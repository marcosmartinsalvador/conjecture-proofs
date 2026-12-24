import conjectures.torus_grid_crossing.Kuratowski
import conjectures.torus_grid_crossing.Count
import Mathlib.Topology.Connected.PathConnected

/-!
# One copy of the subdivided `K_{3,3}` in the torus grid

`Sys m n` is what is left of a drawing: the points, and for every red edge `v — v + (1,0)` and
blue edge `v — v + (0,1)` a set in the plane joining the end points, with numbers `rb, bb, rr`
that are at least `1` for two edges without a common end whose sets meet.
-/

namespace TorusGridCrossing

open Finset

/-- Nine sets joining three points to three points. -/
theorem nine_sets (a b : Fin 3 → ℂ) (F : Fin 3 → Fin 3 → Set ℂ)
    (h : ∀ i j, JoinedIn (F i j) (a i) (b j)) :
    ∃ i k j l, i < k ∧ j ≠ l ∧ ∃ z, z ∈ F i j ∧ z ∈ F k l := by
  choose p hp using h
  by_contra hcon
  push Not at hcon
  refine nine_curves a b (fun i j => (p i j).extend) (fun i j => (p i j).continuous_extend)
    (fun i j => (p i j).extend_zero) (fun i j => (p i j).extend_one) ?_
  intro i k j l hik hjl s t hst
  have m1 : ∀ i j s, (p i j).extend s ∈ F i j := fun i j s => by
    have : (p i j).extend s ∈ Set.range (p i j).extend := ⟨s, rfl⟩
    rw [Path.extend_range] at this
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact hp i j u
  rcases lt_or_gt_of_ne hik with h | h
  · exact hcon i k j l h hjl _ (m1 i j s) (by have := m1 k l t; rwa [← hst] at this)
  · exact hcon k i l j h hjl.symm _ (m1 k l t)
      (by have := m1 i j s; rwa [hst] at this)

/-- A chain of sets joining consecutive points joins the ends. -/
lemma chain (p : ℕ → ℂ) (S : ℕ → Set ℂ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → JoinedIn (S i) (p i) (p (i + 1))) :
    JoinedIn {z | ∃ i, a ≤ i ∧ i ≤ b ∧ z ∈ S i} (p a) (p (b + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact (h a le_rfl le_rfl).mono fun z hz => ⟨a, le_rfl, le_rfl, hz⟩
  | succ b hab ih =>
    refine JoinedIn.trans ((ih fun i h1 h2 => h i h1 (by omega)).mono ?_)
      ((h (b + 1) (by omega) le_rfl).mono fun z hz => ⟨b + 1, by omega, le_rfl, hz⟩)
    rintro z ⟨i, h1, h2, h3⟩
    exact ⟨i, h1, by omega, h3⟩

structure Sys (m n : ℕ) where
  P : ZMod m × ZMod n → ℂ
  R : ZMod m × ZMod n → Set ℂ
  B : ZMod m × ZMod n → Set ℂ
  hR : ∀ v, JoinedIn (R v) (P v) (P (v + (1, 0)))
  hB : ∀ v, JoinedIn (B v) (P v) (P (v + (0, 1)))
  rb : ZMod m × ZMod n → ZMod m × ZMod n → ℤ
  bb : ZMod m × ZMod n → ZMod m × ZMod n → ℤ
  rr : ZMod m × ZMod n → ZMod m × ZMod n → ℤ
  rb0 : ∀ v w, 0 ≤ rb v w
  bb0 : ∀ v w, 0 ≤ bb v w
  rr0 : ∀ v w, 0 ≤ rr v w
  rb1 : ∀ v w, v ≠ w → v ≠ w + (0, 1) → v + (1, 0) ≠ w → v + (1, 0) ≠ w + (0, 1) →
    (∃ z, z ∈ R v ∧ z ∈ B w) → 1 ≤ rb v w
  bb1 : ∀ v w, v ≠ w → v ≠ w + (0, 1) → v + (0, 1) ≠ w → (∃ z, z ∈ B v ∧ z ∈ B w) → 1 ≤ bb v w
  rr1 : ∀ v w, v ≠ w → v ≠ w + (1, 0) → v + (1, 0) ≠ w → (∃ z, z ∈ R v ∧ z ∈ R w) → 1 ≤ rr v w

variable {m n : ℕ}

/-- Two residues with representatives closer than the modulus are different. -/
lemma cast_ne {N : ℕ} (a b : ℤ) (h : a ≠ b) (h1 : a - b < N) (h2 : b - a < N) :
    (a : ZMod N) ≠ b := by
  intro e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  obtain ⟨c, hc⟩ := e
  have hc0 : c ≠ 0 := by rintro rfl; apply h; linarith
  rcases lt_or_gt_of_ne hc0 with hc1 | hc1
  · have : (N : ℤ) * c ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  · have : (N : ℤ) * 1 ≤ N * c := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith

/-- The point of the torus with integer coordinates `a, b`. -/
def pt (a b : ℤ) : ZMod m × ZMod n := ((a : ZMod m), (b : ZMod n))

lemma pt_ne_left {a b c d : ℤ} (h : a ≠ c) (h1 : a - c < m) (h2 : c - a < m)
    (v : ZMod m × ZMod n) : v + pt a b ≠ v + pt c d := by
  intro e; exact cast_ne a c h h1 h2 (congrArg Prod.fst (add_left_cancel e))

lemma pt_ne_right {a b c d : ℤ} (h : b ≠ d) (h1 : b - d < n) (h2 : d - b < n)
    (v : ZMod m × ZMod n) : v + pt a b ≠ v + pt c d := by
  intro e; exact cast_ne b d h h1 h2 (congrArg Prod.snd (add_left_cancel e))

lemma pt_right (v : ZMod m × ZMod n) (a b : ℤ) : v + pt a b + (1, 0) = v + pt (a + 1) b := by
  ext <;> simp [pt, add_assoc]

lemma pt_up (v : ZMod m × ZMod n) (a b : ℤ) : v + pt a b + (0, 1) = v + pt a (b + 1) := by
  ext <;> simp [pt, add_assoc]

section meet
variable (S : Sys m n) (v : ZMod m × ZMod n) {a b c d : ℤ} {z : ℂ}

lemma rb_meet (h1 : z ∈ S.R (v + pt a b)) (h2 : z ∈ S.B (v + pt c d))
    (h : (1 < c - a ∧ c - a < m) ∨ (0 < a - c ∧ a - c < m - 1) ∨ (1 < b - d ∧ b - d < n) ∨
      (0 < d - b ∧ d - b < n - 1)) : 1 ≤ S.rb (v + pt a b) (v + pt c d) := by
  refine S.rb1 _ _ ?_ ?_ ?_ ?_ ⟨z, h1, h2⟩ <;> (try simp only [pt_right, pt_up]) <;>
    rcases h with h | h | h | h <;>
    first
    | exact pt_ne_left (by omega) (by omega) (by omega) v
    | exact pt_ne_right (by omega) (by omega) (by omega) v

lemma bb_meet (h1 : z ∈ S.B (v + pt a b)) (h2 : z ∈ S.B (v + pt c d))
    (h : (0 < c - a ∧ c - a < m) ∨ (0 < a - c ∧ a - c < m)) :
    1 ≤ S.bb (v + pt a b) (v + pt c d) := by
  refine S.bb1 _ _ ?_ ?_ ?_ ⟨z, h1, h2⟩ <;> (try simp only [pt_up]) <;>
    exact pt_ne_left (by omega) (by omega) (by omega) v

lemma rr_meet (h1 : z ∈ S.R (v + pt a b)) (h2 : z ∈ S.R (v + pt c d))
    (h : 0 < d - b ∧ d - b < n) : 1 ≤ S.rr (v + pt a b) (v + pt c d) := by
  refine S.rr1 _ _ ?_ ?_ ?_ ⟨z, h1, h2⟩ <;> (try simp only [pt_right]) <;>
    exact pt_ne_right (by omega) (by omega) (by omega) v

end meet

lemma le_sum₁ {s : Finset ℕ} {f : ℕ → ℤ} (hf : ∀ i, 0 ≤ f i) {i : ℕ} (hi : i ∈ s)
    (h : 1 ≤ f i) : 1 ≤ ∑ i ∈ s, f i :=
  h.trans (single_le_sum (f := f) (fun j _ => hf j) hi)

lemma le_sum₂ {s t : Finset ℕ} {f : ℕ → ℕ → ℤ} (hf : ∀ i k, 0 ≤ f i k) {i k : ℕ} (hi : i ∈ s)
    (hk : k ∈ t) (h : 1 ≤ f i k) : 1 ≤ ∑ i ∈ s, ∑ k ∈ t, f i k :=
  le_sum₁ (f := fun i => ∑ k ∈ t, f i k) (fun i => sum_nonneg fun k _ => hf i k) hi
    (le_sum₁ (hf i) hk h)

/-- Red-blue pairs on paths without a common end, in the copy at `v`. -/
def copyRB (S : Sys m n) (v : ZMod m × ZMod n) (x y : ℕ) : ℤ :=
  (∑ i ∈ Icc (x + 1) (m - 1), S.rb (v + pt (-i) 1) (v + pt 0 0))
  + (S.rb (v + pt 0 (1 + y)) (v + pt 0 0))
  + (∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 0 0))
  + (∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt 0 k))
  + (∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt (-x) k))
  + (S.rb (v + pt 0 1) (v + pt (-x) 0))
  + (∑ i ∈ Icc 1 x, S.rb (v + pt (-i) 0) (v + pt 1 0))
  + (∑ i ∈ Icc 1 x, ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 0) (v + pt 0 k))
  + (∑ i ∈ Icc 1 x, ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 0) (v + pt 1 k))
  + (S.rb (v + pt 0 (1 + y)) (v + pt (-x) 0))
  + (∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt 0 1) (v + pt 1 k))
  + (∑ k ∈ Icc 1 y, S.rb (v + pt 0 1) (v + pt (-x) k))
  + (∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 1 0))
  + (∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 1) (v + pt 0 k))
  + (∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 1) (v + pt 1 k))

/-- Blue-blue pairs on paths without a common end, in the copy at `v`. -/
def copyBB (S : Sys m n) (v : ZMod m × ZMod n) (x y : ℕ) : ℤ :=
  (S.bb (v + pt 0 0) (v + pt 1 0))
  + (∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt 0 0) (v + pt 1 k))
  + (∑ k ∈ Icc 1 y, S.bb (v + pt 0 0) (v + pt (-x) k))
  + (S.bb (v + pt (-x) 0) (v + pt 1 0))
  + (∑ k ∈ Icc 1 y, S.bb (v + pt (-x) 0) (v + pt 0 k))
  + (∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt (-x) 0) (v + pt 1 k))
  + (∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt 0 k))
  + (∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt (-x) k))

/-- Red-red pairs on paths without a common end, in the copy at `v`. -/
def copyRR (S : Sys m n) (v : ZMod m × ZMod n) (x y : ℕ) : ℤ :=
  (S.rr (v + pt 0 0) (v + pt 0 1))
  + (∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt 0 0) (v + pt (-i) 1))
  + (∑ i ∈ Icc 1 x, S.rr (v + pt 0 0) (v + pt (-i) (1 + y)))
  + (∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 1))
  + (∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 (1 + y)))
  + (S.rr (v + pt 0 1) (v + pt 0 (1 + y)))
  + (∑ i ∈ Icc 1 x, S.rr (v + pt 0 1) (v + pt (-i) (1 + y)))
  + (∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt (-i) 1) (v + pt 0 (1 + y)))

/-- Nine named sets joining three points to three points. -/
lemma nine_named {a0 a1 a2 b0 b1 b2 : ℂ} {F00 F01 F02 F10 F11 F12 F20 F21 F22 : Set ℂ}
    (h00 : JoinedIn F00 a0 b0) (h01 : JoinedIn F01 a0 b1) (h02 : JoinedIn F02 a0 b2)
    (h10 : JoinedIn F10 a1 b0) (h11 : JoinedIn F11 a1 b1) (h12 : JoinedIn F12 a1 b2)
    (h20 : JoinedIn F20 a2 b0) (h21 : JoinedIn F21 a2 b1) (h22 : JoinedIn F22 a2 b2) :
    ∃ z, (z ∈ F00 ∧ (z ∈ F11 ∨ z ∈ F12 ∨ z ∈ F21 ∨ z ∈ F22)) ∨
      (z ∈ F01 ∧ (z ∈ F10 ∨ z ∈ F12 ∨ z ∈ F20 ∨ z ∈ F22)) ∨
      (z ∈ F02 ∧ (z ∈ F10 ∨ z ∈ F11 ∨ z ∈ F20 ∨ z ∈ F21)) ∨
      (z ∈ F10 ∧ (z ∈ F21 ∨ z ∈ F22)) ∨ (z ∈ F11 ∧ (z ∈ F20 ∨ z ∈ F22)) ∨
      (z ∈ F12 ∧ (z ∈ F20 ∨ z ∈ F21)) := by
  obtain ⟨i, k, j, l, hik, hjl, z, h1, h2⟩ := nine_sets ![a0, a1, a2] ![b0, b1, b2]
    ![![F00, F01, F02], ![F10, F11, F12], ![F20, F21, F22]] (by
      intro i j; fin_cases i <;> fin_cases j <;> assumption)
  refine ⟨z, ?_⟩
  fin_cases i <;> fin_cases k <;> first | exact absurd hik (by decide) | skip
  all_goals fin_cases j <;> fin_cases l <;> first | exact absurd rfl hjl | skip
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h1 h2
    tauto

end TorusGridCrossing
