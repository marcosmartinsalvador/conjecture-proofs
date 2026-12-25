import conjectures.posa_square_cycle.Bound

/-!
**The count at a place.** A round of `c` places seen from place `0`: `e t` says that a point `x`
outside the cycle is joined to place `t`, `n t` that the point at place `0` is not joined to place
`t`. The first way out ahead is at `B`, the first way in behind is at `c - A`. Then the misses `n`
are at least about half of what lies between.
-/

namespace Posa

open Finset

namespace Count

/-- table of a potential: region (0 ahead, 1 middle, 2 behind, 3 the start), last three `e`, `n` -/
def tab : List ℤ := [-2, 0, -4, -2, -2, -2, -2, -2, -2, 0, -4, -2, -2, -2, -4, -2, -1, 1, -3, -1,
  -2, -1, -2, -1, -1, 1, -3, -1, -2, -1, -3, -1, -3, -1, -3, -3, -3, -1, -3, -1, -3, -1, -3, -3,
  -3, -1, -3, -3, 9, 9, -2, 9, 9, 9, 0, 9, 9, 9, -2, 9, 9, 9, -2, 9]

def psi (r : Fin 4) (a b d m : Bool) : ℤ :=
  tab.getD (16 * r.val + 8 * a.toNat + 4 * b.toNat + 2 * d.toNat + m.toNat) 0

/-- a step to a region that is allowed -/
def okr (r r' : Fin 4) : Bool :=
  (r == 3 && (r' == 0 || r' == 1)) || (r == 0 && (r' == 0 || r' == 1)) ||
    (r == 1 && (r' == 1 || r' == 2)) || (r == 2 && r' == 2)

theorem step : ∀ (r r' : Fin 4) (a b d m e m' : Bool), okr r r' = true →
    (a && b && d && e) = false → (r = 0 → d = true → (m || m') = true) →
    (r' = 2 → e = true → (m' || m) = true) → (r = 3 → r' = 0 → e = false) →
    psi r' b d e m' ≤ psi r a b d m + 2 * m'.toNat - 2 * e.toNat + 2 * (!b && d && e).toNat +
      (if r' = 1 then 1 else 0) := by
  decide

theorem start : ∀ a b : Bool, psi 3 a b true false ≤ -2 + 2 * (!a && b).toNat := by decide

theorem stop : ∀ (r : Fin 4) (a b e m : Bool), (r = 1 ∨ (r = 2 ∧ e = false)) →
    -3 ≤ psi r a b e m := by decide

end Count

open Posa.Count in
/-- the count, in the form of a round word -/
theorem count_core {c A B : ℕ} {e n : ℕ → Bool} (he : ∀ t, e (t + c) = e t)
    (h4 : ∀ t, (e t && e (t + 1) && e (t + 2) && e (t + 3)) = false) (h0 : e 0 = true)
    (hn0 : n 0 = false) (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A + B ≤ c)
    (a1 : 1 < B → e 1 = false)
    (a2 : ∀ q, 2 ≤ q → q < B → e q = true → (n q || n (q + 1)) = true)
    (b1 : 1 < A → e (c - 1) = false)
    (b2 : ∀ q, 2 ≤ q → q < A → e (c - q) = true → (n (c - q) || n (c - q - 1)) = true) :
    2 * ∑ t ∈ range c, (e t).toNat ≤ 2 * ∑ t ∈ range c, (n t).toNat +
      2 * ∑ t ∈ range c, (!e t && e (t + 1) && e (t + 2)).toNat + (c + 1 - A - B) + 3 := by
  have hc : 2 ≤ c := by omega
  let ρ : ℕ → Fin 4 := fun j => if j = 0 then 3 else if j < B then 0 else if j ≤ c - A then 1 else 2
  let s : ℕ → ℕ := fun j => (!e (j + c - 2) && e (j + c - 1) && e j).toNat
  have key : ∀ j, j < c → psi (ρ j) (e (j + c - 2)) (e (j + c - 1)) (e j) (n j) ≤
      ∑ t ∈ range (j + 1), (2 * ((n t).toNat : ℤ) - 2 * (e t).toNat + 2 * s t +
        if ρ t = 1 then 1 else 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [sum_range_one]
      have := start (e (0 + c - 2)) (e (0 + c - 1))
      simp only [ρ, s, h0, hn0] at this ⊢
      simpa using this
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      rw [sum_range_succ]
      have e1 : e (j + 1 + c - 2) = e (j + c - 1) := by
        rw [show j + 1 + c - 2 = j + c - 1 by omega]
      have e2 : e (j + 1 + c - 1) = e j := by rw [show j + 1 + c - 1 = j + c by omega, he]
      have st := step (ρ j) (ρ (j + 1)) (e (j + c - 2)) (e (j + c - 1)) (e j) (n j) (e (j + 1))
        (n (j + 1)) ?_ ?_ ?_ ?_ ?_
      · simp only [s, e1, e2] at st ⊢
        linarith
      · simp only [ρ]
        split_ifs <;> first | decide | (exfalso; omega)
      · have := h4 (j + c - 2)
        rwa [show j + c - 2 + 1 = j + c - 1 by omega, show j + c - 2 + 2 = j + c by omega,
          show j + c - 2 + 3 = j + 1 + c by omega, he, he] at this
      · intro hr hd
        have : j ≠ 0 ∧ j < B := by
          simp only [ρ] at hr
          split_ifs at hr with h1 h2 h3 <;> simp_all
        rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h
        · rw [a1 this.2] at hd; exact absurd hd (by simp)
        · exact a2 j h this.2 hd
      · intro hr hd
        have : c - A < j + 1 := by
          simp only [ρ] at hr
          split_ifs at hr with h1 h2 h3 <;> simp_all
        obtain ⟨q, hq⟩ : ∃ q, j + 1 = c - q ∧ q < A ∧ 1 ≤ q := ⟨c - (j + 1), by omega, by omega, by omega⟩
        rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | h
        · rw [hq.1, b1 hq.2.1] at hd; exact absurd hd (by simp)
        · have := b2 q h hq.2.1 (by rw [← hq.1]; exact hd)
          rwa [← hq.1, show j + 1 - 1 = j by omega] at this
      · intro h1 h2
        have h1 : j = 0 := by
          simp only [ρ] at h1
          split_ifs at h1 with h3 h4 h5 <;> simp_all
        subst h1
        have : 1 < B := by
          simp only [ρ] at h2
          split_ifs at h2 with h3 h4 h5 <;> simp_all
        exact a1 this
  have fin := key (c - 1) (by omega)
  rw [show c - 1 + 1 = c by omega] at fin
  have hst := stop (ρ (c - 1)) (e (c - 1 + c - 2)) (e (c - 1 + c - 1)) (e (c - 1)) (n (c - 1)) (by
    rcases (show A = 1 ∨ 1 < A by omega) with h | h
    · left
      simp only [ρ]
      split_ifs <;> first | decide | (exfalso; omega)
    · right
      refine ⟨?_, b1 h⟩
      simp only [ρ]
      split_ifs <;> first | decide | (exfalso; omega))
  have hs : ∑ t ∈ range c, s t = ∑ t ∈ range c, (!e t && e (t + 1) && e (t + 2)).toNat := by
    rw [← sum_period (g := fun t => (!e t && e (t + 1) && e (t + 2)).toNat) (c := c)
      (fun t => by
        rw [he, show t + c + 1 = t + 1 + c by omega, he, show t + c + 2 = t + 2 + c by omega, he])
      (c - 2)]
    refine sum_congr rfl fun t _ => ?_
    simp only [s]
    rw [show c - 2 + t = t + c - 2 by omega, show t + c - 2 + 1 = t + c - 1 by omega,
      show t + c - 2 + 2 = t + c by omega, he]
  have hm : ∑ t ∈ range c, (if ρ t = 1 then (1 : ℤ) else 0) = c + 1 - A - B := by
    rw [sum_boole]
    have : {t ∈ range c | ρ t = 1} = Ico B (c - A + 1) := by
      ext t
      simp only [mem_filter, mem_range, mem_Ico, ρ]
      split_ifs <;> simp <;> omega
    rw [this, Nat.card_Ico]
    omega
  rw [sum_add_distrib, hm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at fin
  have hs' : ∑ t ∈ range c, (s t : ℤ) =
      ∑ t ∈ range c, ((!e t && e (t + 1) && e (t + 2)).toNat : ℤ) := by exact_mod_cast hs
  rw [hs'] at fin
  zify
  rw [show ((c + 1 - A - B : ℕ) : ℤ) = c + 1 - A - B by omega]
  linarith

section
open Classical
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

/-- the places that the point at place `i` is not joined to -/
noncomputable def nu (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) (i : ℕ) : ℕ :=
  ∑ t ∈ range c, if t ≠ 0 ∧ ¬ G.Adj (f i) (f (i + t)) then 1 else 0

/-- the number of runs `11` or `111` in the row of `x` -/
noncomputable def lam (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) (x : V) : ℕ :=
  ∑ t ∈ range c, if ¬ G.Adj x (f t) ∧ G.Adj x (f (t + 1)) ∧ G.Adj x (f (t + 2)) then 1 else 0

/-- `y x c_i c_{i+q} c_{i+q+1}` is a way out -/
def Ahead (G : SimpleGraph V) (f : ℕ → V) (i : ℕ) (x : V) (q : ℕ) : Prop :=
  G.Adj x (f (i + q)) ∧ (q = 1 ∨ G.Adj (f i) (f (i + q)) ∧ G.Adj (f i) (f (i + q + 1)))

/-- `c_{i-q-1} c_{i-q} c_i x y` is a way in -/
def Behind (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) (i : ℕ) (x : V) (q : ℕ) : Prop :=
  G.Adj x (f (i + c - q)) ∧
    (q = 1 ∨ G.Adj (f i) (f (i + c - q)) ∧ G.Adj (f i) (f (i + c - q - 1)))

/-- **The count.** -/
theorem Opt.count (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) {i A B : ℕ} (hi : G.Adj x (f i))
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A + B ≤ c) (hb : ∀ q, 1 ≤ q → q < B → ¬ Ahead G f i x q)
    (ha : ∀ q, 1 ≤ q → q < A → ¬ Behind G c f i x q) :
    2 * deg G c f x ≤ 2 * nu G c f i + 2 * lam G c f x + (c + 1 - A - B) + 3 := by
  have hper := hC.per
  have h := count_core (c := c) (A := A) (B := B) (e := fun t => decide (G.Adj x (f (i + t))))
    (n := fun t => decide (t ≠ 0 ∧ ¬ G.Adj (f i) (f (i + t))))
    (fun t => by simp only [← add_assoc, hper]) (fun t => ?_) (by simpa using hi) (by simp)
    hA hB hAB (fun h => ?_) (fun q h1 h2 h3 => ?_) (fun h => ?_) (fun q h1 h2 h3 => ?_)
  · have hp : ∀ g : ℕ → ℕ, (∀ t, g (t + c) = g t) → ∑ t ∈ range c, g (i + t) = ∑ t ∈ range c, g t :=
      fun g hg => sum_period hg i
    have e1 : ∑ t ∈ range c, (decide (G.Adj x (f (i + t)))).toNat = deg G c f x := by
      unfold deg
      rw [← hp (row G f x) (row_per hC.toCycF x)]
      refine sum_congr rfl fun t _ => ?_
      unfold row
      by_cases h : G.Adj x (f (i + t)) <;> simp [h]
    have e2 : ∑ t ∈ range c, (decide (t ≠ 0 ∧ ¬ G.Adj (f i) (f (i + t)))).toNat = nu G c f i := by
      unfold nu
      refine sum_congr rfl fun t _ => ?_
      by_cases h : t ≠ 0 ∧ ¬ G.Adj (f i) (f (i + t))
      · rw [ite_eq_left h, decide_eq_true h]; rfl
      · rw [ite_eq_right h, decide_eq_false h]; rfl
    have e3 : ∑ t ∈ range c, (!decide (G.Adj x (f (i + t))) && decide (G.Adj x (f (i + (t + 1)))) &&
        decide (G.Adj x (f (i + (t + 2))))).toNat = lam G c f x := by
      unfold lam
      rw [← hp (fun t => if ¬ G.Adj x (f t) ∧ G.Adj x (f (t + 1)) ∧ G.Adj x (f (t + 2)) then 1 else 0)
        (fun t => by
          rw [hper, show t + c + 1 = t + 1 + c by omega, hper, show t + c + 2 = t + 2 + c by omega,
            hper])]
      refine sum_congr rfl fun t _ => ?_
      simp only [← add_assoc]
      by_cases h : G.Adj x (f (i + t)) <;> by_cases h' : G.Adj x (f (i + t + 1)) <;>
        by_cases h'' : G.Adj x (f (i + t + 2)) <;> simp [h, h', h'']
    rw [e1, e2, e3] at h
    exact h
  · by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, ← add_assoc] at h
    exact hC.no_four hx (i + t) h.1.1.1 h.1.1.2 h.1.2 h.2
  · have := hb 1 le_rfl h
    rw [decide_eq_false_iff_not]
    exact fun h' => this ⟨h', Or.inl rfl⟩
  · have := hb q (by omega) h2
    have h3 := of_decide_eq_true h3
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_contra h4
    push Not at h4
    exact this ⟨h3, Or.inr ⟨h4.1 (by omega), h4.2 (by omega)⟩⟩
  · have := ha 1 le_rfl h
    rw [decide_eq_false_iff_not, show i + (c - 1) = i + c - 1 by omega]
    exact fun h' => this ⟨h', Or.inl rfl⟩
  · have := ha q (by omega) h2
    have h3 := of_decide_eq_true h3
    rw [show i + (c - q) = i + c - q by omega] at h3 ⊢
    rw [show i + (c - q - 1) = i + c - q - 1 by omega]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_contra h4
    push Not at h4
    exact this ⟨h3, Or.inr ⟨h4.1 (by omega), h4.2 (by omega)⟩⟩

end

end Posa
