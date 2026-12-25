import conjectures.posa_square_cycle.Base
import conjectures.posa_square_cycle.Levels

/-!
Longest square cycles with most 3-chords and 4-chords, and the chord bound: a point outside sees at
most `(2c+1)/3` of the `c` points.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- number of pairs `f t ~ f (t+m)` -/
noncomputable def chords (G : SimpleGraph V) (c m : ℕ) (f : ℕ → V) : ℕ :=
  ∑ t ∈ range c, if G.Adj (f t) (f (t + m)) then 1 else 0

/-- A longest square cycle with most 3-chords and then most 4-chords. -/
structure Opt (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop extends CycF G c f where
  longest : ∀ l, SqCyc G l → l.length ≤ c
  opt : ∀ g, CycF G c g → chords G c 3 g ≤ chords G c 3 f ∧
    (chords G c 3 g = chords G c 3 f → chords G c 4 g ≤ chords G c 4 f)

variable {c : ℕ} {f : ℕ → V}

/-- The move, for a longest square cycle: it is impossible when it gains a point. -/
theorem Opt.no_move (hC : Opt G c f) {t s : ℕ} (h1 : t + 2 ≤ s) (h2 : s ≤ t + c) (P : List V)
    (hnd : P.Nodup) (hdis : ∀ p ∈ P, ∀ i, s ≤ i → i ≤ t + c + 1 → f i ≠ p)
    (hp : SqP G (f t :: f (t + 1) :: (P ++ [f s, f (s + 1)]))) : P.length + t + 2 ≤ s := by
  rcases eq_or_ne P [] with rfl | hP
  · simpa using h1
  · obtain ⟨l, hl, hlen⟩ := hC.toCycF.move h1 h2 P hP hnd hdis hp
    have := hC.longest l hl
    omega

/-- Exchange the point at place `z` for `x`. -/
def swap (c : ℕ) (f : ℕ → V) (z : ℕ) (x : V) (t : ℕ) : V := if t % c = z % c then x else f t

theorem swap_self (z : ℕ) (x : V) : swap c f z x z = x := by simp [swap]

theorem mod_ne {c s z : ℕ} (h1 : s ≠ z) (h2 : s < z + c) (h3 : z < s + c) : s % c ≠ z % c := by
  intro h
  rcases lt_or_gt_of_ne h1 with h4 | h4
  · have := (Nat.modEq_iff_dvd' h4.le).1 h
    have := Nat.le_of_dvd (by omega) this
    omega
  · have := (Nat.modEq_iff_dvd' h4.le).1 h.symm
    have := Nat.le_of_dvd (by omega) this
    omega

theorem swap_ne {z t : ℕ} (x : V) (h1 : t ≠ z) (h2 : t < z + c) (h3 : z < t + c) :
    swap c f z x t = f t := by
  simp [swap, mod_ne h1 h2 h3]

theorem swap_cycF (hC : CycF G c f) (hc : 5 ≤ c) {z : ℕ} {x : V} (hx : ∀ t, f t ≠ x)
    (h1 : G.Adj x (f z)) (h2 : G.Adj x (f (z + 1))) (h4 : G.Adj x (f (z + 3)))
    (h5 : G.Adj x (f (z + 4))) : CycF G c (swap c f (z + 2) x) := by
  have hper : ∀ t, swap c f (z + 2) x (t + c) = swap c f (z + 2) x t := by
    intro t; simp only [swap, Nat.add_mod_right, hC.per]
  -- neighbours of place `z + 2` in any period
  have key : ∀ t j, t % c = (z + 2) % c → f (t + j) = f (z + 2 + j) := by
    intro t j h
    rw [← hC.mod (t + j), ← hC.mod (z + 2 + j), Nat.add_mod t, Nat.add_mod (z + 2), h]
  have key2 : ∀ t j, (t + j) % c = (z + 2) % c → j ≤ 2 → f t = f (z + 2 - j) := by
    intro t j h hj
    have h6 : t % c = (z + 2 - j) % c := by
      have : (t + j) ≡ (z + 2 - j) + j [MOD c] := by
        rw [Nat.sub_add_cancel (by omega)]; exact h
      exact Nat.ModEq.add_right_cancel' j this
    rw [← hC.mod t, ← hC.mod (z + 2 - j), h6]
  refine ⟨hC.three, hper, ?_, ?_, ?_⟩
  · intro s t hst hts
    unfold swap
    split_ifs with h6 h7 h7
    · exact absurd (h6.trans h7.symm) (mod_ne (by omega) (by omega) (by omega))
    · exact (hx t).symm
    · exact hx s
    · exact hC.inj s t hst hts
  · intro t
    unfold swap
    split_ifs with h6 h7 h7
    · exact absurd (h6.trans h7.symm) (mod_ne (by omega) (by omega) (by omega))
    · rw [key t 1 h6]; exact h4
    · rw [key2 t 1 h7 (by omega)]; exact h2.symm
    · exact hC.adj1 t
  · intro t
    unfold swap
    split_ifs with h6 h7 h7
    · exact absurd (h6.trans h7.symm) (mod_ne (by omega) (by omega) (by omega))
    · rw [key t 2 h6]; exact h5
    · rw [key2 t 2 h7 (by omega)]; exact h1.symm
    · exact hC.adj2 t

open Classical in
/-- chords of `f` at place `z` with difference `m` -/
theorem chords_split (hper : ∀ t, f (t + c) = f t) {m z : ℕ} (hm : 0 < m) (hmc : 2 * m < c) :
    chords G c m f = (if G.Adj (f z) (f (z + m)) then 1 else 0)
      + (if G.Adj (f (z + m)) (f (z + 2 * m)) then 1 else 0)
      + ∑ t ∈ ((range c).erase 0).erase m, if G.Adj (f (z + t)) (f (z + t + m)) then 1 else 0 := by
  have hp : ∀ t, (if G.Adj (f (t + c)) (f (t + c + m)) then 1 else 0)
      = (if G.Adj (f t) (f (t + m)) then 1 else 0) := by
    intro t; rw [show t + c + m = t + m + c by ring, hper, hper]
  rw [chords, ← sum_period (g := fun t => if G.Adj (f t) (f (t + m)) then 1 else 0) hp z,
    ← add_sum_erase (range c) _ (mem_range.2 (show 0 < c by omega)),
    ← add_sum_erase ((range c).erase 0) _
      (mem_erase.2 ⟨hm.ne', mem_range.2 (show m < c by omega)⟩), ← add_assoc]
  simp only [add_zero]
  rw [show z + m + m = z + 2 * m by ring]

open Classical in
/-- Chords after an exchange. -/
theorem chords_swap (hper : ∀ t, f (t + c) = f t) (hper' : ∀ (z : ℕ) (x : V) t,
      swap c f z x (t + c) = swap c f z x t) {m z : ℕ} {x : V} (hm : 0 < m) (hmc : 2 * m < c) :
    chords G c m (swap c f (z + m) x) + (if G.Adj (f z) (f (z + m)) then 1 else 0)
      + (if G.Adj (f (z + m)) (f (z + 2 * m)) then 1 else 0)
    = chords G c m f + (if G.Adj (f z) x then 1 else 0) + (if G.Adj x (f (z + 2 * m)) then 1 else 0) := by
  rw [chords_split hper (z := z) hm hmc, chords_split (hper' _ _) (z := z) hm hmc, swap_self,
    swap_ne x (by omega) (by omega) (by omega), swap_ne x (by omega) (by omega) (by omega)]
  have : ∑ t ∈ ((range c).erase 0).erase m, (if G.Adj (swap c f (z + m) x (z + t))
        (swap c f (z + m) x (z + t + m)) then 1 else 0)
      = ∑ t ∈ ((range c).erase 0).erase m, (if G.Adj (f (z + t)) (f (z + t + m)) then 1 else 0) := by
    refine sum_congr rfl (fun t ht => ?_)
    simp only [mem_erase, mem_range] at ht
    rw [swap_ne x (by omega) (by omega) (by omega), swap_ne x (by omega) (by omega) (by omega)]
  rw [this]; ring

end Posa
