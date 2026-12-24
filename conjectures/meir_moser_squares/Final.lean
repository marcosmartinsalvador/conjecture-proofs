import conjectures.meir_moser_squares.SoundPart
import conjectures.meir_moser_squares.Table

/-!
**From the last part to a good start.**
-/

namespace MeirMoser.Check

open Finset

/-- The body of `last`. -/
def last1 : List ℕ → ℕ → Prop
  | [], j => 8416 ≤ j
  | o :: C, j => (j < 8416 → ∀ m < 32, (32 * j + 46) * capf o m ≤ 0xa3333333) ∧ last1 C (j + 1)

/-- `last` on the unpacked caps. -/
noncomputable def last0 (C : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun j => Nat.ble 8416 j) (fun o _ ih j =>
    br (lef (Nat.mul (capv o) (Nat.add (Nat.mul 32 j) 46)) (Nat.mul 0xa3333333 ON)) (frc (Nat.succ j) ih) false) C

theorem last0_cons (o : ℕ) (C : List ℕ) (j : ℕ) : last0 (o :: C) j =
    br (lef (Nat.mul (capv o) (Nat.add (Nat.mul 32 j) 46)) (Nat.mul 0xa3333333 ON)) (frc (Nat.succ j) (last0 C)) false := rfl

theorem last0_eq {C : List ℕ} {j : ℕ} (h : last0 C j = true) : last1 C j := by
  induction C generalizing j with
  | nil => exact ble_iff.1 h
  | cons o C ih =>
    rw [last0_cons, br_and, frc_eq] at h
    refine ⟨fun hj m hm => ?_, ih h.2⟩
    have e1 : Nat.mul (capv o) (Nat.add (Nat.mul 32 j) 46) = vec Y 32 fun m => (32 * j + 46) * capf o m := by rw [← vec_mul, ← capv_eq]; exact Nat.mul_comm _ _
    have e2 : Nat.mul 0xa3333333 ON = vec Y 32 fun _ => 0xa3333333 * 1 := by rw [← vec_mul, ← ON_eq]; rfl
    have h1 := h.1
    rw [e1, e2] at h1
    have h2 := lef_sound (fun i _ => ?_) (fun i _ => by norm_num) h1 m hm
    · simpa using h2
    · have h3 : capf o i ≤ 2 ^ 17 := (Nat.mod_lt _ (by positivity)).le
      exact (Nat.mul_le_mul (show 32 * j + 46 ≤ 2 ^ 19 by omega) h3).trans (by norm_num)

theorem last_eq {L : List ℕ} {j : ℕ} (h : last L j = true) : last1 (unC L) j := last0_eq h

theorem last1_get : ∀ {C : List ℕ} {j : ℕ}, last1 C j → ∀ k, j + k < 8416 → ∀ m < 32, (32 * (j + k) + 46) * capf (C.getD k 0) m ≤ 0xa3333333
  | [], j, h, k, hk => by have : 8416 ≤ j := h; omega
  | o :: C, j, h, 0, hk => fun m hm => h.1 hk m hm
  | o :: C, j, h, k + 1, hk => fun m hm => by
    have := last1_get h.2 k (by omega) m hm
    rw [show j + (k + 1) = j + 1 + k by omega]; exact this

theorem last_sound {L : List ℕ} (h : last L 1024 = true) {l : ℕ} (hl : 2 ^ 15 ≤ l) : ((l : ℝ) + 15) / 48 * capR (unC L) l ≤ 0.85 := by
  unfold capR
  split_ifs with h2
  · have k := last1_get (last_eq h) (l / 32 - 1024) (by omega) (l % 32) (by omega)
    have e : (l + 15) * capf ((unC L).getD (l / 32 - 1024) 0) (l % 32) ≤ 0xa3333333 := (Nat.mul_le_mul_right _ (by omega)).trans k
    have e' : ((l : ℝ) + 15) * (capf ((unC L).getD (l / 32 - 1024) 0) (l % 32) : ℝ) ≤ 2738041651 := by exact_mod_cast e
    generalize (capf ((unC L).getD (l / 32 - 1024) 0) (l % 32) : ℝ) = q at e' ⊢
    rw [show ((l : ℝ) + 15) / 48 * (q / 2 ^ 26) = (l + 15) * q / (48 * 2 ^ 26) by ring, div_le_iff₀ (by positivity)]
    linarith
  · norm_num

/-- When all entries are used, no box waits, and the numbers of the last state are right, the start is good. -/
theorem Mid.start {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {x y : ℝ} {L : List ℕ} {w h e A : ℕ} (hT : TabOk T N) (hx : 0 < x) (hy : 0 < y)
    (ha : x * y = Real.pi ^ 2 / 6 - 1) (h0 : Move {(x, y)} (Ico 2 2000) S₀) (g : Mid T S₀ (unC L) w h e [] (N + 1) A)
    (hl : last L 1024 = true) (h1 : 2 ^ 76 + e ≤ w) (h2 : w + e ≤ 2 ^ 86) (h3 : 10000 * A ≤ 65 * 2 ^ 96) : ∃ P Q R E, GoodStart x y P Q R E := by
  obtain ⟨_, W, H, S, R, E, La, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6⟩ := g
  have hS : S = 0 := a5
  subst hS
  have hU : (U : ℝ) = 2 ^ 96 := by norm_num [U]
  rw [b2.all hT] at b1
  have hm := h0.trans b1 (by rw [disjoint_left]; intro m h1 h2; rw [mem_Ico] at h1 h2; omega)
  rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)] at hm
  have h1' : (2 : ℝ) ^ 76 + e ≤ w := by exact_mod_cast h1
  have h2' : (w : ℝ) + e ≤ 2 ^ 86 := by exact_mod_cast h2
  have h3' : 10000 * (A : ℝ) ≤ 65 * 2 ^ 96 := by exact_mod_cast h3
  refine ⟨W, H, R, E, hx, hy, ha, by simpa using hm, ?_, ?_, a4, fun r hr => (b3 r hr).1, fun r hr => (b3 r hr).2.1, fun r hr => (b3 r hr).2.2,
    fun r hr => (b4 r hr).1, fun r hr => (b4 r hr).2.1, fun r hr => (b4 r hr).2.2, fun l hl2 => ?_, ?_⟩
  · have := a1.lo; rw [hU] at this; linarith
  · have := a1.hi; rw [hU] at this; linarith
  · exact (mul_le_mul_of_nonneg_left (b6 l hl2) (by positivity)).trans (last_sound hl hl2)
  · rw [hU] at b5; linarith

end MeirMoser.Check
