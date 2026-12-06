import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs
import conjectures.tilted_r_polynomial_comparison.Basic
import conjectures.tilted_r_polynomial_comparison.Gale
import conjectures.tilted_r_polynomial_comparison.PtSupport
import conjectures.tilted_r_polynomial_comparison.PtCells

/-!
# The point count: the flags that differ from a given flag in one step

Plan and proof sketches: `lean_dev/points/PLAN.md`, section "PtLine".

Write `i1 = i + 1`, `m2 = w i`, `m1 = w i1` (so `κ i m2 < κ i m1`) and `W = w s_i`. From the cell
witnesses of `V` we get `a, b ∈ V (i+2)` vanishing on `pre w i`, with `a` of top `m2` and
`a m1 = 0`, and `b` of top `m1`. Since `V (i+2)` meets `vanishOn (pre w (i+2))` only in `0`
(`cell_vanish_bot`), every vector of `V (i+2)` vanishing on `pre w i` is a combination of
`a` and `b` (`pl_decomp`). A flag `V'` adjacent to `V` has a nonzero vector `x` in `V' (i+1)`
vanishing on `pre w i` (`pl_exists_vec`); if `x m1 = 0` then `V' ∈ Cell κ w` (`pl_cell_w`),
otherwise `V' ∈ Cell κ W` (`pl_cell_W`).
-/

namespace TiltedCore

open Finset

variable {n : ℕ} {K : Type} [Field K]

theorem pl_mem_vanishOn {S : Set (Fin n)} {c : Fin n → K} :
    c ∈ vanishOn K S ↔ ∀ e ∈ S, c e = 0 := Iff.rfl

theorem pl_mem_vanishOn_pre {w : Perm n} {k : ℕ} {c : Fin n → K} :
    c ∈ vanishOn K (↑(pre w k) : Set (Fin n)) ↔ ∀ j : Fin n, j.val < k → c (w j) = 0 := by
  rw [pl_mem_vanishOn]
  constructor
  · intro hc j hj
    apply hc
    rw [Finset.mem_coe, mem_pre, Equiv.symm_apply_apply]
    exact hj
  · intro hc e he
    rw [Finset.mem_coe, mem_pre] at he
    have := hc _ he
    rwa [Equiv.apply_symm_apply] at this

theorem pl_W_fst (w : Perm n) (i : Fin n) (h : i.val + 1 < n) :
    mulRefl w (simple i h) i = w ⟨i.val + 1, h⟩ :=
  mulRefl_apply_fst w (simple i h)

theorem pl_W_snd (w : Perm n) (i : Fin n) (h : i.val + 1 < n) :
    mulRefl w (simple i h) ⟨i.val + 1, h⟩ = w i :=
  mulRefl_apply_snd w (simple i h)

theorem pl_W_of_ne (w : Perm n) (i : Fin n) (h : i.val + 1 < n) {j : Fin n}
    (h1 : j.val ≠ i.val) (h2 : j.val ≠ i.val + 1) : mulRefl w (simple i h) j = w j := by
  apply mulRefl_apply_of_ne
  · intro e
    apply h1
    rw [e]
    rfl
  · intro e
    apply h2
    rw [e]
    rfl

/-- Every vector of `Q` vanishing on `S` is a combination of `a` and `b`, when `Q` meets the
vectors vanishing on `S ∪ {m1, m2}` only in `0`. -/
theorem pl_decomp {Q : Submodule K (Fin n → K)} {S : Set (Fin n)} {m1 m2 : Fin n}
    (hQ : Q ⊓ vanishOn K (insert m1 (insert m2 S)) = ⊥) {a b x : Fin n → K}
    (ha : a ∈ Q) (haS : a ∈ vanishOn K S) (hb : b ∈ Q) (hbS : b ∈ vanishOn K S)
    (hx : x ∈ Q) (hxS : x ∈ vanishOn K S)
    (ha2 : a m2 ≠ 0) (ha1 : a m1 = 0) (hb1 : b m1 ≠ 0) :
    ∃ α β : K, x = α • a + β • b := by
  refine ⟨(x m2 - x m1 / b m1 * b m2) / a m2, x m1 / b m1, ?_⟩
  have hy : x - ((x m2 - x m1 / b m1 * b m2) / a m2) • a - (x m1 / b m1) • b ∈
      Q ⊓ vanishOn K (insert m1 (insert m2 S)) := by
    refine Submodule.mem_inf.2 ⟨Q.sub_mem (Q.sub_mem hx (Q.smul_mem _ ha)) (Q.smul_mem _ hb), ?_⟩
    intro e he
    simp only [Set.mem_insert_iff] at he
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases he with rfl | rfl | he
    · rw [ha1, mul_zero, sub_zero, div_mul_cancel₀ _ hb1, sub_self]
    · rw [div_mul_cancel₀ _ ha2]
      ring
    · rw [hxS e he, haS e he, hbS e he]
      ring
  rw [hQ, Submodule.mem_bot, sub_sub, sub_eq_zero] at hy
  exact hy

theorem pl_isTop_comb {κ : Fin n → ℕ} {m1 m2 : Fin n} (hm : κ m2 < κ m1) {a b : Fin n → K}
    (ha : IsTop κ a m2) (hb : IsTop κ b m1) (α β : K) (hβ : β ≠ 0) :
    IsTop κ (α • a + β • b) m1 := by
  refine ⟨?_, ?_⟩
  · have : a m1 = 0 := ha.2 m1 hm
    simp [this, hβ, hb.1]
  · intro e he
    simp [ha.2 e (hm.trans he), hb.2 e he]

/-- The vectors `a` and `b`, from the cell witnesses of `V`. -/
theorem pl_exists_ab (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n)
    (hκi : κ i = κ ⟨i.val + 1, h⟩)
    (w : Perm n) (hw : κ i (w i) < κ i (w ⟨i.val + 1, h⟩))
    (V : Flags K n) (hV : V ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h))) :
    ∃ a b : Fin n → K, a ∈ V (⟨i.val + 1, h⟩ : Fin n).succ ∧
      b ∈ V (⟨i.val + 1, h⟩ : Fin n).succ ∧
      a ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)) ∧
      b ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)) ∧
      IsTop (κ i) a (w i) ∧ a (w ⟨i.val + 1, h⟩) = 0 ∧ IsTop (κ i) b (w ⟨i.val + 1, h⟩) := by
  have hle : i.succ ≤ (⟨i.val + 1, h⟩ : Fin n).succ := by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ]
    simp
  rcases hV with hV | hV
  · obtain ⟨c, hc, hc0, hct⟩ := hV.2 i
    obtain ⟨d, hd, hd0, hdt⟩ := hV.2 ⟨i.val + 1, h⟩
    refine ⟨c, d, hV.1.1 hle hc, hd, ?_, ?_, hct, hct.2 _ hw, ?_⟩
    · rw [pl_mem_vanishOn_pre]
      intro j hj
      exact hc0 j (Fin.lt_def.2 hj)
    · rw [pl_mem_vanishOn_pre]
      intro j hj
      exact hd0 j (Fin.lt_def.2 (by show j.val < i.val + 1; omega))
    · rw [hκi]
      exact hdt
  · have hWj : ∀ j : Fin n, j.val < i.val → mulRefl w (simple i h) j = w j :=
      fun j hj => pl_W_of_ne w i h (by omega) (by omega)
    obtain ⟨c, hc, hc0, hct⟩ := hV.2 i
    obtain ⟨d, hd, hd0, hdt⟩ := hV.2 ⟨i.val + 1, h⟩
    refine ⟨d, c, hd, hV.1.1 hle hc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pl_mem_vanishOn_pre]
      intro j hj
      rw [← hWj j hj]
      exact hd0 j (Fin.lt_def.2 (by show j.val < i.val + 1; omega))
    · rw [pl_mem_vanishOn_pre]
      intro j hj
      rw [← hWj j hj]
      exact hc0 j (Fin.lt_def.2 hj)
    · rw [pl_W_snd, ← hκi] at hdt
      exact hdt
    · rw [← pl_W_fst w i h]
      exact hd0 i (Fin.lt_def.2 (by show i.val < i.val + 1; omega))
    · rw [pl_W_fst] at hct
      exact hct

/-- A witness at a step `k ∉ {i, i+1}` for `w` is a witness for `w s_i`. -/
theorem pl_step_transfer (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n) (w : Perm n)
    (U : Submodule K (Fin n → K)) (k : Fin n) (hk1 : k.val ≠ i.val) (hk2 : k.val ≠ i.val + 1)
    (hc : ∃ c ∈ U, (∀ j : Fin n, j < k → c (w j) = 0) ∧ IsTop (κ k) c (w k)) :
    ∃ c ∈ U, (∀ j : Fin n, j < k → c (mulRefl w (simple i h) j) = 0) ∧
      IsTop (κ k) c (mulRefl w (simple i h) k) := by
  obtain ⟨c, hcU, hc0, hct⟩ := hc
  refine ⟨c, hcU, ?_, ?_⟩
  · intro j hj
    rw [Fin.lt_def] at hj
    by_cases e1 : j.val = i.val
    · have : j = i := Fin.ext e1
      subst this
      rw [pl_W_fst]
      exact hc0 _ (Fin.lt_def.2 (by show j.val + 1 < k.val; omega))
    · by_cases e2 : j.val = i.val + 1
      · have : j = ⟨i.val + 1, h⟩ := Fin.ext e2
        subst this
        rw [pl_W_snd]
        exact hc0 _ (Fin.lt_def.2 (by omega))
      · rw [pl_W_of_ne w i h e1 e2]
        exact hc0 _ (Fin.lt_def.2 hj)
  · rw [pl_W_of_ne w i h hk1 hk2]
    exact hct

theorem pl_step_both (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n) (w : Perm n)
    (V : Flags K n) (hV : V ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h)))
    (k : Fin n) (hk1 : k.val ≠ i.val) (hk2 : k.val ≠ i.val + 1)
    (u : Perm n) (hu : u = w ∨ u = mulRefl w (simple i h)) :
    ∃ c ∈ V k.succ, (∀ j : Fin n, j < k → c (u j) = 0) ∧ IsTop (κ k) c (u k) := by
  rcases hV with hV | hV <;> rcases hu with hu | hu <;> rw [hu]
  · exact hV.2 k
  · exact pl_step_transfer κ i h w _ k hk1 hk2 (hV.2 k)
  · have := pl_step_transfer κ i h (mulRefl w (simple i h)) _ k hk1 hk2 (hV.2 k)
    rwa [mulRefl_mulRefl] at this
  · exact hV.2 k

/-- A flag adjacent to `V` with witnesses at the steps `i` and `i+1` is in the cell. -/
theorem pl_mem_cell (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n) (u : Perm n)
    (V V' : Flags K n) (hV' : IsFlag V') (hadj : Adj i.val V V')
    (hother : ∀ k : Fin n, k.val ≠ i.val → k.val ≠ i.val + 1 →
      ∃ c ∈ V k.succ, (∀ j : Fin n, j < k → c (u j) = 0) ∧ IsTop (κ k) c (u k))
    (hi : ∃ c ∈ V' i.succ, (∀ j : Fin n, j < i → c (u j) = 0) ∧ IsTop (κ i) c (u i))
    (hi1 : ∃ c ∈ V' (⟨i.val + 1, h⟩ : Fin n).succ,
      (∀ j : Fin n, j < ⟨i.val + 1, h⟩ → c (u j) = 0) ∧
      IsTop (κ ⟨i.val + 1, h⟩) c (u ⟨i.val + 1, h⟩)) :
    V' ∈ Cell κ u := by
  refine ⟨hV', fun k => ?_⟩
  by_cases e1 : k.val = i.val
  · have : k = i := Fin.ext e1
    subst this
    exact hi
  by_cases e2 : k.val = i.val + 1
  · have : k = ⟨i.val + 1, h⟩ := Fin.ext e2
    subst this
    exact hi1
  rw [hadj k.succ (by rw [Fin.val_succ]; omega)]
  exact hother k e1 e2

/-- A flag `V'` adjacent to `V` has a nonzero vector in `V' (i+1)` vanishing on `pre w i`. -/
theorem pl_exists_vec (V' : Flags K n) (hV' : IsFlag V') (i : Fin n) (w : Perm n) :
    ∃ x ∈ V' i.succ, x ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)) ∧ x ≠ 0 := by
  have h1 := rankOn_add_finrank (pre w i.val) (V' i.succ)
  have h2 : rankOn (pre w i.val) (V' i.succ) ≤ i.val := by
    unfold rankOn
    calc _ ≤ Module.finrank K ({x // x ∈ pre w i.val} → K) := Submodule.finrank_le _
      _ = (pre w i.val).card := by simp
      _ = i.val := by rw [card_pre, min_eq_left i.isLt.le]
  rw [hV'.2 i.succ, Fin.val_succ] at h1
  have h3 : V' i.succ ⊓ vanishOn K (↑(pre w i.val) : Set (Fin n)) ≠ ⊥ := by
    intro e
    rw [e, finrank_bot] at h1
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨x, (Submodule.mem_inf.1 hx).1, (Submodule.mem_inf.1 hx).2, hx0⟩

theorem pl_bot_two (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n) (w : Perm n)
    (V : Flags K n) (hV : V ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h))) :
    V (⟨i.val + 1, h⟩ : Fin n).succ ⊓
      vanishOn K (insert (w ⟨i.val + 1, h⟩) (insert (w i) (↑(pre w i.val) : Set (Fin n)))) =
      ⊥ := by
  have hpre : (↑(pre w (⟨i.val + 1, h⟩ : Fin n).succ.val) : Set (Fin n)) =
      insert (w ⟨i.val + 1, h⟩) (insert (w i) (↑(pre w i.val) : Set (Fin n))) := by
    rw [Fin.val_succ, pre_succ w ⟨i.val + 1, h⟩, Finset.coe_insert]
    congr 1
    rw [show (⟨i.val + 1, h⟩ : Fin n).val = i.val + 1 from rfl, pre_succ w i, Finset.coe_insert]
  rw [← hpre]
  rcases hV with hV | hV
  · exact cell_vanish_bot κ hV _
  · have := cell_vanish_bot κ hV (⟨i.val + 1, h⟩ : Fin n).succ
    rwa [pre_mulRefl_simple w i h (by rw [Fin.val_succ]; simp)] at this

theorem pl_bot_zero (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n) (w : Perm n)
    (V : Flags K n) (hV : V ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h))) :
    V i.castSucc ⊓ vanishOn K (↑(pre w i.val) : Set (Fin n)) = ⊥ := by
  rcases hV with hV | hV
  · have := cell_vanish_bot κ hV i.castSucc
    rwa [Fin.val_castSucc] at this
  · have := cell_vanish_bot κ hV i.castSucc
    rwa [Fin.val_castSucc, pre_mulRefl_simple w i h (by omega)] at this

theorem pl_succ_le (i : Fin n) (h : i.val + 1 < n) :
    i.succ ≤ (⟨i.val + 1, h⟩ : Fin n).succ := by
  rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ]
  simp

/-- Case `x m1 = 0`: the flag `V'` is in the cell of `w`. -/
theorem pl_cell_w (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n)
    (hκi : κ i = κ ⟨i.val + 1, h⟩) (w : Perm n) (hw : κ i (w i) < κ i (w ⟨i.val + 1, h⟩))
    (V V' : Flags K n) (hV : V ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h)))
    (hV' : IsFlag V') (hadj : Adj i.val V V') {a b : Fin n → K}
    (haV : a ∈ V (⟨i.val + 1, h⟩ : Fin n).succ)
    (haS : a ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)))
    (hbV : b ∈ V (⟨i.val + 1, h⟩ : Fin n).succ)
    (hbS : b ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)))
    (ha : IsTop (κ i) a (w i)) (ha1 : a (w ⟨i.val + 1, h⟩) = 0)
    (hb : IsTop (κ i) b (w ⟨i.val + 1, h⟩))
    (hdec : ∀ x ∈ V (⟨i.val + 1, h⟩ : Fin n).succ,
      x ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)) → ∃ α β : K, x = α • a + β • b)
    {x : Fin n → K} (hx : x ∈ V' i.succ) (hxS : x ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)))
    (hx0 : x ≠ 0) (hx1 : x (w ⟨i.val + 1, h⟩) = 0) : V' ∈ Cell κ w := by
  have hV'2 : V' (⟨i.val + 1, h⟩ : Fin n).succ = V (⟨i.val + 1, h⟩ : Fin n).succ :=
    hadj _ (by rw [Fin.val_succ]; simp)
  have hxV : x ∈ V (⟨i.val + 1, h⟩ : Fin n).succ := hV'2 ▸ hV'.1 (pl_succ_le i h) hx
  obtain ⟨α, β, rfl⟩ := hdec x hxV hxS
  have hβ : β = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha1, mul_zero, zero_add] at hx1
    exact (mul_eq_zero.1 hx1).resolve_right hb.1
  subst hβ
  have hα : α ≠ 0 := by
    rintro rfl
    apply hx0
    simp
  refine pl_mem_cell κ i h w V V' hV' hadj
    (fun k hk1 hk2 => pl_step_both κ i h w V hV k hk1 hk2 w (Or.inl rfl))
    ⟨_, hx, ?_, ?_⟩ ⟨b - (b (w i) / a (w i)) • a, ?_, ?_, ?_⟩
  · intro j hj
    exact pl_mem_vanishOn_pre.1 hxS j (Fin.lt_def.1 hj)
  · exact ⟨by simp [hα, ha.1], fun e he => by simp [ha.2 e he]⟩
  · rw [hV'2]
    exact Submodule.sub_mem _ hbV (Submodule.smul_mem _ _ haV)
  · intro j hj
    have hj' : j.val < i.val + 1 := Fin.lt_def.1 hj
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases e : j.val < i.val
    · rw [pl_mem_vanishOn_pre.1 haS j e, pl_mem_vanishOn_pre.1 hbS j e]
      ring
    · have : j = i := Fin.ext (by omega)
      rw [this, div_mul_cancel₀ _ ha.1, sub_self]
  · rw [← hκi]
    exact ⟨by simp [ha1, hb.1], fun e he => by simp [hb.2 e he, ha.2 e (hw.trans he)]⟩

/-- Case `x m1 ≠ 0`: the flag `V'` is in the cell of `w s_i`. -/
theorem pl_cell_W (κ : Fin n → Fin n → ℕ) (i : Fin n) (h : i.val + 1 < n)
    (hκi : κ i = κ ⟨i.val + 1, h⟩) (w : Perm n) (hw : κ i (w i) < κ i (w ⟨i.val + 1, h⟩))
    (V V' : Flags K n) (hV : V ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h)))
    (hV' : IsFlag V') (hadj : Adj i.val V V') {a b : Fin n → K}
    (haV : a ∈ V (⟨i.val + 1, h⟩ : Fin n).succ)
    (haS : a ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)))
    (ha : IsTop (κ i) a (w i)) (ha1 : a (w ⟨i.val + 1, h⟩) = 0)
    (hb : IsTop (κ i) b (w ⟨i.val + 1, h⟩))
    (hdec : ∀ x ∈ V (⟨i.val + 1, h⟩ : Fin n).succ,
      x ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)) → ∃ α β : K, x = α • a + β • b)
    {x : Fin n → K} (hx : x ∈ V' i.succ) (hxS : x ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)))
    (hx1 : x (w ⟨i.val + 1, h⟩) ≠ 0) : V' ∈ Cell κ (mulRefl w (simple i h)) := by
  have hV'2 : V' (⟨i.val + 1, h⟩ : Fin n).succ = V (⟨i.val + 1, h⟩ : Fin n).succ :=
    hadj _ (by rw [Fin.val_succ]; simp)
  have hxV : x ∈ V (⟨i.val + 1, h⟩ : Fin n).succ := hV'2 ▸ hV'.1 (pl_succ_le i h) hx
  obtain ⟨α, β, rfl⟩ := hdec x hxV hxS
  have hβ : β ≠ 0 := by
    rintro rfl
    apply hx1
    simp [ha1]
  refine pl_mem_cell κ i h _ V V' hV' hadj
    (fun k hk1 hk2 => pl_step_both κ i h w V hV k hk1 hk2 _ (Or.inr rfl))
    ⟨_, hx, ?_, ?_⟩ ⟨a, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j.val < i.val := Fin.lt_def.1 hj
    rw [pl_W_of_ne w i h (by omega) (by omega)]
    exact pl_mem_vanishOn_pre.1 hxS j hj'
  · rw [pl_W_fst]
    exact pl_isTop_comb hw ha hb α β hβ
  · rw [hV'2]
    exact haV
  · intro j hj
    have hj' : j.val < i.val + 1 := Fin.lt_def.1 hj
    by_cases e : j.val < i.val
    · rw [pl_W_of_ne w i h (by omega) (by omega)]
      exact pl_mem_vanishOn_pre.1 haS j e
    · have : j = i := Fin.ext (by omega)
      rw [this, pl_W_fst]
      exact ha1
  · rw [pl_W_snd, ← hκi]
    exact ha

/-- Replacing `V (i+1)` by `V i ⊔ K a` for `a ∈ V (i+2)` outside `V i` gives a flag. -/
theorem pl_update_flag (V : Flags K n) (hV : IsFlag V) (i : Fin n) (h : i.val + 1 < n)
    (a : Fin n → K) (haV : a ∈ V (⟨i.val + 1, h⟩ : Fin n).succ) (ha : a ∉ V i.castSucc) :
    IsFlag (Function.update V i.succ (V i.castSucc ⊔ Submodule.span K {a})) := by
  refine ⟨fun j k hjk => ?_, fun k => ?_⟩
  · rw [Fin.le_iff_val_le_val] at hjk
    by_cases hj : j = i.succ
    · by_cases hk : k = i.succ
      · rw [hj, hk]
      · have hk' : k.val ≠ i.val + 1 := fun e => hk (Fin.ext (by rw [e, Fin.val_succ]))
        have hj' : j.val = i.val + 1 := by rw [hj, Fin.val_succ]
        rw [hj, Function.update_self, Function.update_of_ne hk]
        apply sup_le
        · exact hV.1 (Fin.le_iff_val_le_val.2 (by rw [Fin.val_castSucc]; omega))
        · rw [Submodule.span_singleton_le_iff_mem]
          exact hV.1 (Fin.le_iff_val_le_val.2 (by rw [Fin.val_succ]; simp; omega)) haV
    · rw [Function.update_of_ne hj]
      have hj' : j.val ≠ i.val + 1 := fun e => hj (Fin.ext (by rw [e, Fin.val_succ]))
      by_cases hk : k = i.succ
      · have hk' : k.val = i.val + 1 := by rw [hk, Fin.val_succ]
        rw [hk, Function.update_self]
        exact le_sup_of_le_left
          (hV.1 (Fin.le_iff_val_le_val.2 (by rw [Fin.val_castSucc]; omega)))
      · rw [Function.update_of_ne hk]
        exact hV.1 (Fin.le_iff_val_le_val.2 hjk)
  · by_cases hk : k = i.succ
    · rw [hk, Function.update_self, Submodule.finrank_sup_span_singleton ha, hV.2]
      simp
    · rw [Function.update_of_ne hk]
      exact hV.2 k

theorem line_cells (κ : Fin n → Fin n → ℕ) (hκ : ∀ k, Function.Injective (κ k))
    (i : Fin n) (h : i.val + 1 < n) (hκi : κ i = κ ⟨i.val + 1, h⟩)
    (w : Perm n) (hw : κ i (w i) < κ i (w ⟨i.val + 1, h⟩))
    (V : Flags K n) (hV : V ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h))) :
    (∀ V' : Flags K n, IsFlag V' → Adj i.val V V' →
        V' ∈ Cell κ w ∪ Cell κ (mulRefl w (simple i h))) ∧
    (∃! V' : Flags K n, IsFlag V' ∧ Adj i.val V V' ∧ V' ∈ Cell κ w) := by
  have hflag : IsFlag V := by
    rcases hV with hV | hV
    · exact hV.1
    · exact hV.1
  obtain ⟨a, b, haV, hbV, haS, hbS, ha, ha1, hb⟩ := pl_exists_ab κ i h hκi w hw V hV
  have hdec : ∀ x ∈ V (⟨i.val + 1, h⟩ : Fin n).succ,
      x ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)) → ∃ α β : K, x = α • a + β • b :=
    fun x hx hxS => pl_decomp (pl_bot_two κ i h w V hV) haV haS hbV hbS hx hxS ha.1 ha1 hb.1
  refine ⟨fun V' hV' hadj => ?_, ?_⟩
  · obtain ⟨x, hx, hxS, hx0⟩ := pl_exists_vec V' hV' i w
    by_cases hx1 : x (w ⟨i.val + 1, h⟩) = 0
    · exact Or.inl (pl_cell_w κ i h hκi w hw V V' hV hV' hadj haV haS hbV hbS ha ha1 hb hdec
        hx hxS hx0 hx1)
    · exact Or.inr (pl_cell_W κ i h hκi w hw V V' hV hV' hadj haV haS ha ha1 hb hdec
        hx hxS hx1)
  · have ha0 : a ≠ 0 := fun e => ha.1 (by rw [e]; rfl)
    have haVi : a ∉ V i.castSucc := by
      intro hm
      have : a ∈ V i.castSucc ⊓ vanishOn K (↑(pre w i.val) : Set (Fin n)) :=
        Submodule.mem_inf.2 ⟨hm, haS⟩
      rw [pl_bot_zero κ i h w V hV, Submodule.mem_bot] at this
      exact ha0 this
    have hadj : Adj i.val V (Function.update V i.succ (V i.castSucc ⊔ Submodule.span K {a})) :=
      fun j hj => Function.update_of_ne (fun e => hj (by rw [e, Fin.val_succ])) _ _
    have hflag' := pl_update_flag V hflag i h a haV haVi
    refine ⟨Function.update V i.succ (V i.castSucc ⊔ Submodule.span K {a}),
      ⟨hflag', hadj, ?_⟩, ?_⟩
    · refine pl_cell_w κ i h hκi w hw V _ hV hflag' hadj haV haS hbV hbS ha ha1 hb hdec
        (x := a) ?_ haS ha0 ha1
      rw [Function.update_self]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
    · rintro V'' ⟨hV'', hadj'', hcell''⟩
      obtain ⟨c, hc, hc0, hct⟩ := hcell''.2 i
      have hcV : c ∈ V (⟨i.val + 1, h⟩ : Fin n).succ := by
        rw [← hadj'' _ (by rw [Fin.val_succ]; simp)]
        exact hV''.1 (pl_succ_le i h) hc
      have hcS : c ∈ vanishOn K (↑(pre w i.val) : Set (Fin n)) :=
        pl_mem_vanishOn_pre.2 (fun j hj => hc0 j (Fin.lt_def.2 hj))
      obtain ⟨α, β, hcab⟩ := hdec c hcV hcS
      have hc1 : c (w ⟨i.val + 1, h⟩) = 0 := hct.2 _ hw
      have hβ : β = 0 := by
        rw [hcab] at hc1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha1, mul_zero, zero_add] at hc1
        exact (mul_eq_zero.1 hc1).resolve_right hb.1
      have hα : α ≠ 0 := by
        rintro rfl
        apply hct.1
        rw [hcab, hβ]
        simp
      have haV'' : a ∈ V'' i.succ := by
        have : a = α⁻¹ • c := by
          rw [hcab, hβ, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hα, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ hc
      have hle : V i.castSucc ⊔ Submodule.span K {a} ≤ V'' i.succ := by
        apply sup_le
        · rw [← hadj'' i.castSucc (by rw [Fin.val_castSucc]; omega)]
          exact hV''.1 (Fin.castSucc_lt_succ (i := i)).le
        · rw [Submodule.span_singleton_le_iff_mem]
          exact haV''
      have heq : V i.castSucc ⊔ Submodule.span K {a} = V'' i.succ :=
        Submodule.eq_of_le_of_finrank_eq hle
          (by rw [Submodule.finrank_sup_span_singleton haVi, hflag.2, hV''.2]; simp)
      funext j
      by_cases hj : j = i.succ
      · rw [hj, Function.update_self]
        exact heq.symm
      · rw [Function.update_of_ne hj]
        exact hadj'' j (fun e => hj (Fin.ext (by rw [e, Fin.val_succ])))

end TiltedCore
