import conjectures.tilted_r_polynomial_comparison.Statement

/-!
# Basic algebra: the simple reflection `s_k` on positions, roots and coweights

PROOF.md §0 and the proof of Lemma 5(c). Throughout, `k : Fin n` with `h : k.val + 1 < n`
stands for the simple root `α = simple k h = e_k - e_{k+1}` (0-indexed positions) and
`s = s_k` for its reflection, the transposition of the positions `k, k+1`.

* `sRoot k h β` is the positive root `s(β)` for `β ≠ α` (and `α` itself for `β = α`).
* `pairing k h λ = ⟨α, λ⟩ = 2 λ_k - λ_{k-1} - λ_{k+1}` (`λ_{-1} := 0`), and
  `sAct k h λ = s λ = λ - ⟨α, λ⟩ α^∨` (PROOF.md §0).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- The transposition `s_k` of the positions `k` and `k + 1`. -/
def sSwap (k : Fin n) (h : k.val + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap k ⟨k.val + 1, h⟩

/-- `s_k(β)` as a positive root: the positions of `β` moved by `s_k`, put in increasing order.
For `β ≠ α_k` this is the root `s_k β`; for `β = α_k` it is `α_k` again (`s_k α_k = -α_k` is
not positive). -/
def sRoot (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n) : PosRoot n :=
  if hlt : sSwap k h β.1.1 < sSwap k h β.1.2 then ⟨(sSwap k h β.1.1, sSwap k h β.1.2), hlt⟩
  else ⟨(sSwap k h β.1.2, sSwap k h β.1.1), by
    have hne : sSwap k h β.1.1 ≠ sSwap k h β.1.2 := fun e =>
      (ne_of_lt β.2) ((sSwap k h).injective e)
    exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩

/-- `⟨α_k, λ⟩ = 2 λ_k - λ_{k-1} - λ_{k+1}` (PROOF.md §0, with `λ_0 = λ_n = 0` in GGG's
1-indexed coordinates; here the coordinate below `0` is `0`, and coordinate `n - 1` is used
as it is, which is `0` for all weights that occur). -/
def pairing (k : Fin n) (h : k.val + 1 < n) (lam : Fin n → ℤ) : ℤ :=
  2 * lam k - (if 0 < k.val then lam ⟨k.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
    else 0) - lam ⟨k.val + 1, h⟩

/-- The simple reflection on coweights: `s_k λ = λ - ⟨α_k, λ⟩ α_k^∨` (PROOF.md §0). -/
def sAct (k : Fin n) (h : k.val + 1 < n) (lam : Fin n → ℤ) : Fin n → ℤ :=
  lam - pairing k h lam • coroot (simple k h)

/-! ### Auxiliary facts about `sSwap`, `sRoot`, `pairing` -/

theorem sSwap_sSwap (k : Fin n) (h : k.val + 1 < n) (x : Fin n) :
    sSwap k h (sSwap k h x) = x := Equiv.swap_apply_self _ _ _

theorem sSwap_val (k : Fin n) (h : k.val + 1 < n) (x : Fin n) :
    (sSwap k h x).val =
      if x.val = k.val then k.val + 1 else if x.val = k.val + 1 then k.val else x.val := by
  unfold sSwap
  by_cases h1 : x = k
  · subst h1; simp
  · by_cases h2 : x = ⟨k.val + 1, h⟩
    · subst h2; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h1' : x.val ≠ k.val := fun e => h1 (Fin.ext e)
      have h2' : x.val ≠ k.val + 1 := fun e => h2 (Fin.ext e)
      simp [h1', h2']

theorem sRoot_of_lt (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n)
    (hlt : sSwap k h β.1.1 < sSwap k h β.1.2) :
    sRoot k h β = ⟨(sSwap k h β.1.1, sSwap k h β.1.2), hlt⟩ := by
  unfold sRoot
  exact dite_eq_left_of_eq_true (eq_true hlt)

theorem sRoot_of_not_lt (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n)
    (hlt : ¬ sSwap k h β.1.1 < sSwap k h β.1.2) :
    sRoot k h β = ⟨(sSwap k h β.1.2, sSwap k h β.1.1), lt_of_le_of_ne (not_lt.mp hlt)
      (fun e => (ne_of_lt β.2) ((sSwap k h).injective e).symm)⟩ := by
  unfold sRoot
  exact dite_eq_right_of_eq_false (eq_false hlt)

theorem swap_sRoot (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n) :
    Equiv.swap (sRoot k h β).1.1 (sRoot k h β).1.2 =
      Equiv.swap (sSwap k h β.1.1) (sSwap k h β.1.2) := by
  by_cases h1 : sSwap k h β.1.1 < sSwap k h β.1.2
  · rw [sRoot_of_lt k h β h1]
  · rw [sRoot_of_not_lt k h β h1, Equiv.swap_comm]

theorem simple_ne_iff (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n) :
    β ≠ simple k h ↔ ¬ (β.1.1.val = k.val ∧ β.1.2.val = k.val + 1) := by
  constructor
  · intro hne hc
    apply hne
    apply Subtype.ext
    simp only [simple]
    exact Prod.ext (Fin.ext hc.1) (Fin.ext hc.2)
  · intro hc e
    apply hc
    subst e
    simp [simple]

theorem sSwap_lt_of_ne (k : Fin n) (h : k.val + 1 < n) {β : PosRoot n} (hβ : β ≠ simple k h) :
    sSwap k h β.1.1 < sSwap k h β.1.2 := by
  rw [simple_ne_iff] at hβ
  have hb := β.2
  rw [Fin.lt_def] at hb ⊢
  rw [sSwap_val, sSwap_val]
  split_ifs <;> omega

theorem coroot_simple_apply (k : Fin n) (h : k.val + 1 < n) (m : Fin n) :
    coroot (simple k h) m = if m.val = k.val then 1 else 0 := by
  simp only [coroot, simple, Fin.le_def, Fin.lt_def]
  split_ifs <;> omega

theorem pairing_coroot_simple (k : Fin n) (h : k.val + 1 < n) :
    pairing k h (coroot (simple k h)) = 2 := by
  simp only [pairing, coroot_simple_apply]
  split_ifs <;> omega

theorem pairing_sAct (k : Fin n) (h : k.val + 1 < n) (x : Fin n → ℤ) :
    pairing k h (sAct k h x) = - pairing k h x := by
  have hlin : ∀ (y : Fin n → ℤ) (c : ℤ), pairing k h (x - c • y) =
      pairing k h x - c * pairing k h y := by
    intro y c
    simp only [pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [sAct, hlin, pairing_coroot_simple]
  ring

theorem sum_coroot_aux (β : PosRoot n) :
    ∑ m, coroot β m = (β.1.2.val : ℤ) - β.1.1.val := by
  unfold coroot
  rw [Finset.sum_boole]
  have hf : (univ.filter fun m : Fin n => β.1.1 ≤ m ∧ m < β.1.2) = Finset.Ico β.1.1 β.1.2 := by
    ext m
    simp [Finset.mem_Ico]
  rw [hf, Fin.card_Ico]
  have := β.2
  rw [Fin.lt_def] at this
  push_cast [Nat.cast_sub this.le]
  ring

theorem coroot_sRoot_aux (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n)
    (hβ : β ≠ simple k h) :
    coroot (⟨(sSwap k h β.1.1, sSwap k h β.1.2), sSwap_lt_of_ne k h hβ⟩ : PosRoot n) =
      sAct k h (coroot β) := by
  rw [simple_ne_iff] at hβ
  have hb := β.2
  rw [Fin.lt_def] at hb
  ext m
  simp only [sAct, pairing, coroot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simple,
    Fin.le_def, Fin.lt_def, sSwap_val]
  have hm := m.isLt
  split_ifs <;> omega

/-! ### Permutations -/

/-- `w t_β t_β = w`. -/
theorem mulRefl_mulRefl (w : Perm n) (β : PosRoot n) : mulRefl (mulRefl w β) β = w := by
  unfold mulRefl
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- `w t_β ≠ w`. -/
theorem mulRefl_ne (w : Perm n) (β : PosRoot n) : mulRefl w β ≠ w := by
  intro e
  have h1 := congrArg (fun f : Perm n => f β.1.1) e
  simp only [mulRefl, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at h1
  exact (ne_of_lt β.2) (w.injective h1).symm

/-- `(w t_β)_i = w_j` for `β = e_i - e_j`. -/
theorem mulRefl_apply_fst (w : Perm n) (β : PosRoot n) : mulRefl w β β.1.1 = w β.1.2 := by
  simp [mulRefl]

/-- `(w t_β)_j = w_i` for `β = e_i - e_j`. -/
theorem mulRefl_apply_snd (w : Perm n) (β : PosRoot n) : mulRefl w β β.1.2 = w β.1.1 := by
  simp [mulRefl]

/-- `w t_β` agrees with `w` away from the two positions of `β`. -/
theorem mulRefl_apply_of_ne (w : Perm n) (β : PosRoot n) {p : Fin n} (h1 : p ≠ β.1.1)
    (h2 : p ≠ β.1.2) : mulRefl w β p = w p := by
  simp [mulRefl, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### `s_k` on roots (Lemma 5(c) of PROOF.md) -/

/-- `s_k` is an involution on positive roots. -/
theorem sRoot_sRoot (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n) :
    sRoot k h (sRoot k h β) = β := by
  by_cases h1 : sSwap k h β.1.1 < sSwap k h β.1.2
  · rw [sRoot_of_lt k h β h1]
    have h2 : sSwap k h (sSwap k h β.1.1) < sSwap k h (sSwap k h β.1.2) := by
      rw [sSwap_sSwap, sSwap_sSwap]; exact β.2
    rw [sRoot_of_lt k h _ h2]
    apply Subtype.ext
    simp [sSwap_sSwap]
  · rw [sRoot_of_not_lt k h β h1]
    have h2 : ¬ sSwap k h (sSwap k h β.1.2) < sSwap k h (sSwap k h β.1.1) := by
      rw [sSwap_sSwap, sSwap_sSwap]; exact not_lt.mpr (le_of_lt β.2)
    rw [sRoot_of_not_lt k h _ h2]
    apply Subtype.ext
    simp [sSwap_sSwap]

/-- `sRoot` fixes `α_k` (by the convention in its definition). -/
theorem sRoot_simple (k : Fin n) (h : k.val + 1 < n) : sRoot k h (simple k h) = simple k h := by
  have h1 : ¬ sSwap k h (simple k h).1.1 < sSwap k h (simple k h).1.2 := by
    simp only [simple, sSwap, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def]
    omega
  rw [sRoot_of_not_lt k h _ h1]
  apply Subtype.ext
  simp [simple, sSwap]

/-- `sRoot k h β = α_k` only for `β = α_k`. -/
theorem sRoot_eq_simple_iff (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n) :
    sRoot k h β = simple k h ↔ β = simple k h := by
  constructor
  · intro e
    rw [← sRoot_sRoot k h β, e, sRoot_simple]
  · intro e
    rw [e, sRoot_simple]

theorem sRoot_injective (k : Fin n) (h : k.val + 1 < n) : Function.Injective (sRoot k h) := by
  exact Function.LeftInverse.injective (sRoot_sRoot k h)

/-- `w s t_{s β} = w t_β s` (because `s t_{sβ} s = t_β`; PROOF.md, proof of Lemma 5(c):
`(x s) t_{sβ} = x t_β s`). Also true for `β = α_k`. -/
theorem mulRefl_sRoot (w : Perm n) (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n) :
    mulRefl (mulRefl w (simple k h)) (sRoot k h β) = mulRefl (mulRefl w β) (simple k h) := by
  unfold mulRefl
  rw [swap_sRoot, Equiv.swap_apply_apply]
  have hs : Equiv.swap (simple k h).1.1 (simple k h).1.2 = sSwap k h := rfl
  rw [hs, sSwap, Equiv.swap_inv]
  simp only [mul_assoc, Equiv.swap_mul_self_mul]

/-- The edge `w s → w s t_{sβ}` has weight `s` applied to the weight of `w → w t_β`, for
`β ≠ α_k` (PROOF.md, proof of Lemma 5(c): `(x s)(sβ) = x(β)` and `(sβ)^∨ = s(β^∨)`). -/
theorem edgeWt_sRoot (w : Perm n) (k : Fin n) (h : k.val + 1 < n) {β : PosRoot n}
    (hβ : β ≠ simple k h) :
    edgeWt (mulRefl w (simple k h)) (sRoot k h β) = sAct k h (edgeWt w β) := by
  have hlt := sSwap_lt_of_ne k h hβ
  rw [sRoot_of_lt k h β hlt]
  unfold edgeWt
  have hw : ∀ x : Fin n, mulRefl w (simple k h) (sSwap k h x) = w x := by
    intro x
    simp [mulRefl, simple, sSwap]
  simp only [hw]
  split_ifs
  · ext m
    simp [sAct, pairing]
  · exact coroot_sRoot_aux k h β hβ

/-! ### `s_k` on coweights -/

theorem sAct_zero (k : Fin n) (h : k.val + 1 < n) : sAct k h 0 = 0 := by
  ext m
  simp [sAct, pairing]

theorem sAct_add (k : Fin n) (h : k.val + 1 < n) (x y : Fin n → ℤ) :
    sAct k h (x + y) = sAct k h x + sAct k h y := by
  ext m
  simp only [sAct, pairing, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem sAct_sub (k : Fin n) (h : k.val + 1 < n) (x y : Fin n → ℤ) :
    sAct k h (x - y) = sAct k h x - sAct k h y := by
  ext m
  simp only [sAct, pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem sAct_neg (k : Fin n) (h : k.val + 1 < n) (x : Fin n → ℤ) :
    sAct k h (-x) = -sAct k h x := by
  ext m
  simp only [sAct, pairing, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `s_k` is an involution on coweights. -/
theorem sAct_sAct (k : Fin n) (h : k.val + 1 < n) (x : Fin n → ℤ) :
    sAct k h (sAct k h x) = x := by
  have hp : pairing k h (sAct k h x) = - pairing k h x := by
    rw [pairing_sAct]
  ext m
  simp only [sAct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  rw [hp]
  ring

/-- `s_k α_k^∨ = -α_k^∨`. -/
theorem sAct_coroot_simple (k : Fin n) (h : k.val + 1 < n) :
    sAct k h (coroot (simple k h)) = -coroot (simple k h) := by
  rw [sAct, pairing_coroot_simple]
  ext m
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  ring

/-- The sum of the coordinates of `s_k λ` is `Σ λ - ⟨α_k, λ⟩`. -/
theorem sum_sAct (k : Fin n) (h : k.val + 1 < n) (x : Fin n → ℤ) :
    ∑ m, sAct k h x m = ∑ m, x m - pairing k h x := by
  simp only [sAct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coroot_aux]
  simp [simple]

/-- `Σ_m (e_i - e_j)^∨_m = j - i`. -/
theorem sum_coroot (β : PosRoot n) : ∑ m, coroot β m = (β.1.2.val : ℤ) - β.1.1.val := by
  exact sum_coroot_aux β

/-! ### The weight `ω(w)` of the edge `w → w s_k` (PROOF.md, before Lemma 5) -/

/-- `ω(w) + ω(w s) = α^∨`. -/
theorem edgeWt_simple_add (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    edgeWt w (simple k h) + edgeWt (mulRefl w (simple k h)) (simple k h) =
      coroot (simple k h) := by
  unfold edgeWt
  have h1 : mulRefl w (simple k h) (simple k h).1.1 = w (simple k h).1.2 := mulRefl_apply_fst _ _
  have h2 : mulRefl w (simple k h) (simple k h).1.2 = w (simple k h).1.1 := mulRefl_apply_snd _ _
  rw [h1, h2]
  have hne : w (simple k h).1.1 ≠ w (simple k h).1.2 := fun e =>
    (ne_of_lt (simple k h).2) (w.injective e)
  rcases lt_or_gt_of_ne hne with hl | hl
  · simp [hl, not_lt.mpr hl.le]
  · simp [hl, not_lt.mpr hl.le]

/-- `s ω(w) = -ω(w)`. -/
theorem sAct_edgeWt_simple (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    sAct k h (edgeWt w (simple k h)) = -edgeWt w (simple k h) := by
  unfold edgeWt
  split_ifs
  · rw [sAct_zero, neg_zero]
  · exact sAct_coroot_simple k h

end TiltedCore
