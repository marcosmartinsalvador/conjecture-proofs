import conjectures.queue_by_stack.Ent5
import conjectures.queue_by_stack.S3Avg

/-!
# Entropy toolkit, part 6: inequalities (2) and (4) of the written proof

From `Constraints.support`: `H(Y_j | X_j) ≤ k₀` and `H(X_j | Y_j) ≤ k₀` (inequality (2)),
`H(Y_t | X_a) ≤ (t - a) + k₀`, the chain rule over the bits of `x`, and inequality (4):
`∑_{a ≤ N} H(X_{a+u} | X_a, Y_{a+v}) ≤ m u k₀ / (v - u + 1)`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3 Ent4 Ent5 S3Avg

noncomputable section

namespace Ent6

variable {m K : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ} {C : Fin (64 * m) → Pt m → Fin K}

/-- A count `n` with `1 ≤ n ≤ 2K·2^j` has `log₂ n ≤ k₀ + j`. -/
private theorem logb_le_k0_add {K n j : ℕ} (h1 : 1 ≤ n) (h : n ≤ 2 * K * 2 ^ j) :
    Real.logb 2 (n : ℝ) ≤ k0 K + j := by
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hn : (0 : ℝ) < n := by exact_mod_cast h1
  have hle : (n : ℝ) ≤ 2 * (K : ℝ) * 2 ^ j := by exact_mod_cast h
  calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 (2 * (K : ℝ) * 2 ^ j) :=
        Real.logb_le_logb_of_le (by norm_num) hn hle
    _ = k0 K + j := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        simp [k0]

/-- The pairs `(X_j, Y_j)` take at most `2K·2^j` values, in either order. -/
private theorem card_image_le (hC : QueueByStack.Constraints m K S Y C) {j : ℕ} (hj : j ≤ m) :
    (univ.image (pr (Xb j) (Yb Y j))).card ≤ 2 * K * 2 ^ j ∧
      (univ.image (pr (Yb Y j) (Xb j))).card ≤ 2 * K * 2 ^ j := by
  have h := hC.support j hj
  have e1 : univ.image (pr (Xb j) (Yb Y j)) =
      univ.image (fun x : ZMod (2 ^ m) => (x.val / 2 ^ (m - j), Y x / 2 ^ (m - j))) := rfl
  refine ⟨e1 ▸ h, ?_⟩
  have e2 : univ.image (pr (Yb Y j) (Xb j)) =
      (univ.image (fun x : ZMod (2 ^ m) => (x.val / 2 ^ (m - j), Y x / 2 ^ (m - j)))).image
        Prod.swap := by
    rw [Finset.image_image]; rfl
  rw [e2]
  exact (Finset.card_image_le).trans h

private theorem one_le_card_image {α : Type} [DecidableEq α] (W : Pt m → α) :
    1 ≤ (univ.image W).card := by
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.image_eq_empty]
  exact Finset.univ_nonempty.ne_empty

/-- (2), first half: `H(Y_j | X_j) ≤ k₀`. -/
theorem condEnt_Yb_Xb_le (hC : QueueByStack.Constraints m K S Y C) {j : ℕ} (hj : j ≤ m) :
    condEnt (Yb Y j) (Xb j) ≤ k0 K := by
  have h1 := ent_le_logb_card (pr (Yb Y j) (Xb j))
  have h2 := logb_le_k0_add (one_le_card_image (pr (Yb Y j) (Xb j))) (card_image_le hC hj).2
  have h3 := ent_Xb (m := m) hj
  unfold condEnt; linarith

/-- (2), second half: `H(X_j | Y_j) ≤ k₀`. -/
theorem condEnt_Xb_Yb_le (hC : QueueByStack.Constraints m K S Y C) {j : ℕ} (hj : j ≤ m) :
    condEnt (Xb j) (Yb Y j) ≤ k0 K := by
  have h1 := ent_le_logb_card (pr (Xb j) (Yb Y j))
  have h2 := logb_le_k0_add (one_le_card_image (pr (Xb j) (Yb Y j))) (card_image_le hC hj).1
  have h3 := ent_Yb Y hC.rank_injective hC.rank_lt hj
  unfold condEnt; linarith

/-- `H(Y_t | X_a) ≤ (t - a) + k₀` for `a ≤ t ≤ m`. -/
theorem condEnt_Yb_Xb_le' (hC : QueueByStack.Constraints m K S Y C) {a t : ℕ} (hat : a ≤ t)
    (ht : t ≤ m) : condEnt (Yb Y t) (Xb a) ≤ ((t - a : ℕ) : ℝ) + k0 K := by
  have h1 : condEnt (Yb Y t) (Xb a) ≤ condEnt (pr (Yb Y a) (Yb Y t)) (Xb a) :=
    condEnt_mono_left _ _ _ (fun x y hxy _ => (Prod.mk.injEq _ _ _ _ ▸ hxy).2)
  have h2 := condEnt_pr (Yb Y a) (Yb Y t) (Xb a)
  have h3 := condEnt_Yb_Xb_le hC (j := a) (hat.trans ht)
  have h4 : condEnt (Yb Y t) (pr (Yb Y a) (Xb a)) ≤ condEnt (Yb Y t) (Yb Y a) :=
    condEnt_anti _ _ _ (fun x y hxy => (Prod.mk.injEq _ _ _ _ ▸ hxy).1)
  have h5 := condEnt_le_logb (Yb Y t) (Yb Y a) (2 ^ (t - a)) (nvals_Yb_le Y hat ht)
  have h6 : Real.logb 2 (((2 ^ (t - a) : ℕ)) : ℝ) = ((t - a : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num),
      mul_one]
  linarith

/-- The chain rule over the bits `b_{a+1}, …, b_k`. -/
theorem condEnt_Xb_chain {γ : Type} [DecidableEq γ] (Z : Pt m → γ) {a k : ℕ} (hak : a ≤ k)
    (hk : k ≤ m) :
    condEnt (Xb k) (pr (Xb a) Z) = ∑ j ∈ Ioc a k, condEnt (bitB j) (pr (Xb (j - 1)) Z) := by
  induction k, hak using Nat.le_induction with
  | base =>
    rw [Finset.Ioc_self, Finset.sum_empty]
    exact condEnt_eq_zero _ _ (fun x y hxy => (Prod.mk.injEq _ _ _ _ ▸ hxy).1)
  | succ k hak ih =>
    rw [Finset.sum_Ioc_succ_top hak, ← ih (by omega)]
    have e1 : condEnt (Xb (k + 1)) (pr (Xb a) Z) =
        condEnt (pr (Xb k) (bitB (k + 1))) (pr (Xb a) Z) :=
      condEnt_congr _ _ _ _ (fun x y => Xb_succ_iff hk x y) (fun _ _ => Iff.rfl)
    rw [e1, condEnt_pr, Nat.add_sub_cancel]
    congr 1
    refine condEnt_congr _ _ _ _ (fun _ _ => Iff.rfl) (fun x y => ?_)
    simp only [pr, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, h2⟩
      rw [Xb_eq_div hak (by omega) x, Xb_eq_div hak (by omega) y, h1]

/-- `e_{j,t} = H(b_j | X_{j-1}, Y_t)` of the written proof, estimate (4). -/
def eBit (Y : Pt m → ℕ) (j t : ℕ) : ℝ := condEnt (bitB j) (pr (Xb (j - 1)) (Yb Y t))

theorem eBit_nonneg (Y : Pt m → ℕ) (j t : ℕ) : 0 ≤ eBit Y j t :=
  condEnt_nonneg _ _

/-- Rows decrease. -/
theorem eBit_succ_le (Y : Pt m → ℕ) (j : ℕ) {t : ℕ} (ht : t + 1 ≤ m) :
    eBit Y j (t + 1) ≤ eBit Y j t := by
  refine condEnt_anti _ _ _ (fun x y hxy => ?_)
  simp only [pr, Prod.mk.injEq] at hxy ⊢
  refine ⟨hxy.1, ?_⟩
  rw [Yb_eq_div Y (Nat.le_succ t) ht x, Yb_eq_div Y (Nat.le_succ t) ht y, hxy.2]

/-- Columns sum to `H(X_t | Y_t)`. -/
theorem sum_eBit (Y : Pt m → ℕ) {t : ℕ} (ht : t ≤ m) :
    ∑ j ∈ Ioc 0 t, eBit Y j t = condEnt (Xb t) (Yb Y t) := by
  unfold eBit
  rw [← condEnt_Xb_chain (Yb Y t) (Nat.zero_le t) ht]
  refine condEnt_congr _ _ _ _ (fun _ _ => Iff.rfl) (fun x y => ?_)
  simp [pr, Xb_zero]

/-- Inequality (4), summed over the scales `a ≤ N`. -/
theorem sum_condEnt_Xb_le (hC : QueueByStack.Constraints m K S Y C) {N u v : ℕ} (huv : u ≤ v)
    (hNv : N + v ≤ m) :
    ∑ a ∈ range (N + 1), condEnt (Xb (a + u)) (labAY Y a (a + v)) ≤
      (m : ℝ) * u * k0 K / (((v - u : ℕ) : ℝ) + 1) := by
  have hterm : ∀ a ∈ range (N + 1), condEnt (Xb (a + u)) (labAY Y a (a + v)) =
      ∑ j ∈ Ioc a (a + u), eBit Y j (a + v) := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    exact condEnt_Xb_chain (Yb Y (a + v)) (Nat.le_add_right a u) (by omega)
  rw [Finset.sum_congr rfl hterm]
  refine array_bound (eBit Y) (k0 K) (eBit_nonneg Y) (fun j t ht => eBit_succ_le Y j ht)
    (fun t ht => ?_) huv hNv
  rw [sum_eBit Y ht]
  exact condEnt_Xb_Yb_le hC ht

end Ent6

end

end QueueByStack.Analysis
