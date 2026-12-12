import conjectures.queue_by_stack.Basic

/-!
# Section 4, shared layer 3: the discrete Hilbert transform of a finite sequence

`dH S v i = ∑_{j ∈ S} κ(i - j) v j` is the unit-cell
average at cell `i` of the Hilbert transform of the step function with value `v j` on
`[j, j+1)` for `j ∈ S` (this is `integral_unitHilbert` of `Toolkit1.lean`). The three
consequences of the classical theorems that section 4 needs are stated here as propositions
(`DH2`, `DH4`, `DHret`); `Step5.lean` and `Step8.lean` prove them from `HilbertL2`,
`HilbertL4`. Everything else in section 4 is discrete and uses only these propositions.

This file also holds the discrete shift estimate behind "only jumps matter".
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace Step3

/-- Discrete Hilbert transform of `v` restricted to `S`, at the integer `i`. -/
def dH (S : Finset ℤ) (v : ℤ → ℂ) (i : ℤ) : ℂ :=
  ∑ j ∈ S, ((kappa (i - j) : ℝ) : ℂ) * v j

/-- `v` on `[0, N)`, zero elsewhere. -/
def cut (N : ℕ) (v : ℤ → ℂ) (p : ℤ) : ℂ := if 0 ≤ p ∧ p < (N : ℤ) then v p else 0

/-- Sum of the squared jumps of `cut N v` (both list ends included). -/
def jumpSq (N : ℕ) (v : ℤ → ℂ) : ℝ :=
  ∑ p ∈ Icc (0 : ℤ) N, ‖cut N v p - cut N v (p - 1)‖ ^ 2

/-- Number of jumps of `cut N v` (both list ends included). -/
def jumpCount (N : ℕ) (v : ℤ → ℂ) : ℕ :=
  ((Icc (0 : ℤ) N).filter fun p => cut N v p ≠ cut N v (p - 1)).card

/-- The discrete transform is an `ℓ²` contraction (from `HilbertL2`). -/
def DH2 : Prop :=
  ∀ (S I : Finset ℤ) (v : ℤ → ℂ), ∑ i ∈ I, ‖dH S v i‖ ^ 2 ≤ ∑ j ∈ S, ‖v j‖ ^ 2

/-- The discrete transform is bounded on `ℓ⁴` with constant `C` (from `HilbertL4`). -/
def DH4 (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (S I : Finset ℤ) (v : ℤ → ℂ), ∑ i ∈ I, ‖dH S v i‖ ^ 4 ≤ C * ∑ j ∈ S, ‖v j‖ ^ 4

/-- Norm retention (from `HilbertL2`): if the transform of the list `v` on `[0, N)` has mass
at most `O` outside `[0, N)`, then inside it keeps the mass `‖v‖²` up to `O` and half the
squared jumps. (The continuous transform keeps all the mass; unit averaging loses at most
`jumpSq / 2`.) -/
def DHret : Prop :=
  ∀ (N : ℕ) (v : ℤ → ℂ) (O : ℝ),
    (∀ I : Finset ℤ, (∀ i ∈ I, i < 0 ∨ (N : ℤ) ≤ i) →
        ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 2 ≤ O) →
      ∑ j ∈ Ico (0 : ℤ) N, ‖v j‖ ^ 2 - jumpSq N v / 2 - O ≤
        ∑ i ∈ Ico (0 : ℤ) N, ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 2

theorem dH_add (S : Finset ℤ) (v u : ℤ → ℂ) (i : ℤ) :
    dH S (fun j => v j + u j) i = dH S v i + dH S u i := by
  simp only [dH, mul_add, sum_add_distrib]

theorem dH_sub (S : Finset ℤ) (v u : ℤ → ℂ) (i : ℤ) :
    dH S (fun j => v j - u j) i = dH S v i - dH S u i := by
  simp only [dH, mul_sub, sum_sub_distrib]

theorem dH_congr (S : Finset ℤ) (v u : ℤ → ℂ) (h : ∀ j ∈ S, v j = u j) (i : ℤ) :
    dH S v i = dH S u i := by
  unfold dH
  exact sum_congr rfl fun j hj => by rw [h j hj]

/-- A sum against `cut N v` over a set containing `[0, N)` is the sum against `v` over
`[0, N)`. -/
private theorem sum_mul_cut (N : ℕ) (v : ℤ → ℂ) (g : ℤ → ℂ) (S : Finset ℤ)
    (hS : Ico 0 (N : ℤ) ⊆ S) :
    ∑ j ∈ S, g j * cut N v j = ∑ j ∈ Ico 0 (N : ℤ), g j * v j := by
  rw [← sum_subset hS]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    simp [cut, hj.1, hj.2]
  · intro j _ hj
    rw [mem_Ico] at hj
    simp [cut, hj]

/-- Shifting the evaluation point is the transform of the shifted-minus-original sequence. -/
theorem dH_shift (N : ℕ) (v : ℤ → ℂ) (i k : ℤ) :
    dH (Ico 0 (N : ℤ)) v (i + k) - dH (Ico 0 (N : ℤ)) v i =
      dH (Ico (-|k|) ((N : ℤ) + |k|)) (fun j => cut N v (j + k) - cut N v j) i := by
  rw [dH_sub]
  congr 1
  · unfold dH
    have e : ∑ j ∈ Ico (-|k|) ((N : ℤ) + |k|), ((kappa (i - j) : ℝ) : ℂ) * cut N v (j + k) =
        ∑ j ∈ (Ico (-|k|) ((N : ℤ) + |k|)).map (addRightEmbedding k),
          ((kappa (i + k - j) : ℝ) : ℂ) * cut N v j := by
      rw [sum_map]
      refine sum_congr rfl fun j _ => ?_
      simp only [addRightEmbedding_apply]
      congr 3
      ring
    rw [e, map_add_right_Ico, sum_mul_cut]
    intro j hj
    rw [mem_Ico] at hj ⊢
    constructor
    · have := neg_abs_le k
      linarith [le_abs_self k, neg_le_abs k]
    · linarith [le_abs_self k, neg_le_abs k]
  · unfold dH
    rw [sum_mul_cut]
    intro j hj
    rw [mem_Ico] at hj ⊢
    constructor <;> linarith [abs_nonneg k]

private theorem norm_cut_le (N : ℕ) (v : ℤ → ℂ) (hv : ∀ j : ℤ, 0 ≤ j → j < N → ‖v j‖ ≤ 1)
    (p : ℤ) : ‖cut N v p‖ ≤ 1 := by
  unfold cut
  split_ifs with h
  · exact hv p h.1 h.2
  · simp

private theorem sq_norm_sub_cut_le (N : ℕ) (v : ℤ → ℂ)
    (hv : ∀ j : ℤ, 0 ≤ j → j < N → ‖v j‖ ≤ 1) (p q : ℤ) :
    ‖cut N v p - cut N v q‖ ^ 2 ≤ 4 := by
  have h : ‖cut N v p - cut N v q‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_cut_le N v hv p, norm_cut_le N v hv q])
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  norm_num at this
  exact this

private theorem jump_mem (N : ℕ) (v : ℤ → ℂ) (p : ℤ) (h : cut N v p ≠ cut N v (p - 1)) :
    p ∈ (Icc (0 : ℤ) N).filter fun p => cut N v p ≠ cut N v (p - 1) := by
  refine mem_filter.mpr ⟨?_, h⟩
  rw [mem_Icc]
  unfold cut at h
  split_ifs at h with h1 h2 <;> first | omega | exact absurd rfl h

private theorem exists_jump (N : ℕ) (v : ℤ → ℂ) :
    ∀ (n : ℕ) (a : ℤ), cut N v a ≠ cut N v (a + n) →
      ∃ p ∈ (Icc (0 : ℤ) N).filter (fun p => cut N v p ≠ cut N v (p - 1)),
        a < p ∧ p ≤ a + n := by
  intro n
  induction n with
  | zero => intro a h; simp at h
  | succ n ih =>
    intro a h
    by_cases hc : cut N v (a + n) = cut N v (a + (n + 1 : ℕ))
    · obtain ⟨p, hp, h1, h2⟩ := ih a (by rw [hc]; exact h)
      exact ⟨p, hp, h1, by push_cast; linarith⟩
    · refine ⟨a + (n + 1 : ℕ), jump_mem N v _ ?_, by push_cast; linarith, le_rfl⟩
      have e : a + ((n + 1 : ℕ) : ℤ) - 1 = a + n := by push_cast; ring
      rw [e]
      exact fun h' => hc h'.symm

/-- "Only jumps matter": for `|v| ≤ 1`, `∑_j |ṽ(j+k) - ṽ(j)|² ≤ 4 |k| · #jumps`. -/
theorem sum_shift_sq_le (N : ℕ) (v : ℤ → ℂ) (hv : ∀ j : ℤ, 0 ≤ j → j < N → ‖v j‖ ≤ 1)
    (k : ℤ) :
    ∑ j ∈ Ico (-|k|) ((N : ℤ) + |k|), ‖cut N v (j + k) - cut N v j‖ ^ 2 ≤
      4 * |(k : ℝ)| * jumpCount N v := by
  set Js := (Icc (0 : ℤ) N).filter fun p => cut N v p ≠ cut N v (p - 1) with hJs
  set W := Ico (-|k|) ((N : ℤ) + |k|)
  let B : ℤ → Finset ℤ := fun p => if 0 ≤ k then Ico (p - k) p else Ico p (p - k)
  have hB : ∀ p, (B p).card = k.natAbs := by
    intro p
    simp only [B]
    split_ifs with hk
    · rw [Int.card_Ico]; omega
    · rw [Int.card_Ico]; omega
  have hsub : W.filter (fun j => cut N v (j + k) - cut N v j ≠ 0) ⊆ Js.biUnion B := by
    intro j hj
    rw [mem_filter] at hj
    have hne : cut N v (j + k) ≠ cut N v j := fun h => hj.2 (by rw [h, sub_self])
    rw [mem_biUnion]
    by_cases hk : 0 ≤ k
    · obtain ⟨p, hp, h1, h2⟩ := exists_jump N v k.toNat j (by
        rw [Int.toNat_of_nonneg hk]; exact fun h => hne h.symm)
      rw [Int.toNat_of_nonneg hk] at h2
      refine ⟨p, hp, ?_⟩
      simp only [B, hk, ↓reduceIte, mem_Ico]
      constructor <;> linarith
    · obtain ⟨p, hp, h1, h2⟩ := exists_jump N v (-k).toNat (j + k) (by
        rw [Int.toNat_of_nonneg (by omega)]
        have e : j + k + -k = j := by ring
        rw [e]; exact hne)
      rw [Int.toNat_of_nonneg (by omega)] at h2
      refine ⟨p, hp, ?_⟩
      simp only [B, hk, ↓reduceIte, mem_Ico]
      constructor <;> linarith
  have hcard : (W.filter (fun j => cut N v (j + k) - cut N v j ≠ 0)).card ≤
      k.natAbs * Js.card := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [sum_congr rfl fun p _ => hB p, sum_const, smul_eq_mul, mul_comm]
  have hcardR : ((W.filter (fun j => cut N v (j + k) - cut N v j ≠ 0)).card : ℝ) ≤
      |(k : ℝ)| * (jumpCount N v : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at this
    rw [Nat.cast_natAbs] at this
    push_cast at this
    exact this
  calc ∑ j ∈ W, ‖cut N v (j + k) - cut N v j‖ ^ 2
      = ∑ j ∈ W.filter (fun j => cut N v (j + k) - cut N v j ≠ 0),
          ‖cut N v (j + k) - cut N v j‖ ^ 2 := by
        refine (sum_filter_of_ne fun j _ h => ?_).symm
        intro h0; rw [h0] at h; simp at h
    _ ≤ ∑ j ∈ W.filter (fun j => cut N v (j + k) - cut N v j ≠ 0), (4 : ℝ) :=
        sum_le_sum fun j _ => sq_norm_sub_cut_le N v hv _ _
    _ = 4 * ((W.filter (fun j => cut N v (j + k) - cut N v j ≠ 0)).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 4 * (|(k : ℝ)| * jumpCount N v) := by linarith
    _ = 4 * |(k : ℝ)| * jumpCount N v := by ring

theorem jumpSq_le (N : ℕ) (v : ℤ → ℂ) (hv : ∀ j : ℤ, 0 ≤ j → j < N → ‖v j‖ ≤ 1) :
    jumpSq N v ≤ 4 * jumpCount N v := by
  unfold jumpSq jumpCount
  rw [← sum_filter_of_ne (p := fun p => cut N v p ≠ cut N v (p - 1))]
  · calc ∑ p ∈ (Icc (0 : ℤ) N).filter (fun p => cut N v p ≠ cut N v (p - 1)),
          ‖cut N v p - cut N v (p - 1)‖ ^ 2
        ≤ ∑ p ∈ (Icc (0 : ℤ) N).filter (fun p => cut N v p ≠ cut N v (p - 1)), (4 : ℝ) :=
          sum_le_sum fun p _ => sq_norm_sub_cut_le N v hv _ _
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  · intro p _ h h0
    rw [h0, sub_self] at h
    simp at h

/-- The translation estimate in discrete form. -/
theorem sum_dH_shift_le (h2 : DH2) (N : ℕ) (v : ℤ → ℂ)
    (hv : ∀ j : ℤ, 0 ≤ j → j < N → ‖v j‖ ≤ 1) (k : ℤ) (I : Finset ℤ) :
    ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) v (i + k) - dH (Ico 0 (N : ℤ)) v i‖ ^ 2 ≤
      4 * |(k : ℝ)| * jumpCount N v := by
  simp_rw [dH_shift]
  exact (h2 _ I _).trans (sum_shift_sq_le N v hv k)

end Step3

end

end QueueByStack.Analysis
