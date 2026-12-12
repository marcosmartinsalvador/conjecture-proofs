import conjectures.queue_by_stack.Ent1

/-!
# Entropy toolkit, part 2: Pinsker's inequality and monotonicity

The finite Pinsker inequality is proved in the Hellinger form
`(∑ |p - q|)² ≤ 4 ∑ p log (p / q)` (constant 4 instead of the optimal 2; only `o(1)`
matters). It gives at once

* `sum_tvAt_sq_le`: `E_x tvAt² ≤ 4 ln 2 · (H(W | Z') - H(W | Z))` when `Z` refines `Z'`,
* `condEnt_anti`: conditioning on a finer labelling does not increase entropy,
* `dep_sq_le`: `dep P D F ² ≤ 4 ln 2 · I(D; F | P)`.
-/

namespace QueueByStack.Analysis

open Finset Ent1

noncomputable section

namespace Ent2

variable {m : ℕ}

/-- Pointwise bound `2p - 2√p√q ≤ p log (p / q)`. -/
private theorem pinsker_pt (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    2 * p - 2 * (Real.sqrt p * Real.sqrt q) ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h0 | hpos
  · subst h0; simp
  have hqpos : 0 < q := by
    rcases hq.eq_or_lt with h1 | h1
    · exact absurd (hac h1.symm) hpos.ne'
    · exact h1
  set a := Real.sqrt p with ha
  set b := Real.sqrt q with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hpos
  have hb0 : 0 < b := Real.sqrt_pos.2 hqpos
  have hpa : p = a * a := (Real.mul_self_sqrt hp).symm
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hl1 : Real.log (p / q) = -2 * Real.log (b / a) := by
    rw [Real.log_div hpos.ne' hqpos.ne', Real.log_div hb0.ne' ha0.ne', ha, hb,
      Real.log_sqrt hp, Real.log_sqrt hq]
    ring
  have hpb : p * (b / a) = a * b := by rw [hpa]; field_simp
  rw [hl1]
  have := mul_le_mul_of_nonneg_left hlog hp
  nlinarith

/-- Pinsker's inequality, Hellinger form, for two probability vectors on a finite set,
with `p ≪ q`. Natural logarithm; `0 * log (0 / q) = 0`. -/
theorem pinsker_hellinger {ι : Type} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1)
    (hac : ∀ i ∈ s, q i = 0 → p i = 0) :
    (∑ i ∈ s, |p i - q i|) ^ 2 ≤ 4 * ∑ i ∈ s, p i * Real.log (p i / q i) := by
  set S1 := ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 with hS1
  set S2 := ∑ i ∈ s, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 with hS2
  have hsq : ∀ i ∈ s, Real.sqrt (p i) ^ 2 = p i ∧ Real.sqrt (q i) ^ 2 = q i := fun i hi =>
    ⟨Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi)⟩
  have hS1' : S1 = ∑ i ∈ s, (2 * p i - 2 * (Real.sqrt (p i) * Real.sqrt (q i))) := by
    have : S1 = ∑ i ∈ s, ((2 * p i - 2 * (Real.sqrt (p i) * Real.sqrt (q i))) + (q i - p i)) := by
      rw [hS1]; refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := hsq i hi; nlinarith
    have hz : ∑ i ∈ s, (q i - p i) = 0 := by rw [Finset.sum_sub_distrib, hp1, hq1]; ring
    rw [this, Finset.sum_add_distrib, hz, add_zero]
  have hS2' : S2 = ∑ i ∈ s, (2 * p i + 2 * q i) - S1 := by
    rw [hS1, ← Finset.sum_sub_distrib, hS2]; refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := hsq i hi; nlinarith
  have hS2le : S2 ≤ 4 := by
    have h0 : 0 ≤ S1 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hS2', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]; linarith
  have hKL : S1 ≤ ∑ i ∈ s, p i * Real.log (p i / q i) := by
    rw [hS1']; exact Finset.sum_le_sum fun i hi =>
      pinsker_pt _ _ (hp i hi) (hq i hi) (hac i hi)
  have habs : ∑ i ∈ s, |p i - q i| =
      ∑ i ∈ s, |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := hsq i hi
    have : p i - q i = (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      nlinarith
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |Real.sqrt (p i) - Real.sqrt (q i)|)
    (fun i => Real.sqrt (p i) + Real.sqrt (q i))
  simp only [sq_abs] at hCS
  rw [habs]
  have h0 : 0 ≤ S1 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc _ ≤ S1 * S2 := hCS
    _ ≤ S1 * 4 := mul_le_mul_of_nonneg_left hS2le h0
    _ ≤ 4 * ∑ i ∈ s, p i * Real.log (p i / q i) := by linarith

variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

private theorem cprob_self (W : Pt m → α) (Z : Pt m → β) (x : Pt m) :
    cprob W Z (W x) x = (fibreCard (pr W Z) x : ℝ) / (fibreCard Z x : ℝ) := by
  rw [cprob, fibreCard_pr]

private theorem cprob_congr (W : Pt m → α) (Z : Pt m → β) (w : α) {x y : Pt m}
    (h : Z x = Z y) : cprob W Z w x = cprob W Z w y := by
  unfold cprob; rw [h, fibreCard_eq_of_eq Z h]

private theorem log_ratio (a b a' b' : ℕ) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') :
    Real.log 2 * (Real.logb 2 ((a' : ℝ) / b') - Real.logb 2 ((a : ℝ) / b)) =
      Real.log (((b : ℝ) / a) / ((b' : ℝ) / a')) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (0 : ℝ) < a' := by exact_mod_cast ha'
  have hb' : (0 : ℝ) < b' := by exact_mod_cast hb'
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.log_div (div_pos hb ha).ne' (div_pos hb' ha').ne', Real.log_div hb.ne' ha.ne',
    Real.log_div hb'.ne' ha'.ne', Real.logb, Real.logb, Real.log_div ha'.ne' hb'.ne',
    Real.log_div ha.ne' hb.ne']
  field_simp
  ring

/-- Conditional mutual information as an average Kullback–Leibler divergence. `Z` refines
`Z'`. -/
theorem log_two_mul_condEnt_sub (W : Pt m → α) (Z : Pt m → β) (Z' : Pt m → γ)
    (h : ∀ x y, Z x = Z y → Z' x = Z' y) :
    Real.log 2 * (condEnt W Z' - condEnt W Z) =
      (∑ x, ∑ w ∈ univ.image W,
          cprob W Z w x * Real.log (cprob W Z w x / cprob W Z' w x)) / 2 ^ m := by
  have hh : ∀ x y, Z x = Z y →
      (fun w => Real.log (cprob W Z w x / cprob W Z' w x)) =
        (fun w => Real.log (cprob W Z w y / cprob W Z' w y)) := by
    intro x y hxy
    funext w
    rw [cprob_congr W Z w hxy, cprob_congr W Z' w (h x y hxy)]
  rw [← sum_eq_sum_cprob W Z (fun x w => Real.log (cprob W Z w x / cprob W Z' w x)) hh,
    condEnt_eq_sum, condEnt_eq_sum, ← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc',
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cprob_self, cprob_self]
  exact log_ratio _ _ _ _ (fibreCard_pos _ _) (fibreCard_pos _ _) (fibreCard_pos _ _)
    (fibreCard_pos _ _)

/-- Pinsker, averaged: `E_x tvAt² ≤ 4 ln 2 · (H(W | Z') - H(W | Z))` when `Z` refines `Z'`. -/
theorem sum_tvAt_sq_le (W : Pt m → α) (Z : Pt m → β) (Z' : Pt m → γ)
    (h : ∀ x y, Z x = Z y → Z' x = Z' y) :
    (∑ x, tvAt W Z Z' x ^ 2) / 2 ^ m ≤ 4 * Real.log 2 * (condEnt W Z' - condEnt W Z) := by
  rw [mul_assoc, log_two_mul_condEnt_sub W Z Z' h, mul_div_assoc', Finset.mul_sum]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) h2.le
  refine pinsker_hellinger _ _ _ (fun w _ => cprob_nonneg _ _ _ _)
    (fun w _ => cprob_nonneg _ _ _ _) (sum_cprob _ _ _) (sum_cprob _ _ _) ?_
  intro w _ hw
  unfold cprob at hw ⊢
  have hpos : (0 : ℝ) < (fibreCard Z' x : ℝ) := by exact_mod_cast fibreCard_pos Z' x
  rw [div_eq_zero_iff] at hw
  rcases hw with hw | hw
  · have hc : (univ.filter fun y => W y = w ∧ Z' y = Z' x).card = 0 := by exact_mod_cast hw
    have hle : (univ.filter fun y => W y = w ∧ Z y = Z x).card ≤
        (univ.filter fun y => W y = w ∧ Z' y = Z' x).card := by
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨hy.1, h y x hy.2⟩
    have : (univ.filter fun y => W y = w ∧ Z y = Z x).card = 0 := by omega
    simp [this]
  · exact absurd hw hpos.ne'

/-- Conditioning on a finer labelling does not increase entropy. -/
theorem condEnt_anti (W : Pt m → α) (Z : Pt m → β) (Z' : Pt m → γ)
    (h : ∀ x y, Z x = Z y → Z' x = Z' y) : condEnt W Z ≤ condEnt W Z' := by
  have h1 := sum_tvAt_sq_le W Z Z' h
  have h0 : 0 ≤ (∑ x, tvAt W Z Z' x ^ 2) / 2 ^ m := by positivity
  have h2 : 0 < 4 * Real.log 2 := by have := Real.log_pos one_lt_two; linarith
  by_contra hc
  rw [not_le] at hc
  have : 4 * Real.log 2 * (condEnt W Z' - condEnt W Z) < 0 :=
    mul_neg_of_pos_of_neg h2 (by linarith)
  linarith

/-- `H(N | P) ≤ H(M | P) + H(N | M)`. -/
theorem condEnt_triangle (N : Pt m → α) (M : Pt m → β) (P : Pt m → γ) :
    condEnt N P ≤ condEnt M P + condEnt N M := by
  have h1 : condEnt N P ≤ condEnt (pr M N) P := by
    refine condEnt_mono_left N (pr M N) P fun x y hxy _ => ?_
    simp only [pr, Prod.mk.injEq] at hxy
    exact hxy.2
  have h3 : condEnt N (pr M P) ≤ condEnt N M := by
    refine condEnt_anti N (pr M P) M fun x y hxy => ?_
    simp only [pr, Prod.mk.injEq] at hxy
    exact hxy.1
  rw [condEnt_pr] at h1
  linarith

/-- `dep` written with `tvAt`. -/
theorem dep_eq (P : Pt m → α) (D : Pt m → β) (F : Pt m → γ) :
    dep P D F = (∑ x, tvAt F (pr P D) P x) / 2 ^ m := by
  simp only [dep, tvAt, cprob, fibreCard, pr, Prod.mk.injEq]

/-- Pinsker for `dep`: `dep P D F ² ≤ 4 ln 2 · (H(F | P) - H(F | P, D))`. -/
theorem dep_sq_le (P : Pt m → α) (D : Pt m → β) (F : Pt m → γ) :
    dep P D F ^ 2 ≤ 4 * Real.log 2 * (condEnt F P - condEnt F (pr P D)) := by
  refine le_trans ?_ (sum_tvAt_sq_le F (pr P D) P fun x y hxy => ?_)
  · rw [dep_eq, div_pow]
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Pt m)))
      (f := fun x => tvAt F (pr P D) P x)
    rw [card_univ_Pt] at hcs
    push_cast at hcs
    rw [div_le_div_iff₀ (by positivity) h2]
    calc (∑ x, tvAt F (pr P D) P x) ^ 2 * 2 ^ m
        ≤ (2 ^ m * ∑ x, tvAt F (pr P D) P x ^ 2) * 2 ^ m :=
          mul_le_mul_of_nonneg_right hcs h2.le
      _ = (∑ x, tvAt F (pr P D) P x ^ 2) * (2 ^ m) ^ 2 := by ring
  · simp only [pr, Prod.mk.injEq] at hxy
    exact hxy.1

theorem dep_nonneg (P : Pt m → α) (D : Pt m → β) (F : Pt m → γ) : 0 ≤ dep P D F := by
  unfold dep
  positivity

/-- Chain rule for mutual information, in the form used for (5): if `F` refines `U` and `U`
refines `P`, then `I(D; F | U) ≤ I(D; F | P)`. -/
theorem condEnt_sub_le_of_chain (P : Pt m → α) (U : Pt m → β) (F : Pt m → γ) (D : Pt m → δ)
    (hUP : ∀ x y, U x = U y → P x = P y) (hFU : ∀ x y, F x = F y → U x = U y) :
    condEnt F U - condEnt F (pr U D) ≤ condEnt F P - condEnt F (pr P D) := by
  rw [condEnt_sub_symm F D U, condEnt_sub_symm F D P]
  have hU : condEnt D (pr U F) = condEnt D F := by
    refine condEnt_congr D D (pr U F) F (fun _ _ => Iff.rfl) fun x y => ?_
    simp only [pr, Prod.mk.injEq]
    exact ⟨fun h => h.2, fun h => ⟨hFU x y h, h⟩⟩
  have hP : condEnt D (pr P F) = condEnt D F := by
    refine condEnt_congr D D (pr P F) F (fun _ _ => Iff.rfl) fun x y => ?_
    simp only [pr, Prod.mk.injEq]
    exact ⟨fun h => h.2, fun h => ⟨hUP x y (hFU x y h), h⟩⟩
  rw [hU, hP]
  linarith [condEnt_anti D U P hUP]

end Ent2

end

end QueueByStack.Analysis
