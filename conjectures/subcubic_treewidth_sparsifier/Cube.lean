import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Two sets of the cube that are far apart are not both big. -/

namespace SubcubicTreewidth

/-- The part of `A` with first coordinate `b`. -/
def slice {d : ℕ} (A : Finset (Fin (d + 1) → Bool)) (b : Bool) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x => (Fin.cons b x : Fin (d + 1) → Bool) ∈ A

theorem card_slice {d : ℕ} (A : Finset (Fin (d + 1) → Bool)) :
    A.card = (slice A false).card + (slice A true).card := by
  have h : ∀ b, (slice A b).card = (A.filter fun x => x 0 = b).card := by
    intro b
    refine Finset.card_bij (fun x _ => (Fin.cons b x : Fin (d + 1) → Bool)) ?_ ?_ ?_
    · intro x hx
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx, by simp⟩
    · intro x _ y _ h
      exact Fin.cons_right_injective (α := fun _ => Bool) b h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨Fin.tail y, ?_, ?_⟩
      · simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hy.2, Fin.cons_self_tail]; exact hy.1
      · rw [← hy.2, Fin.cons_self_tail]
  rw [h, h, ← Finset.card_filter_add_card_filter_not (s := A) (fun x => x 0 = false)]
  congr 2
  ext x; simp

theorem dist_cons {d : ℕ} (a b : Bool) (x y : Fin d → Bool) :
    hammingDist (Fin.cons a x : Fin (d + 1) → Bool) (Fin.cons b y)
      = (if a = b then 0 else 1) + hammingDist x y := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  congr 1
  simp

theorem far_sets {t : ℝ} (ht : 1 < t) : ∀ (d : ℕ) (A B : Finset (Fin d → Bool)) (D : ℕ),
    (∀ a ∈ A, ∀ b ∈ B, D ≤ hammingDist a b) →
    (A.card : ℝ) * B.card * t ^ D ≤ ((1 + t) ^ 2 / t) ^ d := by
  intro d
  have t0 : 0 < t := by linarith
  induction d with
  | zero =>
    intro A B D h
    have hA : (A.card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_one_of_subsingleton A
    have hB : (B.card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_one_of_subsingleton B
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    have := h a ha b hb
    have hD : D = 0 := by simpa [hammingDist] using this
    subst hD
    simp only [pow_zero, mul_one]
    nlinarith [(Nat.cast_nonneg A.card : (0:ℝ) ≤ _), (Nat.cast_nonneg B.card : (0:ℝ) ≤ _)]
  | succ d ih =>
    intro A B D h
    set M := ((1 + t) ^ 2 / t) ^ d with hM
    have M0 : 0 < M := by positivity
    have hs : ∀ i j x y, x ∈ slice A i → y ∈ slice B j →
        D ≤ (if i = j then 0 else 1) + hammingDist x y := by
      intro i j x y hx hy
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [← dist_cons]; exact h _ hx _ hy
    have same : ∀ i, ((slice A i).card : ℝ) * (slice B i).card * t ^ D ≤ M := by
      intro i
      refine ih _ _ D fun a ha b hb => ?_
      simpa using hs i i a b ha hb
    have diff : ∀ i j, i ≠ j → ((slice A i).card : ℝ) * (slice B j).card * t ^ D ≤ t * M := by
      intro i j hij
      have h1 := ih (slice A i) (slice B j) (D - 1) fun a ha b hb => by
        have := hs i j a b ha hb
        simp only [hij, ite_false] at this
        omega
      have h2 : t ^ D ≤ t * t ^ (D - 1) := by
        rcases D with _ | D
        · simpa using ht.le
        · simp [pow_succ, mul_comm]
      have h3 : (0:ℝ) ≤ ((slice A i).card : ℝ) * (slice B j).card := by positivity
      calc ((slice A i).card : ℝ) * (slice B j).card * t ^ D
          ≤ ((slice A i).card : ℝ) * (slice B j).card * (t * t ^ (D - 1)) :=
            mul_le_mul_of_nonneg_left h2 h3
        _ = t * (((slice A i).card : ℝ) * (slice B j).card * t ^ (D - 1)) := by ring
        _ ≤ t * M := mul_le_mul_of_nonneg_left h1 t0.le
    have h00 := same false
    have h11 := same true
    have h01 := diff false true (by simp)
    have h10 := diff true false (by simp)
    rw [card_slice A, card_slice B]
    push_cast
    set a0 : ℝ := ((slice A false).card : ℝ)
    set a1 : ℝ := ((slice A true).card : ℝ)
    set b0 : ℝ := ((slice B false).card : ℝ)
    set b1 : ℝ := ((slice B true).card : ℝ)
    have p0 : 0 < t ^ D := by positivity
    have a00 : 0 ≤ a0 := Nat.cast_nonneg _
    have a10 : 0 ≤ a1 := Nat.cast_nonneg _
    have b00 : 0 ≤ b0 := Nat.cast_nonneg _
    have b10 : 0 ≤ b1 := Nat.cast_nonneg _
    set U := a0 * b1 * t ^ D with hU
    set W := a1 * b0 * t ^ D with hW
    have hUW : U * W ≤ M * M := by
      have : U * W = (a0 * b0 * t ^ D) * (a1 * b1 * t ^ D) := by rw [hU, hW]; ring
      rw [this]
      exact mul_le_mul h00 h11 (by positivity) M0.le
    have h5 : t * M * (U + W) ≤ t * M * ((t + 1 / t) * M) := by
      have e : t * M * ((t + 1 / t) * M) = t * M * (t * M) + M * M := by
        field_simp
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h10)]
    have h6 : U + W ≤ (t + 1 / t) * M := le_of_mul_le_mul_left h5 (by positivity)
    have e : ((1 + t) ^ 2 / t) ^ (d + 1) = M + M + (t + 1 / t) * M := by
      rw [pow_succ, ← hM]; field_simp; ring
    rw [e]
    calc (a0 + a1) * (b0 + b1) * t ^ D
        = a0 * b0 * t ^ D + a1 * b1 * t ^ D + (U + W) := by rw [hU, hW]; ring
      _ ≤ M + M + (t + 1 / t) * M := by linarith

/-- In the cube of dimension `s²`, two sets that are more than `6s` apart are not both as big as a
quarter of the cube. -/
theorem far_sets_small {s : ℕ} (hs : 1 ≤ s) (A B : Finset (Fin (s ^ 2) → Bool))
    (h : ∀ a ∈ A, ∀ b ∈ B, 6 * s < hammingDist a b) :
    16 * (A.card * B.card) < 4 ^ (s ^ 2) := by
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have h1 := far_sets (t := 1 + 1 / s) (by simp [s0]) (s ^ 2) A B (6 * s) fun a ha b hb =>
    (h a ha b hb).le
  have h2 : (64:ℝ) ≤ (1 + 1 / (s:ℝ)) ^ (6 * s) := by
    have h3 : (2:ℝ) ≤ (1 + 1 / (s:ℝ)) ^ s := by
      have h0 : (0:ℝ) < 1 / s := by positivity
      have := one_add_mul_le_pow (a := 1 / (s:ℝ)) (by linarith) s
      have e : (s:ℝ) * (1 / s) = 1 := by field_simp
      rw [e] at this; linarith
    calc (64:ℝ) = 2 ^ 6 := by norm_num
      _ ≤ ((1 + 1 / (s:ℝ)) ^ s) ^ 6 := pow_le_pow_left₀ (by norm_num) h3 6
      _ = _ := by rw [← pow_mul, mul_comm]
  have h4 : ((1 + (1 + 1 / (s:ℝ))) ^ 2 / (1 + 1 / s)) ^ (s ^ 2) ≤ 4 ^ (s ^ 2) * 3 := by
    have h5 : (1 + (1 + 1 / (s:ℝ))) ^ 2 / (1 + 1 / s) ≤ 4 * (1 + 1 / (s:ℝ) ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : (0:ℝ) < 1 / s := by positivity
      have e : 1 / (s:ℝ) ^ 2 = (1 / s) ^ 2 := by rw [one_div_pow]
      rw [e]
      nlinarith [pow_pos this 2, pow_pos this 3]
    calc _ ≤ (4 * (1 + 1 / (s:ℝ) ^ 2)) ^ (s ^ 2) := pow_le_pow_left₀ (by positivity) h5 _
      _ = 4 ^ (s ^ 2) * (1 + 1 / (s:ℝ) ^ 2) ^ (s ^ 2) := by rw [mul_pow]
      _ ≤ 4 ^ (s ^ 2) * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h6 : (1 + 1 / (s:ℝ) ^ 2) ≤ Real.exp (1 / (s:ℝ) ^ 2) := by
          have := Real.add_one_le_exp (1 / (s:ℝ) ^ 2); linarith
        calc (1 + 1 / (s:ℝ) ^ 2) ^ (s ^ 2) ≤ (Real.exp (1 / (s:ℝ) ^ 2)) ^ (s ^ 2) :=
              pow_le_pow_left₀ (by positivity) h6 _
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h7 : ((A.card : ℝ) * B.card) * 64 ≤ 4 ^ (s ^ 2) * 3 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (h1.trans h4)
  have h8 : (0:ℝ) < 4 ^ (s ^ 2) := by positivity
  have h9 : (16:ℝ) * ((A.card : ℝ) * B.card) < 4 ^ (s ^ 2) := by linarith
  exact_mod_cast h9

end SubcubicTreewidth
