import conjectures.hibbard_deletion_coin.Gain
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Field

/-! Nested arcs of a circle: the logarithms of the cuts add up to at most `n log n`. -/

namespace Coin

open Finset

/-- The place `z` of the circle of length `N` is in the arc from `a` to `b`. -/
def Inn (N : ℕ) (a b z : ℤ) : Prop := ∃ r : ℤ, a < z + N * r ∧ z + N * r ≤ b

open Classical in
lemma card_Inn {N : ℕ} (hN : 0 < N) {a b : ℤ} (hab : a ≤ b) (h : b - a ≤ N) :
    (((range N).filter fun z : ℕ => Inn N a b z).card : ℤ) = b - a := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have e : ((Ioc a b).card : ℤ) = b - a := by rw [Int.card_Ioc]; omega
  rw [← e, Nat.cast_inj]
  symm
  refine card_bij (fun x _ => (x % N).toNat) ?_ ?_ ?_
  · intro x hx
    rw [mem_Ioc] at hx
    have h1 := Int.emod_nonneg x hN'.ne'
    have h2 := Int.emod_lt_of_pos x hN'
    rw [mem_filter, mem_range]
    refine ⟨by omega, x / N, ?_⟩
    rw [Int.toNat_of_nonneg h1, Int.emod_add_mul_ediv]
    exact hx
  · intro x hx y hy hxy
    rw [mem_Ioc] at hx hy
    have h1 := Int.emod_nonneg x hN'.ne'
    have h2 := Int.emod_nonneg y hN'.ne'
    have h3 : x % N = y % N := by omega
    have h4 : (N : ℤ) ∣ x - y := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h3)
    have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; omega)
    omega
  · intro z hz
    rw [mem_filter, mem_range] at hz
    obtain ⟨h1, r, h2⟩ := hz
    refine ⟨z + N * r, mem_Ioc.2 h2, ?_⟩
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    simp

lemma Inn_split {N : ℕ} {a v b z : ℤ} (hav : a ≤ v) (hvb : v ≤ b) :
    Inn N a b z ↔ Inn N a v z ∨ Inn N v b z := by
  constructor
  · rintro ⟨r, h1, h2⟩
    rcases le_or_gt (z + N * r) v with h | h
    · exact Or.inl ⟨r, h1, h⟩
    · exact Or.inr ⟨r, h, h2⟩
  · rintro (⟨r, h1, h2⟩ | ⟨r, h1, h2⟩)
    · exact ⟨r, h1, h2.trans hvb⟩
    · exact ⟨r, by omega, h2⟩

lemma Inn_disj {N : ℕ} {a v b z : ℤ} (h : b - a ≤ N) (h1 : Inn N a v z) (h2 : Inn N v b z) :
    False := by
  obtain ⟨r, h3, h4⟩ := h1
  obtain ⟨r', h5, h6⟩ := h2
  have h7 : 0 < (N : ℤ) * (r' - r) := by rw [mul_sub]; linarith
  have h8 : (N : ℤ) * (r' - r) < N * 1 := by rw [mul_sub]; linarith
  have hN : (0 : ℤ) ≤ N := Int.natCast_nonneg _
  have h9 : 0 < r' - r := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hN h
    linarith
  have h10 := lt_of_mul_lt_mul_left h8 hN
  omega

variable {N : ℕ} {a v b : ℕ → ℤ}

open Classical in
/-- What is left for the place `z`. -/
lemma arcs_aux (hN : 0 < N) (S : Finset ℕ) (h1 : ∀ k ∈ S, a k < v k ∧ v k < b k ∧ b k - a k ≤ N)
    (h2 : ∀ j ∈ S, ∀ k ∈ S, j < k → ∀ z : ℤ, Inn N (a k) (b k) z →
      (Inn N (a j) (v j) z → b k - a k ≤ v j - a j) ∧ (Inn N (v j) (b j) z → b k - a k ≤ b j - v j)) :
    ∃ G : ℕ → ℝ, (∀ z, 0 < G z) ∧
      (∀ z, G z = N ∨ ∃ j ∈ S, (Inn N (a j) (v j) z ∧ G z = ((v j - a j : ℤ) : ℝ)) ∨
        (Inn N (v j) (b j) z ∧ G z = ((b j - v j : ℤ) : ℝ))) ∧
      ∑ k ∈ S, lgain ((v k - a k : ℤ) : ℝ) ((b k - v k : ℤ) : ℝ) ≤
        ∑ z ∈ range N, (Real.log N - Real.log (G z)) ∧
      ∑ z ∈ range N, 1 / G z ≤ 1 + 2 * S.card := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => N, fun _ => hN', fun _ => Or.inl rfl, by simp, ?_⟩
    rw [sum_const, card_range, nsmul_eq_mul, mul_one_div_cancel hN'.ne']; simp
  | insert k S hk ih =>
    have hkS : k ∉ S := fun h => lt_irrefl _ (hk k h)
    obtain ⟨G, g1, g2, g3, g4⟩ := ih (fun j hj => h1 j (mem_insert_of_mem hj))
      (fun j hj k hk => h2 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    obtain ⟨k1, k2, k3⟩ := h1 k (mem_insert_self _ _)
    set X : ℝ := ((v k - a k : ℤ) : ℝ) with hX
    set Y : ℝ := ((b k - v k : ℤ) : ℝ) with hY
    have hX0 : 0 < X := by rw [hX]; exact_mod_cast sub_pos.2 k1
    have hY0 : 0 < Y := by rw [hY]; exact_mod_cast sub_pos.2 k2
    have hXY : X + Y = ((b k - a k : ℤ) : ℝ) := by rw [hX, hY]; push_cast; ring
    have hle : ∀ z : ℕ, Inn N (a k) (b k) z → X + Y ≤ G z := by
      intro z hz
      rw [hXY]
      rcases g2 z with h | ⟨j, hj, h | h⟩
      · rw [h]; exact_mod_cast k3
      · rw [h.2]
        exact_mod_cast (h2 j (mem_insert_of_mem hj) k (mem_insert_self _ _) (hk j hj) z hz).1 h.1
      · rw [h.2]
        exact_mod_cast (h2 j (mem_insert_of_mem hj) k (mem_insert_self _ _) (hk j hj) z hz).2 h.1
    set G' : ℕ → ℝ := fun z => if Inn N (a k) (v k) z then X else if Inn N (v k) (b k) z then Y else G z
      with hG'
    set L := (range N).filter fun z : ℕ => Inn N (a k) (v k) z with hL
    set R := (range N).filter fun z : ℕ => Inn N (v k) (b k) z with hR
    have hLc : (L.card : ℝ) = X := by
      have := card_Inn hN k1.le (by omega : v k - a k ≤ N)
      rw [hX, ← this]; push_cast; rfl
    have hRc : (R.card : ℝ) = Y := by
      have := card_Inn hN k2.le (by omega : b k - v k ≤ N)
      rw [hY, ← this]; push_cast; rfl
    have hsp := fun z => Inn_split (N := N) (z := z) k1.le k2.le
    have hdj : ∀ z, Inn N (a k) (v k) z → ¬ Inn N (v k) (b k) z := fun z h h' => Inn_disj k3 h h'
    refine ⟨G', fun z => ?_, fun z => ?_, ?_, ?_⟩
    · simp only [hG']; split_ifs
      exacts [hX0, hY0, g1 z]
    · simp only [hG']; split_ifs with h h'
      · exact Or.inr ⟨k, mem_insert_self _ _, Or.inl ⟨h, rfl⟩⟩
      · exact Or.inr ⟨k, mem_insert_self _ _, Or.inr ⟨h', rfl⟩⟩
      · rcases g2 z with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, mem_insert_of_mem hj, h⟩
    · rw [sum_insert hkS]
      have h3 : lgain X Y ≤ ∑ z ∈ range N, (Real.log (G z) - Real.log (G' z)) := by
        have h4 : lgain X Y = ∑ z ∈ range N, ((if Inn N (a k) (v k) z then Real.log ((X + Y) / X) else 0) +
            if Inn N (v k) (b k) z then Real.log ((X + Y) / Y) else 0) := by
          rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
            nsmul_eq_mul]
          unfold lgain
          rw [← hLc, ← hRc]
        rw [h4]
        refine sum_le_sum fun z _ => ?_
        simp only [hG']
        by_cases c1 : Inn N (a k) (v k) z
        · rw [ite_eq_left c1, ite_eq_right (hdj z c1), ite_eq_left c1, add_zero,
            Real.log_div (by positivity) hX0.ne']
          have := Real.log_le_log (by positivity) (hle z ((hsp z).2 (Or.inl c1)))
          linarith
        · by_cases c2 : Inn N (v k) (b k) z
          · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c1, ite_eq_left c2, zero_add,
              Real.log_div (by positivity) hY0.ne']
            have := Real.log_le_log (by positivity) (hle z ((hsp z).2 (Or.inr c2)))
            linarith
          · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c1, ite_eq_right c2]; simp
      calc _ ≤ ∑ z ∈ range N, (Real.log (G z) - Real.log (G' z)) +
            ∑ z ∈ range N, (Real.log N - Real.log (G z)) := add_le_add h3 g3
        _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
    · rw [card_insert_of_notMem hkS]
      have h3 : ∑ z ∈ range N, 1 / G' z ≤ ∑ z ∈ range N, (((if Inn N (a k) (v k) z then 1 / X else 0) +
          if Inn N (v k) (b k) z then 1 / Y else 0) + 1 / G z) := by
        refine sum_le_sum fun z _ => ?_
        have := one_div_pos.2 (g1 z)
        have := one_div_pos.2 hX0
        have := one_div_pos.2 hY0
        simp only [hG']
        split_ifs <;> linarith
      refine h3.trans ?_
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, hLc, hRc, mul_one_div_cancel hX0.ne', mul_one_div_cancel hY0.ne']
      push_cast; linarith

/-- The sum of the gains, in units of `M`. -/
theorem arcs_sum {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (S : Finset ℕ)
    (h1 : ∀ k ∈ S, a k < v k ∧ v k < b k ∧ b k - a k ≤ (n * M : ℕ))
    (h2 : ∀ j ∈ S, ∀ k ∈ S, j < k → ∀ z : ℤ, Inn (n * M) (a k) (b k) z →
      (Inn (n * M) (a j) (v j) z → b k - a k ≤ v j - a j) ∧
      (Inn (n * M) (v j) (b j) z → b k - a k ≤ b j - v j)) :
    ∑ k ∈ S, lgain (((v k : ℝ) - a k) / M) (((b k : ℝ) - v k) / M) ≤
      n * Real.log n + 1 + 2 * S.card := by
  obtain ⟨G, g1, -, g3, g4⟩ := arcs_aux (Nat.mul_pos hn hM) S h1 h2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ∀ X Y : ℝ, lgain (X / M) (Y / M) = lgain X Y / M := by
    intro X Y
    unfold lgain
    rw [← add_div, div_div_div_cancel_right₀ hM'.ne', div_div_div_cancel_right₀ hM'.ne']
    ring
  simp only [h3, ← sum_div]
  rw [div_le_iff₀ hM']
  push_cast at g3
  refine g3.trans ?_
  have h4 : ∀ z ∈ range (n * M), Real.log ((n : ℝ) * M) - Real.log (G z) ≤
      Real.log n + M * (1 / G z) := by
    intro z _
    have h5 := Real.log_le_sub_one_of_pos (div_pos hM' (g1 z))
    rw [Real.log_div hM'.ne' (g1 z).ne'] at h5
    rw [Real.log_mul hn'.ne' hM'.ne', mul_one_div]
    linarith
  refine (sum_le_sum h4).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  push_cast
  nlinarith

end Coin
