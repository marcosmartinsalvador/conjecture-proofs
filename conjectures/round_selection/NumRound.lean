import conjectures.round_selection.Upper

/-!
The numbers for round one: `r = 24 ^ 8` colourings with `N` colours, words of length `l` with `N` about `24 ^ (13 l)`.
-/

namespace Rounds

open Real
open scoped Finset

/-- Enough steps make the list meet every union. -/
lemma steps {n τ t l h : ℕ} (hn : 2 ≤ n) (hh : 0 < h) (hL : log n ≤ 520 * l) (ht : 3000 * (n : ℝ) ^ 2 * l ≤ t * τ) :
    (n + 1) * (n ^ (3 * h) * (n * n - h * τ) ^ t) ≤ (n * n) ^ t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((n * n - h * τ : ℕ) : ℝ) ≤ n * n * exp (-(h * τ / (n * n))) := by
    rcases le_total (h * τ) (n * n) with a | a
    · have a1 : 1 - (h * τ / (n * n) : ℝ) ≤ exp (-(h * τ / (n * n))) := one_sub_le_exp_neg _
      calc ((n * n - h * τ : ℕ) : ℝ) = n * n * (1 - (h * τ / (n * n) : ℝ)) := by
            push_cast [a]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
    · rw [Nat.sub_eq_zero_of_le a]; push_cast; positivity
  have h2 : ((n * n - h * τ : ℕ) : ℝ) ^ t ≤ (n * n : ℝ) ^ t * exp (-(3000 * l * h)) := by
    calc ((n * n - h * τ : ℕ) : ℝ) ^ t ≤ (n * n * exp (-(h * τ / (n * n)))) ^ t := pow_le_pow_left₀ (by positivity) h1 t
      _ = (n * n : ℝ) ^ t * exp (-(h * (t * τ / (n * n)))) := by
          rw [mul_pow, ← exp_nat_mul]; congr 2; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
          have : 3000 * (l : ℝ) ≤ t * τ / (n * n) := by rw [le_div_iff₀ (by positivity)]; nlinarith
          calc (3000 * l * h : ℝ) = h * (3000 * l) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h3 : ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 * h) ≤ exp (3000 * l * h) := by
    have a1 : (n + 1) * n ^ (3 * h) ≤ n ^ (5 * h) := by
      calc (n + 1) * n ^ (3 * h) ≤ n ^ 2 * n ^ (3 * h) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = n ^ (2 + 3 * h) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : (n : ℝ) ^ (5 * h) = exp (5 * h * log n) := by
      conv_lhs => rw [← exp_log hn0]
      rw [← exp_nat_mul]; push_cast; ring_nf
    calc ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 * h) ≤ (n : ℝ) ^ (5 * h) := by exact_mod_cast a1
      _ = _ := a2
      _ ≤ _ := by
        refine exp_le_exp.mpr ?_
        have : (5 * h : ℝ) * log n ≤ 5 * h * (520 * l) := mul_le_mul_of_nonneg_left hL (by positivity)
        have h0 : (0 : ℝ) ≤ h * l := by positivity
        nlinarith
  have h4 : (((n + 1) * (n ^ (3 * h) * (n * n - h * τ) ^ t) : ℕ) : ℝ) ≤ (((n * n) ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul n n]
    have h0 : (0 : ℝ) < (n * n : ℝ) ^ t := by positivity
    calc ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (3 * h) * ((n * n - h * τ : ℕ) : ℝ) ^ t)
        = (((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 * h)) * ((n * n - h * τ : ℕ) : ℝ) ^ t := by ring
      _ ≤ exp (3000 * l * h) * ((n * n : ℝ) ^ t * exp (-(3000 * l * h))) :=
          mul_le_mul h3 h2 (by positivity) (exp_pos _).le
      _ = (n * n : ℝ) ^ t * (exp (3000 * l * h) * exp (-(3000 * l * h))) := by ring
      _ = _ := by rw [← exp_add]; simp
  exact_mod_cast h4

open Classical in
/-- One good graph for round one. -/
theorem round_big : ∃ A N0 : ℕ, 1 ≤ A ∧ 1 ≤ N0 ∧ ∀ n N : ℕ, N0 ≤ N → N ≤ n → n ≤ N ^ 5 → (n : ℝ) ≤ 4 * N ^ 2 * log n →
    ∃ (G : SimpleGraph (Fin n)) (B : ℕ), (G.edgeSet.ncard : ℝ) * N ≤ A * n ^ 2 ∧ (B : ℝ) ≤ A * (N * log n) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)),
        #{p ∈ W ×ˢ W | σ p.1 < σ p.2 ∧ ¬ Relation.TransGen (Ans G σ) p.1 p.2} ≤ #W * B := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 24 ^ 8 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; norm_num
  refine ⟨2 * r + 6066, 24 ^ (13 * (r + 40)), by omega, Nat.one_le_pow _ _ (by norm_num), fun n N hN0 hNn hn5 hnN => ?_⟩
  -- the length of the words
  obtain ⟨l, h1, h2⟩ : ∃ l, 24 ^ (13 * l) ≤ N ∧ N < 24 ^ (13 * l + 13) := by
    have hNpos : N ≠ 0 := by
      have : 0 < 24 ^ (13 * (r + 40)) := by positivity
      omega
    refine ⟨Nat.log (24 ^ 13) N, ?_, ?_⟩
    · rw [pow_mul]; exact Nat.pow_log_le_self _ hNpos
    · have := Nat.lt_pow_succ_log_self (b := 24 ^ 13) (by norm_num) N
      rw [← pow_mul] at this; exact this
  have hl : r + 40 ≤ l := by
    by_contra hcon
    have a1 : 13 * l + 13 ≤ 13 * (r + 40) := by omega
    have a2 := Nat.pow_le_pow_right (show 0 < 24 by norm_num) a1
    omega
  clear hN0
  have hl40 : 40 ≤ l := by omega
  set x : ℕ := 24 ^ l with hx
  have hx0 : 0 < x := by positivity
  have hrl : r ^ l = x ^ 8 := by rw [hr, hx, ← pow_mul, ← pow_mul, mul_comm]
  clear hr
  have h1' : x ^ 13 ≤ N := by rw [hx, ← pow_mul, mul_comm]; exact h1
  have h2' : N < 24 ^ 13 * x ^ 13 := by
    rw [hx, ← pow_mul, ← pow_add, mul_comm l, add_comm]; exact h2
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) h1'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hN2 : 2 ≤ N := by
    refine le_trans ?_ h1'
    calc 2 ≤ x := by rw [hx]; exact (by norm_num : 2 ≤ 24 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ x ^ 13 := Nat.le_self_pow (by norm_num) x
  -- the logarithm
  have hL1 : (l : ℝ) ≤ log n := by
    have a1 : log ((24 : ℝ) ^ (13 * l)) ≤ log n := log_le_log (by positivity) (by exact_mod_cast h1.trans hNn)
    rw [log_pow] at a1
    have a2 : (1 : ℝ) ≤ log 24 := by
      rw [le_log_iff_exp_le (by norm_num)]; have := exp_one_lt_d9; linarith
    push_cast at a1
    have a3 : (13 * l : ℝ) * 1 ≤ 13 * l * log 24 := mul_le_mul_of_nonneg_left a2 (by positivity)
    clear h1 h2 h1' h2'
    linarith
  have hL2 : log n ≤ 520 * l := by
    have a0 : log n ≤ 5 * log N := by
      have := log_le_log hnr (by exact_mod_cast hn5 : (n : ℝ) ≤ (N : ℝ) ^ 5)
      rwa [log_pow] at this
    have a1 : log N ≤ log ((24 : ℝ) ^ (13 * l + 13)) := log_le_log hNr (by exact_mod_cast h2.le)
    rw [log_pow] at a1
    have a2 : log 24 ≤ 4 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have a3 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      have a4 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by have := exp_one_gt_d9; linarith) 4
      rw [a3]; refine le_trans (by norm_num) a4
    push_cast at a1
    have a5 : (40 : ℝ) ≤ l := by exact_mod_cast hl40
    have a6 : (13 * l + 13 : ℝ) * log 24 ≤ (13 * l + 13) * 4 := mul_le_mul_of_nonneg_left a2 (by positivity)
    clear h1 h2 h1' h2' hn5
    linarith
  clear h1 h2 hn5
  set τ := 3000 * l * N with hτ
  have hτ0 : 0 < τ := by positivity
  set t := n * n / N + 1 with ht
  have ht1 : n * n ≤ t * N := by
    rw [ht]; have := Nat.lt_div_mul_add (a := n * n) hN0; rw [add_mul, one_mul]; exact this.le
  have ht2 : t * N ≤ 2 * (n * n) := by
    rw [ht, add_mul, one_mul]
    have := Nat.div_mul_le_self (n * n) N
    have : N ≤ n * n := hNn.trans (Nat.le_mul_of_pos_left _ hn0)
    omega
  have hc : 16 * τ * 24 ^ (2 * l) ≤ r ^ (2 * l) := by
    have a1 : r ^ (2 * l) = x ^ 14 * x ^ 2 := by
      rw [mul_comm 2 l, pow_mul, hrl]; ring
    have a2 : 24 ^ (2 * l) = x ^ 2 := by rw [hx, ← pow_mul, mul_comm]
    rw [a1, a2]
    refine Nat.mul_le_mul_right _ ?_
    have a3 : 48000 * 24 ^ 13 * l ≤ x := by
      obtain ⟨j, rfl⟩ : ∃ j, l = 18 + j := ⟨l - 18, by omega⟩
      have b1 : 18 + j ≤ 24 ^ j := by
        have c1 : j < 2 ^ j := Nat.lt_pow_self (by norm_num)
        calc 18 + j ≤ 2 ^ j * 2 ^ j := by nlinarith
          _ = 4 ^ j := by rw [← mul_pow]; norm_num
          _ ≤ _ := Nat.pow_le_pow_left (by norm_num) j
      calc 48000 * 24 ^ 13 * (18 + j) ≤ 24 ^ 18 * 24 ^ j := Nat.mul_le_mul (by norm_num) b1
        _ = x := by rw [hx, pow_add]
    calc 16 * τ = 48000 * l * N := by rw [hτ]; ring
      _ ≤ 48000 * l * (24 ^ 13 * x ^ 13) := Nat.mul_le_mul_left _ h2'.le
      _ = (48000 * 24 ^ 13 * l) * x ^ 13 := by ring
      _ ≤ x * x ^ 13 := Nat.mul_le_mul_right _ a3
      _ = _ := by ring
  have hn' : n ≤ 2080 * l * N ^ 2 := by
    have : (n : ℝ) ≤ 2080 * l * N ^ 2 := by
      calc (n : ℝ) ≤ 4 * N ^ 2 * log n := hnN
        _ ≤ 4 * N ^ 2 * (520 * l) := mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = _ := by ring
    exact_mod_cast this
  have ha : 8 * n * 2 ^ r * (2 * r ^ l) ^ 6 ≤ N ^ 6 := by
    have b1 : 2 ^ 21 * 2 ^ r * l ≤ x ^ 4 := by
      calc 2 ^ 21 * 2 ^ r * l ≤ 2 ^ l * 2 ^ l := by
            refine Nat.mul_le_mul ?_ (Nat.lt_pow_self (by norm_num)).le
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ l) ^ 2 := by ring
        _ ≤ x ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by norm_num) l) 2
        _ ≤ x ^ 4 := Nat.pow_le_pow_right hx0 (by norm_num)
    rw [hrl]
    calc 8 * n * 2 ^ r * (2 * x ^ 8) ^ 6 ≤ 8 * (2080 * l * N ^ 2) * 2 ^ r * (2 * x ^ 8) ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn'))
      _ = 1064960 * (2 ^ r * l * x ^ 48 * N ^ 2) := by ring
      _ ≤ 2 ^ 21 * (2 ^ r * l * x ^ 48 * N ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = (2 ^ 21 * 2 ^ r * l) * x ^ 48 * N ^ 2 := by ring
      _ ≤ x ^ 4 * x ^ 48 * N ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b1)
      _ = (x ^ 13) ^ 4 * N ^ 2 := by ring
      _ ≤ N ^ 4 * N ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1' 4)
      _ = _ := by ring
  obtain ⟨G, ⟨S, hS, hG⟩, hB⟩ := round_one (n := n) (N := N) (r := r) (E := 2 * r ^ l) (l := l) (τ := τ) (t := t)
    hn0 hN0 hr1 hτ0 ha le_rfl hc fun h hh _ => steps (l := l) (by omega) hh hL2 (by
      have a1 : 3000 * n ^ 2 * l ≤ t * τ := by
        calc 3000 * n ^ 2 * l = (3000 * l) * (n * n) := by ring
          _ ≤ (3000 * l) * (t * N) := Nat.mul_le_mul_left _ ht1
          _ = _ := by rw [hτ]; ring
      exact_mod_cast a1)
  refine ⟨G, 64 * l * N + 2 * τ, ?_, ?_, fun σ W => ?_⟩
  · have a1 : G.edgeSet.ncard * N ≤ (2 * r + 6066) * n ^ 2 := by
      calc G.edgeSet.ncard * N ≤ (S + t) * N := Nat.mul_le_mul_right _ hG
        _ = S * N + t * N := add_mul _ _ _
        _ ≤ 2 * (r * (n * n)) + 2 * (n * n) := Nat.add_le_add hS ht2
        _ = (2 * r + 2) * n ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast a1
  · have a1 : ((64 * l * N + 2 * τ : ℕ) : ℝ) = 6064 * (N * l) := by rw [hτ]; push_cast; ring
    rw [a1]
    have a2 : (N * l : ℝ) ≤ N * log n := mul_le_mul_of_nonneg_left hL1 hNr.le
    have a3 : (6064 : ℝ) ≤ ((2 * r + 6066 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 6064 ≤ 2 * r + 6066)
    exact mul_le_mul a3 a2 (mul_nonneg hNr.le hl0.le) (Nat.cast_nonneg _)
  · convert hB σ W

end Rounds
