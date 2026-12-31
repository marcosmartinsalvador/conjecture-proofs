import conjectures.two_round_sorting.Upper
import conjectures.two_round_sorting.NumLow

/-!
The numbers for the upper bound: `r = 24 ^ 8` colourings, words of length `l` with `n` about `24 ^ (26 l)`.
`Y` stands for `√(n l)`.
-/

namespace TwoRound

open Real

lemma sorts_mono {n : ℕ} {m m' : ℝ} (h : SortsInTwoRounds n m) (hm : m ≤ m') : SortsInTwoRounds n m' := by
  obtain ⟨G, H, h1, h2, h3⟩ := h
  exact ⟨G, H, h1, h2, fun σ => (h3 σ).trans hm⟩

/-- Asking everything at once. -/
lemma all_pairs (n : ℕ) : SortsInTwoRounds n (n * n) := by
  classical
  refine ⟨⊤, fun _ => ⊥, fun _ _ _ => rfl, fun σ τ h _ => eq_of_lt_iff fun x y => ?_, fun σ => ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · simp
    · exact h x y hne
  · have h1 : (⊤ : SimpleGraph (Fin n)).edgeSet ⊆
        (((Finset.univ : Finset (Fin n × Fin n)).image fun p => s(p.1, p.2)) : Finset (Sym2 (Fin n))) := by
      intro e
      induction e using Sym2.ind with | _ x y => ?_
      intro _
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)
    have h2 : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ≤ n * n := by
      calc _ ≤ _ := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
        _ = _ := Set.ncard_coe_finset _
        _ ≤ _ := Finset.card_image_le
        _ = _ := by simp
    have h3 : ((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ) ≤ n * n := by exact_mod_cast h2
    simpa using h3

/-- Enough steps make the list meet every union. -/
lemma steps {n τ t : ℕ} (hn : 0 < n) (hτ : τ ≤ n) (h : 3 * (n : ℝ) ^ 2 * log n < t * τ) :
    n ^ (3 * n) * (n * n - n * τ) ^ t < (n * n) ^ t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n * n - n * τ : ℕ) : ℝ) = n * n * (1 - τ / n) := by
    have : n * τ ≤ n * n := Nat.mul_le_mul_left _ hτ
    push_cast [this]; field_simp
  have h2 : (0 : ℝ) ≤ 1 - τ / n := by
    have : (τ : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hτ
    linarith
  have h3 : (1 - (τ : ℝ) / n) ^ t ≤ exp (-(t * τ / n)) := by
    calc (1 - (τ : ℝ) / n) ^ t ≤ exp (-(τ / n)) ^ t := pow_le_pow_left₀ h2 (one_sub_le_exp_neg _) t
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  have h4 : (n : ℝ) ^ (3 * n) = exp (3 * n * log n) := by
    conv_lhs => rw [← exp_log hn0]
    rw [← exp_nat_mul]; push_cast; ring_nf
  have h5 : (n : ℝ) ^ (3 * n) * (1 - (τ : ℝ) / n) ^ t < 1 := by
    calc (n : ℝ) ^ (3 * n) * (1 - (τ : ℝ) / n) ^ t ≤ exp (3 * n * log n) * exp (-(t * τ / n)) := by
          rw [h4]; exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le
      _ = exp (3 * n * log n - t * τ / n) := by rw [← exp_add]; ring_nf
      _ < 1 := by
          rw [exp_lt_one_iff]
          have : 3 * n * log n < t * τ / n := by
            rw [lt_div_iff₀ hn0]; nlinarith
          linarith
  have h6 : ((n ^ (3 * n) * (n * n - n * τ) ^ t : ℕ) : ℝ) < (((n * n) ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h1, mul_pow]
    have : (0 : ℝ) < (n * n : ℝ) ^ t := by positivity
    push_cast
    calc (n : ℝ) ^ (3 * n) * ((n * n : ℝ) ^ t * (1 - τ / n) ^ t)
        = (n * n : ℝ) ^ t * ((n : ℝ) ^ (3 * n) * (1 - τ / n) ^ t) := by ring
      _ < (n * n : ℝ) ^ t * 1 := mul_lt_mul_of_pos_left h5 this
      _ = _ := mul_one _
  exact_mod_cast h6

/-- The upper bound for large `n`. -/
lemma upper_big {r l n : ℕ} (hr : r = 24 ^ 8) (hl : r + 15 ≤ l) (h1 : 24 ^ (26 * l) ≤ n)
    (h2 : n < 24 ^ (26 * l + 26)) : SortsInTwoRounds n ((4 * r + 901) * (n * √(n * log n))) := by
  have hl29 : 29 ≤ l := by rw [hr] at hl; norm_num at hl; omega
  have hr1 : 1 ≤ r := by rw [hr]; norm_num
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) h1
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  -- `x = 24 ^ l`
  set x : ℕ := 24 ^ l with hx
  have hx0 : 0 < x := by positivity
  have hrl : r ^ l = x ^ 8 := by rw [hr, hx, ← pow_mul, ← pow_mul, mul_comm]
  clear hr
  have h1' : x ^ 26 ≤ n := by rw [hx, ← pow_mul, mul_comm]; exact h1
  have h2' : n < 24 ^ 26 * x ^ 26 := by
    rw [hx, ← pow_mul, ← pow_add, mul_comm l, add_comm]; exact h2
  have hlx : l ≤ x := (Nat.lt_pow_self (by norm_num)).le
  have hln : l ≤ n := hlx.trans ((Nat.le_self_pow (by norm_num) x).trans h1')
  -- the logarithm
  have hL1 : (l : ℝ) ≤ log n := by
    have a1 : log ((24 : ℝ) ^ (26 * l)) ≤ log n := log_le_log (by positivity) (by exact_mod_cast h1)
    rw [log_pow] at a1
    have a2 : (1 : ℝ) ≤ log 24 := by
      rw [le_log_iff_exp_le (by norm_num)]; have := exp_one_lt_d9; linarith
    push_cast at a1
    have a3 : (26 * l : ℝ) * 1 ≤ 26 * l * log 24 := mul_le_mul_of_nonneg_left a2 (by positivity)
    clear h1 h2 h1' h2'
    linarith
  have hL2 : log n ≤ 208 * l := by
    have a1 : log n ≤ log ((24 : ℝ) ^ (26 * l + 26)) := log_le_log hn (by exact_mod_cast h2.le)
    rw [log_pow] at a1
    have a2 : log 24 ≤ 4 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have a3 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      have a4 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by have := exp_one_gt_d9; linarith) 4
      rw [a3]; refine le_trans (by norm_num) a4
    push_cast at a1
    have a5 : (29 : ℝ) ≤ l := by exact_mod_cast hl29
    have a6 : (26 * l + 26 : ℝ) * log 24 ≤ (26 * l + 26) * 4 := mul_le_mul_of_nonneg_left a2 (by positivity)
    clear h1 h2 h1' h2'
    linarith
  clear h1 h2
  set Y := √(n * l) with hY
  have hY2 : Y ^ 2 = n * l := sq_sqrt (by positivity)
  have hY0 : 0 < Y := sqrt_pos.mpr (by positivity)
  have hY1 : 1 ≤ Y := by
    rw [hY, one_le_sqrt]
    have a1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have a2 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    nlinarith
  have hYX : Y ≤ √(n * log n) := sqrt_le_sqrt (by nlinarith)
  -- `N` colours, with `n / N` about `Y`
  set Z := √(n / l) with hZ
  have hZ2 : Z ^ 2 = n / l := sq_sqrt (by positivity)
  have hZ0 : 0 < Z := sqrt_pos.mpr (by positivity)
  have hZl : Z * l = Y := by
    have : (Z * l) ^ 2 = Y ^ 2 := by rw [mul_pow, hZ2, hY2]; field_simp
    exact (pow_left_inj₀ (by positivity) hY0.le (by norm_num)).mp this
  have hZY : Z * Y = n := by
    have : Z * Y = Z ^ 2 * l := by rw [← hZl]; ring
    rw [this, hZ2]; field_simp
  have hZ1 : 1 ≤ Z := by
    rw [hZ, one_le_sqrt, le_div_iff₀ hl0, one_mul]; exact_mod_cast hln
  set N := ⌊Z⌋₊ with hN
  have hN1 : (N : ℝ) ≤ Z := Nat.floor_le hZ0.le
  have hN2 : Z / 2 ≤ N := by
    have a1 := Nat.lt_floor_add_one Z
    rw [← hN] at a1
    have a2 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr hZ1
    linarith
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  set τ := ⌈Y⌉₊ with hτ
  have hτ1 : Y ≤ τ := Nat.le_ceil _
  have hτ2 : (τ : ℝ) ≤ 2 * Y := by
    have := Nat.ceil_lt_add_one hY0.le; rw [← hτ] at this; linarith
  have hτ0 : 0 < τ := by
    have : (0 : ℝ) < τ := by linarith
    exact_mod_cast this
  set t := ⌈832 * (n * Y)⌉₊ with ht
  have ht1 : 832 * (n * Y) ≤ t := Nat.le_ceil _
  have hnY : 1 ≤ n * Y := by
    have a1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
  have ht2 : (t : ℝ) ≤ 833 * (n * Y) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 832 * (n * Y) by positivity); rw [← ht] at this; linarith
  -- the four conditions
  have hc : 16 * τ * 24 ^ (2 * l) ≤ r ^ (2 * l) := by
    have a1 : r ^ (2 * l) = x ^ 14 * x ^ 2 := by
      rw [mul_comm 2 l, pow_mul, hrl]; ring
    have a2 : 24 ^ (2 * l) = x ^ 2 := by rw [hx, ← pow_mul, mul_comm]
    rw [a1, a2]
    refine Nat.mul_le_mul_right _ ?_
    have a3 : (32 * Y) ^ 2 ≤ ((x : ℝ) ^ 14) ^ 2 := by
      have a4 : 1024 * (n * l) ≤ (x ^ 14) ^ 2 := by
        have b1 : 24 ^ 29 ≤ x := by rw [hx]; exact Nat.pow_le_pow_right (by norm_num) hl29
        calc 1024 * (n * l) ≤ 1024 * ((24 ^ 26 * x ^ 26) * x) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h2'.le hlx)
          _ ≤ 24 ^ 29 * (x ^ 26 * x) := by
              have : 1024 * ((24 ^ 26 * x ^ 26) * x) = (1024 * 24 ^ 26) * (x ^ 26 * x) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ x * (x ^ 26 * x) := Nat.mul_le_mul_right _ b1
          _ = _ := by ring
      have a5 : (1024 * (n * l) : ℝ) ≤ ((x : ℝ) ^ 14) ^ 2 := by exact_mod_cast a4
      rw [mul_pow, hY2]; linarith
    have a6 : 32 * Y ≤ (x : ℝ) ^ 14 := (abs_le_of_sq_le_sq' a3 (by positivity)).2
    have a7 : ((16 * τ : ℕ) : ℝ) ≤ ((x ^ 14 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast a7
  have ha : 8 * n * 2 ^ r * (2 * r ^ l) ^ 6 ≤ N ^ 6 := by
    have b1 : 2 ^ 15 * 2 ^ r * l ^ 3 ≤ x ^ 4 := by
      calc 2 ^ 15 * 2 ^ r * l ^ 3 ≤ 2 ^ l * (2 ^ l) ^ 3 := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num)).le 3)
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ l) ^ 4 := by ring
        _ ≤ x ^ 4 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by norm_num) l) 4
    have b2 : 2 ^ 15 * 2 ^ r * l ^ 3 * x ^ 48 ≤ n ^ 2 := by
      calc 2 ^ 15 * 2 ^ r * l ^ 3 * x ^ 48 ≤ x ^ 4 * x ^ 48 := Nat.mul_le_mul_right _ b1
        _ = (x ^ 26) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left h1' 2
    have b3 : (2 ^ 15 * 2 ^ r * l ^ 3 * x ^ 48 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast b2
    have b4 : (Z / 2) ^ 6 ≤ (N : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hN2 6
    have b5 : (Z / 2) ^ 6 = (n : ℝ) ^ 3 / (64 * l ^ 3) := by
      have : (Z / 2) ^ 6 = (Z ^ 2) ^ 3 / 64 := by ring
      rw [this, hZ2]; field_simp
    have b6 : ((8 * n * 2 ^ r * (2 * r ^ l) ^ 6 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 / (64 * l ^ 3) := by
      rw [hrl]
      push_cast
      rw [le_div_iff₀ (by positivity)]
      calc (8 * n * 2 ^ r * (2 * (x : ℝ) ^ 8) ^ 6) * (64 * l ^ 3)
          = n * (2 ^ 15 * 2 ^ r * l ^ 3 * x ^ 48) := by ring
        _ ≤ n * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left b3 hn.le
        _ = _ := by ring
    have b7 : ((8 * n * 2 ^ r * (2 * r ^ l) ^ 6 : ℕ) : ℝ) ≤ ((N ^ 6 : ℕ) : ℝ) := by
      push_cast at b6 ⊢; rw [← b5] at b6; exact b6.trans b4
    exact_mod_cast b7
  have hτn : τ ≤ n := by
    have a1 : 16 * τ ≤ x ^ 14 := by
      have a1 : r ^ (2 * l) = x ^ 14 * x ^ 2 := by
        rw [mul_comm 2 l, pow_mul, hrl]; ring
      have a2 : 24 ^ (2 * l) = x ^ 2 := by rw [hx, ← pow_mul, mul_comm]
      rw [a1, a2] at hc
      exact Nat.le_of_mul_le_mul_right hc (by positivity)
    have a2 : x ^ 14 ≤ x ^ 26 := Nat.pow_le_pow_right hx0 (by norm_num)
    omega
  have hd : n ^ (3 * n) * (n * n - n * τ) ^ t < (n * n) ^ t := by
    refine steps hn0 hτn ?_
    have a1 : 832 * (n * Y) * Y ≤ t * τ := mul_le_mul ht1 hτ1 hY0.le (by positivity)
    have a2 : 832 * (n * Y) * Y = 832 * (n : ℝ) ^ 2 * l := by
      calc 832 * (n * Y) * Y = 832 * n * Y ^ 2 := by ring
        _ = _ := by rw [hY2]; ring
    have a3 : 0 < (n : ℝ) ^ 2 * l := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hL2 (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)]
  obtain ⟨S, hS, hsort⟩ := upper_comb (E := 2 * r ^ l) hn0 hN0 hr1 hτ0 ha le_rfl hc hd
  refine sorts_mono hsort ?_
  -- the total
  have c1 : (S : ℝ) ≤ 4 * r * (n * Y) := by
    have a1 : (S : ℝ) * N ≤ 2 * (r * (n * n)) := by exact_mod_cast hS
    have a2 : (S : ℝ) * (Z / 2) ≤ 2 * (r * (n * n)) :=
      (mul_le_mul_of_nonneg_left hN2 (by positivity)).trans a1
    have a3 : (S : ℝ) * (Z / 2) ≤ 4 * r * (n * Y) * (Z / 2) := by
      calc (S : ℝ) * (Z / 2) ≤ 2 * (r * (n * n)) := a2
        _ = 2 * (r * (n * (Z * Y))) := by rw [hZY]
        _ = _ := by ring
    exact le_of_mul_le_mul_right a3 (by positivity)
  have c2 : (32 * l * (2 * N * n) : ℝ) ≤ 64 * (n * Y) := by
    calc (32 * l * (2 * N * n) : ℝ) = 64 * n * l * N := by ring
      _ ≤ 64 * n * l * Z := mul_le_mul_of_nonneg_left hN1 (by positivity)
      _ = 64 * (n * (Z * l)) := by ring
      _ = _ := by rw [hZl]
  have c3 : (2 * (n * τ) : ℝ) ≤ 4 * (n * Y) := by nlinarith
  push_cast
  calc (S : ℝ) + t + (32 * l * (2 * N * n) + 2 * (n * τ)) ≤ (4 * r + 901) * (n * Y) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYX hn.le) (by positivity)

/-- The upper bound. -/
theorem upper : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → SortsInTwoRounds n (C * ((n : ℝ) ^ (3 / 2 : ℝ) * √(log n))) := by
  have hX : ∀ n : ℕ, 2 ≤ n → 1 ≤ √(n * log n) := by
    intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_le_sqrt]
    have a1 : log 2 ≤ log n := log_le_log (by norm_num) hn'
    have := log_two_gt_d9
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 24 ^ 8 := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, n0 = 24 ^ (26 * (r + 15)) := ⟨_, rfl⟩
  refine ⟨4 * r + 901 + n0, fun n hn => ?_⟩
  rw [size_eq hn]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  replace hX := hX n hn
  have hX0 : 0 ≤ (n : ℝ) * √(n * log n) := by positivity
  rcases le_or_gt n0 n with h | h
  · -- the length of the words
    obtain ⟨l, h1, h2⟩ : ∃ l, 24 ^ (26 * l) ≤ n ∧ n < 24 ^ (26 * l + 26) := by
      refine ⟨Nat.log (24 ^ 26) n, ?_, ?_⟩
      · rw [pow_mul]; exact Nat.pow_log_le_self _ (by omega)
      · have := Nat.lt_pow_succ_log_self (b := 24 ^ 26) (by norm_num) n
        rw [← pow_mul] at this; exact this
    have hl : r + 15 ≤ l := by
      by_contra hcon
      have a1 : 26 * l + 26 ≤ 26 * (r + 15) := by omega
      have a2 := Nat.pow_le_pow_right (show 0 < 24 by norm_num) a1
      rw [← hn0] at a2; omega
    refine sorts_mono (upper_big hr hl h1 h2) (mul_le_mul_of_nonneg_right ?_ hX0)
    have : (0 : ℝ) ≤ n0 := by positivity
    linarith
  · clear hr hn0
    refine sorts_mono (all_pairs n) ?_
    have a1 : (n : ℝ) ≤ n0 := by exact_mod_cast h.le
    calc (n * n : ℝ) ≤ n0 * n := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ n0 * (n * √(n * log n)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ 4 * r + 901 := by positivity
                                              linarith) hX0

end TwoRound
