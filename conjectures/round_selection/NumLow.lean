import conjectures.round_selection.NumStep
import conjectures.round_selection.NumUp

/-!
The lower bound for every fixed number of rounds.
-/

namespace Rounds

open Real

lemma state_le {k n : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)} {t i V a g : ℕ}
    (h : State Q t i V a g) : V * a ≤ n := by
  obtain ⟨_, _, B, _, _, _, _, _, _, _, _, _, _, _, hlev, hlv, _⟩ := h
  rw [← card_levels hlev hlv]; simpa using Finset.card_le_univ B

/-- The size of the adversary's levels after `i` rounds. -/
noncomputable def sz (n e K i : ℕ) : ℝ := e / (log K / 1024) * (log K / 1024 * n / (16 * e)) ^ 2 ^ i

/-- The adversary survives `k` rounds. -/
lemma survive {k n : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ) {e : ℕ}
    (he : ∀ i σ, (Q i σ).edgeSet.ncard ≤ e) (hn : 8 ≤ n) (he0 : 0 < e) {K : ℕ} (hK : 3 ≤ K)
    (hc1 : 2 * (K : ℝ) ^ (2 * k) * n ≤ 4 * e) (hc2 : log K / 1024 * n ≤ 16 * e)
    (hc3 : log K * (K : ℝ) ^ (2 * k) ≤ sz n e K k) (i : ℕ) (hi : i ≤ k) :
    ∃ a g, State Q (n / 2) i (K ^ (2 * i)) a g ∧ g ≤ 8 * K ∧ sz n e K i ≤ ((K ^ (2 * i) * a : ℕ) : ℝ) := by
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have her : (0 : ℝ) < e := by exact_mod_cast he0
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam1 : 1 ≤ log K := by
    rw [le_log_iff_exp_le (by linarith)]; have := exp_one_lt_d9; linarith
  set l := log K / 1024 with hl
  have hl0 : 0 < l := by positivity
  set ρ := l * n / (16 * e) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; exact hc2
  have hsz : ∀ i, sz n e K i = e / l * ρ ^ 2 ^ i := fun i => rfl
  have hpos : ∀ i, 0 < sz n e K i := fun i => by rw [hsz]; positivity
  have hsucc : ∀ i, e * sz n e K (i + 1) = l * sz n e K i ^ 2 := fun i => by
    rw [hsz, hsz, pow_succ 2 i, pow_mul]; field_simp
  induction i with
  | zero =>
    refine ⟨n / 8, 0, by simpa using state_zero Q, by omega, ?_⟩
    have a1 : n ≤ 16 * (n / 8) := by omega
    have a2 : (n : ℝ) ≤ 16 * ((n / 8 : ℕ) : ℝ) := by exact_mod_cast a1
    have a3 : sz n e K 0 = n / 16 := by rw [hsz, hρ, pow_zero, pow_one]; field_simp
    rw [a3, mul_zero, pow_zero, one_mul]; linarith
  | succ i ih =>
    obtain ⟨a, g, hS, hg, ha⟩ := ih (by omega)
    have hV0 : 0 < K ^ (2 * i) := by positivity
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h, mul_zero] at ha; have := hpos i; simp at ha; linarith
      · exact h
    have e1 : K ^ 2 * K ^ (2 * i) = K ^ (2 * (i + 1)) := by rw [← pow_add]; congr 1; ring
    have b0 : K ^ 2 * K ^ (2 * i) ≤ K ^ (2 * k) := by rw [e1]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have b0r : ((K ^ 2 * K ^ (2 * i) : ℕ) : ℝ) ≤ (K : ℝ) ^ (2 * k) := by exact_mod_cast b0
    have hSn := state_le hS
    have b1 : 2 * (K ^ 2 * K ^ (2 * i)) * (K ^ (2 * i) * a) ≤ 4 * e := by
      have : 2 * K ^ (2 * k) * n ≤ 4 * e := by exact_mod_cast hc1
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ b0) hSn).trans this
    -- the size does not grow
    have hdec : sz n e K k ≤ sz n e K (i + 1) := by
      rw [hsz, hsz]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1 (Nat.pow_le_pow_right (by norm_num) hi)) (by positivity)
    have hsq : sz n e K i ^ 2 ≤ ((K ^ (2 * i) * a : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (hpos i).le ha 2
    have b2 : 1024 * e * (K ^ 2 * K ^ (2 * i)) ≤ (K ^ (2 * i) * a) ^ 2 := by
      have a1 : l * (1024 * e * (K : ℝ) ^ (2 * k)) ≤ l * ((K ^ (2 * i) * a : ℕ) : ℝ) ^ 2 := by
        calc l * (1024 * e * (K : ℝ) ^ (2 * k)) = e * (log K * (K : ℝ) ^ (2 * k)) := by rw [hl]; ring
          _ ≤ e * sz n e K (i + 1) := mul_le_mul_of_nonneg_left (hc3.trans hdec) her.le
          _ = l * sz n e K i ^ 2 := hsucc i
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq hl0.le
      have a2 := le_of_mul_le_mul_left a1 hl0
      have a3 : 1024 * (e : ℝ) * ((K ^ 2 * K ^ (2 * i) : ℕ) : ℝ) ≤ ((K ^ (2 * i) * a : ℕ) : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left b0r (by positivity)).trans a2
      exact_mod_cast a3
    obtain ⟨Δ, c, a', d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := nums hK hV0 ha0 hg b1 b2
    have hS' := state_succ h1 he (by omega) hS hV0 ha0 d1 d2 d3 (Nat.mul_pos (by positivity) d4) d5 d6 d7 d8
    rw [e1] at hS' d9
    refine ⟨a', 8 * K, hS', le_rfl, ?_⟩
    have c1 : e * sz n e K (i + 1) ≤ e * ((K ^ (2 * (i + 1)) * a' : ℕ) : ℝ) := by
      rw [hsucc]
      calc l * sz n e K i ^ 2 ≤ l * ((K ^ (2 * i) * a : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hl0.le
        _ = log K * ((K ^ (2 * i) * a : ℕ) : ℝ) ^ 2 / 1024 := by rw [hl]; ring
        _ ≤ 1024 * e * ((K ^ (2 * (i + 1)) * a' : ℕ) : ℝ) / 1024 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left c1 her

lemma one_le {k n : ℕ} (hn : 2 ≤ n) {t : Fin n} {m : ℝ} (h : SelectsInRounds k n t m) : 1 ≤ m := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  by_contra hcon
  have h4 : ∀ σ i, (Q i σ).edgeSet.ncard = 0 := by
    intro σ i
    have a1 := h3 σ
    have a2 : ((Q i σ).edgeSet.ncard : ℝ) ≤ ∑ i, ((Q i σ).edgeSet.ncard : ℝ) :=
      Finset.single_le_sum (f := fun i => ((Q i σ).edgeSet.ncard : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    have a3 : ((Q i σ).edgeSet.ncard : ℝ) < 1 := by linarith
    have a4 : (Q i σ).edgeSet.ncard < 1 := by exact_mod_cast a3
    omega
  have h5 : ∀ K : SimpleGraph (Fin n), K.edgeSet.ncard = 0 → ∀ x y, ¬ K.Adj x y := by
    intro K hK x y hxy
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hK
    have : s(x, y) ∈ K.edgeSet := hxy
    rw [hK] at this; exact this
  obtain ⟨u, hu⟩ : ∃ u : Fin n, u ≠ t := by
    rcases eq_or_ne t ⟨0, by omega⟩ with h | h
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨_, h.symm⟩
  have h6 := h2 1 (Equiv.swap t u) fun i x y hxy => absurd hxy (h5 _ (h4 1 i) x y)
  have h7 : (1 : Equiv.Perm (Fin n)).symm t = t := rfl
  rw [h7, Equiv.symm_swap, Equiv.swap_apply_left] at h6
  exact hu h6.symm

/-- Powers of the logarithm are small. -/
lemma log_pow_small (q : ℕ) {w : ℝ} (hw : 0 < w) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → w * (log n) ^ q ≤ n := by
  have h1 := (isLittleO_pow_log_id_atTop (n := q)).def (show 0 < 1 / w by positivity)
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h1
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp h2
  refine ⟨n0, fun n hn => ?_⟩
  have h3 := hn0 n hn
  simp only [norm_eq_abs, id] at h3
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n), div_mul_eq_mul_div, one_mul, le_div_iff₀ hw] at h3
  have h4 := le_abs_self ((log n) ^ q)
  nlinarith

lemma ex_eq (k : ℕ) : ex k + 2 = 2 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ex, pow_succ]; omega

/-- The contradiction, once the numbers are right. -/
lemma clash {k n e K : ℕ} (hn : 8 ≤ n) (he0 : 0 < e) (hK : 3 ≤ K)
    (hc1 : 2 * (K : ℝ) ^ (2 * k) * n ≤ 4 * e) (hc2 : log K / 1024 * n ≤ 16 * e)
    (hB : (K : ℝ) ^ (4 * k + 2) ≤ e) (hE : 81 * (K : ℝ) ^ 2 ≤ e)
    (hA : 16 ^ (ex k + 2) * (e : ℝ) ^ (ex k + 1) ≤ (log K / 1024) ^ ex k * n ^ (ex k + 2))
    {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)} {t : Fin n} (ht : (t : ℕ) = n / 2)
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ)
    (h2 : ∀ σ τ, (∀ i, SameAnswers (Q i σ) σ τ) → σ.symm t = τ.symm t) :
    ∃ i σ, e < (Q i σ).edgeSet.ncard := by
  by_contra hcon
  push Not at hcon
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have her : (0 : ℝ) < e := by exact_mod_cast he0
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam1 : 1 ≤ log K := by
    rw [le_log_iff_exp_le (by linarith)]; have := exp_one_lt_d9; linarith
  have hlamK : log K ≤ K := by have := log_le_sub_one_of_pos (show (0 : ℝ) < K by linarith); linarith
  set l := log K / 1024 with hl
  have hl0 : 0 < l := by positivity
  have hs0 : 0 < sz n e K k := by unfold sz; positivity
  have hsq : (e : ℝ) ≤ sz n e K k ^ 2 := by
    have a1 : sz n e K k ^ 2 = e ^ 2 / l ^ 2 * (l * n / (16 * e)) ^ (ex k + 2) := by
      unfold sz; rw [← hl, mul_pow, ← pow_mul, ex_eq, mul_comm (2 ^ k) 2, div_pow]
    rw [a1, div_pow (l * (n : ℝ)) (16 * (e : ℝ)), div_mul_div_comm, le_div_iff₀ (by positivity)]
    calc (e : ℝ) * (l ^ 2 * (16 * e) ^ (ex k + 2)) = e ^ 2 * l ^ 2 * (16 ^ (ex k + 2) * e ^ (ex k + 1)) := by
          rw [mul_pow, pow_succ (e : ℝ) (ex k + 1)]; ring
      _ ≤ e ^ 2 * l ^ 2 * (l ^ ex k * n ^ (ex k + 2)) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = e ^ 2 * (l * n) ^ (ex k + 2) := by rw [mul_pow, pow_add l]; ring
  have hc3 : log K * (K : ℝ) ^ (2 * k) ≤ sz n e K k := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hs0.le (le_trans ?_ hsq)
    refine le_trans ?_ hB
    calc (log K * (K : ℝ) ^ (2 * k)) ^ 2 ≤ (K * (K : ℝ) ^ (2 * k)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_add]; congr 1; ring
  have hc4 : 9 * (K : ℝ) ≤ sz n e K k := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hs0.le (le_trans ?_ hsq)
    calc (9 * (K : ℝ)) ^ 2 = 81 * K ^ 2 := by ring
      _ ≤ (e : ℝ) := hE
  obtain ⟨a, g, hS, hg, ha⟩ := survive h1 hcon hn he0 hK hc1 hc2 hc3 k le_rfl
  rw [← ht] at hS
  have hgS : 1 + g ≤ K ^ (2 * k) * a := by
    have a1 : 9 * (K : ℝ) ≤ ((K ^ (2 * k) * a : ℕ) : ℝ) := hc4.trans ha
    have a2 : 9 * K ≤ K ^ (2 * k) * a := by exact_mod_cast a1
    omega
  have hlast := state_last h1 h2 hcon hS hgS
  have a1 : 2 * ((K ^ (2 * k) * a : ℕ) : ℝ) * ((K ^ (2 * k) * a : ℕ) : ℝ) ≤ e := by exact_mod_cast hlast
  have a2 : sz n e K k ^ 2 ≤ ((K ^ (2 * k) * a : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hs0.le ha 2
  nlinarith

end Rounds
