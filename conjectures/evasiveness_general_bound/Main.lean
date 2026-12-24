import conjectures.evasiveness_general_bound.PrimeBase
import conjectures.evasiveness_general_bound.PrimeChoice

/-!
`main_of_case3 : Case3Bound → Claim`: decreasing properties by complements, then the chain of
Kahn, Saks and Sturtevant from `n` down to a prime `Q ∈ ((1 - δ) n, n]`, with the prime base case
at `Q` and the case-3 bound `6p² - 2p` at every size `K = 4p + 1 + r` in between, for a prime
`p ≡ 11 (mod 12)` in `((1 - δ)(K - 3)/4, (K - 3)/4]`.
-/

namespace Evasive

open SimpleGraph

/-- Case 3 at any vertex `c`, on a size given as `K = 4p + 1 + r`. -/
theorem case3_at (h3 : Case3Bound) (hO : OliverAb) {K p r : ℕ} (hK : K = 4 * p + 1 + r)
    (hp : p.Prime) (hp12 : p % 12 = 11) (hr : 2 ≤ r) (hrp : r + 3 ≤ p)
    (P : SimpleGraph (Fin K) → Prop) (hP : IsGood P) (c : Fin K)
    (hs : P (starGraph c)) (hc : ¬ P (coStarGraph c)) (t : DTree (Pair K)) (ht : Computes t P) :
    6 * p ^ 2 - 2 * p ≤ t.depth := by
  subst hK
  have hs0 : P (starGraph ⟨0, by omega⟩) := by
    have := (hP.2.1 (starGraph c) (Equiv.swap c ⟨0, by omega⟩)).2 hs
    rwa [map_starGraph, Equiv.swap_apply_left] at this
  have hc0 : ¬ P (coStarGraph ⟨0, by omega⟩) := by
    intro h
    apply hc
    have := (hP.2.1 (coStarGraph c) (Equiv.swap c ⟨0, by omega⟩)).1
    rw [map_coStarGraph, Equiv.swap_apply_left] at this
    exact this h
  exact h3 hO p r hp hp12 hr hrp P hP.1 hP.2.1 hs0 hc0 t ht

theorem good_compl {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    (hdec : ∀ G H : SimpleGraph (Fin n), G ≤ H → P H → P G)
    (hinv : ∀ (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n), P (G.map σ.toEmbedding) ↔ P G)
    (hex : ∃ G, P G) (hnex : ∃ G, ¬ P G) : IsGood (fun G => P Gᶜ) := by
  refine ⟨fun G H hGH h => hdec _ _ (compl_le_compl hGH) h, fun G σ => ?_, ?_, ?_⟩
  · show P (G.map σ.toEmbedding)ᶜ ↔ P Gᶜ
    rw [← map_compl_perm]
    exact hinv _ _
  · obtain ⟨G, hG⟩ := hex
    exact ⟨Gᶜ, by simpa using hG⟩
  · obtain ⟨G, hG⟩ := hnex
    exact ⟨Gᶜ, by simpa using hG⟩

theorem computes_flip {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (t : DTree (Pair n))
    (ht : ∀ x : Pair n → Bool, t.eval x = true ↔ P (graphOf x)) :
    Computes t.flip (fun G => P Gᶜ) := by
  intro x
  rw [DTree.eval_flip, ht, graphOf_not]

/-- The arithmetic of the base case: `Q(Q - 1)/2 ≥ (3/8) n²` for `Q > (63/64) n`, `n ≥ 100`. -/
theorem base_arith {m q e : ℝ} (hm : 100 ≤ m) (hq : 63 / 64 * m < q) (he : 0 < e) :
    (3 / 8 - e) * m ^ 2 ≤ q * (q - 1) / 2 := by
  have ha : 1 ≤ 63 / 64 * m := by linarith
  have h1 : (63 / 64 * m) * (63 / 64 * m - 1) ≤ q * (q - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (by linarith : (0 : ℝ) ≤ q + 63 / 64 * m - 1)]
  nlinarith [sq_nonneg m, mul_pos he (by positivity : (0 : ℝ) < m ^ 2)]

/-- The arithmetic of case 3: `6p² - 2p ≥ (3/8 - e) n²`. -/
theorem case3_arith {m p δ e : ℝ} (hm : 100 ≤ m) (hem : 4 ≤ e * m) (he : 0 < e)
    (hδ : δ = e / 8) (hδ1 : δ ≤ 1 / 64) (hp : ((1 - 2 * δ) * m - 3) / 4 < p) (hpm : p ≤ m / 4) :
    (3 / 8 - e) * m ^ 2 ≤ 6 * p ^ 2 - 2 * p := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hb0 : 0 ≤ ((1 - 2 * δ) * m - 3) / 4 := by nlinarith
  have hsq : (((1 - 2 * δ) * m - 3) / 4) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hb0 hp.le 2
  have h1 : 6 * (((1 - 2 * δ) * m - 3) / 4) ^ 2 ≥ 3 / 8 * (1 - 4 * δ) * m ^ 2 - 9 / 4 * m := by
    nlinarith [sq_nonneg (δ * m), mul_pos hδ0 (by linarith : (0 : ℝ) < m)]
  have h2 : 13 / 4 * m ≤ 13 / 16 * e * m ^ 2 := by nlinarith
  rw [hδ] at h1
  nlinarith

/-- **`Case3Bound → Claim`.** -/
theorem main_of_case3 (h3 : Case3Bound) : Claim := by
  intro ε hε
  have hO : OliverAb := oliverAb
  set e : ℝ := min ε (1 / 8) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 8 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set δ : ℝ := e / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 64 := by rw [hδ]; linarith
  obtain ⟨x₀, hx₀⟩ := exists_prime_11_mod_12 hδ0 (by linarith)
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp (Nat.eventually_exists_prime_mem_Ioc_sub hδ0)
  refine ⟨⌈|y₀| + 8 * |x₀| + 4 / e + 100⌉₊, fun n hn P hmono hinv hex hnex d hd => ?_⟩
  obtain ⟨t, ht, htd⟩ := (decidedIn_iff _ _).mp hd
  refine le_trans ?_ (Nat.cast_le.mpr htd)
  have hn' : |y₀| + 8 * |x₀| + 4 / e + 100 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hy0 : y₀ ≤ (n : ℝ) := by linarith [le_abs_self y₀, abs_nonneg x₀, div_pos (by norm_num : (0:ℝ) < 4) he0]
  have hx0 : 8 * |x₀| + 100 ≤ (n : ℝ) := by
    linarith [abs_nonneg y₀, div_pos (by norm_num : (0:ℝ) < 4) he0]
  have hm100 : (100 : ℝ) ≤ n := by linarith [abs_nonneg x₀]
  have hem : 4 ≤ e * n := by
    have : 4 / e ≤ (n : ℝ) := by linarith [abs_nonneg y₀, abs_nonneg x₀]
    rwa [div_le_iff₀ he0, mul_comm] at this
  suffices key : ∀ P : SimpleGraph (Fin n) → Prop, IsGood P → ∀ t : DTree (Pair n),
      Computes t P → (3 / 8 - e) * (n : ℝ) ^ 2 ≤ t.depth by
    have hle : (3 / 8 - ε) * (n : ℝ) ^ 2 ≤ (3 / 8 - e) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rcases hmono with hinc | hdec
    · exact hle.trans (key P ⟨hinc, hinv, hex, hnex⟩ t ht)
    · have := key (fun G => P Gᶜ) (good_compl P hdec hinv hex hnex) t.flip
        (computes_flip P t ht)
      rw [DTree.depth_flip] at this
      exact hle.trans this
  intro P hP t ht
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := hy₀ n hy0
  have hQn : Q ≤ n := by exact_mod_cast hQ2
  have hQ63 : 63 / 64 * (n : ℝ) < Q := by nlinarith
  set L := ⌈(3 / 8 - e) * (n : ℝ) ^ 2⌉₊ with hL
  suffices hmain : L ≤ t.depth from le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hmain)
  refine chain L Q n ?_ ?_ n hQn le_rfl P hP t ht
  · intro P' hP' t' ht'
    refine le_trans (Nat.ceil_le.mpr ?_) (prime_base hO hQ P' hP' t' ht')
    rw [Nat.cast_choose_two]
    exact base_arith hm100 hQ63 he0
  · intro k hQk hkn P' hP' hs hc t' ht'
    have hK : (Q : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hQk
    have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have hx : x₀ ≤ ((k : ℝ) + 1 - 3) / 4 := by
      nlinarith [le_abs_self x₀]
    obtain ⟨p, hp, hp12, hpl, hpu⟩ := hx₀ _ hx
    have h4p : 4 * p + 3 ≤ k + 1 := by
      have : (4 * p + 3 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hKr : k + 1 = 4 * p + 1 + (k + 1 - 1 - 4 * p) := by omega
    have hr : 2 ≤ k + 1 - 1 - 4 * p := by omega
    have hrp : (k + 1 - 1 - 4 * p) + 3 ≤ p := by
      have hcast : ((k + 1 - 1 - 4 * p : ℕ) : ℝ) = (k : ℝ) - 4 * p := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hδK : δ * ((k : ℝ) + 1 - 3) ≤ ((k : ℝ) + 1 - 3) / 64 := by nlinarith
      have : ((k + 1 - 1 - 4 * p : ℕ) : ℝ) + 3 < p := by
        rw [hcast]
        nlinarith
      exact_mod_cast this.le
    have hcase := case3_at h3 hO hKr hp hp12 hr hrp P' hP' (Fin.last k) hs hc t' ht'
    refine le_trans (Nat.ceil_le.mpr ?_) hcase
    rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    push_cast
    apply case3_arith hm100 hem he0 hδ hδ1
    · -- p > (1 - δ)(K - 3)/4 ≥ ((1 - 2δ) n - 3)/4
      have h1 : (1 - δ) * (((k : ℝ) + 1 - 3) / 4) ≥ (1 - δ) * (((1 - δ) * n - 3) / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
      nlinarith
    · linarith

end Evasive
