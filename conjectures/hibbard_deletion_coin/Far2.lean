import conjectures.hibbard_deletion_coin.Far

/-! A key that is far from a walker has little influence on its mean later place: the proof. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- What is known at `S`, if one more slot is counted. -/
lemma D_one_more (S : Finset (Fin n)) (u : Fin n) (A : Fin n → Finset (Fin M)) :
    D S A ≤ D (insert u S) A + 1 := by
  by_cases h : u ∈ S
  · rw [insert_eq_of_mem h]; linarith
  · rw [D_insert _ h]; linarith [cj_le_one A u]

/-- The refreshed slots make the exponential smaller. -/
lemma sum_exp_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (S : Finset (Fin n))
    (A : Fin n → Finset (Fin M)) :
    ∑ j ∈ Sᶜ, Real.exp (θ * (D S A - cj A j)) ≤
      Real.exp (θ * D S A) * ((Sᶜ).card - θ * D S A / 2) := by
  have hE := Real.exp_pos (θ * D S A)
  have h3 : ∑ j ∈ Sᶜ, Real.exp (θ * (D S A - cj A j)) ≤
      ∑ j ∈ Sᶜ, Real.exp (θ * D S A) * (1 - θ * cj A j / 2) := by
    refine sum_le_sum fun j _ => ?_
    have h4 := cj_nonneg A j
    have h5 := cj_le_one A j
    have h6 := exp_neg_le (mul_nonneg h0 h4) (by nlinarith)
    have h7 : θ * (D S A - cj A j) = θ * D S A + -(θ * cj A j) := by ring
    rw [h7, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h6 hE.le
  refine h3.trans (le_of_eq ?_)
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum, mul_one]
  rfl

/-- The mean later place is near, when the slot `u` has any keys. -/
lemma Nx_near_u (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {x : ℤ}
    {u : Fin n} {Y : Finset (Fin M)} (hA : ∀ i, i ≠ u → (A i).Nonempty)
    (hY : Y.Nonempty)
    (hx : A (slot n x) = {lev n M x}) (hu : slot n x ≠ u) :
    |Nx o r (update A u Y) x - x / M| ≤ 2000000 * (2 + D {slot n x, u} A) := by
  have h1 : Ok (update A u Y) (wk x) := by
    refine ok_wk.2 ⟨fun i => ?_, by rw [update_of_ne hu]; exact hx⟩
    by_cases hi : i = u
    · subst hi; simpa using hY
    · rw [update_of_ne hi]; exact hA i hi
  refine (Nx_wk hn hnM o r h1).trans ?_
  have h2 := D_one_more {slot n x} u (update A u Y)
  rw [D_update_mem A Y (mem_insert_self _ _), pair_comm] at h2
  rw [DD_wk]
  linarith

lemma ok_u {A : Fin n → Finset (Fin M)} {x : ℤ} {u : Fin n} {Y : Finset (Fin M)}
    (hA : ∀ i, i ≠ u → (A i).Nonempty) (hY : Y.Nonempty) (hx : A (slot n x) = {lev n M x})
    (hu : slot n x ≠ u) : Ok (update A u Y) (wk x) := by
  refine ok_wk.2 ⟨fun i => ?_, by rw [update_of_ne hu]; exact hx⟩
  by_cases hi : i = u
  · subst hi; simpa using hY
  · rw [update_of_ne hi]; exact hA i hi

set_option maxHeartbeats 1000000 in
/-- The hops of a walker, with two sets of far keys in the slot `u`. -/
lemma infl_hop (hn : 16 ≤ n) (hnM : n ≤ M) {θ K B B' C3 cθ L : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    (hsq : ∀ {d : ℝ}, 0 ≤ d → (1 + d) ^ 2 ≤ cθ * Real.exp (θ * d)) (hcθ : 0 ≤ cθ) (hK0 : 0 < K)
    (hB0 : 0 < B) (hB'0 : 0 < B') (hC3 : (8 * K + 4 * 10 ^ 7) * cθ ≤ C3) (hL0 : 0 < L)
    {u : Fin n} {Y Y' : Finset (Fin M)} (hY : Y.Nonempty) (hY' : Y'.Nonempty) {x0 : ℤ}
    (hfY : FarS L x0 u Y) (hfY' : FarS L x0 u Y') (r : ℕ) (o : Way)
    (ih : ∀ (x : ℤ) (A : Fin n → Finset (Fin M)), (∀ i, i ≠ u → (A i).Nonempty) →
      A (slot n x) = {lev n M x} → slot n x ≠ u →
        Nx o r (update A u Y) x - Nx o r (update A u Y') x ≤
          K / L * ((((x : ℝ) - x0) / M) ^ 2 + B * Real.exp (θ * D {slot n x, u} A) + B'))
    {x : ℤ} {A : Fin n → Finset (Fin M)} (hA : ∀ i, i ≠ u → (A i).Nonempty)
    (hx : A (slot n x) = {lev n M x}) (hu : slot n x ≠ u)
    (hd : |((x : ℝ) - x0) / M| < L / 2) (b : Bool) :
    hopE x b (update A u Y) (fun A1 z => Nx o r (update A1 (slot n x) univ)
        (x + sg b * z)) ≤ hopE x b (update A u Y') (fun A1 z =>
        Nx o r (update A1 (slot n x) univ) (x + sg b * z)) +
      (1 / L * (2 * K * (((x : ℝ) - x0) / M) ^ 2 + K * B' + (K * B + C3) *
        (2 * Real.exp (θ * D {slot n x, u} A))) +
        1 / L * (C3 * (2 * Real.exp (θ * D {slot n x, u} A)))) := by
  have hM := M_pos' (M := M)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hC30 : 0 ≤ C3 := le_trans (by positivity) hC3
  have hok := fun (Y : Finset (Fin M)) (hY : Y.Nonempty) => ok_u hA hY hx hu
  set ξ := ((x : ℝ) - x0) / M with hξ
  set S : Finset (Fin n) := {slot n x, u} with hS
  set d := D S A with hdd
  set e := Real.exp (θ * d) with he
  set F : (Fin n → Finset (Fin M)) → ℕ → ℝ := fun A1 z =>
    Nx o r (update A1 (slot n x) univ) (x + sg b * z) with hF
  set dd : (Fin n → Finset (Fin M)) → ℕ → ℝ := fun A1 z =>
    D (insert (slot n (x + sg b * z)) S) A1 with hdd'
  have hdd0 : ∀ A1 z, 0 ≤ dd A1 z := fun _ _ => D_nonneg _ _
  set F1 : (Fin n → Finset (Fin M)) → ℕ → ℝ := fun A1 z =>
    open Classical in if Leaf x b (update A u Y) A1 z then F A1 z else x / M with hF1
  set F2 : (Fin n → Finset (Fin M)) → ℕ → ℝ := fun A1 z =>
    open Classical in if Leaf x b (update A u Y') A1 z then F A1 z else x / M with hF2
  set G1 : (Fin n → Finset (Fin M)) → ℕ → ℝ := fun A1 z =>
    1 / L * ((2 * K * ξ ^ 2 + K * B') + (K * B + C3) * Real.exp (θ * dd A1 z)) with hG1
  set G2 : (Fin n → Finset (Fin M)) → ℕ → ℝ := fun A1 z =>
    1 / L * (C3 * Real.exp (θ * dd A1 z)) with hG2
  have hG1' : ∀ A1 z, 0 ≤ G1 A1 z := fun A1 z => by
    have := Real.exp_pos (θ * dd A1 z)
    rw [hG1]; positivity
  have hG2' : ∀ A1 z, 0 ≤ G2 A1 z := fun A1 z => by
    have := Real.exp_pos (θ * dd A1 z)
    rw [hG2]; positivity
  have e1 : hopE x b (update A u Y) F = hopE x b (update A u Y) F1 :=
    hopE_congr (by omega) (hok Y hY).ne ((hok Y hY).occ ()) fun A1 z hl => by
      have hl' : Leaf x b (update A u Y) A1 z := hl
      rw [hF1]; simp only [ite_eq_left hl']
  have e2 : hopE x b (update A u Y') F = hopE x b (update A u Y') F2 :=
    hopE_congr (by omega) (hok Y' hY').ne ((hok Y' hY').occ ()) fun A1 z hl => by
      have hl' : Leaf x b (update A u Y') A1 z := hl
      rw [hF2]; simp only [ite_eq_left hl']
  -- the length of a hop
  have hlen : ∀ (Y : Finset (Fin M)) A1 (z : ℕ), Leaf x b (update A u Y) A1 z →
      (z : ℝ) / M ≤ 1 + 2 * dd A1 z := by
    intro Y A1 z hl
    refine hl.dist_le hnM ?_
    have c1 := card_insert_le (slot n (x + sg b * z)) S
    have c2 : S.card ≤ 2 := by rw [hS]; exact card_le_two
    omega
  -- a long hop
  have hlong : ∀ (Y : Finset (Fin M)), Y.Nonempty → ∀ A1 (z : ℕ),
      Leaf x b (update A u Y) A1 z → L * M / 2 ≤ z →
      |F A1 z - x / M| ≤ 1 / L * (C3 * Real.exp (θ * dd A1 z)) := by
    intro Y hY A1 z hl hz
    have c1 := hlen Y A1 z hl
    have c0 := hdd0 A1 z
    have c2 := Nx_wk hn hnM o r (A := update A1 (slot n x) univ) (x := x + sg b * z)
      (ok_wk.2 ⟨fun i => by
        by_cases hi : i = slot n x
        · subst hi; simp
        · rw [update_of_ne hi]; exact hl.ne i, by rw [update_of_ne hl.own]; exact hl.land⟩)
    have c3 : DD (update A1 (slot n x) univ) (wk (x + sg b * z)) ≤ dd A1 z + 1 := by
      rw [DD_wk]
      refine (D_univ_le (S := {slot n x, slot n (x + sg b * z)}) A1 (fun i hi hij => by
        rw [mem_insert, mem_singleton] at hi
        rw [mem_singleton]
        exact hi.resolve_left hij)).trans ?_
      refine (D_one_more _ u A1).trans (le_of_eq ?_)
      rw [hdd', hS]
      congr 2
      ext i; simp only [mem_insert, mem_singleton]; tauto
    have c4 : (((x + sg b * z : ℤ) : ℝ)) / M = x / M + sg b * (z / M) := by
      push_cast; ring
    rw [c4] at c2
    have c5 : |(sg b : ℝ) * (z / M)| = z / M := by
      rw [abs_mul, abs_sg, one_mul, abs_of_nonneg (by positivity)]
    have c6 : |F A1 z - x / M| ≤ 10 ^ 7 * (1 + dd A1 z) := by
      have c7 := abs_le.1 c5.le
      rw [abs_le] at c2 ⊢
      change _ ≤ Nx o r (update A1 (slot n x) univ) (x + sg b * z) - x / M ∧ _
      constructor <;> linarith [c2.1, c2.2]
    have c8 : L / 2 ≤ 1 + 2 * dd A1 z := by
      refine le_trans ?_ c1
      rw [le_div_iff₀ hM]; linarith
    have c9 : 1 ≤ 1 / L * (4 * (1 + dd A1 z)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hL0]; linarith
    have c10 : 10 ^ 7 * (1 + dd A1 z) * 1 ≤
        10 ^ 7 * (1 + dd A1 z) * (1 / L * (4 * (1 + dd A1 z))) :=
      mul_le_mul_of_nonneg_left c9 (by positivity)
    have c11 := hsq c0
    have c12 : 4 * 10 ^ 7 * (1 + dd A1 z) ^ 2 ≤ C3 * Real.exp (θ * dd A1 z) := by
      calc 4 * 10 ^ 7 * (1 + dd A1 z) ^ 2 ≤ 4 * 10 ^ 7 * (cθ * Real.exp (θ * dd A1 z)) := by
            gcongr
        _ ≤ ((8 * K + 4 * 10 ^ 7) * cθ) * Real.exp (θ * dd A1 z) := by
            rw [← mul_assoc]; gcongr; linarith
        _ ≤ _ := by gcongr
    calc |F A1 z - x / M| ≤ 10 ^ 7 * (1 + dd A1 z) * (1 / L * (4 * (1 + dd A1 z))) := by
          linarith
      _ = 1 / L * (4 * 10 ^ 7 * (1 + dd A1 z) ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hz0 : ∀ w : ℕ, min ⌈L * M / 2⌉₊ (n * M) ≤ w → w < n * M → L * M / 2 ≤ w := by
    intro w hw hw2
    have : ⌈L * M / 2⌉₊ ≤ w := by omega
    exact Nat.ceil_le.1 this
  have hz1 : ∀ w : ℕ, w < min ⌈L * M / 2⌉₊ (n * M) → (w : ℝ) < L * M / 2 := by
    intro w hw
    exact Nat.lt_ceil.1 (by omega)
  have hsee : ∀ w : ℕ, w < min ⌈L * M / 2⌉₊ (n * M) → slot n (x + sg b * w) = u →
      lev n M (x + sg b * w) ∉ Y ∧ lev n M (x + sg b * w) ∉ Y' := by
    intro w hw hs
    have c1 := hz1 w hw
    have c2 : |((x + sg b * w : ℤ) : ℝ) - x0| < L * M := by
      have e : ((x + sg b * w : ℤ) : ℝ) - x0 = ξ * M + sg b * w := by
        rw [hξ]; push_cast; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_sg, one_mul, abs_of_pos hM,
        abs_of_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
      have := mul_lt_mul_of_pos_right hd hM
      linarith
    exact ⟨fun h => absurd (hfY _ hs h) (not_le.2 c2),
      fun h => absurd (hfY' _ hs h) (not_le.2 c2)⟩
  have h2 : ∀ A1 w, w < min ⌈L * M / 2⌉₊ (n * M) → slot n (x + sg b * w) ≠ u →
      F1 (update A1 u Y) w ≤ F2 (update A1 u Y') w + G1 (update A1 u Y) w := by
    intro A1 w hw hsu
    by_cases hl : Leaf x b (update A u Y) (update A1 u Y) w
    · have hl' := hl.swap hY' hsu fun y hy1 hy2 hys => (hsee y (by omega) hys).2
      rw [hF1, hF2]
      simp only [ite_eq_left hl, ite_eq_left hl', hF]
      rw [update_comm hu.symm, update_comm hu.symm]
      have c1 := ih (x + sg b * w) (update A1 (slot n x) univ) (fun i hi' => by
          by_cases hi : i = slot n x
          · subst hi; simp
          · rw [update_of_ne hi]
            have := hl.ne i
            rwa [update_of_ne hi'] at this)
        (by
          rw [update_of_ne hl.own]
          have := hl.land
          rwa [update_of_ne hsu] at this) hsu
      have c2 : D {slot n (x + sg b * w), u} (update A1 (slot n x) univ) ≤ dd (update A1 u Y) w := by
        rw [hdd']
        simp only
        rw [D_update_mem A1 Y (by rw [hS]; simp)]
        refine D_univ_le A1 fun i hi hij => ?_
        rw [hS] at hi
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      have c3 := hlen Y _ w hl
      have c0 := hdd0 (update A1 u Y) w
      set t := dd (update A1 u Y) w with ht
      have c4 : (((x + sg b * w : ℤ) : ℝ) - x0) / M = ξ + sg b * (w / M) := by
        rw [hξ]; push_cast; ring
      have c5 : ((sg b : ℝ) * (w / M)) ^ 2 = (w / M : ℝ) ^ 2 := by
        rw [mul_pow, ← sq_abs (sg b : ℝ), abs_sg]; ring
      have c6 : (ξ + sg b * (w / M)) ^ 2 ≤ 2 * ξ ^ 2 + 8 * (1 + t) ^ 2 := by
        have c7 : (w / M : ℝ) ^ 2 ≤ (1 + 2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) c3 2
        nlinarith [sq_nonneg (ξ - sg b * (w / M))]
      have c8 := hsq c0
      have c9 : Real.exp (θ * D {slot n (x + sg b * w), u} (update A1 (slot n x) univ)) ≤
          Real.exp (θ * t) := by gcongr
      rw [c4] at c1
      have c10 : K * (8 * (1 + t) ^ 2) ≤ C3 * Real.exp (θ * t) := by
        calc K * (8 * (1 + t) ^ 2) ≤ K * (8 * (cθ * Real.exp (θ * t))) := by gcongr
          _ ≤ ((8 * K + 4 * 10 ^ 7) * cθ) * Real.exp (θ * t) := by
              have : 0 ≤ cθ * Real.exp (θ * t) := by positivity
              nlinarith
          _ ≤ _ := by gcongr
      have c11 : K / L * ((ξ + sg b * (w / M)) ^ 2 + B * Real.exp (θ * D {slot n (x + sg b * w), u}
          (update A1 (slot n x) univ)) + B') ≤ G1 (update A1 u Y) w := by
        have : K / L * ((ξ + sg b * (w / M)) ^ 2 + B * Real.exp (θ * D {slot n (x + sg b * w), u}
          (update A1 (slot n x) univ)) + B') = 1 / L * (K * (ξ + sg b * (w / M)) ^ 2 +
          K * B * Real.exp (θ * D {slot n (x + sg b * w), u} (update A1 (slot n x) univ)) +
          K * B') := by ring
        rw [this, hG1]
        have c12 := mul_le_mul_of_nonneg_left c6 hK0.le
        have c13 := mul_le_mul_of_nonneg_left c9 (by positivity : 0 ≤ K * B)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← ht]
        linarith
      linarith
    · have hl' : ¬ Leaf x b (update A u Y') (update A1 u Y') w := fun hh => hl
        (hh.swap hY hsu fun y hy1 hy2 hys => (hsee y (by omega) hys).1)
      rw [hF1, hF2]
      simp only [ite_eq_right hl, ite_eq_right hl']
      have := hG1' (update A1 u Y) w
      linarith
  have h3 : ∀ A1 w, min ⌈L * M / 2⌉₊ (n * M) ≤ w → F1 A1 w ≤ x / M + G1 A1 w := by
    intro A1 w hw
    by_cases hl : Leaf x b (update A u Y) A1 w
    · have c1 := (abs_le.1 (hlong Y hY A1 w hl (hz0 w hw hl.lt))).2
      rw [hF1]
      simp only [ite_eq_left hl]
      have c2 : 1 / L * (C3 * Real.exp (θ * dd A1 w)) ≤ G1 A1 w := by
        rw [hG1]
        have := Real.exp_pos (θ * dd A1 w)
        have h5 : 0 ≤ 2 * K * ξ ^ 2 + K * B' + K * B * Real.exp (θ * dd A1 w) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      linarith
    · rw [hF1]
      simp only [ite_eq_right hl]
      have := hG1' A1 w
      linarith
  have h3' : ∀ A1 w, min ⌈L * M / 2⌉₊ (n * M) ≤ w → x / M ≤ F2 A1 w + G2 A1 w := by
    intro A1 w hw
    by_cases hl : Leaf x b (update A u Y') A1 w
    · have c1 := (abs_le.1 (hlong Y' hY' A1 w hl (hz0 w hw hl.lt))).1
      rw [hF2]
      simp only [ite_eq_left hl]
      change -(G2 A1 w) ≤ _ at c1
      linarith
    · rw [hF2]
      simp only [ite_eq_right hl]
      have := hG2' A1 w
      linarith
  have main := srch_pair (F1 := F1) (F2 := F2) (G1 := G1) (G2 := G2) x (sg b) u Y Y'
    (min ⌈L * M / 2⌉₊ (n * M)) (x / M) hsee h2 h3 h3' hG2' (n * M) 1 A (by omega)
  rw [e1, e2]
  refine main.trans ?_
  have g1 : srch x (sg b) (n * M) 1 (update A u Y) G1 ≤
      1 / L * (2 * K * ξ ^ 2 + K * B' + (K * B + C3) * (2 * e)) := by
    have c1 := hopE_exp h0.le h1 x b S (update A u Y)
    rw [D_update_mem A Y (by rw [hS]; simp)] at c1
    have c2 : srch x (sg b) (n * M) 1 (update A u Y) G1 =
        1 / L * ((2 * K * ξ ^ 2 + K * B') + (K * B + C3) *
          hopE x b (update A u Y) fun A1 z => Real.exp (θ * dd A1 z)) := by
      have k1 := hopE_mul x b (update A u Y) (1 / L) fun A1 z =>
        (fun _ _ => 2 * K * ξ ^ 2 + K * B') A1 z +
          (fun A1 z => (K * B + C3) * Real.exp (θ * dd A1 z)) A1 z
      rw [hopE_add, hopE_const, hopE_mul _ _ _ (K * B + C3)] at k1
      exact k1
    rw [c2]
    have : 0 ≤ K * B + C3 := by positivity
    gcongr
  have g2 : srch x (sg b) (n * M) 1 (update A u Y') G2 ≤ 1 / L * (C3 * (2 * e)) := by
    have c1 := hopE_exp h0.le h1 x b S (update A u Y')
    rw [D_update_mem A Y' (by rw [hS]; simp)] at c1
    have c2 : srch x (sg b) (n * M) 1 (update A u Y') G2 =
        1 / L * (C3 * hopE x b (update A u Y') fun A1 z => Real.exp (θ * dd A1 z)) := by
      rw [← hopE_mul, ← hopE_mul]; rfl
    rw [c2]
    gcongr
  exact add_le_add le_rfl (add_le_add g1 g2)

end

end Coin
