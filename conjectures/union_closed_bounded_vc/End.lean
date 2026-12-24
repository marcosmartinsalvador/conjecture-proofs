import conjectures.union_closed_bounded_vc.Family
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From the bound on the loss to an element in more than half of the members. -/

namespace UCL
open Finset Real

variable {α : Type} [DecidableEq α]

/-- total weight of the elements that are not in `x` -/
noncomputable def phi (a : ℕ → ℝ) (l : ℕ → α) (n : ℕ) (x : Finset α) : ℝ :=
  ∑ i ∈ range n, a i * (if l i ∈ x then 0 else 1)

lemma sum_out (A : Finset (Finset α)) (e : α) :
    ∑ x ∈ A, (if e ∈ x then (0 : ℝ) else 1) = A.card - (A.filter (fun x => e ∈ x)).card := by
  have h := card_filter_add_card_filter_not (s := A) (fun x => e ∈ x)
  have h' : ((A.filter (fun x => e ∈ x)).card : ℝ) + (A.filter (fun x => ¬ e ∈ x)).card = A.card := by
    exact_mod_cast h
  have : ∑ x ∈ A, (if e ∈ x then (0 : ℝ) else 1) = (A.filter (fun x => ¬ e ∈ x)).card := by
    rw [card_filter]; push_cast
    exact sum_congr rfl fun x _ => by split_ifs <;> simp_all
  rw [this]; linarith

lemma sum_phi (a : ℕ → ℝ) (l : ℕ → α) (n : ℕ) (A : Finset (Finset α)) :
    ∑ x ∈ A, phi a l n x =
      ∑ i ∈ range n, a i * (A.card - (A.filter (fun x => l i ∈ x)).card) := by
  unfold phi
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, sum_out]

lemma sum_phi_union (a : ℕ → ℝ) (l : ℕ → α) (n : ℕ) (A : Finset (Finset α)) :
    ∑ x ∈ A, ∑ y ∈ A, phi a l n (x ∪ y) =
      ∑ i ∈ range n, a i * ((A.card - (A.filter (fun x => l i ∈ x)).card : ℝ) *
        (A.card - (A.filter (fun x => l i ∈ x)).card)) := by
  unfold phi
  have h1 : ∀ x ∈ A, ∑ y ∈ A, ∑ i ∈ range n, a i * (if l i ∈ x ∪ y then (0 : ℝ) else 1) =
      ∑ i ∈ range n, a i * ((if l i ∈ x then (0 : ℝ) else 1) *
        ∑ y ∈ A, (if l i ∈ y then (0 : ℝ) else 1)) := by
    intro x _
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : l i ∈ x <;> by_cases h2 : l i ∈ y <;> simp [h1, h2]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← sum_mul, sum_out]

/-- the threshold for `ln N` -/
noncomputable def thr (K : ℝ) : ℝ := 32 * (4 * K) + 8 * (4 * K) * exp (4 * (4 * K + 1)) + 5

theorem main {F : Finset (Finset α)} {l : ℕ → α} {n : ℕ} {K : ℝ}
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hcov : ∀ A ∈ F, A ⊆ pre l n) (hF : F.Nonempty)
    (hloss : ∀ A ⊆ F, A.Nonempty → ∑ i ∈ range n, (c A (X l) i) ^ 2 ≤ K)
    (hN : thr K < log F.card) :
    ∃ x : α, F.card < 2 * (F.filter (fun A => x ∈ A)).card := by
  by_contra hcon
  push Not at hcon
  have hK0 : 0 ≤ K := le_trans (sum_nonneg fun i _ => sq_nonneg _) (hloss F Subset.rfl hF)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * K := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = F.card := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast hF.card_pos
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = log N := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = exp (4 * (C + 1)) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; exact exp_pos _
  have hCG : 0 ≤ C * G := by positivity
  have hL1 : 32 * C + 8 * C * G + 5 < L := by
    rw [hL, hNdef, hG, hC]; exact hN
  clear hN
  have hL0 : 0 < L := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ i, m i = (F.filter (fun A => l i ∈ A)).card := ⟨_, fun _ => rfl⟩
  have hm2 : ∀ i, 2 * m i ≤ N := fun i => by
    have := hcon (l i)
    rw [hm, hNdef]; exact_mod_cast this
  have hm0 : ∀ i, 0 ≤ m i := fun i => by rw [hm]; exact Nat.cast_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i, a i = h F l i / N := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ i, 0 ≤ a i := fun i => by rw [ha]; exact div_nonneg (h_nonneg i) hN0.le
  have hha : ∀ i, h F l i = N * a i := fun i => by rw [ha]; field_simp
  have hsum : ∑ i ∈ range n, a i = L := by
    simp only [ha]; rw [← sum_div, sum_h hcov, ← hNdef, ← hL]; field_simp
  -- the sum of the losses
  have hcc : ∀ A ⊆ F, A.Nonempty → ∑ i ∈ range n, c A (X l) i * c F (X l) i ≤ K := by
    intro A hA hAn
    have h1 := hloss A hA hAn
    have h2 := hloss F Subset.rfl hF
    calc _ ≤ ∑ i ∈ range n, ((c A (X l) i) ^ 2 + (c F (X l) i) ^ 2) / 2 :=
          sum_le_sum fun i _ => by nlinarith [sq_nonneg (c A (X l) i - c F (X l) i)]
      _ ≤ K := by rw [← sum_div, sum_add_distrib]; linarith
  -- `A = B = F`
  have hFF : ∀ t : Finset α → ℝ, (∀ z ∈ F, 0 < t z) → ∑ z ∈ F, (t z)⁻¹ ≤ 1 →
      N * N * (2 * ∑ i ∈ range n, a i * (1 - m i / N) - C) ≤ ∑ x ∈ F, ∑ y ∈ F, log (t (x ∪ y)) := by
    intro t ht ht1
    have himg : (F ×ˢ F).image (fun w => w.1 ∪ w.2) ⊆ F := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      obtain ⟨h1, h2⟩ := mem_product.1 hw
      exact hU _ h1 _ h2
    have key := pairs_ineq hF hF hcov hcov t (fun x hx y hy => ht _ (hU x hx y hy))
      (le_trans (sum_le_sum_of_subset_of_nonneg himg fun z hz _ => (inv_pos.2 (ht z hz)).le) ht1)
    simp only [← hm, ← hNdef] at key
    refine le_trans ?_ key
    rw [sum_sub_distrib, ← mul_sum]
    have h1 := hcc F Subset.rfl hF
    have h2 : ∑ i ∈ range n, ((N - m i) * h F l i + (N - m i) * h F l i) =
        N * N * (2 * ∑ i ∈ range n, a i * (1 - m i / N)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hha]; field_simp; ring
    have h3 : 4 * (N * N) * ∑ i ∈ range n, c F (X l) i * c F (X l) i ≤ N * N * C := by
      calc _ ≤ 4 * (N * N) * K := by gcongr
        _ = _ := by rw [hC]; ring
    have h4 : N * N * (2 * ∑ i ∈ range n, a i * (1 - m i / N) - C) =
        N * N * (2 * ∑ i ∈ range n, a i * (1 - m i / N)) - N * N * C := by ring
    rw [h4, ← h2]
    linarith
  have hq : ∀ i, 1 / 2 ≤ 1 - m i / N := fun i => by
    have : m i / N ≤ 1 / 2 := by rw [div_le_iff₀ hN0]; linarith [hm2 i]
    linarith
  have hq1 : ∀ i, 1 - m i / N ≤ 1 := fun i => by
    have : 0 ≤ m i / N := div_nonneg (hm0 i) hN0.le
    linarith
  have hhalf : L / 2 ≤ ∑ i ∈ range n, a i * (1 - m i / N) := by
    rw [← hsum, sum_div]
    exact sum_le_sum fun i _ => by nlinarith [ha0 i, hq i]
  have hsumn : ∑ x ∈ F, ∑ _y ∈ F, L = N * N * L := by simp only [sum_const, nsmul_eq_mul, ← hNdef]; ring
  -- first use: outcomes with equal lengths
  have h1 : 2 * ∑ i ∈ range n, a i * (1 - m i / N) - C ≤ L := by
    have := hFF (fun _ => N) (fun _ _ => hN0) (by
      simp only [sum_const, nsmul_eq_mul, ← hNdef]; rw [mul_inv_cancel₀ hN0.ne'])
    rw [← hL, hsumn] at this
    exact le_of_mul_le_mul_left this (by positivity)
  -- the average weight outside a union
  have h2 : ∑ x ∈ F, ∑ y ∈ F, phi a l n (x ∪ y) ≤ N * N * (L / 4 + C) := by
    rw [sum_phi_union]
    simp only [← hm, ← hNdef]
    have : ∀ i ∈ range n, a i * ((N - m i) * (N - m i)) ≤
        N * N * (a i * (1 - m i / N) * (3 / 2) - a i / 2) := by
      intro i _
      have e : (N - m i) = N * (1 - m i / N) := by field_simp
      rw [e]
      have h3 : (1 - m i / N) * (1 - m i / N) ≤ (1 - m i / N) * (3 / 2) - 1 / 2 := by
        nlinarith [hq i, hq1 i]
      calc a i * (N * (1 - m i / N) * (N * (1 - m i / N)))
          = N * N * (a i * ((1 - m i / N) * (1 - m i / N))) := by ring
        _ ≤ N * N * (a i * ((1 - m i / N) * (3 / 2) - 1 / 2)) := by
            have := ha0 i
            gcongr
        _ = _ := by ring
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_div, hsum]
    gcongr
    linarith
  -- the members with small weight outside
  obtain ⟨E, hE⟩ : ∃ E, E = F.filter (fun x => phi a l n x ≤ 3 / 8 * L) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = F.filter (fun x => ¬ phi a l n x ≤ 3 / 8 * L) := ⟨_, rfl⟩
  have hEF : E ⊆ F := by rw [hE]; exact filter_subset _ _
  have hDF : D ⊆ F := by rw [hD]; exact filter_subset _ _
  have hEm : ∀ x, x ∈ E ↔ x ∈ F ∧ phi a l n x ≤ 3 / 8 * L := fun x => by rw [hE, mem_filter]
  have hDm : ∀ x, x ∈ D ↔ x ∈ F ∧ ¬ phi a l n x ≤ 3 / 8 * L := fun x => by rw [hD, mem_filter]
  have hED : (E.card : ℝ) + D.card = N := by
    rw [hNdef, hE, hD]; exact_mod_cast card_filter_add_card_filter_not (s := F) (fun x => phi a l n x ≤ 3 / 8 * L)
  have hphi0 : ∀ x, 0 ≤ phi a l n x := fun x =>
    sum_nonneg fun i _ => mul_nonneg (ha0 i) (by split_ifs <;> norm_num)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ∑ x ∈ F, ∑ y ∈ F, (if x ∪ y ∈ E then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have hp4 : N * N / 4 ≤ p := by
    have h3 : 3 / 8 * L * (N * N - p) ≤ ∑ x ∈ F, ∑ y ∈ F, phi a l n (x ∪ y) := by
      have e : 3 / 8 * L * (N * N - p) =
          ∑ x ∈ F, ∑ y ∈ F, 3 / 8 * L * (1 - (if x ∪ y ∈ E then (1 : ℝ) else 0)) := by
        simp only [← mul_sum, sum_sub_distrib, hp, sum_const, nsmul_eq_mul, ← hNdef]; ring
      rw [e]
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      split_ifs with h4
      · simpa using hphi0 _
      · have : ¬ phi a l n (x ∪ y) ≤ 3 / 8 * L := fun h5 => h4 ((hEm _).2 ⟨hU x hx y hy, h5⟩)
        linarith [not_le.1 this]
    have h4 := h3.trans h2
    have h5 : L * (3 / 8 * (N * N - p)) ≤ L * (9 / 32 * (N * N)) := by
      have : N * N * (L / 4 + C) ≤ N * N * (L / 4 + L / 32) := by gcongr; nlinarith
      linarith
    have := le_of_mul_le_mul_left h5 hL0
    linarith
  have hE0 : 0 < E.card := by
    rw [card_pos]
    by_contra h3
    rw [not_nonempty_iff_eq_empty] at h3
    have : p = 0 := by rw [hp, h3]; simp
    rw [this] at hp4
    have : 0 < N * N := by positivity
    linarith
  have hE0' : (0 : ℝ) < E.card := by exact_mod_cast hE0
  have hEN : (E.card : ℝ) ≤ N := by linarith [(Nat.cast_nonneg D.card : (0 : ℝ) ≤ D.card)]
  -- second use: short code for the outcomes in `E`
  have h3 : p * (L - log E.card) ≤ N * N * (C + 1) := by
    have key := hFF (fun z => if z ∈ E then 2 * (E.card : ℝ) else 2 * N)
      (fun z _ => by
        by_cases h4 : z ∈ E
        · rw [ite_eq_left h4]; exact mul_pos two_pos hE0'
        · rw [ite_eq_right h4]; exact mul_pos two_pos hN0) (by
        have e : ∑ z ∈ F, (if z ∈ E then 2 * (E.card : ℝ) else 2 * N)⁻¹ =
            E.card * (2 * (E.card : ℝ))⁻¹ + D.card * (2 * N)⁻¹ := by
          rw [← sum_filter_add_sum_filter_not F (fun x => phi a l n x ≤ 3 / 8 * L), ← hE, ← hD]
          congr 1
          · rw [sum_congr rfl (fun z hz => by rw [ite_eq_left hz]), sum_const, nsmul_eq_mul]
          · rw [sum_congr rfl (fun z hz => by
              rw [ite_eq_right (fun h4 => ((hDm z).1 hz).2 ((hEm z).1 h4).2)]), sum_const, nsmul_eq_mul]
        rw [e]
        have h4 : (E.card : ℝ) * (2 * (E.card : ℝ))⁻¹ = 1 / 2 := by
          rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hE0'.ne']; norm_num
        have h5 : (D.card : ℝ) * (2 * N)⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (mul_pos two_pos hN0)]; linarith
        linarith)
    have e : ∑ x ∈ F, ∑ y ∈ F, log (if x ∪ y ∈ E then 2 * (E.card : ℝ) else 2 * N) =
        N * N * (log 2 + L) - p * (L - log E.card) := by
      have : ∀ x ∈ F, ∀ y ∈ F, log (if x ∪ y ∈ E then 2 * (E.card : ℝ) else 2 * N) =
          (log 2 + L) - (if x ∪ y ∈ E then (1 : ℝ) else 0) * (L - log E.card) := by
        intro x _ y _
        split_ifs
        · rw [log_mul (by norm_num) hE0'.ne']; ring
        · rw [log_mul (by norm_num) hN0.ne', ← hL]; ring
      rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => this x hx y hy]
      simp only [sum_sub_distrib, ← sum_mul, hp]
      simp only [sum_const, nsmul_eq_mul, ← hNdef]; ring
    rw [e] at key
    have h4 : N * N * (L - C) ≤ N * N * (2 * ∑ i ∈ range n, a i * (1 - m i / N) - C) := by
      gcongr; linarith
    have h5 : N * N * log 2 ≤ N * N * 1 := by gcongr; linarith [log_two_lt_d9]
    linarith
  have hEL : log E.card ≤ L := by rw [hL]; exact log_le_log hE0' hEN
  have h4 : N ≤ E.card * G := by
    have h5 : N * N * ((L - log E.card) / 4) ≤ N * N * (C + 1) := by
      refine le_trans ?_ h3
      have : N * N / 4 * (L - log E.card) ≤ p * (L - log E.card) :=
        mul_le_mul_of_nonneg_right hp4 (by linarith)
      linarith
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    have h7 : L ≤ log E.card + 4 * (C + 1) := by linarith
    have h8 := exp_le_exp.2 h7
    rwa [exp_add, hL, exp_log hN0, exp_log hE0', ← hG] at h8
  -- the other members
  have h5 : ∑ x ∈ D, phi a l n x ≤ D.card * L / 2 + E.card / 2 + D.card * C := by
    rcases D.eq_empty_or_nonempty with h6 | h6
    · rw [h6]
      simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul, zero_div, add_zero, zero_add]
      exact (half_pos hE0').le
    have hD0 : (0 : ℝ) < D.card := by exact_mod_cast h6.card_pos
    have hDN : (D.card : ℝ) ≤ N := by linarith
    have himg : (D ×ˢ F).image (fun w => w.1 ∪ w.2) ⊆ F := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      obtain ⟨h1, h2⟩ := mem_product.1 hw
      exact hU _ (hDF h1) _ h2
    have hcovD : ∀ x ∈ D, x ⊆ pre l n := fun x hx => hcov x (hDF hx)
    have key := pairs_ineq h6 hF hcovD hcov (fun _ => N) (fun _ _ _ _ => hN0)
      (le_trans (sum_le_sum_of_subset_of_nonneg himg fun z _ _ => (inv_pos.2 hN0).le)
        (by
      simp only [sum_const, nsmul_eq_mul, ← hNdef]; rw [mul_inv_cancel₀ hN0.ne']))
    have eR : ∑ x ∈ D, ∑ y ∈ F, log N = D.card * N * L := by
      simp only [sum_const, nsmul_eq_mul, ← hNdef, ← hL]; ring
    simp only [← hm, ← hNdef] at key
    rw [eR, sum_sub_distrib, sum_add_distrib, ← mul_sum] at key
    have e1 : ∑ i ∈ range n, (D.card - (D.filter (fun x => l i ∈ x)).card) * h F l i =
        N * ∑ x ∈ D, phi a l n x := by
      rw [sum_phi, mul_sum]
      exact sum_congr rfl fun i _ => by rw [hha]; ring
    have e2 : N / 2 * (D.card * log D.card) ≤ ∑ i ∈ range n, (N - m i) * h D l i := by
      rw [← sum_h hcovD, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hm2 i]) (h_nonneg i)
    have e3 : 4 * (D.card * N) * ∑ i ∈ range n, c D (X l) i * c F (X l) i ≤ D.card * N * C := by
      calc _ ≤ 4 * (D.card * N) * K := by
            exact mul_le_mul_of_nonneg_left (hcc D hDF h6)
              (mul_nonneg (by norm_num) (mul_nonneg hD0.le hN0.le))
        _ = _ := by rw [hC]; ring
    have e4 : D.card * L - E.card ≤ D.card * log D.card := by
      have h7 := one_sub_inv_le_log_of_pos (div_pos hD0 hN0)
      rw [log_div hD0.ne' hN0.ne', inv_div] at h7
      have h8 : D.card * (1 - N / D.card) ≤ D.card * (log D.card - L) := by
        rw [hL]; exact mul_le_mul_of_nonneg_left h7 hD0.le
      have h9 : (D.card : ℝ) * (1 - N / D.card) = D.card - N := by
        rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hD0.ne']
      linarith
    have e5 : N * (∑ x ∈ D, phi a l n x + D.card * log D.card / 2) ≤
        N * (D.card * L + D.card * C) := by
      rw [e1] at key
      nlinarith
    have := le_of_mul_le_mul_left e5 hN0
    linarith
  have h6 : ∑ x ∈ E, phi a l n x ≤ E.card * (3 / 8 * L) := by
    have := sum_le_card_nsmul E (phi a l n) (3 / 8 * L) (fun x hx => ((hEm x).1 hx).2)
    simpa using this
  have h7 : N * (L / 2) ≤ ∑ x ∈ F, phi a l n x := by
    rw [sum_phi]
    simp only [← hm, ← hNdef]
    have e : ∀ i ∈ range n, a i * (N - m i) = N * (a i * (1 - m i / N)) := fun i _ => by
      have : N * (m i / N) = m i := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hN0.ne']
      linear_combination a i * this
    rw [sum_congr rfl e, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hhalf hN0.le
  have h8 : ∑ x ∈ F, phi a l n x = ∑ x ∈ E, phi a l n x + ∑ x ∈ D, phi a l n x := by
    rw [hE, hD]; exact (sum_filter_add_sum_filter_not F _ _).symm
  have h9 : (E.card : ℝ) * (L / 8) ≤ E.card * (1 / 2 + C * G) := by
    have : (D.card : ℝ) * C ≤ E.card * G * C :=
      mul_le_mul_of_nonneg_right (by linarith) hC0
    rw [← hED] at h7
    nlinarith
  have := le_of_mul_le_mul_left h9 hE0'
  nlinarith

end UCL
