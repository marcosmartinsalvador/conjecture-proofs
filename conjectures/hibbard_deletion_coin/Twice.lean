import conjectures.hibbard_deletion_coin.Spread

/-! Two updates in a row: the side of the next update hardly matters for the mean final distance
as long as no walker hops, and so a hop to one side in the first update can be compared with a hop
to the other side in the second. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- A walker hops: the distance changes by at most the length of the hop. -/
lemma gap_mv (out : ℤ → Bool) {s : Fin 2 → Walker} (hs : Unmet n s) (a : Fin 2) (b : Bool)
    (z : ℕ) :
    |(((mv out (slot n (s a).loc) (sg b * z) s 1).loc : ℝ) -
        (mv out (slot n (s a).loc) (sg b * z) s 0).loc) / M -
      (((s 1).loc : ℝ) - (s 0).loc) / M| ≤ z / M := by
  have h0 : (0 : ℝ) ≤ (z : ℝ) / M := by positivity
  have h1 : |(sg b : ℝ) * (z / M)| ≤ z / M := by rw [abs_mul, abs_sg, one_mul, abs_of_nonneg h0]
  fin_cases a
  · simp only [Fin.zero_eta]
    rw [mv_loc_eq out _ rfl, mv_loc_ne out _ hs.symm]
    have e : (((s 1).loc : ℝ) - ((s 0).loc + sg b * z : ℤ)) / M -
        (((s 1).loc : ℝ) - (s 0).loc) / M = -((sg b : ℝ) * (z / M)) := by push_cast; ring
    rw [e, abs_neg]; exact h1
  · simp only [Fin.mk_one]
    rw [mv_loc_eq out _ rfl, mv_loc_ne out _ hs]
    have e : ((((s 1).loc + sg b * z : ℤ) : ℝ) - (s 0).loc) / M -
        (((s 1).loc : ℝ) - (s 0).loc) / M = (sg b : ℝ) * (z / M) := by push_cast; ring
    rw [e]; exact h1

/-- The mean final distance after a hop is not far from the present distance. -/
lemma aft_near (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) (r : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : Ok A s) (hs : Unmet n s)
    (a : Fin 2) (b : Bool) :
    |aft out r A s a b - (((s 1).loc : ℝ) - (s 0).loc) / M| ≤ 10 ^ 7 * (1 + DD A s) := by
  set g : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M with hg
  have hD0 := DD_nonneg A s
  have key : ∀ A' z, Leaf (s a).loc b A A' z →
      |E out r gapF (update A' (slot n (s a).loc) univ)
        (mv out (slot n (s a).loc) (sg b * z) s) - g| ≤
      6000001 + 2000002 * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' := by
    intro A' z hl
    have h1 := gap_drift hn hnM out r (h.hop out hl)
    have h2 := DD_hop h out hl
    have h3 := hop_len hnM (by simp; omega) hl
    have h4 := gap_mv (M := M) out hs a b z
    rw [← hg] at h4
    rw [abs_le] at h1 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]
  have h1 := hopE_lin (α := 6000001) (β := 2000002) (by norm_num) (s a).loc b (slots n s) A
  have e : D (slots n s) A = DD A s := rfl
  rw [e] at h1
  rw [abs_le]
  constructor
  · have h2 := hopE_mono (by omega) h.ne (h.occ a) (F := fun A' z => g + (-1) *
      (6000001 + 2000002 * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'))
      (G := fun A' z => E out r gapF (update A' (slot n (s a).loc) univ)
        (mv out (slot n (s a).loc) (sg b * z) s)) fun A' z hl => by
          have := (abs_le.1 (key A' z hl)).1; linarith
    rw [hopE_add, hopE_const, hopE_mul] at h2
    unfold aft
    linarith
  · have h2 := hopE_mono (by omega) h.ne (h.occ a) (G := fun A' z => g +
      (6000001 + 2000002 * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'))
      (F := fun A' z => E out r gapF (update A' (slot n (s a).loc) univ)
        (mv out (slot n (s a).loc) (sg b * z) s)) fun A' z hl => by
          have := (abs_le.1 (key A' z hl)).2; linarith
    rw [hopE_add, hopE_const] at h2
    unfold aft
    linarith

/-- A refill changes a mean value only as much as something was known about the slot. -/
lemma cav_refill {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) (j : Fin n)
    (G : (Fin n → Fin M) → ℝ) {g K : ℝ} (h1 : |cav A G - g| ≤ K)
    (h2 : (univ \ A j).Nonempty → |cav (update A j (univ \ A j)) G - g| ≤ K) :
    |cav (update A j univ) G - cav A G| ≤ cj A j * (2 * K) := by
  have hM := M_pos' (M := M)
  have hc0 := cj_nonneg A j
  have hK : 0 ≤ K := (abs_nonneg _).trans h1
  by_cases hu : A j = univ
  · rw [← hu, update_eq_self, sub_self, abs_zero]; positivity
  have hc1 : (univ \ A j).Nonempty := by
    rw [sdiff_nonempty]; intro hh; exact hu (univ_subset_iff.1 hh)
  have h3 := h2 hc1
  have hs := cav_split (A := update A j univ) (i := j) (by simp) (B := A j) (by simp) G
  simp only [update_idem, update_eq_self, update_self, card_univ, Fintype.card_fin] at hs
  have hcard : ((univ \ A j).card : ℝ) = M - (A j).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub]
    exact (card_le_univ _).trans_eq (Fintype.card_fin M)
  have hc3 : ((A j).card : ℝ) = M * (1 - cj A j) := by unfold cj; field_simp; ring
  rw [hcard, hc3] at hs
  have hs' : cav (update A j univ) G =
      (1 - cj A j) * cav A G + cj A j * cav (update A j (univ \ A j)) G := by
    have : (M : ℝ) * cav (update A j univ) G =
        M * ((1 - cj A j) * cav A G + cj A j * cav (update A j (univ \ A j)) G) := by
      rw [hs]; ring
    exact mul_left_cancel₀ hM.ne' this
  rw [hs']
  have e : (1 - cj A j) * cav A G + cj A j * cav (update A j (univ \ A j)) G - cav A G =
      cj A j * ((cav (update A j (univ \ A j)) G - g) - (cav A G - g)) := by ring
  rw [e, abs_mul, abs_of_nonneg hc0]
  gcongr
  refine (abs_sub _ _).trans ?_
  linarith

/-- The opposite of what is known about a slot without a walker. -/
lemma Ok.compl {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : Ok A s) {j : Fin n}
    (hj : j ∉ slots n s) (hc : (univ \ A j).Nonempty) :
    Ok (update A j (univ \ A j)) s ∧ DD (update A j (univ \ A j)) s ≤ DD A s + 1 := by
  refine ⟨⟨fun i => ?_, fun a => ?_⟩, ?_⟩
  · by_cases hi : i = j
    · subst hi; simpa using hc
    · simpa [hi] using h.ne i
  · rw [update_of_ne]
    · exact h.occ a
    · rintro rfl; exact hj (mem_slots.2 ⟨a, rfl⟩)
  · unfold DD
    rw [D_update A _ hj]
    have : (0 : ℝ) ≤ ((univ \ A j).card : ℝ) / M := by positivity
    linarith [cj_nonneg A j]

lemma E_refill (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) {j : Fin n} (hj : j ∉ slots n s) :
    |E o r gapF (update A j univ) s - E o r gapF A s| ≤
      cj A j * (4000000 * (4 + DD A s)) := by
  have h1 := cav_refill h.ne j (fun c => itr Q o r gapF c s)
    (g := (((s 1).loc : ℝ) - (s 0).loc) / M) (K := 2000000 * (4 + DD A s))
    ((gap_drift hn hnM o r h).trans (by linarith)) (fun hc => by
      obtain ⟨h1, h2⟩ := h.compl hj hc
      exact (gap_drift hn hnM o r h1).trans (by linarith))
  refine h1.trans (le_of_eq (by ring))

lemma aft_refill (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) (hs : Unmet n s) {j : Fin n} (hj : j ∉ slots n s)
    (a : Fin 2) (b : Bool) :
    |aft o r (update A j univ) s a b - aft o r A s a b| ≤
      cj A j * (2 * (10 ^ 7 * (2 + DD A s))) := by
  have hf : Ok (update A j univ) s := h.fresh fun hh => hj (mem_slots.2 hh)
  rw [aft_eq (by omega) o r h, aft_eq (by omega) o r hf]
  refine cav_refill h.ne j _ (g := (((s 1).loc : ℝ) - (s 0).loc) / M) ?_ fun hc => ?_
  · rw [← aft_eq (by omega) o r h]
    exact (aft_near hn hnM o r h hs a b).trans (by linarith)
  · obtain ⟨h1, h2⟩ := h.compl hj hc
    rw [← aft_eq (by omega) o r h1]
    exact (aft_near hn hnM o r h1 hs a b).trans (by linarith)

/-- The side of the next update hardly matters. -/
lemma phase (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) :
    |E o.sw (r + 1) gapF A s - E o r gapF A s| ≤ 10 ^ 8 * (1 + DD A s) ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hD := DD_nonneg A s
  by_cases hs : slot n (s 0).loc = slot n (s 1).loc
  · rw [gap_same (by omega) _ _ h hs, gap_same (by omega) _ _ h hs, sub_self, abs_zero]
    positivity
  have hs' : Unmet n s := hs
  rw [gap_step (by omega) o.sw r h hs', o.sw_sw]
  set F := E o r gapF A s with hF
  set g : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M with hg
  have h1 : |F - g| ≤ 2000000 * (3 + DD A s) := gap_drift hn hnM o r h
  have h2 : ∀ a, |hop2 o.sw (E o r gapF) A s a - g| ≤ 10 ^ 7 * (1 + DD A s) := fun a =>
    hop_sum o.sw fun b => aft_near hn hnM o r h hs' a b
  have h3 : |∑ j ∈ (slots n s)ᶜ, (E o r gapF (update A j univ) s - F)| ≤
      DD A s * (4000000 * (4 + DD A s)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j hj => E_refill hn hnM o r h (mem_compl.1 hj)).trans ?_
    rw [← sum_mul]; exact le_rfl
  have hcard : (((slots n s)ᶜ).card : ℝ) = n - 2 := by
    rw [card_compl_slots, hs'.card]; norm_num
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard] at h3
  have e : (∑ j ∈ (slots n s)ᶜ, E o r gapF (update A j univ) s +
      (hop2 o.sw (E o r gapF) A s 0 + hop2 o.sw (E o r gapF) A s 1)) / n - F =
      ((∑ j ∈ (slots n s)ᶜ, E o r gapF (update A j univ) s - (n - 2) * F) +
        ((hop2 o.sw (E o r gapF) A s 0 - g) + (hop2 o.sw (E o r gapF) A s 1 - g)
          - 2 * (F - g))) / n := by field_simp; ring
  rw [e, abs_div, abs_of_pos hn0]
  gcongr
  have h4 := h2 0
  have h5 := h2 1
  rw [abs_le] at h1 h3 h4 h5 ⊢
  constructor <;> nlinarith

/-- The same after a hop. -/
lemma aft_phase (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) (hD : DD A s ≤ 4) (a : Fin 2) (b : Bool) :
    aft o.sw (r + 1) A s a b ≤ aft o r A s a b + 10 ^ 11 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h1 : aft o.sw (r + 1) A s a b ≤ hopE (s a).loc b A fun A' z =>
      E o r gapF (update A' (slot n (s a).loc) univ) (mv o (slot n (s a).loc) (sg b * z) s) +
      10 ^ 8 * 128 / n * Real.exp (1 / 8 *
        D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by
    refine hopE_mono (by omega) h.ne (h.occ a) fun A' z hl => ?_
    have h2 := (abs_le.1 (phase hn hnM o r (h.hop o hl))).2
    have h3 := DD_hop h o hl
    have h4 := DD_nonneg (update A' (slot n (s a).loc) univ)
      (mv o (slot n (s a).loc) (sg b * z) s)
    have h5 := (sq_le_ex h4).trans (mul_le_mul_of_nonneg_left (ex_mono h3) (by norm_num))
    have h6 : 10 ^ 8 * (1 + DD (update A' (slot n (s a).loc) univ)
        (mv o (slot n (s a).loc) (sg b * z) s)) ^ 2 / n ≤ 10 ^ 8 * (128 * ex
        (D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')) / n := by gcongr
    unfold ex at h6
    have e : 10 ^ 8 * (128 * Real.exp (1 / 8 *
        D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')) / (n : ℝ) =
        10 ^ 8 * 128 / n * Real.exp (1 / 8 *
        D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by ring
    rw [e] at h6
    linarith
  refine h1.trans ?_
  rw [hopE_add, hopE_mul]
  have h2 := hopE_exp (θ := 1 / 8) (by norm_num) (by norm_num) (s a).loc b (slots n s) A
  have h3 : Real.exp (1 / 8 * D (slots n s) A) ≤ 3 := by
    have h4 : 1 / 8 * D (slots n s) A ≤ 1 / 2 := by
      have : D (slots n s) A ≤ 4 := hD
      linarith
    have h5 := Real.add_one_le_exp (-(1 / 8 * D (slots n s) A))
    have h6 : Real.exp (-(1 / 8 * D (slots n s) A)) * Real.exp (1 / 8 * D (slots n s) A) = 1 := by
      rw [← Real.exp_add]; simp
    have h7 := Real.exp_pos (1 / 8 * D (slots n s) A)
    nlinarith
  have h4 : 10 ^ 8 * 128 / (n : ℝ) * hopE (s a).loc b A (fun A' z => Real.exp (1 / 8 *
      D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')) ≤
      10 ^ 8 * 128 / n * (2 * 3) := by gcongr; linarith
  have h5 : 10 ^ 8 * 128 / (n : ℝ) * (2 * 3) ≤ 10 ^ 11 / n := by
    rw [div_mul_eq_mul_div]; gcongr; norm_num
  unfold aft
  linarith

/-- With at least this many keys, the errors above are small. -/
noncomputable def N0 : ℕ := 4 * L0 + 4 + ⌈4 * 10 ^ 11 / c2⌉₊

lemma N0_ge : 4 * L0 + 4 ≤ N0 := Nat.le_add_right _ _

lemma N0_ge' : 4 * 10 ^ 7 + 4 ≤ N0 := by have := N0_ge; unfold L0 at this; omega

lemma sq_split {κ : Type*} (J : Finset κ) {N c α m : ℝ} {y u : κ → ℝ} (hcard : (J.card : ℝ) = N)
    (hc : 0 ≤ c) (key : N * (c / 2) ≤ ∑ j ∈ J, ((m - α) + (y j - u j))) :
    N * (c ^ 2 / 8) ≤ N * (α - m) ^ 2 + ∑ j ∈ J, (y j - u j) ^ 2 := by
  have h14 : ∀ j, c * ((m - α) + (y j - u j)) - c ^ 2 / 4 ≤
      2 * (α - m) ^ 2 + 2 * (y j - u j) ^ 2 := by
    intro j
    nlinarith [sq_nonneg ((m - α) + (y j - u j) - c / 2), sq_nonneg ((m - α) - (y j - u j))]
  have h15 := sum_le_sum fun j (_ : j ∈ J) => h14 j
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard,
    sum_add_distrib (f := fun _ => 2 * (α - m) ^ 2), sum_const,
    nsmul_eq_mul, hcard, ← mul_sum] at h15
  have h16 := mul_le_mul_of_nonneg_left key hc
  nlinarith

/-- **Two updates in a row**: the hop to the one side in the first, and to the other side in the
second, make a difference together. -/
lemma twice (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) {r : ℕ}
    (hr : (1 - 2 / (n : ℝ)) ^ r ≤ c2) {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (h : Ok A s) (hs : Unmet n s) (hD : DD A s ≤ 4) (e : Bool) :
    (n - 2) * (c2 ^ 2 / 8) ≤
      (n - 2) * (aft o.sw (r + 1) A s (ow e) (!e) - E o (r + 2) gapF A s) ^ 2 +
      ∑ j ∈ (slots n s)ᶜ, (aft o r (update A j univ) s (ow e) e -
        E o.sw (r + 1) gapF (update A j univ) s) ^ 2 := by
  have hc := c2_pos
  have hn1 := N0_ge.trans hn
  have hn2 := N0_ge'.trans hn
  have hn16 : 16 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn3 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hbig : 4 * 10 ^ 11 ≤ (n - 2) * c2 := by
    have h1 : 4 * 10 ^ 11 / c2 ≤ (n : ℝ) - 2 := by
      have h2 := Nat.le_ceil (4 * 10 ^ 11 / c2)
      have h3 : ⌈4 * 10 ^ 11 / c2⌉₊ + 2 ≤ n := by unfold N0 at hn; omega
      have h4 : ((⌈4 * 10 ^ 11 / c2⌉₊ : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast h3
      linarith
    rwa [div_le_iff₀ hc] at h1
  have hD0 := DD_nonneg A s
  have hcard : (((slots n s)ᶜ).card : ℝ) = n - 2 := by
    rw [card_compl_slots, hs.card]; norm_num
  set α := aft o.sw (r + 1) A s (ow e) (!e) with hα
  set α' := aft o r A s (ow e) (!e) with hα'
  set β := aft o r A s (ow e) e with hβ
  set m := E o (r + 2) gapF A s with hm
  set g : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M with hg
  have h1 : c2 ≤ β - α' := spread hn1 hnM o hr h hs hD e
  have h2 : α ≤ α' + 10 ^ 11 / n := aft_phase hn16 hnM o r h hD _ _
  have h3 : |∑ j ∈ (slots n s)ᶜ, (aft o r (update A j univ) s (ow e) e - β)| ≤
      DD A s * (2 * (10 ^ 7 * (2 + DD A s))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j hj => aft_refill hn16 hnM o r h hs (mem_compl.1 hj) _ _).trans ?_
    rw [← sum_mul]; exact le_rfl
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard] at h3
  have h4 : m * n = ∑ j ∈ (slots n s)ᶜ, E o.sw (r + 1) gapF (update A j univ) s +
      (hop2 o (E o.sw (r + 1) gapF) A s 0 + hop2 o (E o.sw (r + 1) gapF) A s 1) := by
    rw [hm, gap_step (by omega) o (r + 1) h hs]; field_simp
  have h5 : ∀ a, |hop2 o (E o.sw (r + 1) gapF) A s a - g| ≤ 10 ^ 7 * (1 + DD A s) := fun a =>
    hop_sum o fun b => aft_near hn16 hnM o.sw (r + 1) h hs a b
  have h6 : |m - g| ≤ 2000000 * (3 + DD A s) := gap_drift hn16 hnM o (r + 2) h
  have h7 := (abs_le.1 (h5 0)).1
  have h8 := (abs_le.1 (h5 1)).1
  have h9 := (abs_le.1 h6).2
  have h10 := (abs_le.1 h3).1
  have h11 : DD A s * (2 * (10 ^ 7 * (2 + DD A s))) ≤ 4 * (2 * (10 ^ 7 * (2 + 4))) := by gcongr
  have h12 : (n - 2) * α ≤ (n - 2) * α' + 10 ^ 11 := by
    have h13 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ n - 2)
    have h14 : ((n : ℝ) - 2) * (10 ^ 11 / n) ≤ 10 ^ 11 := by
      rw [mul_div_assoc', div_le_iff₀ hn0]; nlinarith
    linarith
  have h13 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n - 2)
  set u : Fin n → ℝ := fun j => E o.sw (r + 1) gapF (update A j univ) s with hu
  set y : Fin n → ℝ := fun j => aft o r (update A j univ) s (ow e) e with hy
  have key : (n - 2) * (c2 / 2) ≤ ∑ j ∈ (slots n s)ᶜ, ((m - α) + (y j - u j)) := by
    rw [sum_add_distrib, sum_sub_distrib y u, sum_const, nsmul_eq_mul, hcard]
    have e1 : ∑ j ∈ (slots n s)ᶜ, u j = m * n -
      (hop2 o (E o.sw (r + 1) gapF) A s 0 + hop2 o (E o.sw (r + 1) gapF) A s 1) := by
      rw [h4]; ring
    rw [e1]
    linarith
  exact sq_split _ hcard hc.le key

end Coin
