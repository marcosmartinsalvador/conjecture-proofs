import conjectures.hibbard_deletion_coin.HopSep

/-! The steps of the mean later places of two walkers that are far apart have a small mean product. -/

namespace Coin

open Finset Function

/-- One update more or less hardly changes the mean later place. -/
lemma dN_st (ι : Type*) [Fintype ι] {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → 2 * (Fintype.card ι + 1) ≤ n →
      n ≤ M → ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → ∀ i,
      |Nx o.sw r A (s i).loc - Nx o (r + 1) A (s i).loc| ≤ C * Real.exp (θ * DD A s) / n := by
  classical
  have hK := Kn_ge (ι := ι)
  set K := Kn ι with hKdef
  have hθ : 0 < θ / 2 := by linarith
  set c := 5 * K * (1 + 1 / (θ / 2)) with hc
  have hc0 : 0 < c := by positivity
  have hks := Ks_pos (ι := ι) hθ
  refine ⟨c * Ks (θ / 2) ι, by positivity, ?_⟩
  intro n M _ _ hn hι hnM o r A s h i
  have hD := DD_nonneg A s
  have hsm : Sm (θ / 2) c A s o
      (fun A' s' => Nx o.sw r A' (s' i).loc - Nx o.sw r A (s i).loc) := by
    constructor
    · intro j hj
      refine (Nx_fresh hn hnM o.sw r h i hj).trans ?_
      have h2 := one_add_le_fx hθ hD
      have h3 := cj_nonneg A j
      have h4 : (0 : ℝ) ≤ 1 / n := by positivity
      rw [hc]
      calc cj A j * (5 * K * (1 + DD A s))
          ≤ cj A j * (5 * K * ((1 + 1 / (θ / 2)) * Real.exp (θ / 2 * DD A s))) := by gcongr
        _ = 5 * K * (1 + 1 / (θ / 2)) * Real.exp (θ / 2 * DD A s) * (cj A j + 0) := by ring
        _ ≤ _ := by gcongr
    · intro a b A' z hl
      refine (Nx_hop hn hnM hι o.sw o.sw r r h hl o i).trans ?_
      have hd := D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'
      have h2 := one_add_le_fx hθ hd
      rw [hc]
      calc 4 * K * (1 + D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')
          ≤ 5 * K * (1 + D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by
            gcongr; norm_num
        _ ≤ 5 * K * ((1 + 1 / (θ / 2)) * Real.exp (θ / 2 *
              D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')) := by gcongr
        _ = _ := by ring
  have h2 := hsm.T_le (by omega) h hθ (by linarith) hc0.le
  have h3 : T o (fun A' s' => Nx o.sw r A' (s' i).loc - Nx o.sw r A (s i).loc) A s =
      Nx o (r + 1) A (s i).loc - Nx o.sw r A (s i).loc := by
    have h4 := T_add o (fun A' s' => Nx o.sw r A' (s' i).loc)
      (fun _ _ => -Nx o.sw r A (s i).loc) A s
    rw [T_const, T_Nx (by omega) o r h i] at h4
    simp only [← sub_eq_add_neg] at h4
    exact h4
  rw [h3, abs_sub_comm] at h2
  refine h2.trans (le_of_eq ?_)
  congr 3
  ring

/-- How much is known about the slots without walker, counted with squares. -/
noncomputable def FF {n M : ℕ} [NeZero n] {ι : Type*} [Fintype ι] (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : ℝ := ∑ j ∈ (slots n s)ᶜ, cj A j ^ 2

lemma FF_nonneg {n M : ℕ} [NeZero n] {ι : Type*} [Fintype ι] (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : 0 ≤ FF A s := sum_nonneg fun _ _ => sq_nonneg _

/-- The steps of two walkers in one update. -/
noncomputable def dd {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} (o : Way) (r : ℕ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) (i : ι) (A' : Fin n → Finset (Fin M))
    (s' : ι → Walker) : ℝ := Nx o.sw r A' (s' i).loc - Nx o (r + 1) A (s i).loc

/-- After a hop of the walker `a`, the step of a far walker `i` is small. -/
lemma dd_far (ι : Type*) [Fintype ι] {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → 2 * (Fintype.card ι + 1) ≤ n →
      n ≤ M → ∀ (L : ℝ), 1 ≤ L → 8 * L ≤ n →
      ∀ (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → ∀ (a i : ι) (b : Bool)
        (A1 : Fin n → Finset (Fin M)) (z : ℕ), Leaf' (s a).loc b A A1 z →
        slot n (s i).loc ≠ slot n (s a).loc → Sep n M (2 * L) (s a).loc (s i).loc → ∀ (r : ℕ) (o : Way),
        |dd o r A s i (update A1 (slot n (s a).loc) univ)
          (mv o (slot n (s a).loc) (sg b * z) s)| ≤
          C * (1 / L + L / n + FF A s) * Real.exp (2 * θ *
            D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A1) := by
  classical
  obtain ⟨C1, hC1, H1⟩ := hop_sep ι h0 (by linarith)
  obtain ⟨C2, hC2, H2⟩ := dN_st ι h0 (by linarith)
  obtain ⟨C3, hC3, H3⟩ := dN_sm ι h0 (by linarith)
  set e0 := Real.exp θ with he0
  have he00 : 0 < e0 := Real.exp_pos _
  refine ⟨C1 + C2 * e0 + C3 * (2 * (1 + 1 / θ)) + 16 * C3, by positivity, ?_⟩
  intro n M _ _ hn hι hnM L hL hLn A s h a i b A1 z hl hia hsep r o
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have hL0 : 0 < L := by linarith
  have hF := FF_nonneg A s
  set d := D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A1 with hd
  have hd0 : 0 ≤ d := D_nonneg _ _
  set e := Real.exp (θ * d) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have he2 : Real.exp (2 * θ * d) = e * e := by rw [he, ← Real.exp_add]; ring_nf
  rw [he2]
  have hL1 : 0 ≤ 1 / L := by positivity
  have hL2 : 0 ≤ L / n := by positivity
  set q := 1 / L + L / n + FF A s with hq
  have hq0 : 0 ≤ q := by positivity
  have hmain : ∀ c, 0 ≤ c → c ≤ C1 + C2 * e0 + C3 * (2 * (1 + 1 / θ)) + 16 * C3 → ∀ y,
      y ≤ c * q * (e * e) → y ≤ (C1 + C2 * e0 + C3 * (2 * (1 + 1 / θ)) + 16 * C3) * q * (e * e) := by
    intro c _ hc y hy
    refine hy.trans ?_
    gcongr
  have hcr := (H3 n M hn hι hnM o r A s h i).hop a b A1 z hl.toLeaf
  change |dd o r A s i _ _| ≤ C3 * e at hcr
  have p1 : 0 < C2 * e0 := by positivity
  have p2 : 0 < C3 * (2 * (1 + 1 / θ)) := by positivity
  by_cases hz : (z : ℝ) ≤ L * M
  swap
  · push Not at hz
    have h2 := hop_len hnM hι hl.toLeaf
    change (z : ℝ) / M ≤ 1 + 2 * d at h2
    have h3 : L < z / M := by rwa [lt_div_iff₀ hM]
    have h4 := one_add_le_fx h0 hd0
    have h5 : 1 ≤ 1 / L * (2 * ((1 + 1 / θ) * e)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hL0]
      linarith
    refine hmain (C3 * (2 * (1 + 1 / θ))) (by positivity) (by linarith) _ (hcr.trans ?_)
    calc C3 * e = C3 * e * 1 := by ring
      _ ≤ C3 * e * (1 / L * (2 * ((1 + 1 / θ) * e))) := by gcongr
      _ = C3 * (2 * (1 + 1 / θ)) * (1 / L) * (e * e) := by ring
      _ ≤ _ := by gcongr; rw [hq]; linarith
  by_cases hc : ∀ j ∉ slots n s, cj A j ≤ 1 / 4
  swap
  · push Not at hc
    obtain ⟨j, hj, hj2⟩ := hc
    have h2 : 1 / 16 ≤ FF A s := by
      have h3 := single_le_sum (f := fun j => cj A j ^ 2) (fun j _ => sq_nonneg _)
        (mem_compl.2 hj)
      change cj A j ^ 2 ≤ FF A s at h3
      nlinarith
    refine hmain (16 * C3) (by positivity) (by linarith) _ (hcr.trans ?_)
    calc C3 * e = C3 * e * 1 * 1 := by ring
      _ ≤ C3 * e * (16 * q) * e := by
        gcongr
        rw [hq]; linarith
      _ = _ := by ring
  have h2 := H1 n M hn hι hnM L hL hLn A s h a i b A1 z hl hsep hz hc r o.sw
  rw [← hd, he2] at h2
  have h3 := H2 n M hn hι hnM o r A s h i
  have h4 : Real.exp (θ * DD A s) ≤ e0 * e := by
    rw [he0, he, ← Real.exp_add]
    have : DD A s ≤ d + 1 := hl.toLeaf.D_ge (slots n s)
    have := mul_le_mul_of_nonneg_left this h0.le
    gcongr
    linarith
  unfold dd
  rw [mv_loc_ne o _ hia]
  set x := (s i).loc
  have h5 := abs_add_le (Nx o.sw r (update A1 (slot n (s a).loc) univ) x - Nx o.sw r A x)
    (Nx o.sw r A x - Nx o (r + 1) A x)
  rw [sub_add_sub_cancel] at h5
  refine hmain (C1 + C2 * e0) (by positivity) (by linarith [mul_pos (by norm_num : (0:ℝ) < 16) hC3]) _
    (h5.trans ?_)
  have h6 : C1 * (1 / L + L / n) * (e * e) ≤ C1 * q * (e * e) := by
    gcongr; rw [hq]; linarith
  have h7 : C2 * Real.exp (θ * DD A s) / n ≤ C2 * e0 * q * (e * e) := by
    calc C2 * Real.exp (θ * DD A s) / n ≤ C2 * (e0 * e) / n := by gcongr
      _ = C2 * e0 * (1 / n) * (1 * e) := by ring
      _ ≤ C2 * e0 * (L / n) * (e * e) := by gcongr
      _ ≤ _ := by gcongr; rw [hq]; linarith
  linarith

/-- **Two far walkers hardly influence each other.** -/
theorem cross (ι : Type*) [Fintype ι] {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → 2 * (Fintype.card ι + 1) ≤ n →
      n ≤ M → ∀ (L : ℝ), 1 ≤ L → 8 * L ≤ n →
      ∀ (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s →
      (∀ a b, a ≠ b → slot n (s a).loc ≠ slot n (s b).loc ∧ Sep n M (2 * L) (s a).loc (s b).loc) →
      ∀ (r : ℕ) (o : Way) (i k : ι), i ≠ k →
        |T o (fun A' s' => dd o r A s i A' s' * dd o r A s k A' s') A s| ≤
          C * (1 / L + L / n + FF A s) * Real.exp (3 * θ * DD A s) / n := by
  classical
  obtain ⟨C1, hC1, H1⟩ := dd_far ι h0 h1
  obtain ⟨C3, hC3, H3⟩ := dN_sm ι h0 (by linarith)
  refine ⟨4 * C3 ^ 2 + 2 * Fintype.card ι * (C1 * C3), by positivity, ?_⟩
  intro n M _ _ hn hι hnM L hL hLn A s h hsep r o i k hik
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hL0 : 0 < L := by linarith
  have hF := FF_nonneg A s
  have hD := DD_nonneg A s
  have hL1 : 0 ≤ 1 / L := by positivity
  have hL2 : 1 / (n : ℝ) ≤ L / n := by gcongr
  set q := 1 / L + L / n + FF A s with hq
  have hq0 : 0 ≤ q := by positivity
  set E := Real.exp (3 * θ * DD A s) with hE
  have hE2 : Real.exp (θ * DD A s) * Real.exp (θ * DD A s) ≤ E := by
    rw [hE, ← Real.exp_add]
    have := mul_nonneg h0.le hD
    gcongr; linarith
  set B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ :=
    fun A' s' => dd o r A s i A' s' * dd o r A s k A' s' with hB
  have hfr : ∀ j ∉ slots n s, |B (update A j univ) s| ≤ 2 * C3 ^ 2 * E * (cj A j ^ 2 + 1 / n ^ 2) := by
    intro j hj
    have h2 := (H3 n M hn hι hnM o r A s h i).fresh j hj
    have h3 := (H3 n M hn hι hnM o r A s h k).fresh j hj
    rw [hB, abs_mul]
    refine (mul_le_mul h2 h3 (abs_nonneg _) (by have := cj_add_nonneg A j; positivity)).trans ?_
    have h4 : (cj A j + 1 / (n : ℝ)) ^ 2 ≤ 2 * (cj A j ^ 2 + 1 / n ^ 2) := by
      have h5 : (1 : ℝ) / n ^ 2 = (1 / n) ^ 2 := by rw [one_div_pow]
      rw [h5]; nlinarith [sq_nonneg (cj A j - 1 / n)]
    calc _ = C3 ^ 2 * (Real.exp (θ * DD A s) * Real.exp (θ * DD A s)) * (cj A j + 1 / (n : ℝ)) ^ 2 := by
          ring
      _ ≤ C3 ^ 2 * E * (2 * (cj A j ^ 2 + 1 / n ^ 2)) := by gcongr
      _ = _ := by ring
  have hhop : ∀ a b A' z, Leaf' (s a).loc b A A' z →
      |B (update A' (slot n (s a).loc) univ) (mv o (slot n (s a).loc) (sg b * z) s)| ≤
        C1 * C3 * q * Real.exp (3 * θ * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by
    intro a b A' z hl
    set d := D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' with hd
    have e3 : Real.exp (3 * θ * d) = Real.exp (2 * θ * d) * Real.exp (θ * d) := by
      rw [← Real.exp_add]; ring_nf
    have key : ∀ i k : ι, i ≠ a → |dd o r A s i (update A' (slot n (s a).loc) univ)
          (mv o (slot n (s a).loc) (sg b * z) s)| *
        |dd o r A s k (update A' (slot n (s a).loc) univ)
          (mv o (slot n (s a).loc) (sg b * z) s)| ≤ C1 * C3 * q * Real.exp (3 * θ * d) := by
      intro i k hi
      obtain ⟨h2, h3⟩ := hsep a i hi.symm
      have h4 := H1 n M hn hι hnM L hL hLn A s h a i b A' z hl h2.symm h3 r o
      have h5 := (H3 n M hn hι hnM o r A s h k).hop a b A' z hl.toLeaf
      refine (mul_le_mul h4 h5 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [e3]; ring
    rw [hB, abs_mul]
    by_cases hi : i = a
    · rw [mul_comm]
      exact key k i (by rw [← hi]; exact hik.symm)
    · exact key i k hi
  have key : ∀ B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ, (∀ A' s', B' A' s' ≤ |B A' s'|) →
      T o B' A s ≤ (4 * C3 ^ 2 + 2 * Fintype.card ι * (C1 * C3)) * q * E / n := by
    intro B' hB'
    refine (T_le (v := C1 * C3 * q * (2 * E)) o
      (fun j hj => (hB' _ _).trans (hfr j hj)) fun a => ?_).trans ?_
    · refine o.sum_le fun b => ?_
      refine (hopE_mono' (by omega) h.ne (h.occ a)
        fun A' z hl => (hB' _ _).trans (hhop a b A' z hl)).trans ?_
      rw [hopE_mul]
      exact mul_le_mul_of_nonneg_left (hopE_exp (by positivity) (by linarith) _ _ _ _)
        (by positivity)
    · refine div_le_div_of_nonneg_right ?_ hn0.le
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      change 2 * C3 ^ 2 * E * (FF A s + _) + _ ≤ _
      have h2 : (((slots n s)ᶜ).card : ℝ) ≤ n := by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
      have h3 : (((slots n s)ᶜ).card : ℝ) * (1 / n ^ 2) ≤ 1 / n := by
        calc _ ≤ (n : ℝ) * (1 / n ^ 2) := by gcongr
          _ = _ := by field_simp
      have h4 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
      have h5 : FF A s + (((slots n s)ᶜ).card : ℝ) * (1 / n ^ 2) ≤ q := by rw [hq]; linarith
      have hE0 : 0 < E := Real.exp_pos _
      calc _ ≤ 2 * C3 ^ 2 * E * q + Fintype.card ι * (C1 * C3 * q * (2 * E)) := by gcongr
        _ ≤ 4 * C3 ^ 2 * E * q + Fintype.card ι * (C1 * C3 * q * (2 * E)) := by
          have : 0 ≤ C3 ^ 2 * E * q := by positivity
          linarith
        _ = _ := by ring
  rw [abs_le]
  constructor
  · have h2 := key (fun A s => -B A s) fun A' s' => by rw [← abs_neg]; exact le_abs_self _
    rw [T_neg] at h2
    linarith
  · exact key B fun A' s' => le_abs_self _

end Coin
