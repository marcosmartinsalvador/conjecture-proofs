import conjectures.hibbard_deletion_coin.Survive

/-! The same bounds with the weight of what is known, and all of them in one. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

lemma decay (n k : ℕ) [NeZero n] : (1 - 1 / (n : ℝ)) ^ k * (1 + k / n) ≤ 1 := by
  obtain ⟨h0, h1⟩ := one_sub_inv n
  have h2 : (1 - 1 / (n : ℝ)) ^ k ≤ Real.exp (-(k / n)) := by
    have h3 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / n)) := by
      have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
    refine (pow_le_pow_left₀ h0 h3 k).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 := Real.add_one_le_exp ((k : ℝ) / n)
  have h4 : (0 : ℝ) ≤ k / n := by positivity
  calc (1 - 1 / (n : ℝ)) ^ k * (1 + k / n) ≤ Real.exp (-(k / n)) * Real.exp (k / n) := by
        gcongr; linarith
    _ = 1 := by rw [← Real.exp_add]; simp

lemma halves (n w : ℕ) [NeZero n] : ∃ m m' : ℕ, w = m + m' ∧ m' ≤ m + 1 ∧ m ≤ m' ∧
    tt n m ≤ tt n w ∧ tt n w ≤ 2 * tt n m ∧ tt n w ≤ 2 * (1 + (m' : ℝ) / n) ∧
    (m' : ℝ) / n ≤ tt n m ^ 2 := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one hnp]; exact_mod_cast Nat.pos_of_neZero n
  refine ⟨w / 2, w - w / 2, by omega, by omega, by omega, ?_⟩
  set m := w / 2
  set m' := w - m
  have h1 : (w : ℝ) = m + m' := by exact_mod_cast (by omega : w = m + m')
  have h2 : (m' : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : m' ≤ m + 1)
  have h3 : (m : ℝ) ≤ m' := by exact_mod_cast (by omega : m ≤ m')
  have e1 := tt_sq n m
  have e2 := tt_sq n w
  have p1 := tt_pos n m
  have p2 := one_le_tt n w
  have h4 : (w : ℝ) / n = m / n + m' / n := by rw [h1, add_div]
  have h5 : (m' : ℝ) / n ≤ m / n + 1 := by
    have : (m' : ℝ) / n ≤ (m + 1) / n := by gcongr
    rw [add_div] at this; linarith
  have h6 : (m : ℝ) / n ≤ m' / n := by gcongr
  have h7 : (0 : ℝ) ≤ m / n := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [e1, e2]; linarith
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, e1, e2]; linarith
  · nlinarith
  · rw [e1]; exact h5

/-- The constant for the weight. -/
noncomputable def Cu : ℝ := 256 * Cm * Kr 3 + 2 * (1 + Kr 3)

lemma Cu_pos : 0 < Cu := by
  have h1 := Cm_pos; have h2 := Kr_ge 3; unfold Cu; positivity

lemma uu_iter_nonneg (hn : 2 ≤ n) (out : Way) (m : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s) :
    0 ≤ (itr T out m fun _ s => uu n s) A s := by
  have := T_iter_mono hn out m (B := fun _ _ => 0) (B' := fun _ s => uu n s)
    (fun A s _ _ => uu_nonneg s) A s h hw
  rwa [T_iter_const] at this

lemma ex_uu (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    (itr T out w fun A s => uu n s * ex (DD A s)) A s ≤ Cu * G0 A s / tt n w := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hCm := Cm_pos
  have hK := Kr_ge 3
  obtain ⟨hG1, hG2⟩ := G0_ge (n := n) (A := A) (M := M) hs
  have hG3 : ex (DD A s) ≤ G0 A s := by
    unfold G0; have := gp_nonneg (M := M) hs; linarith
  obtain ⟨m, m', hmm, hm1, hm2, ht1, ht2, ht3, ht4⟩ := halves n w
  have htm := tt_pos n m
  have htw := tt_pos n w
  set q := (1 - 1 / (n : ℝ)) ^ m' with hq
  have hq0 : 0 ≤ q := pow_nonneg (one_sub_inv n).1 _
  have h1 : ∀ (A' : Fin n → Finset (Fin M)) (s' : Fin 3 → Walker), Ok A' s' → Wf s' →
      (itr T (out.at m) m' fun A s => uu n s * ex (DD A s)) A' s' ≤
        q * ex (DD A' s') + Kr 3 * uu n s' + 0 * 0 + 0 * 0 := by
    intro A' s' h' hw'
    have h2 := T_iter_uu hn2 (out.at m) m' (Y := fun A s => ex (DD A s)) (fun _ _ _ => (ex_pos _).le)
      h' hw'
    have h3 := T_iter_exp_decay (θ := 1 / 8) hn2 (out.at m) (by norm_num) (by norm_num) m' A' s' h' hw'
    simp only [Fintype.card_fin] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (uu_nonneg (n := n) s')
    have h5 := uu_le (n := n) s'
    have h6 : 0 ≤ q * ex (DD A' s') := mul_nonneg hq0 (ex_pos _).le
    change _ ≤ uu n s' * (q * ex (DD A' s') + Kr 3) at h4
    change _ ≤ uu n s' * (itr T (out.at m) m' fun A s => Real.exp (1 / 8 * DD A s)) A' s' at h2
    nlinarith
  rw [hmm, itr_add]
  have h2 := T_iter_mono hn2 out m h1 A s h hw
  rw [T_iter_comb out m q (Kr 3) 0 0 (fun A' s' => ex (DD A' s')) (fun _ s' => uu n s')
    (fun _ _ => 0) (fun _ _ => 0)] at h2
  rw [← hmm]
  refine h2.trans ?_
  have h3 := meet3 hn hnM out m h hw hs
  have h4 := T_iter_exp (θ := 1 / 8) hn2 out (by norm_num) (by norm_num) m h hw
  simp only [Fintype.card_fin] at h4
  change (itr T out m fun A' s' => ex (DD A' s')) A s ≤ ex (DD A s) + Kr 3 at h4
  have h5 : (itr T out m fun _ s' => uu n s') A s ≤ 256 * Cm * G0 A s / tt n w := by
    refine h3.trans ?_
    rw [div_le_div_iff₀ htm htw]
    have h6 : Cm * (gp M s + 1 + DD A s) ≤ Cm * (128 * G0 A s) := by gcongr
    have h7 : 0 ≤ Cm * (128 * G0 A s) := by positivity
    calc Cm * (gp M s + 1 + DD A s) * tt n w ≤ Cm * (128 * G0 A s) * (2 * tt n m) :=
          mul_le_mul h6 ht2 htw.le h7
      _ = _ := by ring
  have h6 : q ≤ 2 / tt n w := by
    rw [le_div_iff₀ htw]
    have := mul_le_mul_of_nonneg_left ht3 hq0
    have h7 := decay n m'
    rw [← hq] at h7
    linarith
  have h7 : q * (itr T out m fun A' s' => ex (DD A' s')) A s ≤
      2 / tt n w * ((1 + Kr 3) * G0 A s) := by
    have h8 : (itr T out m fun A' s' => ex (DD A' s')) A s ≤ (1 + Kr 3) * G0 A s := by
      refine h4.trans ?_
      nlinarith
    refine (mul_le_mul_of_nonneg_left h8 hq0).trans ?_
    gcongr
  have h8 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ Kr 3)
  have h9 : Cu * G0 A s / tt n w = Kr 3 * (256 * Cm * G0 A s / tt n w) +
      2 / tt n w * ((1 + Kr 3) * G0 A s) := by unfold Cu; ring
  rw [h9]
  linarith

/-- The size of the start, with a greater weight. -/
noncomputable def G1 (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  gp M s + Real.exp (1 / 4 * DD A s)

lemma G0_le_G1 (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : G0 A s ≤ G1 A s := by
  have := DD_nonneg A s
  unfold G0 G1 ex
  gcongr; norm_num

/-- The constant for the weighted way. -/
noncomputable def Cx : ℝ := 2 * Cw3 * (128 * Cm) + 2 * Cw3 * (1 + Kr 3) + 2 * Kr 3 * Ch + 4 * Cw3

lemma Ch_nonneg : 0 ≤ Ch := by
  have h1 := Cs_nonneg; have h2 := Cm_pos; have h3 := Kr_ge 3
  unfold Ch; positivity

lemma Cx_pos : 0 < Cx := by
  have h1 := Cw3_pos; have h2 := Cm_pos; have h3 := Kr_ge 3; have h4 := Ch_nonneg
  unfold Cx; positivity

lemma wT_alg {C Cm K Ch q u U E H W G t t' g : ℝ} (hC : 0 < C) (hCm : 0 < Cm) (hK : 1 ≤ K)
    (hCh : 0 ≤ Ch) (hG : 1 ≤ G) (ht : 1 ≤ t) (ht' : 0 < t') (htt : t' ≤ t)
    (h1 : u * U ≤ 128 * Cm * t' * G) (h2 : E ≤ G + K) (h3 : H ≤ Ch * t' * G)
    (h4 : W ≤ C * (g + G)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqg : q * g ≤ 1) :
    2 * C * u * U + 2 * C * E + 2 * K * H + 2 * q * W ≤
      (2 * C * (128 * Cm) + 2 * C * (1 + K) + 2 * K * Ch + 4 * C) * t * G := by
  have hG0 : 0 ≤ G := by linarith
  have e1 : 128 * Cm * t' * G ≤ 128 * Cm * t * G := by gcongr
  have e2 : Ch * t' * G ≤ Ch * t * G := by gcongr
  have a1 := mul_le_mul_of_nonneg_left (h1.trans e1) (by positivity : 0 ≤ 2 * C)
  have a2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * C)
  have a3 := mul_le_mul_of_nonneg_left (h3.trans e2) (by positivity : 0 ≤ 2 * K)
  have a4 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * q)
  have h11 : 1 ≤ t * G := by nlinarith
  have h12 : G ≤ t * G := by nlinarith
  have h5 : G + K ≤ (1 + K) * (t * G) := by nlinarith
  have a5 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * C)
  have h6 : q * (g + G) ≤ 2 * (t * G) := by nlinarith
  have a6 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * C)
  linarith

theorem way_uu_ex (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (a : Fin 3) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    (itr T out w fun A s' => uu n s' * wT a ((s a).rest / M) A s') A s ≤
      Cx * tt n w * G1 A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hCm := Cm_pos
  have hK := Kr_ge 3
  have hC := Cw3_pos
  have hCh := Ch_nonneg
  obtain ⟨hG1, hG2⟩ := G0_ge (n := n) (A := A) (M := M) hs
  have hG3 := G0_le_G1 A s
  have hgp := gp_nonneg (M := M) hs
  have hG4 : Real.exp (1 / 4 * DD A s) ≤ G1 A s := by unfold G1; linarith
  obtain ⟨m, m', hmm, hm1, hm2, ht1, ht2, ht3, ht4⟩ := halves n w
  have htm := tt_pos n m
  have htw := one_le_tt n w
  set r : ℝ := (s a).rest / M with hr
  set q := (1 - 1 / (n : ℝ)) ^ m' with hq
  have hq0 : 0 ≤ q := pow_nonneg (one_sub_inv n).1 _
  have h1 : ∀ (A' : Fin n → Finset (Fin M)) (s' : Fin 3 → Walker), Ok A' s' → Wf s' →
      (itr T (out.at m) m' fun A s => uu n s * wT a r A s) A' s' ≤
        2 * Cw3 * (m' / n) * uu n s' + 2 * Cw3 * Real.exp (1 / 4 * DD A' s') +
        2 * Kr 3 * (uu n s' * way (M := M) a r s') + 2 * q * wT a r A' s' := by
    intro A' s' h' hw'
    have hwn : ∀ (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), 0 ≤ wT a r A s :=
      fun A s => mul_nonneg (way_nonneg _ _ _) (ex_pos _).le
    have h2 := T_iter_uu hn2 (out.at m) m' (Y := wT a r) (fun A s _ => hwn A s) h' hw'
    set p : ℝ := (s' a).rest / M with hp
    have h3 := T_iter_mono hn2 (out.at m) m' (B := wT a r)
      (B' := fun A s'' => (fun A s'' => 2 * wT a p A s'') A s'' +
        (fun A s'' => 2 * (p - r) ^ 2 * (fun A s'' => ex (DD A s'')) A s'') A s'')
      (fun A s'' _ _ => by
        have := way_split (M := M) a r p s'' (e := 1) (by norm_num)
        have h4 := mul_le_mul_of_nonneg_right this (ex_pos (DD A s'')).le
        unfold wT
        norm_num at h4 ⊢; linarith) A' s' h' hw'
    rw [T_iter_add, T_iter_mul, T_iter_mul] at h3
    have h4 := weighted3 hn16 hnM (out.at m) m' a h' hw'
    rw [← hp] at h4
    have h5 := T_iter_exp_decay (θ := 1 / 8) hn2 (out.at m) (by norm_num) (by norm_num) m' A' s' h' hw'
    simp only [Fintype.card_fin] at h5
    change (itr T (out.at m) m' fun A s => ex (DD A s)) A' s' ≤ q * ex (DD A' s') + Kr 3 at h5
    have e1 : way (M := M) a r s' = (p - r) ^ 2 := rfl
    have e2 : wT a r A' s' = (p - r) ^ 2 * ex (DD A' s') := rfl
    change _ ≤ 2 * (itr T (out.at m) m' (wT a p)) A' s' +
      2 * (p - r) ^ 2 * (itr T (out.at m) m' fun A s => ex (DD A s)) A' s' at h3
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * (p - r) ^ 2)
    have h7 : (itr T (out.at m) m' (wT a r)) A' s' ≤ 2 * (Cw3 * (m' / n + Real.exp (1 / 4 * DD A' s'))) +
        2 * (p - r) ^ 2 * (q * ex (DD A' s') + Kr 3) := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (uu_nonneg (n := n) s')
    have h9 := uu_le (n := n) s'
    have h10 : 0 ≤ 2 * Cw3 * Real.exp (1 / 4 * DD A' s') := by positivity
    have h11 : 0 ≤ 2 * q * ((p - r) ^ 2 * ex (DD A' s')) := by
      have := ex_pos (DD A' s'); positivity
    have h12 := mul_le_mul_of_nonneg_right h9 h10
    have h13 := mul_le_mul_of_nonneg_right h9 h11
    rw [e1, e2]
    linarith
  rw [hmm, itr_add]
  have h2 := T_iter_mono hn2 out m h1 A s h hw
  rw [T_iter_comb out m (2 * Cw3 * (m' / n)) (2 * Cw3) (2 * Kr 3) (2 * q)
    (fun _ s' => uu n s') (fun A' s' => Real.exp (1 / 4 * DD A' s'))
    (fun _ s' => uu n s' * way (M := M) a r s') (wT a r)] at h2
  rw [← hmm]
  refine h2.trans ?_
  have h3 := meet3 hn hnM out m h hw hs
  have h4 := T_iter_exp (θ := 1 / 4) hn2 out (by norm_num) (by norm_num) m h hw
  simp only [Fintype.card_fin] at h4
  have h5 := way_uu hn hnM out a h hw hs m
  rw [← hr] at h5
  have h6 := weighted3 hn16 hnM out m a h hw
  rw [← hr] at h6
  have hU := uu_iter_nonneg hn2 out m h hw
  have h7 : (m' : ℝ) / n * (itr T out m fun _ s' => uu n s') A s ≤
      128 * Cm * tt n m * G1 A s := by
    have h8 : (itr T out m fun _ s' => uu n s') A s ≤ 128 * Cm * G1 A s / tt n m := by
      refine h3.trans ?_
      rw [show 128 * Cm * G1 A s = Cm * (128 * G1 A s) by ring]
      have : gp M s + 1 + DD A s ≤ 128 * G1 A s := by linarith
      gcongr
    calc (m' : ℝ) / n * (itr T out m fun _ s' => uu n s') A s
        ≤ tt n m ^ 2 * (128 * Cm * G1 A s / tt n m) := mul_le_mul ht4 h8 hU (by positivity)
      _ = _ := by field_simp
  have h8 : Ch * tt n m * G0 A s ≤ Ch * tt n m * G1 A s := by gcongr
  have h9 := decay n m'
  rw [← hq] at h9
  have h10 : (0 : ℝ) ≤ m' / n := by positivity
  have h11 : (m : ℝ) / n ≤ m' / n := by gcongr
  have h12 : q * ((m : ℝ) / n) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h11 hq0
    linarith
  have h13 : Cw3 * ((m : ℝ) / n + Real.exp (1 / 4 * DD A s)) ≤ Cw3 * (m / n + G1 A s) := by
    gcongr
  exact wT_alg hC hCm hK hCh (by linarith) htw htm ht1 h7 (h4.trans (by linarith)) (h5.trans h8)
    (h6.trans h13) hq0 (pow_le_one₀ (one_sub_inv n).1 (one_sub_inv n).2) h12

/-- The constant of the three together. -/
noncomputable def Cz : ℝ := 3 * Cx + 2 * Cu

lemma Cz_pos : 0 < Cz := by have := Cx_pos; have := Cu_pos; unfold Cz; positivity

/-- **All in one.** -/
theorem all_in_one (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) (z : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    (itr T out w fun A s' => uu n s' * ((way (M := M) 0 z s' +
        way (M := M) 1 ((s 1).rest / M) s' + tt n w ^ 2) * ex (DD A s'))) A s ≤
      Cz * (tt n w * G1 A s + way (M := M) 0 z s * G0 A s / tt n w) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have htw := one_le_tt n w
  have hCx := Cx_pos
  have hCu := Cu_pos
  obtain ⟨hG1, hG2⟩ := G0_ge (n := n) (A := A) (M := M) hs
  have hG3 := G0_le_G1 A s
  set p : ℝ := (s 0).rest / M with hp
  set r : ℝ := (s 1).rest / M with hr
  have h1 := T_iter_mono hn2 out w (A := A) (s := s) (B := fun A s' => uu n s' * ((way (M := M) 0 z s' +
        way (M := M) 1 r s' + tt n w ^ 2) * ex (DD A s')))
      (B' := fun A s' => 2 * (uu n s' * wT 0 p A s') + 1 * (uu n s' * wT 1 r A s') +
        (2 * (p - z) ^ 2 + tt n w ^ 2) * (uu n s' * ex (DD A s')) + 0 * 0) (fun A s' _ _ => by
    have h2 := way_split (M := M) 0 z p s' (e := 1) (by norm_num)
    norm_num at h2
    have h3 := uu_nonneg (n := n) s'
    have h4 := ex_pos (DD A s')
    have h5 : (way (M := M) 0 z s' + way (M := M) 1 r s' + tt n w ^ 2) * ex (DD A s') ≤
      (2 * (p - z) ^ 2 + 2 * way (M := M) 0 p s' + way (M := M) 1 r s' + tt n w ^ 2) *
        ex (DD A s') := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h5 h3
    refine h6.trans (le_of_eq ?_)
    unfold wT; ring) h hw
  rw [T_iter_comb out w 2 1 (2 * (p - z) ^ 2 + tt n w ^ 2) 0 (fun A s' => uu n s' * wT 0 p A s')
    (fun A s' => uu n s' * wT 1 r A s') (fun A s' => uu n s' * ex (DD A s'))
    (fun _ _ => 0)] at h1
  have h2 := way_uu_ex hn hnM out 0 w h hw hs
  have h3 := way_uu_ex hn hnM out 1 w h hw hs
  have h4 := ex_uu hn hnM out w h hw hs
  rw [← hp] at h2
  rw [← hr] at h3
  refine h1.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * (p - z) ^ 2 + tt n w ^ 2)
  have h6 : (2 * (p - z) ^ 2 + tt n w ^ 2) * (Cu * G0 A s / tt n w) =
      2 * Cu * ((p - z) ^ 2 * G0 A s / tt n w) + Cu * tt n w * G0 A s := by
    have : tt n w ≠ 0 := by positivity
    field_simp
  have h7 : Cu * tt n w * G0 A s ≤ Cu * tt n w * G1 A s := by gcongr
  have h8 : way (M := M) 0 z s = (p - z) ^ 2 := rfl
  rw [h8]
  have h9 : 0 ≤ (p - z) ^ 2 * G0 A s / tt n w := by positivity
  have h10 : 0 ≤ tt n w * G1 A s := by
    have : 0 ≤ G1 A s := by linarith
    positivity
  have h11 := mul_nonneg hCx.le h9
  have h12 := mul_nonneg hCu.le h10
  unfold Cz
  linarith

end Coin
