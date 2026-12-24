import conjectures.hibbard_deletion_coin.Weight

/-! The bound for three walkers once more, now with a smaller weight at the end. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- A smaller weight. -/
noncomputable def e16 (d : ℝ) : ℝ := Real.exp (1 / 16 * d)

lemma e16_pos (d : ℝ) : 0 < e16 d := Real.exp_pos _

lemma one_le_e16 {d : ℝ} (h : 0 ≤ d) : 1 ≤ e16 d := Real.one_le_exp (by positivity)

lemma one_add_le_e16 {d : ℝ} (h : 0 ≤ d) : 1 + d ≤ 16 * e16 d := by
  have := Real.add_one_le_exp (1 / 16 * d)
  unfold e16; linarith

lemma e16_mono {d d' : ℝ} (h : d ≤ d') : e16 d ≤ e16 d' := by unfold e16; gcongr

lemma e16_sq (d : ℝ) : e16 d * e16 d = ex d := by
  unfold e16 ex; rw [← Real.exp_add]; ring_nf

lemma e16_le_ex {d : ℝ} (h : 0 ≤ d) : e16 d ≤ ex d := by
  unfold e16 ex; gcongr; norm_num

/-- The size of the start, with a smaller weight. -/
noncomputable def Ge (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  gp M s + e16 (DD A s)

lemma Ge_ge {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : (s 1).loc ≤ (s 2).loc) :
    1 ≤ Ge A s ∧ gp M s + 1 + DD A s ≤ 16 * Ge A s := by
  have h1 := gp_nonneg (M := M) hs
  have h2 := one_le_e16 (DD_nonneg A s)
  have h3 := one_add_le_e16 (DD_nonneg A s)
  unfold Ge
  constructor <;> linarith

/-- The constant for the smaller weight. -/
noncomputable def Cv16 : ℝ := 32 * Cm * Kr 3 + 2 * (1 + Kr 3)

lemma Cv16_pos : 0 < Cv16 := by
  have h1 := Cm_pos; have h2 := Kr_ge 3; unfold Cv16; positivity

lemma e16_uu (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    (itr T out w fun A s => uu n s * e16 (DD A s)) A s ≤ Cv16 * Ge A s / tt n w := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hCm := Cm_pos
  have hK := Kr_ge 3
  obtain ⟨hG1, hG2⟩ := Ge_ge (n := n) (A := A) (M := M) hs
  have hG3 : e16 (DD A s) ≤ Ge A s := by
    unfold Ge; have := gp_nonneg (M := M) hs; linarith
  obtain ⟨m, m', hmm, hm1, hm2, ht1, ht2, ht3, ht4⟩ := halves n w
  have htm := tt_pos n m
  have htw := tt_pos n w
  set q := (1 - 1 / (n : ℝ)) ^ m' with hq
  have hq0 : 0 ≤ q := pow_nonneg (one_sub_inv n).1 _
  have h1 : ∀ (A' : Fin n → Finset (Fin M)) (s' : Fin 3 → Walker), Ok A' s' → Wf s' →
      (itr T (out.at m) m' fun A s => uu n s * e16 (DD A s)) A' s' ≤
        q * e16 (DD A' s') + Kr 3 * uu n s' + 0 * 0 + 0 * 0 := by
    intro A' s' h' hw'
    have h2 := T_iter_uu hn2 (out.at m) m' (Y := fun A s => e16 (DD A s)) (fun _ _ _ => (e16_pos _).le)
      h' hw'
    have h3 := T_iter_exp_decay (θ := 1 / 16) hn2 (out.at m) (by norm_num) (by norm_num) m' A' s' h' hw'
    simp only [Fintype.card_fin] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (uu_nonneg (n := n) s')
    have h5 := uu_le (n := n) s'
    have h6 : 0 ≤ q * e16 (DD A' s') := mul_nonneg hq0 (e16_pos _).le
    change _ ≤ uu n s' * (q * e16 (DD A' s') + Kr 3) at h4
    change _ ≤ uu n s' * (itr T (out.at m) m' fun A s => Real.exp (1 / 16 * DD A s)) A' s' at h2
    nlinarith
  rw [hmm, itr_add]
  have h2 := T_iter_mono hn2 out m h1 A s h hw
  rw [T_iter_comb out m q (Kr 3) 0 0 (fun A' s' => e16 (DD A' s')) (fun _ s' => uu n s')
    (fun _ _ => 0) (fun _ _ => 0)] at h2
  rw [← hmm]
  refine h2.trans ?_
  have h3 := meet3 hn hnM out m h hw hs
  have h4 := T_iter_exp (θ := 1 / 16) hn2 out (by norm_num) (by norm_num) m h hw
  simp only [Fintype.card_fin] at h4
  change (itr T out m fun A' s' => e16 (DD A' s')) A s ≤ e16 (DD A s) + Kr 3 at h4
  have h5 : (itr T out m fun _ s' => uu n s') A s ≤ 32 * Cm * Ge A s / tt n w := by
    refine h3.trans ?_
    rw [div_le_div_iff₀ htm htw]
    have h6 : Cm * (gp M s + 1 + DD A s) ≤ Cm * (16 * Ge A s) := by gcongr
    have h7 : 0 ≤ Cm * (16 * Ge A s) := by positivity
    calc Cm * (gp M s + 1 + DD A s) * tt n w ≤ Cm * (16 * Ge A s) * (2 * tt n m) :=
          mul_le_mul h6 ht2 htw.le h7
      _ = _ := by ring
  have h6 : q ≤ 2 / tt n w := by
    rw [le_div_iff₀ htw]
    have := mul_le_mul_of_nonneg_left ht3 hq0
    have h7 := decay n m'
    rw [← hq] at h7
    linarith
  have h7 : q * (itr T out m fun A' s' => e16 (DD A' s')) A s ≤
      2 / tt n w * ((1 + Kr 3) * Ge A s) := by
    have h8 : (itr T out m fun A' s' => e16 (DD A' s')) A s ≤ (1 + Kr 3) * Ge A s := by
      refine h4.trans ?_
      nlinarith
    refine (mul_le_mul_of_nonneg_left h8 hq0).trans ?_
    gcongr
  have h8 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ Kr 3)
  have h9 : Cv16 * Ge A s / tt n w = Kr 3 * (32 * Cm * Ge A s / tt n w) +
      2 / tt n w * ((1 + Kr 3) * Ge A s) := by unfold Cv16; ring
  rw [h9]
  linarith

lemma Ge_le_G1 (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : Ge A s ≤ G1 A s := by
  have := DD_nonneg A s
  unfold Ge G1 e16
  gcongr; norm_num

/-- The constant of the three together. -/
noncomputable def Cz16 : ℝ := 3 * Cx + 2 * Cv16

lemma Cz16_pos : 0 < Cz16 := by
  have := Cx_pos; have := Cv16_pos; unfold Cz16; positivity

/-- **All in one**, with the smaller weight. -/
theorem all16 (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) (z : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    (itr T out w fun A s' => uu n s' * ((way (M := M) 0 z s' +
        way (M := M) 1 ((s 1).rest / M) s' + tt n w ^ 2) * e16 (DD A s'))) A s ≤
      Cz16 * (tt n w * G1 A s + way (M := M) 0 z s * Ge A s / tt n w) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have htw := one_le_tt n w
  have hCx := Cx_pos
  have hCu := Cv16_pos
  obtain ⟨hG1, hG2⟩ := Ge_ge (n := n) (A := A) (M := M) hs
  have hG3 := Ge_le_G1 A s
  set p : ℝ := (s 0).rest / M with hp
  set r : ℝ := (s 1).rest / M with hr
  have h1 := T_iter_mono hn2 out w (A := A) (s := s) (B := fun A s' => uu n s' * ((way (M := M) 0 z s' +
        way (M := M) 1 r s' + tt n w ^ 2) * e16 (DD A s')))
      (B' := fun A s' => 2 * (uu n s' * wT 0 p A s') + 1 * (uu n s' * wT 1 r A s') +
        (2 * (p - z) ^ 2 + tt n w ^ 2) * (uu n s' * e16 (DD A s')) + 0 * 0) (fun A s' _ _ => by
    have h2 := way_split (M := M) 0 z p s' (e := 1) (by norm_num)
    norm_num at h2
    have h3 := uu_nonneg (n := n) s'
    have h4 := e16_pos (DD A s')
    have h5 : (way (M := M) 0 z s' + way (M := M) 1 r s' + tt n w ^ 2) * e16 (DD A s') ≤
      (2 * (p - z) ^ 2 + 2 * way (M := M) 0 p s' + way (M := M) 1 r s' + tt n w ^ 2) *
        e16 (DD A s') := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h5 h3
    have h7 := e16_le_ex (DD_nonneg A s')
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg h3 (way_nonneg (M := M) 0 p s'))
    have h9 := mul_le_mul_of_nonneg_left h7 (mul_nonneg h3 (way_nonneg (M := M) 1 r s'))
    refine h6.trans ?_
    unfold wT
    linarith) h hw
  rw [T_iter_comb out w 2 1 (2 * (p - z) ^ 2 + tt n w ^ 2) 0 (fun A s' => uu n s' * wT 0 p A s')
    (fun A s' => uu n s' * wT 1 r A s') (fun A s' => uu n s' * e16 (DD A s'))
    (fun _ _ => 0)] at h1
  have h2 := way_uu_ex hn hnM out 0 w h hw hs
  have h3 := way_uu_ex hn hnM out 1 w h hw hs
  have h4 := e16_uu hn hnM out w h hw hs
  rw [← hp] at h2
  rw [← hr] at h3
  refine h1.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * (p - z) ^ 2 + tt n w ^ 2)
  have h6 : (2 * (p - z) ^ 2 + tt n w ^ 2) * (Cv16 * Ge A s / tt n w) =
      2 * Cv16 * ((p - z) ^ 2 * Ge A s / tt n w) + Cv16 * tt n w * Ge A s := by
    have : tt n w ≠ 0 := by positivity
    field_simp
  have h7 : Cv16 * tt n w * Ge A s ≤ Cv16 * tt n w * G1 A s := by gcongr
  have h8 : way (M := M) 0 z s = (p - z) ^ 2 := rfl
  rw [h8]
  have h9 : 0 ≤ (p - z) ^ 2 * Ge A s / tt n w := by positivity
  have h10 : 0 ≤ tt n w * G1 A s := by
    have : 0 ≤ G1 A s := by linarith
    positivity
  have h11 := mul_nonneg hCx.le h9
  have h12 := mul_nonneg hCu.le h10
  unfold Cz16
  linarith

end Coin
