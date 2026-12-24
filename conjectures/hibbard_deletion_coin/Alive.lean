import conjectures.hibbard_deletion_coin.Contact
import conjectures.hibbard_deletion_coin.Gap2

/-! Two far walkers have no contact for a long time, with a good chance. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- Compare two contact parts, also with different moves at the contact. -/
lemma TC_mono (hn : 2 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι] {tr tr' : Bool}
    {out : Way} {u v : ι} {e : Bool}
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s)
    (hh : ∀ a b A3 zp zm zv, L3 (s a).loc (s v).loc e A A3 zp zm zv →
      isC u v e (slot n (s a).loc) b zp zm s →
      B (update A3 (slot n (s a).loc) univ) (stt tr out u v e (slot n (s a).loc) b zp zm zv s) ≤
      B' (update A3 (slot n (s a).loc) univ) (stt tr' out u v e (slot n (s a).loc) b zp zm zv s)) :
    TT 0 1 tr out u v e B A s ≤ TT 0 1 tr' out u v e B' A s := by
  unfold TT
  gcongr with j _
  split_ifs with hj
  · have h3 := hj.choose_spec
    refine rv_mono hn h.ne (h.occ _) (h.occ v) fun A3 zp zm zv hl => ?_
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (out.wt_nonneg _)
    split_ifs with hc
    · rw [one_mul, one_mul]
      have := hh hj.choose b _ _ _ _ hl (by rw [h3]; exact hc)
      rwa [h3] at this
    · rw [zero_mul, zero_mul]
  · rw [zero_mul, zero_mul]

lemma TT_sum {κ : Type*} (s' : Finset κ) (κ0 κ1 : ℝ) (tr : Bool) (out : Way) (u v : Fin 2)
    (e : Bool) (B : κ → (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) :
    TT κ0 κ1 tr out u v e (fun A s => ∑ k ∈ s', B k A s) =
      fun A s => ∑ k ∈ s', TT κ0 κ1 tr out u v e (B k) A s := by
  classical
  induction s' using Finset.induction_on with
  | empty =>
    funext A s
    simp only [sum_empty]
    have := TT_mul κ0 κ1 tr out u v e 0 (fun _ _ => (0 : ℝ)) A s
    simpa using this
  | insert a t ha ih =>
    funext A s
    simp only [sum_insert ha]
    rw [TT_add, ih]

lemma fc_succ (out : Way) (e : Bool) (w : ℕ)
    (B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) :
    fc out e (w + 1) B = fun A s => TT 0 1 true out 0 1 e B A s +
      TT 1 0 true out 0 1 e (fc out.sw e w B) A s := by
  funext A s
  have h1 : fc out.sw e w B = fun A s => ∑ k ∈ range w,
      (itr (fun o => TT 1 0 true o 0 1 e) out.sw k (TT 0 1 true (out.sw.at k) 0 1 e B)) A s := rfl
  rw [h1, TT_sum]
  unfold fc
  rw [sum_range_succ', add_comm]
  rfl

/-- The two walkers as lower and upper walker. -/
def duo (e : Bool) : Fin 2 → Fin 2 := tri e ∘ two

lemma duo_surj (e : Bool) : Surjective (duo e) := by cases e <;> decide

/-- The mean gap does not drift. -/
lemma gq_drift (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) (e : Bool) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : Ok A s) :
    |E out w (fun _ s' => gq M e s') A s - gq M e s| ≤ 2000000 * (3 + DD A s) := by
  have h1 := gap_drift hn hnM out w (h.comp (duo e))
  have h2 : ∀ s' : Fin 2 → Walker, ((((s' ∘ duo e) 1).loc : ℝ) - ((s' ∘ duo e) 0).loc) / M =
      gq M e s' := by
    intro s'; unfold gq; cases e <;> simp [duo, tri, two, sg]
  have h3 : DD A (s ∘ duo e) = DD A s := by unfold DD; rw [slots_comp (duo_surj e)]
  rw [h2, h3, ← E_comp out w gapF (duo e) A s] at h1
  have h4 : (fun (c : Fin n → Fin M) (s' : Fin 2 → Walker) => gapF c (s' ∘ duo e)) =
      fun _ s' => gq M e s' := by funext c s'; exact h2 s'
  rwa [h4] at h1

lemma one_add_le_fx {θ : ℝ} (h0 : 0 < θ) {d : ℝ} (hd : 0 ≤ d) :
    1 + d ≤ (1 + 1 / θ) * Real.exp (θ * d) := by
  have h1 := Real.add_one_le_exp (θ * d)
  have h2 : 1 ≤ Real.exp (θ * d) := Real.one_le_exp (by positivity)
  have h3 : d = 1 / θ * (θ * d) := by field_simp
  have h4 : 1 / θ * (θ * d) ≤ 1 / θ * Real.exp (θ * d) := by gcongr; linarith
  rw [← h3] at h4
  linarith

/-- The fair gap against the gap without a contact. -/
lemma gap_split (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) {e : Bool} {θ : ℝ} (h0 : 0 < θ)
    (r : ℕ) : ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
      E out r (fun _ s' => gq M e s') A s ≤
        (itr (fun o => TT 1 0 true o 0 1 e) out r fun _ s' => gq M e s') A s +
          2 * 10 ^ 7 * (1 + 1 / θ) * fc out e r (fx θ) A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (M := M) hn3 out (u := (0 : Fin 2)) (v := 1) (by decide) e
  have hM := M_pos' (M := M)
  set K : ℝ := 2 * 10 ^ 7 * (1 + 1 / θ) with hK
  induction r generalizing out with
  | zero =>
    intro A s h
    rw [E_zero, cav_const h.ok.ne]
    simp [fc, itr_zero]
  | succ r ih =>
    intro A s h
    rw [← TT_fair hn2 out 0 1 e r _ h.ok, TT_split, ← TT_kill, itr_succ, fc_succ]
    have h1 := TT_class hn2 zero_le_one le_rfl hcl (ih out.sw hcl) h
    rw [TT_add, TT_mul] at h1
    have h2 : TT 0 1 false out 0 1 e (E out.sw r fun _ s' => gq M e s') A s ≤
        TT 0 1 true out 0 1 e (fun A s => K * fx θ A s) A s := by
      refine TC_mono hn2 h.ok fun a b A3 zp zm zv hl hc => ?_
      have g1 := (h.gap (by decide) false out b hl).2.2.2.2 hc
      have g2 := gq_drift hn hnM out.sw e r
        (h.ok.stt hn3 false out (u := (0 : Fin 2)) (v := 1) b hl)
      have g3 := (DD_stt (A3 := A3) h.ok false out 0 1 a e b zp zm zv).2
      have g4 := (DD_stt (A3 := A3) h.ok true out 0 1 a e b zp zm zv).1
      have g5 := hl.len (s := s) hnM (by simp only [Fintype.card_fin]; omega)
      have hd := D3_nonneg A3 s (s a).loc (s 1).loc e zp zm zv
      set d := D3 A3 s (s a).loc (s 1).loc e zp zm zv
      have g6 : gq M e (stt false out 0 1 e (slot n (s a).loc) b zp zm zv s) ≤ 3 * (1 + 2 * d) := by
        unfold gq
        have : (((sg e * ((stt false out 0 1 e (slot n (s a).loc) b zp zm zv s 1).loc -
            (stt false out 0 1 e (slot n (s a).loc) b zp zm zv s 0).loc) : ℤ) : ℝ)) ≤
            zp + zm + zv := by exact_mod_cast g1
        calc _ ≤ ((zp : ℝ) + zm + zv) / M := div_le_div_of_nonneg_right this hM.le
          _ = (zp : ℝ) / M + zm / M + zv / M := by ring
          _ ≤ _ := by linarith [g5.1, g5.2.1, g5.2.2]
      have g7 := (abs_le.1 g2).2
      have g8 := one_add_le_fx h0 hd
      have g9 : Real.exp (θ * d) ≤ fx θ (update A3 (slot n (s a).loc) univ)
          (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) := by
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left g4 h0.le)
      have g10 : K * Real.exp (θ * d) ≤ K * fx θ (update A3 (slot n (s a).loc) univ)
          (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) := by gcongr
      have g11 : 2 * 10 ^ 7 * (1 + d) ≤ K * Real.exp (θ * d) := by
        rw [hK, mul_assoc (2 * 10 ^ 7 : ℝ)]
        exact mul_le_mul_of_nonneg_left g8 (by norm_num)
      linarith
    rw [TT_mul] at h2
    simp only
    linarith

/-- Cauchy and Schwarz for the killed walkers. -/
lemma kill_cs (hn : 3 ≤ n) (out : Way) {e : Bool} (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) (l : ℝ) :
    2 * l * (itr (fun o => TT 1 0 true o 0 1 e) out r fun _ s' => gq M e s') A s -
      l ^ 2 * E out r (fun _ s' => gq M e s' ^ 2) A s ≤
      (itr (fun o => TT 1 0 true o 0 1 e) out r fun _ _ => 1) A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  have h1 := kill_le_E hn out 0 1 e (B := fun _ s' => gq M e s' ^ 2)
    (F := fun _ s' => gq M e s' ^ 2) (fun _ _ => sq_nonneg _)
    (fun A s hs => (cav_const hs.ne _).ge) r h.ok h.wf
  have h2 := TT_iter_class hn2 zero_le_one le_rfl hcl r
    (B := fun _ s' => 2 * l * gq M e s') (B' := fun _ s' => 1 + l ^ 2 * gq M e s' ^ 2)
    (fun A s _ => by nlinarith [sq_nonneg (l * gq M e s - 1)]) A s h
  rw [TT_iter_add, TT_iter_mul, TT_iter_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg l)
  linarith

/-- **Far walkers.** -/
theorem alive_far : ∃ L : ℕ, ∃ c : ℝ, 1 ≤ L ∧ 0 < c ∧ c ≤ 1 ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N0 ≤ n → n ≤ M → ∀ (out : Way) (e : Bool) (r : ℕ) (A : Fin n → Finset (Fin M))
      (s : Fin 2 → Walker), PC 0 1 e A s → (L : ℝ) ≤ gq M e s → DD A s ≤ 1 / 2 →
        c / tt n r ≤ (itr (fun o => TT 1 0 true o 0 1 e) out r fun _ _ => 1) A s := by
  obtain ⟨C, hC1, hC⟩ := first_contact (θ := 1 / 40) (by norm_num) (by norm_num)
  have hCg : 0 < Cg := by
    unfold Cg; have := Cg0_pos; have := Cm_pos; have := Kr_ge 3; positivity
  set K : ℝ := 2 * 10 ^ 7 * (1 + 1 / (1 / 40 : ℝ)) with hK
  have hK0 : 0 < K := by rw [hK]; norm_num
  obtain ⟨L, hL⟩ := exists_nat_ge (4 * (10 ^ 7 + K) + (8 * (K * C)) ^ 2 + 2)
  set Q := 3 * Cg + 2 with hQ
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  refine ⟨L, 1 / (4 * Q), ?_, by positivity, ?_, ?_⟩
  · have : (1 : ℝ) ≤ L := by nlinarith [sq_nonneg (8 * (K * C))]
    exact_mod_cast this
  · rw [div_le_one (by positivity)]; linarith
  intro n M _ _ hn hnM out e r A s h hg hD
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hD0 := DD_nonneg A s
  have ht := tt_pos n r
  have ht1 := one_le_tt n r
  set g := gq M e s with hgdef
  have h1 := gap_split hn16 hnM out (e := e) (θ := 1 / 40) (by norm_num) r A s h
  have h2 := (hC n M hn hnM out e r A s h).1
  have h3 := (abs_le.1 (gq_drift hn16 hnM out e r h.ok)).1
  have h4 := gq_sq hn hnM out r h
  have h5 := kill_cs (by have := N0_ge'; omega) out r h (1 / (2 * Q * tt n r * g))
  rw [← hgdef] at h2 h3 h4
  rw [← hK] at h1
  set ψ := (itr (fun o => TT 1 0 true o 0 1 e) out r fun _ s' => gq M e s') A s
  set E2 := E out r (fun _ s' => gq M e s' ^ 2) A s
  have hfx : fx (1 / 40) A s ≤ 2 := by
    unfold fx
    have h6 : Real.exp (1 / 40 * DD A s) ≤ Real.exp (1 / 2) := by gcongr; linarith
    have h7 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h8 := Real.exp_one_lt_d9
    have h9 := Real.exp_pos (1 / 2)
    nlinarith
  have hg1 : 4 * (10 ^ 7 + K) + (8 * (K * C)) ^ 2 + 2 ≤ g := hL.trans hg
  have hg0 : 2 ≤ g := by nlinarith [sq_nonneg (8 * (K * C))]
  have hKC : 0 < K * C := by positivity
  have hψ : g / 2 ≤ ψ := by
    have h6 : √(g + 1 + DD A s) ≤ 2 * √g := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]; linarith
    have h7 : √g ^ 2 = g := Real.sq_sqrt (by linarith)
    have h8 : K * fc out e r (fx (1 / 40)) A s ≤ K * (2 / 4 + C * (2 * √g)) := by
      gcongr
      refine h2.trans ?_
      gcongr
    have h9 : 8 * (K * C) ≤ √g := by
      apply Real.le_sqrt_of_sq_le; linarith
    have h10 : 8 * (K * C) * √g ≤ g := by
      calc 8 * (K * C) * √g ≤ √g * √g := by gcongr
        _ = g := by rw [← sq]; exact h7
    have h11 : K * (2 / 4 + C * (2 * √g)) = K / 2 + 8 * (K * C) * √g / 4 := by ring
    have h12 := sq_nonneg (8 * (K * C))
    rw [h11] at h8
    clear_value K g ψ
    generalize E out r (fun _ s' => gq M e s') A s = X1 at h1 h3
    generalize K * fc out e r (fx (1 / 40)) A s = X2 at h1 h8
    generalize 8 * (K * C) * √g = X3 at h8 h10
    generalize (8 * (K * C)) ^ 2 = X4 at hg1 h12
    linarith
  have hE2 : E2 ≤ Q * tt n r * g ^ 2 := by
    have h6 : ex (DD A s) ≤ 2 := by
      unfold ex
      have h6 : Real.exp (1 / 8 * DD A s) ≤ Real.exp (1 / 2) := by gcongr; linarith
      have h7 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h8 := Real.exp_one_lt_d9
      have h9 := Real.exp_pos (1 / 2)
      nlinarith
    refine h4.trans ?_
    have h7 : Cg * tt n r * (g + ex (DD A s)) ≤ Cg * tt n r * (3 * g ^ 2) := by
      gcongr; nlinarith
    have h8 : 1 * g ^ 2 ≤ tt n r * g ^ 2 := by gcongr
    have h9 : Q * tt n r * g ^ 2 = Cg * tt n r * (3 * g ^ 2) + 2 * (tt n r * g ^ 2) := by
      rw [hQ]; ring
    rw [h9]; linarith
  refine le_trans ?_ h5
  have e1 : 2 * (1 / (2 * Q * tt n r * g)) * (g / 2) = 1 / (2 * Q * tt n r) := by field_simp
  have e2 : (1 / (2 * Q * tt n r * g)) ^ 2 * (Q * tt n r * g ^ 2) = 1 / (4 * Q * tt n r) := by
    field_simp; ring
  have h6 : 2 * (1 / (2 * Q * tt n r * g)) * (g / 2) ≤ 2 * (1 / (2 * Q * tt n r * g)) * ψ := by
    gcongr
  have h7 : (1 / (2 * Q * tt n r * g)) ^ 2 * E2 ≤
      (1 / (2 * Q * tt n r * g)) ^ 2 * (Q * tt n r * g ^ 2) := by gcongr
  rw [e1] at h6
  rw [e2] at h7
  have e3 : 1 / (4 * Q) / tt n r = 1 / (2 * Q * tt n r) - 1 / (4 * Q * tt n r) := by
    field_simp; norm_num
  rw [e3]; linarith

end Coin
