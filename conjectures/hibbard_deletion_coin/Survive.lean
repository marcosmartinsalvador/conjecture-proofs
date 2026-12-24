import conjectures.hibbard_deletion_coin.Three

/-! Three walkers: the square of the way of one of them, as long as the other two have not
met, is on average only the square root of the time. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- One if the last two walkers have not met. -/
noncomputable def uu (n : ℕ) [NeZero n] (s : Fin 3 → Walker) : ℝ :=
  if slot n (s 1).loc = slot n (s 2).loc then 0 else 1

lemma uu_nonneg (s : Fin 3 → Walker) : 0 ≤ uu n s := by unfold uu; split_ifs <;> norm_num
lemma uu_le (s : Fin 3 → Walker) : uu n s ≤ 1 := by unfold uu; split_ifs <;> norm_num

/-- The last two walkers. -/
def two : Fin 2 → Fin 3 := ![1, 2]

lemma met3_closed (out : Way) : Closed (n := n) (M := M) out
    (fun A (s : Fin 3 → Walker) => (Ok A s ∧ Wf s) ∧ slot n (s 1).loc = slot n (s 2).loc) := by
  refine ⟨fun h => h.1.1, fun h j hj =>
    ⟨⟨h.1.1.fresh fun hh => hj (mem_slots.2 hh), h.1.2⟩, h.2⟩, ?_⟩
  rintro A s ⟨h1, h2⟩ a b A' z hl
  refine ⟨⟨h1.1.hop out hl, h1.2.mv out _ _⟩, ?_⟩
  by_cases h3 : slot n (s 1).loc = slot n (s a).loc
  · rw [mv_loc_eq out _ h3, mv_loc_eq out _ (h2 ▸ h3)]
    rw [slot_eq_iff] at h2 ⊢
    have : (s 1).loc + sg b * z - ((s 2).loc + sg b * z) = (s 1).loc - (s 2).loc := by ring
    rwa [this]
  · rw [mv_loc_ne out _ h3, mv_loc_ne out _ (h2 ▸ h3)]; exact h2

lemma T_iter_comb (out : Way) (k : ℕ) (c1 c2 c3 c4 : ℝ)
    (B1 B2 B3 B4 : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) :
    (itr T out k fun A s => c1 * B1 A s + c2 * B2 A s + c3 * B3 A s + c4 * B4 A s) A s =
      c1 * (itr T out k B1) A s + c2 * (itr T out k B2) A s + c3 * (itr T out k B3) A s +
        c4 * (itr T out k B4) A s := by
  rw [T_iter_add out k (fun A s => c1 * B1 A s + c2 * B2 A s + c3 * B3 A s)
      (fun A s => c4 * B4 A s), T_iter_add out k (fun A s => c1 * B1 A s + c2 * B2 A s)
      (fun A s => c3 * B3 A s), T_iter_add out k (fun A s => c1 * B1 A s)
      (fun A s => c2 * B2 A s), T_iter_mul, T_iter_mul, T_iter_mul, T_iter_mul]

/-- Once they have met, nothing counts any more. -/
lemma T_iter_uu (hn : 2 ≤ n) (out : Way) (k : ℕ)
    {Y : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ} (hY : ∀ A s, Ok A s → 0 ≤ Y A s)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s) :
    (itr T out k fun A s => uu n s * Y A s) A s ≤ uu n s * (itr T out k Y) A s := by
  by_cases hs : slot n (s 1).loc = slot n (s 2).loc
  · have h1 := T_iter_class hn (met3_closed out) k (B := fun A s => uu n s * Y A s)
      (B' := fun _ _ => 0) (fun A s h => by simp [uu, h.2]) A s ⟨⟨h, hw⟩, hs⟩
    rw [T_iter_const] at h1
    simpa [uu, hs] using h1
  · have h1 := T_iter_mono hn out k (B := fun A s => uu n s * Y A s) (B' := Y)
      (fun A s h _ => by
        have := hY A s h
        have h2 := uu_le (n := n) s
        nlinarith) A s h hw
    simpa [uu, hs] using h1

/-- The unit of length after `w` updates. -/
noncomputable def tt (n w : ℕ) : ℝ := √((w : ℝ) / n + 1)

lemma tt_sq (n w : ℕ) : tt n w ^ 2 = w / n + 1 := Real.sq_sqrt (by positivity)
lemma one_le_tt (n w : ℕ) : 1 ≤ tt n w := by
  rw [tt, Real.one_le_sqrt]; have : (0 : ℝ) ≤ w / n := by positivity
  linarith
lemma tt_pos (n w : ℕ) : 0 < tt n w := lt_of_lt_of_le one_pos (one_le_tt n w)

/-- The constant for the last two walkers. -/
noncomputable def Cm : ℝ := 8 * Cp + 2

lemma Cm_pos : 0 < Cm := by unfold Cm; have := Cp_pos; positivity

/-- The distance of the last two walkers. -/
noncomputable def gp (M : ℕ) (s : Fin 3 → Walker) : ℝ := (((s 2).loc : ℝ) - (s 1).loc) / M

lemma gp_nonneg {s : Fin 3 → Walker} (h : (s 1).loc ≤ (s 2).loc) : 0 ≤ gp M s := by
  have h1 : ((s 1).loc : ℝ) ≤ (s 2).loc := by exact_mod_cast h
  exact div_nonneg (by linarith) (Nat.cast_nonneg M)

lemma T_iter_uu_le (hn : 2 ≤ n) (out : Way) (m : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s) :
    (itr T out m fun _ s => uu n s) A s ≤ 1 := by
  have := T_iter_mono hn out m (B := fun _ s => uu n s) (B' := fun _ _ => 1)
    (fun A s _ _ => uu_le s) A s h hw
  rwa [T_iter_const] at this

lemma meet3 (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (m : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    (itr T out m fun _ s => uu n s) A s ≤ Cm * (gp M s + 1 + DD A s) / tt n m := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hD := DD_nonneg A s
  have hg := gp_nonneg (M := M) hs
  have hC := Cp_pos
  have ht := tt_pos n m
  have hsq := tt_sq n m
  rw [le_div_iff₀ ht]
  by_cases hm : m ≤ n
  · have h1 := T_iter_uu_le hn2 out m h hw
    have h2 : tt n m ≤ 2 := by
      have h3 : (m : ℝ) / n ≤ 1 := by rw [div_le_one hnp]; exact_mod_cast hm
      nlinarith
    have h3 : Cm * 1 ≤ Cm * (gp M s + 1 + DD A s) := by
      have := Cm_pos; gcongr; linarith
    have h4 : 2 ≤ Cm := by unfold Cm; linarith
    have h5 := mul_le_mul h1 h2 ht.le zero_le_one
    linarith
  · push Not at hm
    have h1 := meet hn hnM out (w := m) (by omega) (A := A) (s := s ∘ two) ⟨h.comp two, hs⟩
    have h2 : (itr T out m um) A (s ∘ two) = (itr T out m fun _ s => uu n s) A s := by
      rw [T_iter_eq_E hn2 out m (fun s => uu n s) A s h]
      have h3 := T_iter_eq_E (n := n) (M := M) hn2 out m
        (fun s : Fin 2 → Walker => if slot n (s 0).loc = slot n (s 1).loc then (0 : ℝ) else 1)
        A (s ∘ two) (h.comp two)
      have h4 := E_comp (n := n) (M := M) out m
        (fun _ (s : Fin 2 → Walker) => if slot n (s 0).loc = slot n (s 1).loc then (0 : ℝ) else 1)
        two A s
      exact h3.trans h4.symm
    rw [h2] at h1
    have h3 := DD_comp_le A s two
    have h4 : (((s ∘ two) 1).loc : ℝ) = (s 2).loc := rfl
    have h5 : (((s ∘ two) 0).loc : ℝ) = (s 1).loc := rfl
    rw [h4, h5] at h1
    change _ ≤ Cp * (gp M s + 1 + DD A (s ∘ two)) / √(m / n) at h1
    have h6 : (1 : ℝ) ≤ m / n := by rw [one_le_div hnp]; exact_mod_cast hm.le
    have h7 : 0 < √((m : ℝ) / n) := Real.sqrt_pos.2 (by linarith)
    rw [le_div_iff₀ h7] at h1
    have h8 : tt n m ≤ 2 * √((m : ℝ) / n) := by
      have h9 : √((m : ℝ) / n) ^ 2 = m / n := Real.sq_sqrt (by linarith)
      nlinarith
    have h9 : 0 ≤ (itr T out m fun _ s => uu n s) A s := by
      have := T_iter_mono hn2 out m (B := fun _ _ => 0) (B' := fun _ s => uu n s)
        (fun A s _ _ => uu_nonneg s) A s h hw
      rwa [T_iter_const] at this
    have h10 := mul_le_mul_of_nonneg_left h8 h9
    have h11 : Cp * (gp M s + 1 + DD A (s ∘ two)) ≤ Cp * (4 * (gp M s + 1 + DD A s)) := by
      gcongr; linarith
    unfold Cm
    have h12 : 0 ≤ 2 * (gp M s + 1 + DD A s) := by positivity
    linarith

/-- The size of the start. -/
noncomputable def G0 (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  gp M s + ex (DD A s)

lemma one_add_le_ex {d : ℝ} (h : 0 ≤ d) : 1 + d ≤ 128 * ex d := by
  have := sq_le_ex h; nlinarith

lemma G0_ge {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : (s 1).loc ≤ (s 2).loc) :
    1 ≤ G0 A s ∧ gp M s + 1 + DD A s ≤ 128 * G0 A s := by
  have h1 := gp_nonneg (M := M) hs
  have h2 := one_le_ex (DD_nonneg A s)
  have h3 := one_add_le_ex (DD_nonneg A s)
  unfold G0
  constructor <;> linarith

/-- The constant of the main bound. -/
noncomputable def Ch : ℝ := 200 * Cs * (128 * Cm + 1 + Kr 3)

lemma way_split (a : Fin 3) (r q : ℝ) (s : Fin 3 → Walker) {e : ℝ} (he : 0 < e) :
    way (M := M) a r s ≤ (1 + e) * (q - r) ^ 2 + (1 + 1 / e) * way (M := M) a q s := by
  unfold way
  set x := ((s a).rest : ℝ) / M
  have h1 : (1 + e) * (q - r) ^ 2 + (1 + 1 / e) * (x - q) ^ 2 - (x - r) ^ 2 =
      (e * (q - r) - (x - q)) ^ 2 / e := by field_simp; ring
  have h2 : 0 ≤ (e * (q - r) - (x - q)) ^ 2 / e := by positivity
  linarith

lemma T_iter_way (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) (a : Fin 3)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s) :
    (itr T out w fun _ s' => way (M := M) a ((s a).rest / M) s') A s ≤
      2 * Cs * (w / n + ex (DD A s)) := by
  rw [T_iter_eq_E (by omega) out w (fun s' => way (M := M) a ((s a).rest / M) s') A s h]
  exact stop_way hn hnM out w a h hw

lemma way_alg {Cs Cm K H U X G t t' q : ℝ} (hCs : 0 ≤ Cs) (hCm : 0 < Cm) (hK : 1 ≤ K)
    (hG : 1 ≤ G) (ht : 1 ≤ t) (ht' : 0 < t') (h7 : t' ≤ 3 / 4 * t)
    (ihm : H ≤ 200 * Cs * (128 * Cm + 1 + K) * t' * G) (h6 : q * U ≤ 128 * Cm * t' * G)
    (h4 : X ≤ G + K) :
    5 / 4 * H + 10 * Cs * q * U + 10 * Cs * X ≤ 200 * Cs * (128 * Cm + 1 + K) * t * G := by
  have hG0 : 0 ≤ G := by linarith
  have h1 : 200 * Cs * (128 * Cm + 1 + K) * t' * G ≤
      200 * Cs * (128 * Cm + 1 + K) * (3 / 4 * t) * G := by gcongr
  have h2 : 128 * Cm * t' * G ≤ 128 * Cm * (3 / 4 * t) * G := by gcongr
  have h3 := mul_le_mul_of_nonneg_left (h6.trans h2) (by positivity : 0 ≤ 10 * Cs)
  have h5 : G + K ≤ (1 + K) * (t * G) := by
    have h11 : 1 ≤ t * G := by nlinarith
    have h12 : G ≤ t * G := by nlinarith
    nlinarith
  have h8 := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity : 0 ≤ 10 * Cs)
  have h9 : 0 ≤ Cs * Cm * t * G := by
    have : 0 ≤ t := by linarith
    positivity
  have h10 : 0 ≤ Cs * ((1 + K) * (t * G)) := by
    have : 0 ≤ t := by linarith
    positivity
  linarith

/-- **The way of a walker as long as the other two have not met.** -/
theorem way_uu (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (a : Fin 3)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) (w : ℕ) :
    (itr T out w fun _ s' => uu n s' * way (M := M) a ((s a).rest / M) s') A s ≤
      Ch * tt n w * G0 A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hCs := Cs_nonneg
  have hCm := Cm_pos
  have hK := Kr_ge 3
  obtain ⟨hG1, hG2⟩ := G0_ge (A := A) (M := M) hs
  have hG3 : ex (DD A s) ≤ G0 A s := by
    unfold G0; have := gp_nonneg (M := M) hs; linarith
  set r : ℝ := (s a).rest / M with hr
  have hCh : 200 * Cs ≤ Ch := by unfold Ch; nlinarith
  have hCh0 : 0 ≤ Ch := by linarith
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    have ht1 := one_le_tt n w
    by_cases hwn : w ≤ 10 * n
    · have h1 := T_iter_mono hn2 out w (B := fun _ s' => uu n s' * way (M := M) a r s')
        (B' := fun _ s' => way (M := M) a r s') (fun A s _ _ => by
          have h2 := uu_le (n := n) s
          have h3 := way_nonneg (M := M) a r s
          nlinarith) A s h hw
      have h2 := T_iter_way hn16 hnM out w a h hw
      rw [← hr] at h2
      have h3 : (w : ℝ) / n ≤ 10 := by rw [div_le_iff₀ hnp]; exact_mod_cast hwn
      have h4 : 2 * Cs * (w / n + ex (DD A s)) ≤ 2 * Cs * (11 * G0 A s) := by
        gcongr; linarith
      have h5 : 2 * Cs * (11 * G0 A s) ≤ Ch * G0 A s := by
        have := mul_le_mul_of_nonneg_right hCh (by linarith : 0 ≤ G0 A s)
        nlinarith
      have h6 : Ch * G0 A s ≤ Ch * tt n w * G0 A s := by
        have := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hCh0 (by linarith : 0 ≤ G0 A s))
        linarith
      linarith
    · push Not at hwn
      obtain ⟨m, m', hmm, hm1, hm2⟩ : ∃ m m' : ℕ, w = m + m' ∧ 2 * m ≤ w ∧ m' ≤ m + 1 :=
        ⟨w / 2, w - w / 2, by omega, by omega, by omega⟩
      have ihm := ih m (by omega)
      have htm := tt_pos n m
      have h1 : ∀ (A' : Fin n → Finset (Fin M)) (s' : Fin 3 → Walker), Ok A' s' → Wf s' →
          (itr T (out.at m) m' fun _ s' => uu n s' * way (M := M) a r s') A' s' ≤
          5 / 4 * (uu n s' * way (M := M) a r s') + 10 * Cs * (m' / n) * uu n s' +
            10 * Cs * ex (DD A' s') + 0 * 0 := by
        intro A' s' h' hw'
        have h2 := T_iter_uu hn2 (out.at m) m' (Y := fun _ s' => way (M := M) a r s')
          (fun _ _ _ => way_nonneg _ _ _) h' hw'
        set q : ℝ := (s' a).rest / M with hq
        have h3 := T_iter_mono hn2 (out.at m) m' (B := fun _ s'' => way (M := M) a r s'')
          (B' := fun A s'' => (fun _ _ => 5 / 4 * (q - r) ^ 2) A s'' +
            (fun _ s'' => 5 * (fun _ s'' => way (M := M) a q s'') A s'') A s'') (fun A s'' _ _ => by
              have := way_split (M := M) a r q s'' (e := 1 / 4) (by norm_num)
              norm_num at this ⊢; linarith) A' s' h' hw'
        rw [T_iter_add, T_iter_const, T_iter_mul] at h3
        have h4 := T_iter_way hn16 hnM (out.at m) m' a h' hw'
        rw [← hq] at h4
        have h5 : (itr T (out.at m) m' fun _ s'' => way (M := M) a r s'') A' s' ≤
            5 / 4 * way (M := M) a r s' + 10 * Cs * (m' / n + ex (DD A' s')) := by
          have e1 : way (M := M) a r s' = (q - r) ^ 2 := rfl
          rw [e1]
          change _ ≤ 5 / 4 * (q - r) ^ 2 + 5 * _ at h3
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (uu_nonneg (n := n) s')
        have h7 := uu_le (n := n) s'
        have h8 := (ex_pos (DD A' s')).le
        have h9 : uu n s' * (10 * Cs * ex (DD A' s')) ≤ 1 * (10 * Cs * ex (DD A' s')) := by
          gcongr
        linarith
      rw [hmm, itr_add]
      have h2 := T_iter_mono hn2 out m h1 A s h hw
      rw [T_iter_comb out m (5 / 4) (10 * Cs * (m' / n)) (10 * Cs) 0
        (fun _ s' => uu n s' * way (M := M) a r s') (fun _ s' => uu n s')
        (fun A' s' => ex (DD A' s')) (fun _ _ => 0)] at h2
      rw [← hmm]
      refine h2.trans ?_
      have h3 := meet3 hn hnM out m h hw hs
      have h4 := T_iter_exp (θ := 1 / 8) hn2 out (by norm_num) (by norm_num) m h hw
      simp only [Fintype.card_fin] at h4
      change (itr T out m fun A' s' => ex (DD A' s')) A s ≤ ex (DD A s) + Kr 3 at h4
      have h5 : (m' : ℝ) / n ≤ tt n m ^ 2 := by
        rw [tt_sq, div_add_one hnp.ne']
        have : (m' : ℝ) ≤ m + n := by
          have : m' ≤ m + n := by omega
          exact_mod_cast this
        gcongr
      have h6 : (m' : ℝ) / n * (itr T out m fun _ s' => uu n s') A s ≤
          128 * Cm * tt n m * G0 A s := by
        have h7 : (itr T out m fun _ s' => uu n s') A s ≤ 128 * Cm * G0 A s / tt n m := by
          refine h3.trans ?_
          rw [show 128 * Cm * G0 A s = Cm * (128 * G0 A s) by ring]
          gcongr
        calc (m' : ℝ) / n * (itr T out m fun _ s' => uu n s') A s
            ≤ tt n m ^ 2 * (128 * Cm * G0 A s / tt n m) :=
              mul_le_mul h5 h7 (by
                have := T_iter_mono hn2 out m (B := fun _ _ => 0) (B' := fun _ s => uu n s)
                  (fun A s _ _ => uu_nonneg s) A s h hw
                rwa [T_iter_const] at this) (by positivity)
          _ = _ := by field_simp
      have h7 : tt n m ≤ 3 / 4 * tt n w := by
        have e1 := tt_sq n m
        have e2 := tt_sq n w
        have e3 : (2 : ℝ) * (m / n) ≤ w / n := by
          rw [← mul_div_assoc]; gcongr; exact_mod_cast hm1
        have e4 : (10 : ℝ) ≤ w / n := by
          rw [le_div_iff₀ hnp]; exact_mod_cast hwn.le
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, e1, e2]; linarith
      have h8 := way_alg hCs hCm hK hG1 ht1 htm h7 ihm h6 (h4.trans (add_le_add_left hG3 _))
      unfold Ch
      linarith

end Coin
