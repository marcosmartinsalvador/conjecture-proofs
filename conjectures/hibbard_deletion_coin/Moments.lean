import conjectures.hibbard_deletion_coin.Sym

/-! What is known about the other slots stays bounded on average. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

/-- Compare two averages after an update where the update can lead. -/
lemma T_mono_succ (hn : 2 ≤ n) (out : Way)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s)
    (h1 : ∀ j ∉ slots n s, B (update A j univ) s ≤ B' (update A j univ) s)
    (h2 : ∀ a b A' z, Leaf (s a).loc b A A' z →
      B (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s) ≤
      B' (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s)) :
    T out B A s ≤ T out B' A s := by
  unfold T
  gcongr with j _
  split_ifs with hj
  · refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (out.wt_nonneg b)
    have h3 := hj.choose_spec
    refine hopE_mono hn h.ne (h.occ _) fun A' z hl => ?_
    have := h2 _ _ _ _ hl
    rwa [h3] at this
  · exact h1 j fun hh => hj (mem_slots.1 hh)

omit [Fintype ι] in
/-- A walker that still goes is where it rests. -/
def Wf (s : ι → Walker) : Prop := ∀ a, (s a).live = true → (s a).rest = (s a).loc

omit [Fintype ι] in
lemma Wf.mv {s : ι → Walker} (h : Wf s) (out : ℤ → Bool) (j : Fin n) (d : ℤ) :
    Wf (mv out j d s) := by
  intro a
  unfold Coin.mv
  split_ifs
  · intro h1
    simp only [Walker.go, Bool.and_eq_true] at h1 ⊢
    simp [h1.1]
  · exact h a

lemma T_iter_mono (hn : 2 ≤ n) (out : Way) (k : ℕ)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (hB : ∀ A s, Ok A s → Wf s → B A s ≤ B' A s) :
    ∀ A s, Ok A s → Wf s → (itr T out k B) A s ≤ (itr T out k B') A s := by
  induction k generalizing out with
  | zero => exact hB
  | succ k ih =>
    intro A s h hw
    rw [itr_succ, itr_succ]
    exact T_mono_succ hn out h
      (fun j hj => ih _ _ _ (h.fresh fun hh => hj (mem_slots.2 hh)) hw)
      fun a b A' z hl => ih _ _ _ (h.hop out hl) (hw.mv out _ _)

lemma T_iter_add (out : Way) (k : ℕ)
    (B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) :
    itr T out k (fun A s => B A s + B' A s) =
      fun A s => (itr T out k B) A s + (itr T out k B') A s := by
  induction k generalizing B B' with
  | zero => rfl
  | succ k ih =>
    have : T (out.at k) (fun A s => B A s + B' A s) =
        fun A s => T (out.at k) B A s + T (out.at k) B' A s := by
      funext A s; exact T_add _ B B' A s
    rw [itr_last, this, ih]; simp only [itr_last]

lemma T_iter_mul (out : Way) (k : ℕ) (r : ℝ)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) :
    itr T out k (fun A s => r * B A s) = fun A s => r * (itr T out k B) A s := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    have : T (out.at k) (fun A s => r * B A s) = fun A s => r * T (out.at k) B A s := by
      funext A s; exact T_mul _ r B A s
    rw [itr_last, this, ih]; simp only [itr_last]

lemma T_iter_const (out : Way) (k : ℕ) (r : ℝ) :
    itr (T (n := n) (M := M) (ι := ι)) out (k) (fun _ _ => r) = fun _ _ => r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : T (n := n) (M := M) (ι := ι) (out.at k) (fun _ _ => r) = fun _ _ => r := by
      funext A s; exact T_const _ r A s
    rw [itr_last, this, ih]

lemma E_le_T_iter (hn : 2 ≤ n) (out : Way) (k : ℕ)
    {F : (Fin n → Fin M) → (ι → Walker) → ℝ}
    {H : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (hF : ∀ A s, Ok A s → Wf s → cav A (fun c => F c s) ≤ H A s) :
    ∀ A s, Ok A s → Wf s → E out k F A s ≤ (itr T out k H) A s := by
  induction k generalizing out with
  | zero => exact hF
  | succ k ih =>
    intro A s h hw
    rw [itr_succ, E_succ hn out k F h]
    exact T_mono_succ hn out h
      (fun j hj => ih _ _ _ (h.fresh fun hh => hj (mem_slots.2 hh)) hw)
      fun a b A' z hl => ih _ _ _ (h.hop out hl) (hw.mv out _ _)

lemma T_iter_eq_E (hn : 2 ≤ n) (out : Way) (k : ℕ) (F : (ι → Walker) → ℝ) :
    ∀ (A : Fin n → Finset (Fin M)) s, Ok A s →
      (itr T out k fun _ s => F s) A s = E out k (fun _ s => F s) A s := by
  induction k generalizing out with
  | zero => intro A s h; exact (cav_const h.ne _).symm
  | succ k ih =>
    intro A s h
    rw [itr_succ, E_succ hn out k _ h]
    exact le_antisymm (T_mono hn out h fun A' s' h' => (ih _ A' s' h').le)
      (T_mono hn out h fun A' s' h' => (ih _ A' s' h').ge)

lemma card_compl_slots (s : ι → Walker) :
    (((slots n s)ᶜ).card : ℝ) = n - (slots n s).card := by
  rw [card_compl, Fintype.card_fin, Nat.cast_sub]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

lemma cj_le_DD {A : Fin n → Finset (Fin M)} {s : ι → Walker} {j : Fin n}
    (hj : j ∉ slots n s) : cj A j ≤ DD A s := by
  unfold DD D
  exact single_le_sum (f := fun i => cj A i) (fun i _ => cj_nonneg A i) (mem_compl.2 hj)

/-- The average of a growing function of what is known, after one update. -/
lemma T_DD_gen (hn : 2 ≤ n) (out : Way) {f : ℝ → ℝ} {v : ℝ} (hf : Monotone f)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s)
    (hv : ∀ p b, hopE p b A
      (fun A' z => f (D (insert (slot n (p + sg b * z)) (slots n s)) A')) ≤ v) :
    T out (fun A s => f (DD A s)) A s ≤
      (∑ j ∈ (slots n s)ᶜ, f (DD A s - cj A j) + (slots n s).card * v) / n := by
  refine T_le out (fun j hj => by rw [DD_fresh hj]) fun a => ?_
  unfold hop2
  have h1 : ∀ b, hopE (s a).loc b A (fun A' z => f (DD (update A' (slot n (s a).loc) univ)
      (mv out (slot n (s a).loc) (sg b * z) s))) ≤ v := fun b =>
    (hopE_mono hn h.ne (h.occ a) fun A' z hl => hf (DD_hop h out hl)).trans (hv _ b)
  exact out.sum_le h1

lemma T_DD (hn : 2 ≤ n) (out : Way) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) :
    T out (fun A s => DD A s) A s ≤ DD A s + (Fintype.card ι - DD A s) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h1 := T_DD_gen (f := fun x => x) (v := DD A s + 1) hn out monotone_id h (fun p b => by
    have := hopE_lin (α := 0) (β := 1) zero_le_one p b (slots n s) A
    simpa [DD] using this)
  refine h1.trans ?_
  have h2 : ∑ j ∈ (slots n s)ᶜ, (DD A s - cj A j) = (n - (slots n s).card) * DD A s - DD A s := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl_slots]; rfl
  have h3 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  rw [h2, div_le_iff₀ hn0]
  have h4 : (DD A s + (Fintype.card ι - DD A s) / n) * n =
      DD A s * n + Fintype.card ι - DD A s := by field_simp; ring
  rw [h4]
  linarith

/-- An average over many updates of something bounded by what is known. -/
lemma E_lin (hn : 2 ≤ n) (out : Way) {F : (Fin n → Fin M) → (ι → Walker) → ℝ} {a b : ℝ}
    (hb : 0 ≤ b) (hF : ∀ A s, Ok A s → cav A (fun c => F c s) ≤ a + b * DD A s) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    E out w F A s ≤ a + b * (DD A s + Fintype.card ι) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have hq0 : (0 : ℝ) ≤ 1 - 1 / n := by rw [sub_nonneg, div_le_one hn0]; exact hn1
  have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by have : (0 : ℝ) ≤ 1 / n := by positivity
                                       linarith
  set r : ℝ := (Fintype.card ι : ℝ) with hr
  have key := E_le_of_step hn out (F := F) (B := fun k A s =>
      (fun A s => (b * (1 - 1 / (n : ℝ)) ^ k) * DD A s) A s +
        (fun _ _ => a + b * r * (1 - (1 - 1 / (n : ℝ)) ^ k)) A s)
    (fun A s h => (hF A s h).trans (le_of_eq (by simp; ring)))
    (fun o k A s h => by
      rw [T_add, T_const, T_mul]
      have h3 := mul_le_mul_of_nonneg_left (T_DD hn o h)
        (mul_nonneg hb (pow_nonneg hq0 k))
      refine (add_le_add_left h3 _).trans (le_of_eq ?_)
      simp only [pow_succ]
      ring) w A s h
  refine key.trans ?_
  have h4 : (1 - 1 / (n : ℝ)) ^ w ≤ 1 := pow_le_one₀ hq0 hq1
  have h5 := pow_nonneg hq0 w
  have hD := DD_nonneg A s
  have hr0 : 0 ≤ r := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hb hD)
  have h7 := mul_nonneg (mul_nonneg hb hr0) h5
  simp only
  nlinarith

lemma exp_neg_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-t) ≤ 1 - t / 2 := by
  have h2 := Real.add_one_le_exp t
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-t)
  nlinarith [Real.exp_pos t, mul_nonneg h0 h4.le]

lemma T_exp' (hn : 2 ≤ n) (out : Way) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    T out (fun A s => Real.exp (θ * DD A s)) A s ≤
      Real.exp (θ * DD A s) * (1 + (Fintype.card ι - θ * DD A s / 2) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := T_DD_gen (f := fun x => Real.exp (θ * x)) (v := 2 * Real.exp (θ * DD A s)) hn out
    (fun x y hxy => by have := mul_le_mul_of_nonneg_left hxy h0; dsimp only; gcongr) h
    (fun p b => hopE_exp h0 h1 p b (slots n s) A)
  refine h2.trans ?_
  have hE := Real.exp_pos (θ * DD A s)
  have h3 : ∑ j ∈ (slots n s)ᶜ, Real.exp (θ * (DD A s - cj A j)) ≤
      ∑ j ∈ (slots n s)ᶜ, Real.exp (θ * DD A s) * (1 - θ * cj A j / 2) := by
    refine sum_le_sum fun j _ => ?_
    have h4 := cj_nonneg A j
    have h5 := cj_le_one A j
    have h6 := exp_neg_le (mul_nonneg h0 h4) (by nlinarith)
    have h7 : θ * (DD A s - cj A j) = θ * DD A s + -(θ * cj A j) := by ring
    rw [h7, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h6 hE.le
  have h8 : ∑ j ∈ (slots n s)ᶜ, Real.exp (θ * DD A s) * (1 - θ * cj A j / 2) =
      Real.exp (θ * DD A s) * (n - (slots n s).card - θ * DD A s / 2) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl_slots, ← sum_div,
      ← mul_sum, mul_one]
    rfl
  have h9 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  rw [div_le_iff₀ hn0]
  have h10 : Real.exp (θ * DD A s) * (1 + (Fintype.card ι - θ * DD A s / 2) / n) * n =
      Real.exp (θ * DD A s) * (n + Fintype.card ι - θ * DD A s / 2) := by field_simp; ring
  rw [h10]
  have h11 := mul_le_mul_of_nonneg_left h9 hE.le
  nlinarith

/-- The constant in the next lemma, for `r` walkers. -/
noncomputable def Kr (r : ℕ) : ℝ := (r + 1) * Real.exp (2 * (r + 1))

lemma Kr_ge (r : ℕ) : 1 ≤ Kr r := by
  unfold Kr
  have h1 : (1 : ℝ) ≤ r + 1 := by have : (0 : ℝ) ≤ r := by positivity
                                  linarith
  have h2 : 1 ≤ Real.exp (2 * (r + 1)) := Real.one_le_exp (by positivity)
  nlinarith

lemma T_exp (hn : 2 ≤ n) (out : Way) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    T out (fun A s => Real.exp (θ * DD A s)) A s ≤
      Real.exp (θ * DD A s) + (Kr (Fintype.card ι) - Real.exp (θ * DD A s)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  refine (T_exp' hn out h0 h1 h).trans ?_
  have hE := Real.exp_pos (θ * DD A s)
  have hD := DD_nonneg A s
  set r : ℝ := (Fintype.card ι : ℝ)
  have hr : (0 : ℝ) ≤ r := by positivity
  have key : Real.exp (θ * DD A s) * (r + 1 - θ * DD A s / 2) ≤ Kr (Fintype.card ι) := by
    by_cases h2 : 2 * (r + 1) ≤ θ * DD A s
    · have : Real.exp (θ * DD A s) * (r + 1 - θ * DD A s / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)
      linarith [Kr_ge (Fintype.card ι)]
    · push Not at h2
      have h3 : Real.exp (θ * DD A s) ≤ Real.exp (2 * (r + 1)) := by gcongr
      have h4 : r + 1 - θ * DD A s / 2 ≤ r + 1 := by
        have := mul_nonneg h0 hD; linarith
      unfold Kr
      calc Real.exp (θ * DD A s) * (r + 1 - θ * DD A s / 2)
          ≤ Real.exp (θ * DD A s) * (r + 1) := by gcongr
        _ ≤ Real.exp (2 * (r + 1)) * (r + 1) := by gcongr
        _ = _ := by ring
  have h5 : Real.exp (θ * DD A s) * (1 + (r - θ * DD A s / 2) / n) =
      Real.exp (θ * DD A s) +
        (Real.exp (θ * DD A s) * (r + 1 - θ * DD A s / 2) - Real.exp (θ * DD A s)) / n := by
    field_simp; ring
  rw [h5]
  gcongr

/-- What is known stays bounded. -/
lemma T_iter_exp (hn : 2 ≤ n) (out : Way) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (k : ℕ)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (hw : Wf s) :
    (itr T out k fun A s => Real.exp (θ * DD A s)) A s ≤
      Real.exp (θ * DD A s) + Kr (Fintype.card ι) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have hK := Kr_ge (Fintype.card ι)
  set K := Kr (Fintype.card ι)
  have hq0 : (0 : ℝ) ≤ 1 - 1 / n := by rw [sub_nonneg, div_le_one hn0]; exact hn1
  have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by have : (0 : ℝ) ≤ 1 / n := by positivity
                                       linarith
  have key : ∀ (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → Wf s →
      (itr T out k fun A s => Real.exp (θ * DD A s)) A s ≤
      (1 - 1 / (n : ℝ)) ^ k * Real.exp (θ * DD A s) + K * (1 - (1 - 1 / (n : ℝ)) ^ k) := by
    induction k generalizing out with
    | zero => intro A s _ _; simp [itr_zero]
    | succ k ih =>
      intro A s h hw
      rw [itr_succ]
      refine (T_mono_succ (B' := fun A s => (fun A s => (1 - 1 / (n : ℝ)) ^ k *
        (fun A s => Real.exp (θ * DD A s)) A s) A s +
        (fun _ _ => K * (1 - (1 - 1 / (n : ℝ)) ^ k)) A s) hn out h
        (fun j hj => ih _ _ _ (h.fresh fun hh => hj (mem_slots.2 hh)) hw)
        fun a b A' z hl => ih _ _ _ (h.hop out hl) (hw.mv out _ _)).trans ?_
      rw [T_add, T_const, T_mul]
      have h3 := mul_le_mul_of_nonneg_left (T_exp hn out h0 h1 h) (pow_nonneg hq0 k)
      refine (add_le_add_left h3 _).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  refine (key A s h hw).trans ?_
  have h4 : (1 - 1 / (n : ℝ)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
  have h5 := pow_nonneg hq0 k
  have hE := Real.exp_pos (θ * DD A s)
  nlinarith

end Coin
