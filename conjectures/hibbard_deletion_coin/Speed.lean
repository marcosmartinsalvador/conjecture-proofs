import conjectures.hibbard_deletion_coin.Moments

/-! One walker is not too fast. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

/-- The constant of the next lemma. -/
noncomputable def K3 (r : ℕ) (κ : ℝ) : ℝ := (1 + 2 * r * κ) * Real.exp (2 + 4 * r * κ)

lemma K3_ge {r : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) : 1 ≤ K3 r κ := by
  unfold K3
  have h1 : (0 : ℝ) ≤ 2 * r * κ := by positivity
  have h2 : 1 ≤ Real.exp (2 + 4 * r * κ) := Real.one_le_exp (by positivity)
  nlinarith

/-- A bound for one update in terms of what is known. -/
lemma T_le_exp (hn : 2 ≤ n) (out : ℤ → Bool) {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    (h0' : 0 ≤ θ') (h1' : θ' ≤ 1 / 2)
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {a C κ C' : ℝ} (hC : 0 ≤ C)
    (hκ : 1 ≤ κ) (hC' : 0 ≤ C')
    (hf : ∀ j ∉ slots n s, B (update A j univ) s ≤ a + C * Real.exp (θ * (DD A s - cj A j)))
    (hl : ∀ i b A' z, Leaf (s i).loc b A A' z →
      B (update A' (slot n (s i).loc) univ) (mv out (slot n (s i).loc) (sg b * z) s) ≤
        a + κ * C * Real.exp (θ * D (insert (slot n ((s i).loc + sg b * z)) (slots n s)) A') +
          C' * Real.exp (θ' * D (insert (slot n ((s i).loc + sg b * z)) (slots n s)) A')) :
    T out B A s ≤ a + C * Real.exp (θ * DD A s) +
      (C * (K3 (Fintype.card ι) κ - Real.exp (θ * DD A s)) +
        2 * Fintype.card ι * C' * Real.exp (θ' * DD A s)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hD := DD_nonneg A s
  have hE := Real.exp_pos (θ * DD A s)
  have hE' := Real.exp_pos (θ' * DD A s)
  have hκC : 0 ≤ κ * C := mul_nonneg (by linarith) hC
  have hop : ∀ i, hop2 out B A s i ≤
      a + κ * C * (2 * Real.exp (θ * DD A s)) + C' * (2 * Real.exp (θ' * DD A s)) := by
    intro i
    have h2 : ∀ b, hopE (s i).loc b A (fun A' z => B (update A' (slot n (s i).loc) univ)
        (mv out (slot n (s i).loc) (sg b * z) s)) ≤
        a + κ * C * (2 * Real.exp (θ * DD A s)) + C' * (2 * Real.exp (θ' * DD A s)) := by
      intro b
      refine (hopE_mono hn h.ne (h.occ i) (hl i b)).trans ?_
      rw [hopE_add, hopE_add, hopE_const, hopE_mul, hopE_mul]
      have h3 := mul_le_mul_of_nonneg_left (hopE_exp h0 h1 (s i).loc b (slots n s) A) hκC
      have h4 := mul_le_mul_of_nonneg_left (hopE_exp h0' h1' (s i).loc b (slots n s) A) hC'
      unfold DD
      linarith
    unfold hop2
    rw [Fintype.sum_bool]
    linarith [h2 true, h2 false]
  refine (T_le out hf hop).trans ?_
  have h3 : ∑ j ∈ (slots n s)ᶜ, (a + C * Real.exp (θ * (DD A s - cj A j))) ≤
      ∑ j ∈ (slots n s)ᶜ, (a + C * Real.exp (θ * DD A s) * (1 - θ * cj A j / 2)) := by
    refine sum_le_sum fun j _ => ?_
    have h4 := cj_nonneg A j
    have h5 := cj_le_one A j
    have h6 := exp_neg_le (mul_nonneg h0 h4) (by nlinarith)
    have h7 : θ * (DD A s - cj A j) = θ * DD A s + -(θ * cj A j) := by ring
    rw [h7, Real.exp_add, ← mul_assoc]
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hC hE.le)
    linarith
  have h8 : ∑ j ∈ (slots n s)ᶜ, (a + C * Real.exp (θ * DD A s) * (1 - θ * cj A j / 2)) =
      (n - (slots n s).card) * a +
        C * Real.exp (θ * DD A s) * (n - (slots n s).card - θ * DD A s / 2) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_compl_slots, ← mul_sum, sum_sub_distrib,
      sum_const, nsmul_eq_mul, card_compl_slots, ← sum_div, ← mul_sum, mul_one]
    rfl
  have h9 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  set r : ℝ := (Fintype.card ι : ℝ) with hr
  set S : ℝ := ((slots n s).card : ℝ)
  have hS : 0 ≤ S := by positivity
  have hr0 : 0 ≤ r := by positivity
  have key : Real.exp (θ * DD A s) * (1 + 2 * r * κ - θ * DD A s / 2) ≤ K3 (Fintype.card ι) κ := by
    by_cases h2 : 2 + 4 * r * κ ≤ θ * DD A s
    · have : Real.exp (θ * DD A s) * (1 + 2 * r * κ - θ * DD A s / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)
      linarith [K3_ge (r := Fintype.card ι) (κ := κ) (by linarith)]
    · push Not at h2
      have h3 : Real.exp (θ * DD A s) ≤ Real.exp (2 + 4 * r * κ) := by gcongr
      have h5 : 0 ≤ 1 + 2 * r * κ := by positivity
      have h4 : 1 + 2 * r * κ - θ * DD A s / 2 ≤ 1 + 2 * r * κ := by
        have := mul_nonneg h0 hD; linarith
      unfold K3
      calc Real.exp (θ * DD A s) * (1 + 2 * r * κ - θ * DD A s / 2)
          ≤ Real.exp (θ * DD A s) * (1 + 2 * r * κ) := by gcongr
        _ ≤ Real.exp (2 + 4 * r * κ) * (1 + 2 * r * κ) := by gcongr
        _ = _ := by ring
  have key2 := mul_le_mul_of_nonneg_left key hC
  rw [div_le_iff₀ hn0]
  have h10 : (a + C * Real.exp (θ * DD A s) + (C * (K3 (Fintype.card ι) κ -
      Real.exp (θ * DD A s)) + 2 * r * C' * Real.exp (θ' * DD A s)) / n) * n =
      n * a + n * (C * Real.exp (θ * DD A s)) + (C * (K3 (Fintype.card ι) κ -
        Real.exp (θ * DD A s)) + 2 * r * C' * Real.exp (θ' * DD A s)) := by field_simp
  rw [h10]
  have h11 : S * (κ * C * (2 * Real.exp (θ * DD A s))) ≤
      r * (κ * C * (2 * Real.exp (θ * DD A s))) := by gcongr
  have h12 : S * (C' * (2 * Real.exp (θ' * DD A s))) ≤
      r * (C' * (2 * Real.exp (θ' * DD A s))) := by gcongr
  have h13 : 0 ≤ S * (C * Real.exp (θ * DD A s)) := by positivity
  rw [h8] at h3
  nlinarith

/-- The weight of what is known. -/
noncomputable def ex (d : ℝ) : ℝ := Real.exp (1 / 8 * d)

lemma ex_pos (d : ℝ) : 0 < ex d := Real.exp_pos _

lemma ex_mono {d d' : ℝ} (h : d ≤ d') : ex d ≤ ex d' := by unfold ex; gcongr

lemma one_le_ex {d : ℝ} (h : 0 ≤ d) : 1 ≤ ex d := Real.one_le_exp (by positivity)

lemma sq_le_ex {d : ℝ} (h : 0 ≤ d) : (1 + d) ^ 2 ≤ 128 * ex d := by
  have := Real.quadratic_le_exp_of_nonneg (x := 1 / 8 * d) (by positivity)
  unfold ex
  nlinarith

/-- The square of the way that was gone. -/
noncomputable def sqF (r : ℝ) (_ : Fin n → Fin M) (s : Unit → Walker) : ℝ :=
  (((s ()).loc : ℝ) / M - r) ^ 2

/-- The same for the place where the walker rests. -/
noncomputable def rsF (r : ℝ) (_ : Fin n → Fin M) (s : Unit → Walker) : ℝ :=
  (((s ()).rest : ℝ) / M - r) ^ 2

lemma sqF_expand (out : ℤ → Bool) (w : ℕ) (r q : ℝ) {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (s : Unit → Walker) :
    E out w (sqF r) A s = E out w (sqF q) A s + 2 * (q - r) * (E out w locF A s - q) +
      (q - r) ^ 2 := by
  have h : (sqF r : (Fin n → Fin M) → (Unit → Walker) → ℝ) =
      fun c s => (fun c s => sqF q c s + (fun c s => (2 * (q - r)) * locF c s) c s) c s +
        (fun _ _ => -(2 * (q - r) * q) + (q - r) ^ 2) c s := by
    funext c s; unfold sqF locF; ring
  rw [h, E_add, E_add, E_mul, E_const out w _ hA]
  ring

/-- The step of a hop, in units of the mean distance. -/
lemma loc_hop {s : ι → Walker} (out : ℤ → Bool) (i : ι)
    (b : Bool) (z : ℕ) :
    (((mv out (slot n (s i).loc) (sg b * z) s) i).loc : ℝ) / M =
      (s i).loc / M + sg b * (z / M) := by
  simp only [mv, if_true, Walker.go]
  push_cast; ring

lemma abs_sg (b : Bool) : |(sg b : ℝ)| = 1 := by cases b <;> simp [sg]
lemma sg_sq (b : Bool) : (sg b : ℝ) ^ 2 = 1 := by cases b <;> simp [sg]

/-- The length of a hop, bounded by what is known after it. -/
lemma hop_len {A A' : Fin n → Finset (Fin M)} {s : ι → Walker} (hnM : n ≤ M)
    (hι : 2 * (Fintype.card ι + 1) ≤ n) {i : ι} {b : Bool} {z : ℕ}
    (hl : Leaf (s i).loc b A A' z) :
    (z : ℝ) / M ≤ 1 + 2 * D (insert (slot n ((s i).loc + sg b * z)) (slots n s)) A' := by
  refine hl.dist_le hnM ?_
  have h8 := card_insert_le (slot n ((s i).loc + sg b * z)) (slots n s)
  have h9 := card_slots_le (n := n) s
  omega

/-- The constants of the speed lemma. -/
noncomputable def Cv : ℝ := 2 * 10 ^ 15 * K3 1 1

/-- **One walker is not too fast.** -/
lemma speed (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : Unit → Walker), Ok A s →
      E out w (sqF ((s ()).loc / M)) A s ≤ Cv * (w / n) + 2 * 10 ^ 15 * ex (DD A s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  induction w with
  | zero =>
    intro A s h
    have h1 : E out 0 (sqF ((s ()).loc / M) : (Fin n → Fin M) → _ → ℝ) A s = 0 := by
      rw [E_zero]; unfold sqF; rw [cav_const h.ne]; ring
    rw [h1]
    have := ex_pos (DD A s)
    have : Cv * ((0 : ℕ) / (n : ℝ)) = 0 := by simp
    rw [this]; positivity
  | succ w ih =>
    intro A s h
    rw [E_succ (by omega) out w _ h]
    have h2 := T_le_exp (B := E out w (sqF ((s ()).loc / M))) (θ := 1 / 8) (θ' := 1 / 8)
      (a := Cv * (w / n)) (C := 2 * 10 ^ 15) (κ := 1) (C' := 10 ^ 15) (by omega) out
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num) le_rfl
      (by norm_num) (fun j hj => by
        have h3 := ih _ s (h.fresh fun hh => hj (mem_slots.2 hh))
        rw [DD_fresh hj] at h3
        exact h3)
      (fun i b A' z hl => by
        obtain rfl : i = () := rfl
        have h3 := h.hop out hl
        have h4 := ih _ _ h3
        have h5 := drift hn hnM out w h3
        have h6 := DD_hop h out hl
        have h7 := hop_len hnM (by simp only [Fintype.card_unit]; omega) hl
        rw [sqF_expand (A := update A' (slot n (s ()).loc) univ) out w _
          (((mv out (slot n (s ()).loc) (sg b * z) s) ()).loc / M) h3.ne]
        rw [loc_hop] at h4 h5 ⊢
        set t := D (insert (slot n ((s ()).loc + sg b * z)) (slots n s)) A' with ht
        have ht0 : 0 ≤ t := D_nonneg _ _
        have h8 := ex_mono h6
        have h9 := sq_le_ex ht0
        have h10 : (0 : ℝ) ≤ z / M := by positivity
        generalize E out w locF (update A' (slot n (s ()).loc) univ)
          (mv out (slot n (s ()).loc) (sg b * z) s) - ((s ()).loc / M + sg b * (z / M)) = χ at *
        have h11 : |χ| ≤ 1000000 * (1 + t) := h5.trans (by linarith)
        have h12 : χ ^ 2 ≤ (1000000 * (1 + t)) ^ 2 := sq_le_sq' (abs_le.1 h11).1 (abs_le.1 h11).2
        have h13 : ((z : ℝ) / M) ^ 2 ≤ (2 * (1 + t)) ^ 2 := by gcongr; linarith
        have h14 := sg_sq b
        have h15 : ((s ()).loc / M + sg b * (z / M) - (s ()).loc / M : ℝ) = sg b * (z / M) := by
          ring
        rw [h15]
        have h16 : ((sg b : ℝ) * (z / M)) ^ 2 = (z / M : ℝ) ^ 2 := by rw [mul_pow, h14, one_mul]
        have h17 := sq_nonneg ((sg b : ℝ) * (z / M) - χ)
        change _ ≤ Cv * (w / n) + 1 * (2 * 10 ^ 15) * ex t + 10 ^ 15 * ex t
        have h18 : 2 * ((sg b : ℝ) * (z / M)) * χ ≤ ((sg b : ℝ) * (z / M)) ^ 2 + χ ^ 2 := by
          linarith
        rw [h16] at h18 ⊢
        have h19 := ex_pos t
        linarith)
    refine h2.trans (le_of_eq ?_)
    change Cv * (w / n) + 2 * 10 ^ 15 * ex (DD A s) + (2 * 10 ^ 15 * (K3 1 1 - ex (DD A s)) +
      2 * ((1 : ℕ) : ℝ) * 10 ^ 15 * ex (DD A s)) / n = _
    unfold Cv
    push_cast
    field_simp
    ring

/-- The bound for the walker that may be stopped, as long as it is not. -/
noncomputable def gS (out : ℤ → Bool) (w : ℕ) (r : ℝ) (A : Fin n → Finset (Fin M))
    (s : Unit → Walker) : ℝ :=
  2 * E out w (sqF r) A s + 10 ^ 15 * Kr 1 * (w / n) + 10 ^ 15 * ex (DD A s)

lemma gS_ge (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ) (r : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Unit → Walker} (h : Ok A s) :
    ((s ()).loc / M - r) ^ 2 ≤ gS out w r A s := by
  unfold gS
  rw [sqF_expand out w r ((s ()).loc / M) h.ne]
  have h1 : 0 ≤ E out w (sqF ((s ()).loc / M) : (Fin n → Fin M) → _ → ℝ) A s := by
    have := E_mono out w (F := fun _ _ => (0 : ℝ)) (G := sqF ((s ()).loc / M))
      (fun c s => by unfold sqF; positivity) A s
    rwa [E_const out w 0 h.ne] at this
  have h2 := drift hn hnM out w h
  have hD := DD_nonneg A s
  have h3 := sq_le_ex hD
  generalize E out w locF A s - (s ()).loc / M = χ at *
  have h12 : χ ^ 2 ≤ (1000000 * (1 + DD A s)) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have h13 : 0 ≤ 10 ^ 15 * Kr 1 * ((w : ℝ) / n) := by
    have := Kr_ge 1
    positivity
  have h14 := sq_nonneg (((s ()).loc / M - r) + 2 * χ)
  nlinarith

/-- The walker that may be stopped is not too fast either. -/
lemma stop_aux (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (r : ℝ) (w : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : Unit → Walker), Ok A s → Wf s →
      E out w (rsF r) A s ≤
        if (s ()).live then gS out w r A s else ((s ()).rest / M - r) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  induction w with
  | zero =>
    intro A s h hw
    have h1 : E out 0 (rsF r : (Fin n → Fin M) → _ → ℝ) A s = ((s ()).rest / M - r) ^ 2 := by
      rw [E_zero]; unfold rsF; rw [cav_const h.ne]
    rw [h1]
    split_ifs with hl
    · rw [hw () hl]; exact gS_ge hn hnM out 0 r h
    · exact le_rfl
  | succ w ih =>
    intro A s h hw
    rw [E_succ (by omega) out w _ h]
    split_ifs with hl
    · have h1 : T out (E out w (rsF r)) A s ≤ T out (gS out w r) A s := by
        refine T_mono_succ (by omega) out h (fun j hj => ?_) fun a b A' z hl2 => ?_
        · have := ih _ s (h.fresh fun hh => hj (mem_slots.2 hh)) hw
          rwa [if_pos hl] at this
        · obtain rfl : a = () := rfl
          have h3 := h.hop out hl2
          have h4 := ih _ _ h3 (hw.mv out _ _)
          split_ifs at h4 with h5
          · exact h4
          · refine h4.trans ?_
            have h6 : ((mv out (slot n (s ()).loc) (sg b * z) s) ()).rest =
                ((mv out (slot n (s ()).loc) (sg b * z) s) ()).loc := by
              simp [mv, Walker.go, hl]
            rw [h6]
            exact gS_ge hn hnM out w r h3
      refine h1.trans ?_
      have h2 : gS (n := n) (M := M) out w r = fun A s =>
          (fun A s => (fun A s => 2 * E out w (sqF r) A s) A s +
            (fun _ _ => 10 ^ 15 * Kr 1 * ((w : ℝ) / n)) A s) A s +
            (fun A s => 10 ^ 15 * (fun A s => Real.exp (1 / 8 * DD A s)) A s) A s := rfl
      rw [h2, T_add, T_add, T_const, T_mul, T_mul, ← E_succ (by omega) out w _ h]
      have h3 := T_exp (by omega) out (θ := 1 / 8) (by norm_num) (by norm_num) h
      unfold gS
      change T out _ A s ≤ ex (DD A s) + (Kr 1 - ex (DD A s)) / n at h3
      have h4 : (Kr 1 - ex (DD A s)) / n ≤ Kr 1 / n := by
        have := (ex_pos (DD A s)).le
        gcongr; linarith
      have h5 : 10 ^ 15 * Kr 1 * (((w + 1 : ℕ) : ℝ) / n) =
          10 ^ 15 * Kr 1 * ((w : ℝ) / n) + 10 ^ 15 * (Kr 1 / n) := by push_cast; ring
      rw [h5]
      linarith
    · have h1 : T out (E out w (rsF r)) A s ≤
          T out (fun _ _ => ((s ()).rest / M - r) ^ 2) A s := by
        refine T_mono_succ (by omega) out h (fun j hj => ?_) fun a b A' z hl2 => ?_
        · have := ih _ s (h.fresh fun hh => hj (mem_slots.2 hh)) hw
          rwa [if_neg hl] at this
        · obtain rfl : a = () := rfl
          have h4 := ih _ _ (h.hop out hl2) (hw.mv out _ _)
          have h5 : ((mv out (slot n (s ()).loc) (sg b * z) s) ()).live = false := by
            simp [mv, Walker.go, hl]
          have h6 : ((mv out (slot n (s ()).loc) (sg b * z) s) ()).rest = (s ()).rest := by
            simp [mv, Walker.go, hl]
          rwa [h5, h6, if_neg (by simp)] at h4
      exact h1.trans (T_const out _ A s).le

/-- The constant for a walker that may be stopped. -/
noncomputable def Cs : ℝ := 2 * Cv + 10 ^ 15 * Kr 1 + 5 * 10 ^ 15

lemma stop (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Unit → Walker} (h : Ok A s) (hw : Wf s) :
    E out w (rsF ((s ()).rest / M)) A s ≤ Cs * (w / n + ex (DD A s)) := by
  have h1 := stop_aux hn hnM out ((s ()).rest / M) w A s h hw
  have h2 := ex_pos (DD A s)
  have h3 : (0 : ℝ) ≤ w / n := by positivity
  have h4 : 0 ≤ Cv := by unfold Cv; have := K3_ge (r := 1) (κ := 1) zero_le_one; positivity
  have h5 := Kr_ge 1
  refine h1.trans ?_
  split_ifs with hl
  · unfold gS
    rw [hw () hl]
    have h6 := speed hn hnM out w A s h
    unfold Cs
    have h7 := mul_nonneg h4 h2.le
    have h8 : 0 ≤ Kr 1 * ex (DD A s) := by positivity
    nlinarith
  · rw [sub_self]
    have : 0 ≤ Cs := by unfold Cs; linarith
    rw [zero_pow two_ne_zero]
    exact mul_nonneg this (add_nonneg h3 h2.le)

/-- The square of the way, weighted with what is known. -/
noncomputable def wS (r : ℝ) (A : Fin n → Finset (Fin M)) (s : Unit → Walker) : ℝ :=
  ((s ()).rest / M - r) ^ 2 * ex (DD A s)

lemma T_wS (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (r : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Unit → Walker} (h : Ok A s) (hw : Wf s) :
    T out (wS r) A s ≤ (1 - 1 / n) * wS r A s +
      (K3 1 2 * ((s ()).rest / M - r) ^ 2 + 2048 * Real.exp (1 / 4 * DD A s)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := T_le_exp (B := wS r) (θ := 1 / 8) (θ' := 1 / 4)
    (a := 0) (C := ((s ()).rest / M - r) ^ 2) (κ := 2) (C' := 1024) (by omega) out
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by positivity) (by norm_num)
    (by norm_num) (fun j hj => by
      unfold wS ex
      rw [DD_fresh hj, zero_add])
    (fun i b A' z hl => by
      obtain rfl : i = () := rfl
      have h6 := DD_hop h out hl
      have h7 := hop_len hnM (by simp only [Fintype.card_unit]; omega) hl
      unfold wS
      set t := D (insert (slot n ((s ()).loc + sg b * z)) (slots n s)) A' with ht
      have ht0 : 0 ≤ t := D_nonneg _ _
      have h8 := ex_mono h6
      have h9 := sq_le_ex ht0
      have h10 : (0 : ℝ) ≤ z / M := by positivity
      have h11 : Real.exp (1 / 4 * t) = ex t * ex t := by
        unfold ex; rw [← Real.exp_add]; ring_nf
      have h12 := ex_pos t
      set r' := (((mv out (slot n (s ()).loc) (sg b * z) s) ()).rest : ℝ) / M with hr'
      have h13 : (r' - r) ^ 2 ≤ 2 * ((s ()).rest / M - r) ^ 2 + 8 * (1 + t) ^ 2 := by
        by_cases hl2 : (s ()).live = true
        · have e : r' = (s ()).rest / M + sg b * (z / M) := by
            rw [hr', hw () hl2]
            simp only [mv, if_true, Walker.go, hl2]
            push_cast; ring
          have h13 : ((z : ℝ) / M) ^ 2 ≤ (2 * (1 + t)) ^ 2 := by gcongr; linarith
          have h14 := sg_sq b
          have h16 : ((sg b : ℝ) * (z / M)) ^ 2 = (z / M : ℝ) ^ 2 := by
            rw [mul_pow, h14, one_mul]
          rw [e]
          have h17 := sq_nonneg (((s ()).rest / M - r) - (sg b : ℝ) * (z / M))
          nlinarith
        · have e : r' = (s ()).rest / M := by
            rw [hr']; simp [mv, Walker.go, hl2]
          rw [e]
          nlinarith [sq_nonneg ((s ()).rest / M - r), sq_nonneg (1 + t)]
      change _ ≤ 0 + 2 * ((s ()).rest / M - r) ^ 2 * ex t + 1024 * Real.exp (1 / 4 * t)
      rw [h11]
      calc (r' - r) ^ 2 * ex (DD (update A' (slot n (s ()).loc) univ)
            (mv out (slot n (s ()).loc) (sg b * z) s))
          ≤ (2 * ((s ()).rest / M - r) ^ 2 + 8 * (128 * ex t)) * ex t :=
            mul_le_mul (by linarith) h8 (ex_pos _).le (by positivity)
        _ = _ := by ring)
  refine h2.trans (le_of_eq ?_)
  unfold wS ex
  simp only [Fintype.card_unit]
  push_cast
  field_simp
  ring

/-- The constant of the weighted bound. -/
noncomputable def Cw : ℝ := K3 1 2 * Cs + 2048 * (1 + Kr 1)

/-- The weighted square of the way after `k` updates. -/
lemma weighted (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (m : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Unit → Walker} (h : Ok A s) (hw : Wf s) :
    ((T out)^[m] (wS ((s ()).rest / M))) A s ≤
      Cw * (m / n + Real.exp (1 / 4 * DD A s)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  set r : ℝ := (s ()).rest / M with hr
  have hD := DD_nonneg A s
  have h4 : 0 ≤ Cv := by unfold Cv; have := K3_ge (r := 1) (κ := 1) zero_le_one; positivity
  have h5 := Kr_ge 1
  have hCs : 0 ≤ Cs := by unfold Cs; linarith
  have hK3 := K3_ge (r := 1) (κ := 2) (by norm_num)
  have hE1 : 1 ≤ Real.exp (1 / 4 * DD A s) := Real.one_le_exp (by positivity)
  have hE2 : ex (DD A s) ≤ Real.exp (1 / 4 * DD A s) := by unfold ex; gcongr; norm_num
  have key : ∀ k ≤ m, ((T out)^[k] (wS r)) A s ≤ Cw * (m / n + Real.exp (1 / 4 * DD A s)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : wS r A s = 0 := by unfold wS; rw [← hr]; ring
      simp only [iterate_zero, id, this]
      unfold Cw; positivity
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [iterate_succ_apply]
      have h2 := T_iter_mono (B := T out (wS r)) (B' := fun A s =>
        (fun A s => (1 - 1 / (n : ℝ)) * wS r A s) A s +
        (fun A s => (fun A s => K3 1 2 / n * (fun _ s => ((s ()).rest / M - r) ^ 2) A s) A s +
          (fun A s => 2048 / n * (fun A s => Real.exp (1 / 4 * DD A s)) A s) A s) A s)
        (by omega) out k (fun A s h hw => (T_wS hn hnM out r h hw).trans (le_of_eq (by ring)))
        A s h hw
      refine h2.trans ?_
      rw [T_iter_add, T_iter_add, T_iter_mul, T_iter_mul, T_iter_mul]
      have h6 := T_iter_eq_E (n := n) (M := M) (by omega) out k
        (fun s : Unit → Walker => ((s ()).rest / M - r : ℝ) ^ 2) A s h
      have h7 := stop hn hnM out k h hw
      rw [← hr] at h7
      change E out k (fun _ s => ((s ()).rest / M - r : ℝ) ^ 2) A s ≤ _ at h7
      rw [← h6] at h7
      have h8 := T_iter_exp (θ := 1 / 4) (by omega) out (by norm_num) (by norm_num) k h hw
      simp only [Fintype.card_unit] at h8
      have hkm : (k : ℝ) / n ≤ m / n := by gcongr; omega
      set X := ((T out)^[k] fun _ s => ((s ()).rest / M - r : ℝ) ^ 2) A s
      set Y := ((T out)^[k] fun A s => Real.exp (1 / 4 * DD A s)) A s
      set W := ((T out)^[k] (wS r)) A s
      set u := (m : ℝ) / n
      set e := Real.exp (1 / 4 * DD A s)
      have hu : 0 ≤ u := by positivity
      have h9 : X ≤ Cs * (u + e) := h7.trans (by gcongr)
      have h10 : K3 1 2 * X + 2048 * Y ≤ Cw * (u + e) := by
        unfold Cw
        have h11 := mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ K3 1 2)
        have h12 : Kr 1 ≤ Kr 1 * (u + e) := by
          have : 1 ≤ u + e := by linarith
          nlinarith
        nlinarith
      have h13 : (0 : ℝ) ≤ 1 - 1 / n := by rw [sub_nonneg, div_le_one hn0]; exact hn1
      have h14 := mul_le_mul_of_nonneg_left h1 h13
      have h15 : K3 1 2 / n * X + 2048 / n * Y = (K3 1 2 * X + 2048 * Y) / n := by ring
      have h16 : (K3 1 2 * X + 2048 * Y) / n ≤ Cw * (u + e) / n := by gcongr
      have h17 : (1 - 1 / (n : ℝ)) * (Cw * (u + e)) + Cw * (u + e) / n = Cw * (u + e) := by ring
      change (1 - 1 / (n : ℝ)) * W + (K3 1 2 / n * X + 2048 / n * Y) ≤ _
      linarith
  exact key m le_rfl

end Coin
