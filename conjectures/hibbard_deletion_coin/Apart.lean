import conjectures.hibbard_deletion_coin.Jump

/-! Two walkers that have not met end up apart, on average. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The two walkers are in different slots. -/
def Unmet (n : ℕ) [NeZero n] (s : Fin 2 → Walker) : Prop :=
  slot n (s 0).loc ≠ slot n (s 1).loc

lemma Unmet.inj {s : Fin 2 → Walker} (h : Unmet n s) :
    Injective fun a => slot n (s a).loc := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h
  · exact absurd hab.symm h
  · rfl

lemma Unmet.card {s : Fin 2 → Walker} (h : Unmet n s) : (slots n s).card = 2 := by
  unfold slots
  rw [card_image_of_injective _ h.inj]; simp

lemma gap_step (hn : 2 ≤ n) (out : Way) (w : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) (hs : Unmet n s) :
    E out (w + 1) gapF A s = (∑ j ∈ (slots n s)ᶜ, E out.sw w gapF (update A j univ) s +
      (hop2 out (E out.sw w gapF) A s 0 + hop2 out (E out.sw w gapF) A s 1)) / n := by
  rw [E_succ hn out w _ h, T_eq out _ A hs.inj, Fin.sum_univ_two]

lemma hopE_nonneg (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (h0 : A (slot n p) = {lev n M p})
    {F : (Fin n → Finset (Fin M)) → ℕ → ℝ} (h : ∀ A' z, Leaf p b A A' z → 0 ≤ F A' z) :
    0 ≤ hopE p b A F := by
  have := hopE_mono hn hA h0 (F := fun _ _ => (0 : ℝ)) h
  rwa [hopE_const] at this

/-- The walker that goes away from the other one when it hops to the side `b`. -/
def ow (b : Bool) : Fin 2 := if b then 1 else 0

/-- One of the two sides has a chance of at least a half. -/
lemma Way.half (o : Way) : ∃ b, 1 / 2 ≤ o.wt b := by
  by_contra h
  push Not at h
  linarith [h true, h false, o.wt_add]

/-- The way in which one update can be bounded from below. -/
lemma gap_step_ge (hn : 2 ≤ n) (out : Way) (w : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Pair A s) (hs : Unmet n s) {u : Fin n → ℝ} {v : ℝ} (e : Bool)
    (hu : ∀ j ∉ slots n s, u j ≤ E out.sw w gapF (update A j univ) s)
    (hv : v ≤ hopE (s (ow e)).loc e A fun A' z => E out.sw w gapF
      (update A' (slot n (s (ow e)).loc) univ)
        (mv out (slot n (s (ow e)).loc) (sg e * z) s)) :
    (∑ j ∈ (slots n s)ᶜ, u j + out.wt e * v) / n ≤ E out (w + 1) gapF A s := by
  rw [gap_step hn out w h.ok hs]
  have h1 : ∀ a b, 0 ≤ out.wt b * hopE (s a).loc b A fun A' z => E out.sw w gapF
      (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s) :=
    fun a b => mul_nonneg (out.wt_nonneg b) (hopE_nonneg hn h.ok.ne (h.ok.occ a) fun A' z hl =>
      gap_nonneg hn out.sw w ((pair_closed out).hop h a b A' z hl))
  refine div_le_div_of_nonneg_right (add_le_add
    (sum_le_sum fun j hj => hu j (mem_compl.1 hj)) ?_) (Nat.cast_nonneg n)
  · refine (mul_le_mul_of_nonneg_left hv (out.wt_nonneg e)).trans ?_
    unfold hop2
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have h2 := h1 0 true
    have h3 := h1 0 false
    have h4 := h1 1 true
    have h5 := h1 1 false
    cases e
    · simp only [ow, Bool.false_eq_true, if_false]
      linarith
    · simp only [ow, if_true]
      linarith

/-- The number that decides when two walkers are far apart. -/
def L0 : ℕ := 10 ^ 7

lemma exp_fresh {β D c : ℝ} : Real.exp (-(β * D)) * (1 + β * c) ≤ Real.exp (-(β * (D - c))) := by
  have e : -(β * (D - c)) = -(β * D) + β * c := by ring
  rw [e, Real.exp_add]
  have := Real.add_one_le_exp (β * c)
  have h2 := Real.exp_pos (-(β * D))
  nlinarith

/-- The sum over the refilled slots. -/
lemma sum_fresh {s : Fin 2 → Walker} (hs : Unmet n s) (A : Fin n → Finset (Fin M)) {C β ρ : ℝ}
    (hC : 0 ≤ C) :
    (n - 2) * (C * Real.exp (-(β * DD A s)) - ρ) +
        C * Real.exp (-(β * DD A s)) * (β * DD A s) ≤
      ∑ j ∈ (slots n s)ᶜ, (C * Real.exp (-(β * (DD A s - cj A j))) - ρ) := by
  have h1 : ∑ j ∈ (slots n s)ᶜ, (C * (Real.exp (-(β * DD A s)) * (1 + β * cj A j)) - ρ) ≤
      ∑ j ∈ (slots n s)ᶜ, (C * Real.exp (-(β * (DD A s - cj A j))) - ρ) := by
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (exp_fresh (β := β) (D := DD A s) (c := cj A j)) hC
    linarith
  refine le_trans (le_of_eq ?_) h1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl_slots, hs.card, ← mul_sum, ← mul_sum,
    sum_add_distrib, sum_const, nsmul_eq_mul, card_compl_slots, hs.card, ← mul_sum]
  have : ∑ i ∈ (slots n s)ᶜ, cj A i = DD A s := rfl
  rw [this]
  push_cast
  ring

/-- Two walkers that are far apart stay apart. -/
lemma far (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), Pair A s → Unmet n s →
      (L0 : ℝ) ≤ (((s 1).loc : ℝ) - (s 0).loc) / M →
      Real.exp (-(2 * DD A s)) - (1 - 2 / n) ^ w ≤ E out w gapF A s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ : (0 : ℝ) ≤ 1 - 2 / n := by rw [sub_nonneg, div_le_one hn0]; linarith
  induction w generalizing out with
  | zero =>
    intro A s h _ _
    have h1 := gap_nonneg (by omega) out 0 h
    have h2 : Real.exp (-(2 * DD A s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [DD_nonneg A s])
    simp only [pow_zero]; linarith
  | succ w ih =>
    intro A s h hs hL
    rcases le_or_gt (DD A s) 1 with hD | hD
    · have h1 := (abs_le.1 (gap_drift hn hnM out (w + 1) h.ok)).1
      have h2 : Real.exp (-(2 * DD A s)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [DD_nonneg A s])
      have h3 := pow_nonneg hρ (w + 1)
      have h4 : (L0 : ℝ) = 10 ^ 7 := by unfold L0; norm_num
      rw [h4] at hL
      linarith
    · have h1 := gap_step_ge (by omega) out w h hs (v := 0) false
        (u := fun j => 1 * Real.exp (-(2 * (DD A s - cj A j))) - (1 - 2 / n) ^ w)
        (fun j hj => by
          have h2 := ih out.sw _ s ((pair_closed out).fresh h j hj) hs hL
          rw [DD_fresh hj] at h2
          linarith)
        (hopE_nonneg (by omega) h.ok.ne (h.ok.occ 0) fun A' z hl =>
          gap_nonneg (by omega) out.sw w ((pair_closed out).hop h 0 false A' z hl))
      refine le_trans ?_ h1
      have h2 := sum_fresh hs A (C := 1) (β := 2) (ρ := (1 - 2 / (n : ℝ)) ^ w) zero_le_one
      rw [le_div_iff₀ hn0]
      refine le_trans ?_ (add_le_add_left h2 _)
      have h3 : (1 - 2 / (n : ℝ)) ^ (w + 1) * n = (n - 2) * (1 - 2 / (n : ℝ)) ^ w := by
        rw [pow_succ]; field_simp
      have h4 := Real.exp_pos (-(2 * DD A s))
      rw [sub_mul, h3]
      nlinarith

/-- The constants of the next lemma. -/
noncomputable def q0 : ℝ := Real.exp (-(4 * L0 + 4))
noncomputable def p0 : ℝ := Real.exp (-(2 * (3 / q0))) * q0 / 2
noncomputable def c1 : ℝ := p0 / 8

lemma q0_pos : 0 < q0 := Real.exp_pos _
lemma q0_le : q0 ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) L0])
lemma p0_pos : 0 < p0 := by unfold p0; have := q0_pos; positivity
lemma c1_pos : 0 < c1 := by unfold c1; have := p0_pos; positivity
lemma c1_le : c1 ≤ 1 := by
  have h1 := q0_pos
  have h2 := q0_le
  have h3 : Real.exp (-(2 * (3 / q0))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 3 / q0 := by positivity
    linarith)
  have h4 := Real.exp_pos (-(2 * (3 / q0)))
  unfold c1 p0
  nlinarith

/-- A long hop away from the other walker that does not reveal too much. -/
lemma jump_out (e : Bool) (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Pair A s) (hD : DD A s < 1 / 2)
    (hL : (((s 1).loc : ℝ) - (s 0).loc) / M < L0) :
    p0 ≤ hopE (s (ow e)).loc e A fun A' z => if L0 * M ≤ z then
      Real.exp (-(2 * D (insert (slot n ((s (ow e)).loc + sg e * z)) (slots n s)) A')) else 0 := by
  have hM := M_pos' (M := M)
  have hn2 : 2 ≤ n := by omega
  have hq := q0_pos
  have hq1 := q0_le
  have h1 := jump hn hnM (s (ow e)).loc e h.ok.ne (h.ok.occ (ow e)) (slots n s) (by
    intro i hi y y1 y2 h3
    obtain ⟨a, rfl⟩ := mem_slots.1 hi
    rw [h.ok.occ a, mem_singleton]
    intro h4
    have h5 := dvd_of_slot_lev h3 h4
    have h6 := h.le
    have h7 : ((s 1).loc : ℝ) - (s 0).loc < L0 * M := by rwa [div_lt_iff₀ hM] at hL
    have h7' : (s 1).loc - (s 0).loc < L0 * M := by exact_mod_cast h7
    have h8 : (y : ℤ) < L0 * M := by exact_mod_cast y2
    have h9 : 2 * ((L0 : ℤ) * M) ≤ n * M := by
      have : 2 * (L0 * M) ≤ n * M := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast this
    have h10 : (s 0).loc ≤ (s a).loc ∧ (s a).loc ≤ (s 1).loc := by
      fin_cases a <;> simp [h6]
    cases e
    · simp only [ow, Bool.false_eq_true, if_false] at h5
      have h11 : (n * M : ℤ) ∣ (s a).loc - (s 0).loc + y := by
        have e : (s a).loc - (s 0).loc + y = -((s 0).loc + sg false * y - (s a).loc) := by
          simp only [sg]; simp
          ring
        rw [e]; exact (dvd_neg).2 h5
      have h12 := Int.le_of_dvd (by omega) h11
      omega
    · simp only [ow, if_true] at h5
      have h11 : (n * M : ℤ) ∣ (s 1).loc - (s a).loc + y := by
        have e : (s 1).loc - (s a).loc + y = (s 1).loc + sg true * y - (s a).loc := by
          simp only [sg]; simp
          ring
        rw [e]; exact h5
      have h12 := Int.le_of_dvd (by omega) h11
      omega) (by
    intro i hi
    have h3 := cj_le_DD hi (A := A)
    have h4 : cj A i ≤ 1 / 2 := by linarith
    unfold cj at h4
    have h5 : 1 / 2 ≤ ((A i).card : ℝ) / M := by linarith
    rw [le_div_iff₀ hM] at h5
    linarith)
  set p := (s (ow e)).loc with hp
  set R := 3 / q0 with hR
  have hR0 : 0 < R := by positivity
  have h2 := hopE_lin (α := 0) (β := 1 / R) (by positivity) p e (slots n s) A
  have h3 : hopE p e A (fun A' z => Real.exp (-(2 * R)) *
      ((if L0 * M ≤ z then (1 : ℝ) else 0) + (-1) * (0 + 1 / R *
        D (insert (slot n (p + sg e * z)) (slots n s)) A'))) ≤
      hopE p e A fun A' z => if L0 * M ≤ z then
      Real.exp (-(2 * D (insert (slot n (p + sg e * z)) (slots n s)) A')) else 0 := by
    refine hopE_mono hn2 h.ok.ne (h.ok.occ (ow e)) fun A' z _ => ?_
    set t := D (insert (slot n (p + sg e * z)) (slots n s)) A'
    have ht : 0 ≤ t := D_nonneg _ _
    have hE := Real.exp_pos (-(2 * R))
    have ht2 : 0 ≤ 1 / R * t := by positivity
    split_ifs
    · rcases le_or_gt t R with h4 | h4
      · have h5 : Real.exp (-(2 * R)) ≤ Real.exp (-(2 * t)) := by gcongr
        nlinarith
      · have h5 : 1 < 1 / R * t := by rw [one_div, inv_mul_eq_div, one_lt_div hR0]; exact h4
        have h6 := Real.exp_pos (-(2 * t))
        nlinarith
    · nlinarith
  refine le_trans ?_ h3
  rw [hopE_mul, hopE_add, hopE_mul]
  have h4 : 1 / R * (D (slots n s) A + 1) ≤ q0 / 2 := by
    have h5 : D (slots n s) A < 1 / 2 := hD
    have h6 : 1 / R = q0 / 3 := by rw [hR]; field_simp
    rw [h6]
    nlinarith
  have h5 : q0 / 2 ≤ hopE p e A (fun _ z => if L0 * M ≤ z then (1 : ℝ) else 0) +
      -1 * hopE p e A (fun A' z => 0 + 1 / R *
        D (insert (slot n (p + sg e * z)) (slots n s)) A') := by
    unfold q0 at *
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(2 * R))).le
  unfold p0
  rw [← hR]
  linarith

/-- The new distance after a hop away from the other walker. -/
lemma gap_out (out : ℤ → Bool) {s : Fin 2 → Walker} (hs : Unmet n s) (e : Bool) (z : ℕ) :
    (((mv out (slot n (s (ow e)).loc) (sg e * z) s 1).loc : ℝ) -
        (mv out (slot n (s (ow e)).loc) (sg e * z) s 0).loc) / M =
      (((s 1).loc : ℝ) - (s 0).loc) / M + z / M := by
  cases e
  · simp only [ow, Bool.false_eq_true, if_false]
    rw [mv_loc_eq out _ rfl, mv_loc_ne out _ hs.symm]
    simp only [sg]; push_cast; simp; ring
  · simp only [ow, if_true]
    rw [mv_loc_eq out _ rfl, mv_loc_ne out _ hs]
    simp only [sg]; push_cast; simp; ring

/-- **Two walkers that have not met end up apart, on average.** -/
lemma apart (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), Pair A s → Unmet n s →
      c1 * Real.exp (-(4 * DD A s)) - (1 - 2 / n) ^ w ≤ E out w gapF A s := by
  have hL0 : L0 = 10 ^ 7 := rfl
  have hn16 : 16 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hρ : (0 : ℝ) ≤ 1 - 2 / n := by rw [sub_nonneg, div_le_one hn0]; linarith
  have hc1 := c1_pos
  have hc2 := c1_le
  induction w generalizing out with
  | zero =>
    intro A s h _
    have h1 := gap_nonneg hn2 out 0 h
    have h2 : Real.exp (-(4 * DD A s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [DD_nonneg A s])
    have h3 := Real.exp_pos (-(4 * DD A s))
    simp only [pow_zero]; nlinarith
  | succ w ih =>
    intro A s h hs
    have hD0 := DD_nonneg A s
    have hE := Real.exp_pos (-(4 * DD A s))
    have hE1 : Real.exp (-(4 * DD A s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hfresh : ∀ j ∉ slots n s, c1 * Real.exp (-(4 * (DD A s - cj A j))) - (1 - 2 / n) ^ w ≤
        E out.sw w gapF (update A j univ) s := by
      intro j hj
      have h2 := ih out.sw _ s ((pair_closed out).fresh h j hj) hs
      rwa [DD_fresh hj] at h2
    have h2 := sum_fresh hs A (C := c1) (β := 4) (ρ := (1 - 2 / (n : ℝ)) ^ w) hc1.le
    have h3 : (1 - 2 / (n : ℝ)) ^ (w + 1) * n = (n - 2) * (1 - 2 / (n : ℝ)) ^ w := by
      rw [pow_succ]; field_simp
    rcases le_or_gt (1 / 2) (DD A s) with hD | hD
    · have h1 := gap_step_ge hn2 out w h hs (v := 0) false hfresh
        (hopE_nonneg hn2 h.ok.ne (h.ok.occ 0) fun A' z hl =>
          gap_nonneg hn2 out.sw w ((pair_closed out).hop h 0 false A' z hl))
      refine le_trans ?_ h1
      rw [le_div_iff₀ hn0]
      refine le_trans ?_ (add_le_add_left h2 _)
      rw [sub_mul, h3]
      have : 0 ≤ c1 * Real.exp (-(4 * DD A s)) := by positivity
      nlinarith
    rcases le_or_gt (L0 : ℝ) ((((s 1).loc : ℝ) - (s 0).loc) / M) with hg | hg
    · have h1 := far hn16 hnM out (w + 1) A s h hs hg
      have h4 : Real.exp (-(4 * DD A s)) ≤ Real.exp (-(2 * DD A s)) := by gcongr; linarith
      nlinarith
    rcases le_or_gt c1 ((1 - 2 / (n : ℝ)) ^ (w + 1)) with hr | hr
    · have h1 := gap_nonneg hn2 out (w + 1) h
      nlinarith
    have hw : (1 - 2 / (n : ℝ)) ^ w ≤ 2 * c1 := by
      have h4 := pow_nonneg hρ w
      rw [pow_succ] at hr
      have h5 : (1 : ℝ) / 2 ≤ 1 - 2 / n := by
        have : (2 : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
        linarith
      nlinarith
    obtain ⟨e, he⟩ := out.half
    have hj := jump_out e hn hnM h hD hg
    have h4 : p0 + (-(1 - 2 / (n : ℝ)) ^ w) ≤
        hopE (s (ow e)).loc e A fun A' z => E out.sw w gapF
          (update A' (slot n (s (ow e)).loc) univ)
          (mv out (slot n (s (ow e)).loc) (sg e * z) s) := by
      refine le_trans (add_le_add_left hj _) ?_
      rw [← hopE_const (s (ow e)).loc e A (-(1 - 2 / (n : ℝ)) ^ w), ← hopE_add]
      refine hopE_mono hn2 h.ok.ne (h.ok.occ (ow e)) fun A' z hl => ?_
      have h5 := (pair_closed out).hop h (ow e) e A' z hl
      have h6 := gap_nonneg hn2 out.sw w h5
      have h7 := pow_nonneg hρ w
      have h8 := DD_hop h.ok out hl
      set t := D (insert (slot n ((s (ow e)).loc + sg e * z)) (slots n s)) A'
      split_ifs with hz
      · have hz' : (L0 : ℝ) ≤ z / M := by
          rw [le_div_iff₀ (M_pos' (M := M))]; exact_mod_cast hz
        have hgap := gap_out (M := M) out hs e z
        have hg0 : 0 ≤ (((s 1).loc : ℝ) - (s 0).loc) / M := by
          have : ((s 0).loc : ℝ) ≤ (s 1).loc := by exact_mod_cast h.le
          apply div_nonneg _ (M_pos' (M := M)).le; linarith
        have ht : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have : 0 ≤ t := D_nonneg _ _
          linarith)
        by_cases hu : Unmet n (mv out (slot n (s (ow e)).loc) (sg e * z) s)
        · have h9 := far hn16 hnM out.sw w _ _ h5 hu (by rw [hgap]; linarith)
          have h10 : Real.exp (-(2 * t)) ≤ Real.exp (-(2 * DD
            (update A' (slot n (s (ow e)).loc) univ)
            (mv out (slot n (s (ow e)).loc) (sg e * z) s))) := by
            gcongr
          linarith
        · unfold Unmet at hu
          push Not at hu
          rw [gap_same hn2 out.sw w h5.ok hu, hgap]
          have : (L0 : ℝ) = 10 ^ 7 := by rw [hL0]; norm_num
          linarith
      · linarith
    have h1 := gap_step_ge hn2 out w h hs e hfresh h4
    refine le_trans ?_ h1
    rw [le_div_iff₀ hn0]
    refine le_trans ?_ (add_le_add_left h2 _)
    rw [sub_mul, h3]
    have h11 : p0 = 8 * c1 := by unfold c1; ring
    have h14 : 1 / 2 * (p0 + -(1 - 2 / (n : ℝ)) ^ w) ≤
        out.wt e * (p0 + -(1 - 2 / (n : ℝ)) ^ w) :=
      mul_le_mul_of_nonneg_right he (by rw [h11]; linarith)
    refine le_trans ?_ (add_le_add_right h14 _)
    rw [h11]
    have h12 : 0 ≤ c1 * Real.exp (-(4 * DD A s)) * (4 * DD A s) := by positivity
    have h13 : c1 * Real.exp (-(4 * DD A s)) ≤ c1 := by nlinarith
    nlinarith

end Coin
