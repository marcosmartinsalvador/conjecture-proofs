import conjectures.hibbard_deletion_coin.Alive

/-! No contact for a long time, from every state. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The chance of no contact in `r` updates. -/
noncomputable def rho (out : Way) (e : Bool) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ := (itr (fun o => TT 1 0 true o 0 1 e) out r fun _ _ => 1) A s

lemma rho_succ (out : Way) (e : Bool) (r : ℕ) :
    rho (n := n) (M := M) out e (r + 1) = TT 1 0 true out 0 1 e (rho out.sw e r) := by
  funext A s; unfold rho; rw [itr_succ]

lemma rho_nonneg (hn : 3 ≤ n) (out : Way) {e : Bool} (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) : 0 ≤ rho out e r A s :=
  TT_iter_nonneg (by omega) zero_le_one le_rfl
    (cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e)
    (fun _ _ _ => zero_le_one) r A s h

lemma rho_le (hn : 3 ≤ n) (out : Way) {e : Bool} (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) : rho out e r A s ≤ 1 := by
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  have h1 := kill_le_true hn out 0 1 e hcl (B := fun _ _ => 1) (fun _ _ _ => zero_le_one) r h
  rwa [TT_iter_const] at h1

/-- One update, from below: all free slots, and one more slot. -/
lemma rho_ge (hn : 3 ≤ n) (out : Way) {e : Bool} (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hf : ∀ j ∉ slots n s, a * Real.exp (-(12 * (DD A s - cj A j))) ≤
      rho out.sw e r (update A j univ) s)
    (hv : x = 0 ∨ slot n (s 0).loc ≠ slot n (s 1).loc ∧
      x ≤ rv (s 1).loc (s 1).loc e A (fun A3 zp zm zv =>
        ∑ b, out.wt (b == e) * ((if isC 0 1 e (slot n (s 1).loc) b zp zm s then 0 else 1) *
          rho out.sw e r (update A3 (slot n (s 1).loc) univ)
            (stt true out 0 1 e (slot n (s 1).loc) b zp zm zv s)))) :
    (a * Real.exp (-(12 * DD A s)) * (n - 2 + 12 * DD A s) + x) / n ≤ rho out e (r + 1) A s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  rw [rho_succ]
  have h1 := le_TT (κ0 := 1) (κ1 := 0) (tr := true) (out := out) (u := (0 : Fin 2)) (v := 1) (e := e)
    (B := rho out.sw e r) (A := A) (s := s)
    (w := fun j => if j ∉ slots n s then a * Real.exp (-(12 * (DD A s - cj A j)))
      else if j = slot n (s 1).loc then x else 0)
    (fun j hj => by rw [if_pos hj, one_mul]; exact hf j hj)
    (fun i => by
      have hi : slot n (s i).loc ∈ slots n s := mem_slots.2 ⟨i, rfl⟩
      simp only [hi, not_true_eq_false, if_false]
      have hnn : ∀ i : Fin 2, 0 ≤ rv (s i).loc (s 1).loc e A (fun A3 zp zm zv =>
          ∑ b, out.wt (b == e) * ((if isC 0 1 e (slot n (s i).loc) b zp zm s then 0 else 1) *
            rho out.sw e r (update A3 (slot n (s i).loc) univ)
              (stt true out 0 1 e (slot n (s i).loc) b zp zm zv s))) := by
        intro i
        refine (rv_const (s i).loc (s 1).loc e A 0).symm.le.trans
          (rv_mono hn2 h.ok.ne (h.ok.occ i) (h.ok.occ 1) fun A3 zp zm zv hl => ?_)
        refine sum_nonneg fun b _ => mul_nonneg (out.wt_nonneg _)
          (mul_nonneg (by split_ifs <;> norm_num) ?_)
        exact rho_nonneg hn out.sw r (hcl.hop h i b _ _ _ _ hl)
      split_ifs with hj
      · rcases hv with hv | ⟨hv1, hv2⟩
        · rw [hv]; exact hnn i
        · have hi1 : i = 1 := by
            fin_cases i
            · exact absurd hj hv1
            · rfl
          rw [hi1]; exact hv2
      · exact hnn i)
  refine le_trans ?_ h1
  gcongr
  rw [← sum_compl_add_sum (slots n s)]
  have h2 : ∑ j ∈ slots n s, (if j ∉ slots n s then a * Real.exp (-(12 * (DD A s - cj A j)))
      else if j = slot n (s 1).loc then x else 0) = x := by
    rw [sum_congr rfl (g := fun j => if j = slot n (s 1).loc then x else 0)
      (fun j hj => by simp [hj]), sum_ite_eq' (slots n s)]
    rw [if_pos (mem_slots.2 ⟨1, rfl⟩)]
  have h3 : ∑ j ∈ (slots n s)ᶜ, a * Real.exp (-(12 * DD A s)) * (1 + 12 * cj A j) ≤
      ∑ j ∈ (slots n s)ᶜ, (if j ∉ slots n s then a * Real.exp (-(12 * (DD A s - cj A j)))
      else if j = slot n (s 1).loc then x else 0) := by
    refine sum_le_sum fun j hj => ?_
    rw [if_pos (mem_compl.1 hj), mul_assoc]
    exact mul_le_mul_of_nonneg_left exp_fresh ha
  rw [h2]
  refine add_le_add (le_trans ?_ h3) le_rfl
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, card_compl_slots]
  have h4 : ((slots n s).card : ℝ) ≤ 2 := by
    have := card_slots_le (n := n) s
    simp only [Fintype.card_fin] at this; exact_mod_cast this
  have h5 : ∑ i ∈ (slots n s)ᶜ, cj A i = DD A s := rfl
  rw [h5]
  refine mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha (Real.exp_pos _).le)

/-- A long hop of the second walker. -/
lemma long_hop {L : ℕ} (hn : 4 * L + 4 ≤ n) (hnM : n ≤ M) {e : Bool} {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) (hD : DD A s < 1 / 2) (hL : gq M e s < L) :
    Real.exp (-(4 * L + 4)) ≤
      hopE (s 1).loc e A (fun _ z => if L * M ≤ z then 1 else 0) := by
  have hM := M_pos' (M := M)
  refine jump hn hnM (s 1).loc e h.ok.ne (h.ok.occ 1) (slots n s) ?_ ?_
  · intro i hi y y1 y2 h3
    obtain ⟨a, rfl⟩ := mem_slots.1 hi
    rw [h.ok.occ a, mem_singleton]
    intro h4
    have h5 := dvd_of_slot_lev h3 h4
    have h6 := h.pos
    have h7 : ((sg e * ((s 1).loc - (s 0).loc) : ℤ) : ℝ) < L * M := by
      unfold gq at hL; rwa [div_lt_iff₀ hM] at hL
    have h7' : sg e * ((s 1).loc - (s 0).loc) < L * M := by exact_mod_cast h7
    have h8 : (y : ℤ) < L * M := by exact_mod_cast y2
    have h9 : 2 * ((L : ℤ) * M) ≤ n * M := by
      have : 2 * (L * M) ≤ n * M := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast this
    have hse := sg_mul_self e
    have h10 : 0 ≤ sg e * ((s 1).loc - (s a).loc) ∧
        sg e * ((s 1).loc - (s a).loc) ≤ sg e * ((s 1).loc - (s 0).loc) := by
      fin_cases a <;> simp [h6.le]
    have h11 : (n * M : ℤ) ∣ sg e * ((s 1).loc - (s a).loc) + y := by
      have e1 : sg e * ((s 1).loc - (s a).loc) + y =
          sg e * ((s 1).loc + sg e * y - (s a).loc) := by linear_combination (-(y : ℤ)) * hse
      rw [e1]; exact Dvd.dvd.mul_left h5 _
    have h12 := Int.le_of_dvd (by omega) h11
    omega
  · intro i hi
    have h3 := cj_le_DD hi (A := A)
    have h4 : cj A i ≤ 1 / 2 := by linarith
    unfold cj at h4
    have h5 : 1 / 2 ≤ ((A i).card : ℝ) / M := by linarith
    rw [le_div_iff₀ hM] at h5
    linarith

set_option maxHeartbeats 1000000 in
/-- One long hop brings the second walker far. -/
lemma hop_far {L : ℕ} (hnL : 4 * L + 4 ≤ n) (hnM : n ≤ M) (hn3 : 3 ≤ n) (out : Way)
    {e : Bool} {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s)
    (hD : DD A s < 1 / 2) (hg : gq M e s < L) (hne : slot n (s 0).loc ≠ slot n (s 1).loc)
    {c' K : ℝ} (hc'0 : 0 ≤ c') (hK0 : 0 ≤ K)
    (hK : 16 * Real.exp (-(K / 2)) ≤ Real.exp (-(4 * L + 4)) / 2) (hwt : 1 / 2 ≤ out.wt e) {r : ℕ}
    (far : ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
      (L : ℝ) ≤ gq M e s → c' * Real.exp (-(12 * DD A s)) ≤ rho out.sw e r A s) :
    c' * (Real.exp (-(12 * (K + 3))) * (Real.exp (-(4 * L + 4)) / 2)) / 2 ≤
      rv (s 1).loc (s 1).loc e A (fun A3 zp zm zv =>
          ∑ b, out.wt (b == e) * ((if isC 0 1 e (slot n (s 1).loc) b zp zm s then 0 else 1) *
            rho out.sw e r (update A3 (slot n (s 1).loc) univ)
              (stt true out 0 1 e (slot n (s 1).loc) b zp zm zv s))) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hM := M_pos' (M := M)
  have hD0 := DD_nonneg A s
  have hcl := cl_pc (M := M) hn3 out (u := (0 : Fin 2)) (v := 1) (by decide) e
  have h2 : rv (s 1).loc (s 1).loc e A (fun A3 zp zm zv =>
      c' / 2 * Real.exp (-(12 * (K + 3))) * ((if L * M ≤ zp then (1 : ℝ) else 0) +
        (-Real.exp (-(K / 2))) * Real.exp (1 / 2 * D3 A3 s (s 1).loc (s 1).loc e zp zm zv))) ≤
      rv (s 1).loc (s 1).loc e A (fun A3 zp zm zv =>
    ∑ b, out.wt (b == e) * ((if isC 0 1 e (slot n (s 1).loc) b zp zm s then 0 else 1) *
      rho out.sw e r (update A3 (slot n (s 1).loc) univ)
        (stt true out 0 1 e (slot n (s 1).loc) b zp zm zv s))) := by
    refine rv_mono hn2 h.ok.ne (h.ok.occ 1) (h.ok.occ 1) fun A3 zp zm zv hl => ?_
    have hP := fun b => hcl.hop h 1 b _ _ _ _ hl
    have hN := fun b => rho_nonneg hn3 out.sw r (hP b)
    have h3 : (if isC 0 1 e (slot n (s 1).loc) true zp zm s then (0 : ℝ) else 1) = 1 := by
      rw [if_neg]
      unfold isC
      rintro (⟨h4, -⟩ | ⟨-, h4, -⟩)
      · exact hne h4
      · exact absurd h4 (by decide)
    rw [Fintype.sum_bool, h3, one_mul, Bool.true_beq]
    have h4 : 0 ≤ out.wt (false == e) * ((if isC 0 1 e (slot n (s 1).loc) false zp zm s then (0 : ℝ) else 1) *
        rho out.sw e r (update A3 (slot n (s 1).loc) univ)
          (stt true out 0 1 e (slot n (s 1).loc) false zp zm zv s)) :=
      mul_nonneg (out.wt_nonneg _) (mul_nonneg (by split_ifs <;> norm_num) (hN false))
    set d := D3 A3 s (s 1).loc (s 1).loc e zp zm zv with hd
    have hd0 : 0 ≤ d := D3_nonneg _ _ _ _ _ _ _ _
    have hkey : c' * Real.exp (-(12 * (K + 3))) * ((if L * M ≤ zp then (1 : ℝ) else 0) +
        (-Real.exp (-(K / 2))) * Real.exp (1 / 2 * d)) ≤
        rho out.sw e r (update A3 (slot n (s 1).loc) univ)
          (stt true out 0 1 e (slot n (s 1).loc) true zp zm zv s) := by
      have hE : Real.exp (-(K / 2)) * Real.exp (1 / 2 * d) = Real.exp ((d - K) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [neg_mul, hE]
      have hE0 := Real.exp_pos ((d - K) / 2)
      have hF0 := Real.exp_pos (-(12 * (K + 3)))
      by_cases hz : L * M ≤ zp ∧ d ≤ K
      · rw [if_pos hz.1]
        have h5 := (DD_stt (A3 := A3) h.ok true out 0 1 1 e true zp zm zv).2
        have h6 : (L : ℝ) ≤ gq M e (stt true out 0 1 e (slot n (s 1).loc) true zp zm zv s) := by
          rw [stt_mv out zv (fun hc => by
            have := h3; rw [if_pos hc.2] at this; exact absurd this (by norm_num))]
          unfold gq
          rw [mvf_loc, mvf_loc, if_pos rfl, if_neg hne, le_div_iff₀ hM]
          have h7 := h.pos
          have h8 : (L * M : ℤ) ≤ zp := by exact_mod_cast hz.1
          have h9 : sg e * ((s 1).loc + sg e * (if (true : Bool) = true then (zp : ℤ) else -zm) -
              ((s 0).loc + 0)) = sg e * ((s 1).loc - (s 0).loc) + zp := by
            rw [if_pos rfl]; linear_combination (zp : ℤ) * sg_mul_self e
          rw [h9]
          have : (L * M : ℤ) ≤ sg e * ((s 1).loc - (s 0).loc) + zp := by omega
          exact_mod_cast this
        refine le_trans ?_ (far _ _ (hP true) h6)
        have h7 : Real.exp (-(12 * (K + 3))) ≤ Real.exp (-(12 * DD (update A3
            (slot n (s 1).loc) univ) (stt true out 0 1 e (slot n (s 1).loc) true zp zm zv s))) := by
          gcongr; linarith [hz.2]
        have h8 : 0 ≤ c' * Real.exp (-(12 * (K + 3))) * Real.exp ((d - K) / 2) := by positivity
        have h9 := mul_le_mul_of_nonneg_left h7 hc'0
        linarith
      · refine le_trans ?_ (hN true)
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        by_cases h5 : L * M ≤ zp
        · have h6 : K < d := by by_contra h7; exact hz ⟨h5, by linarith⟩
          rw [if_pos h5]
          have : 1 ≤ Real.exp ((d - K) / 2) := Real.one_le_exp (by linarith)
          linarith
        · rw [if_neg h5]; linarith
    have hkey2 := mul_le_mul_of_nonneg_right hwt (hN true)
    linarith
  refine le_trans ?_ h2
  rw [rv_mul, rv_add, rv_mul]
  have h5 : rv (s 1).loc (s 1).loc e A (fun _ zp _ _ => if L * M ≤ zp then (1 : ℝ) else 0) =
      hopE (s 1).loc e A (fun _ z => if L * M ≤ z then 1 else 0) := by
    unfold rv; simp only [hopE_const]
  rw [h5]
  have h6 := long_hop hnL hnM h hD hg
  have h7 := rv_exp (θ := 1 / 2) (by norm_num) le_rfl hn2 (s := s) (y := (s 1).loc) (e := e)
    h.ok.ne (h.ok.occ 1)
  have h8 : Real.exp (1 / 2 * DD A s) ≤ 2 := by
    have h9 : Real.exp (1 / 2 * DD A s) ≤ Real.exp (1 / 2) := by gcongr; linarith
    have h10 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h11 := Real.exp_one_lt_d9
    have h12 := Real.exp_pos (1 / 2)
    nlinarith
  have h9 : Real.exp (-(K / 2)) * rv (s 1).loc (s 1).loc e A (fun A3 zp zm zv =>
      Real.exp (1 / 2 * D3 A3 s (s 1).loc (s 1).loc e zp zm zv)) ≤
      Real.exp (-(K / 2)) * 16 := by
    gcongr; linarith
  have h10 : Real.exp (-(4 * L + 4)) / 2 ≤ hopE (s 1).loc e A (fun _ z => if L * M ≤ z then (1 : ℝ) else 0) +
      (-Real.exp (-(K / 2))) * rv (s 1).loc (s 1).loc e A (fun A3 zp zm zv =>
      Real.exp (1 / 2 * D3 A3 s (s 1).loc (s 1).loc e zp zm zv)) := by
    linarith
  calc _ = c' / 2 * Real.exp (-(12 * (K + 3))) * (Real.exp (-(4 * L + 4)) / 2) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- **From every state.** The long hop needs the right side of the deletion. When that side has a
small chance now, it has a large one in the next update. -/
theorem alive_all : ∃ N : ℕ, ∃ c : ℝ, N0 ≤ N ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], N ≤ n → n ≤ M → ∀ (out : Way) (e : Bool) (w : ℕ)
      (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
        c * Real.exp (-(12 * DD A s)) / tt n w ≤ rho out e w A s := by
  obtain ⟨L, c, hL1, hc0, hc1, hfar⟩ := alive_far
  -- the chance of the long hop, with little knowledge after it
  set q := Real.exp (-(4 * L + 4) : ℝ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ L := by positivity
                                                linarith)
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ 16 * Real.exp (-(K / 2)) ≤ q / 2 := by
    refine ⟨2 * Real.log (32 / q), ?_, ?_⟩
    · have : 0 ≤ Real.log (32 / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
      linarith
    · rw [show -(2 * Real.log (32 / q) / 2) = -Real.log (32 / q) by ring, Real.exp_neg,
        Real.exp_log (by positivity)]
      apply le_of_eq; field_simp; norm_num
  set p := Real.exp (-(12 * (K + 3))) * (q / 2) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    have : Real.exp (-(12 * (K + 3))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hp]; nlinarith [Real.exp_pos (-(12 * (K + 3)))]
  refine ⟨max N0 (4 * L + 4), c * (p / 16), le_max_left _ _, by positivity, by nlinarith, ?_⟩
  intro n M _ _ hN hnM out e w
  have hn := (le_max_left _ _).trans hN
  have hnL := (le_max_right _ _).trans hN
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn4 : (4 : ℝ) ≤ n := by
    have : 4 ≤ n := by have := N0_ge'; omega
    exact_mod_cast this
  have hM := M_pos' (M := M)
  have hcl := fun out : ℤ → Bool =>
    cl_pc (M := M) hn3 out (u := (0 : Fin 2)) (v := 1) (by decide) e
  have ht := tt_pos n w
  have ht1 := one_le_tt n w
  set c' := c / tt n w with hc'
  have hc'0 : 0 < c' := by positivity
  have hc'1 : c' ≤ 1 := by rw [hc', div_le_one ht]; linarith
  have hE : ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker),
      0 < Real.exp (-(12 * DD A s)) ∧ Real.exp (-(12 * DD A s)) ≤ 1 := fun A s =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith [DD_nonneg A s])⟩
  have far : ∀ r, r ≤ w → ∀ (out : Way) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker),
      PC 0 1 e A s → (L : ℝ) ≤ gq M e s → c' * Real.exp (-(12 * DD A s)) ≤ rho out e r A s := by
    intro r
    induction r with
    | zero =>
      intro _ out A s h _
      obtain ⟨h2, h1⟩ := hE A s
      change _ ≤ (1 : ℝ)
      nlinarith
    | succ r ih =>
      intro hr out A s h hg
      obtain ⟨h4, h3⟩ := hE A s
      by_cases hD : DD A s ≤ 1 / 2
      · have h1 := hfar n M hn hnM out e (r + 1) A s h hg hD
        have h2 : c' ≤ c / tt n (r + 1) := by
          rw [hc']
          exact div_le_div_of_nonneg_left hc0.le (tt_pos _ _) (tt_mono n hr)
        unfold rho
        nlinarith
      · refine le_trans ?_ (rho_ge hn3 out r h hc'0.le le_rfl (fun j hj => ?_) (Or.inl rfl))
        · rw [le_div_iff₀ hn0, add_zero]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · have := ih (by omega) out.sw (update A j univ) s ((hcl out).fresh h j hj) hg
          rwa [DD_fresh hj] at this
  set a := c' * (p / 8) with ha
  have ha0 : 0 < a := by positivity
  have hac : a ≤ c' := by rw [ha]; nlinarith
  have h2n : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have h2n0 : 0 < 2 / (n : ℝ) := by positivity
  set a' := a * (1 - 2 / n) with ha'
  have ha'0 : 0 ≤ a' := mul_nonneg ha0.le (by linarith)
  have ha'a : a' ≤ a := by rw [ha']; nlinarith
  have ha'n : a' * n = a * n - 2 * a := by rw [ha']; field_simp
  have ha'2 : a / 2 ≤ a' := by rw [ha']; nlinarith
  have all : ∀ r, r ≤ w → ∀ (out : Way) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker),
      PC 0 1 e A s → a' * Real.exp (-(12 * DD A s)) ≤ rho out e r A s ∧
        (1 / 2 ≤ out.wt e → a * Real.exp (-(12 * DD A s)) ≤ rho out e r A s) := by
    intro r
    induction r with
    | zero =>
      intro _ out A s h
      obtain ⟨h2, h1⟩ := hE A s
      have h3 : a * Real.exp (-(12 * DD A s)) ≤ 1 := by nlinarith
      exact ⟨(mul_le_mul_of_nonneg_right ha'a h2.le).trans h3, fun _ => h3⟩
    | succ r ih =>
      intro hr out A s h
      obtain ⟨hE0, hE1⟩ := hE A s
      have hD0 := DD_nonneg A s
      have good : 1 / 2 ≤ out.wt e → a * Real.exp (-(12 * DD A s)) ≤ rho out e (r + 1) A s := by
        intro hwt
        have hf : ∀ j ∉ slots n s, a' * Real.exp (-(12 * (DD A s - cj A j))) ≤
            rho out.sw e r (update A j univ) s := by
          intro j hj
          have := (ih (by omega) out.sw (update A j univ) s ((hcl out).fresh h j hj)).1
          rwa [DD_fresh hj] at this
        by_cases hD : DD A s < 1 / 2
        swap
        · refine le_trans ?_ (rho_ge hn3 out r h ha'0 le_rfl hf (Or.inl rfl))
          rw [le_div_iff₀ hn0, add_zero]
          push Not at hD
          have h1 : a * n ≤ a' * (n - 2 + 12 * DD A s) := by nlinarith
          nlinarith
        by_cases hg : (L : ℝ) ≤ gq M e s
        · exact (mul_le_mul_of_nonneg_right hac hE0.le).trans (far (r + 1) hr out A s h hg)
        push Not at hg
        have hne : slot n (s 0).loc ≠ slot n (s 1).loc := by
          intro hs
          obtain ⟨t, ht⟩ := loc_eq h.ok hs
          have h1 := h.pos
          have h2 : ((sg e * ((s 1).loc - (s 0).loc) : ℤ) : ℝ) < L * M := by
            unfold gq at hg; rwa [div_lt_iff₀ hM] at hg
          have h2' : sg e * ((s 1).loc - (s 0).loc) < L * M := by exact_mod_cast h2
          have h3 : (n * M : ℤ) ∣ sg e * ((s 1).loc - (s 0).loc) := by
            rw [ht]; exact ⟨-(sg e * t), by ring⟩
          have h4 := Int.le_of_dvd h1 h3
          have h5 : (L : ℤ) * M ≤ n * M := by
            have : L * M ≤ n * M := Nat.mul_le_mul_right _ (by omega)
            exact_mod_cast this
          omega
        have h1 := hop_far hnL hnM hn3 out h hD hg hne hc'0.le hK0 hK hwt (far r (by omega) out.sw)
        refine le_trans ?_ (rho_ge hn3 out r h ha'0 (x := 4 * a) (by positivity) hf
          (Or.inr ⟨hne, le_trans (le_of_eq ?_) h1⟩))
        · rw [le_div_iff₀ hn0]
          have h2 : a * n ≤ a' * (n - 2 + 12 * DD A s) + 4 * a := by nlinarith
          nlinarith
        · rw [ha, hp, hq]; ring
      refine ⟨?_, good⟩
      by_cases hwt : 1 / 2 ≤ out.wt e
      · exact (mul_le_mul_of_nonneg_right ha'a hE0.le).trans (good hwt)
      · have hwt' : 1 / 2 ≤ out.sw.wt e := by
          rw [Way.wt_sw]
          have := out.wt_add
          push Not at hwt
          cases e <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
        refine le_trans ?_ (rho_ge hn3 out r h ha0.le le_rfl (fun j hj => ?_) (Or.inl rfl))
        · rw [le_div_iff₀ hn0, add_zero]
          have h2 : a' * n ≤ a * (n - 2 + 12 * DD A s) := by nlinarith
          nlinarith
        · have := (ih (by omega) out.sw (update A j univ) s ((hcl out).fresh h j hj)).2 hwt'
          rwa [DD_fresh hj] at this
  intro A s h
  have h1 := (all w le_rfl out A s h).1
  refine le_trans ?_ h1
  have h2 := mul_le_mul_of_nonneg_right ha'2 (hE A s).1.le
  refine le_trans (le_of_eq ?_) h2
  rw [ha, hc']; ring

end Coin
