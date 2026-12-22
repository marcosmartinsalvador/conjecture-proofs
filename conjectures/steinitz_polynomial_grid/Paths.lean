import conjectures.steinitz_polynomial_grid.Weights
import conjectures.steinitz_polynomial_grid.Tutte

/-! Section 7.3 of `PROOF.md`: carrying labels along the legs of one tripod. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V} {ρ : Fin 3 → V → ℝ}
  {W : Wood S a ρ} {dep : V → ℕ} {cen : V → V} {reg : V → Finset V} {N : Fin 3 → V → ℕ} {D : ℕ}

/-- from `L` to `L'` with loss `κ` -/
def Ext (S : Sphere V) (c : V → V → ℝ) (L0 : State V) (κ : ℝ) (L L' : State V) : Prop :=
  ∀ k, Chain S c L0 k L → ∃ k', Chain S c L0 k' L' ∧ k * κ ≤ k'

theorem Ext.refl {c : V → V → ℝ} {L0 : State V} (L : State V) : Ext S c L0 1 L L := fun k h => ⟨k, h, by rw [mul_one]⟩

theorem Ext.trans {c : V → V → ℝ} {L0 : State V} {κ κ' : ℝ} {L L' L'' : State V} (h : Ext S c L0 κ L L')
    (h' : Ext S c L0 κ' L' L'') (hk : 0 ≤ κ') : Ext S c L0 (κ * κ') L L'' := by
  intro k hc
  obtain ⟨k1, h1, h2⟩ := h k hc
  obtain ⟨k2, h3, h4⟩ := h' k1 h1
  exact ⟨k2, h3, by nlinarith⟩

theorem Ext.mono {c : V → V → ℝ} (hc : S.Wt c) {L0 : State V} {κ κ' : ℝ} {L L' : State V} (h : Ext S c L0 κ L L')
    (hk : κ' ≤ κ) : Ext S c L0 κ' L L' := by
  intro k hk'
  obtain ⟨k1, h1, h2⟩ := h k hk'
  exact ⟨k1, h1, (mul_le_mul_of_nonneg_left hk (hk'.nonneg hc)).trans h2⟩

theorem step_ext {c : V → V → ℝ} (hc : S.Wt c) {L0 L : State V} {x y : V} {b : Fin 3} (hx : L x = none)
    (hy : L y = some b) (hxy : S.Adj x y) {φ : V → ℝ} (h1 : φ x = 1) (h0 : ∀ z, L z ≠ none → φ z = 0)
    {ω F : ℝ} (hω : 0 < ω) (hωc : ω ≤ c x y) (hF : 0 ≤ F) (hE : En c φ ≤ F + ω) :
    Ext S c L0 (1 / (1 + F * (1 / ω))) L (Function.update L x (some b)) := by
  intro k hk
  refine ⟨_, hk.step hx hy hxy h1 h0, mul_le_mul_of_nonneg_left ?_ (hk.nonneg hc)⟩
  have h2 := edge_le_En hc φ hxy.ne
  rw [h1, h0 y (by simp [hy])] at h2
  have h3 : 0 < En c φ := by linarith
  have h4 : 1 / (1 + F * (1 / ω)) = ω / (F + ω) := by field_simp; ring
  rw [h4, div_le_div_iff₀ (by positivity) h3]
  nlinarith

/-- a function on one leg -/
noncomputable def legF (W : Wood S a ρ) (i : Fin 3) (v : V) (n : ℕ) (f : ℕ → ℝ) (y : V) : ℝ :=
  if h : ∃ t, 1 ≤ t ∧ t < n ∧ y = W.pt i v t then f h.choose else 0

section
variable (H : Trip W dep cen reg N D)
include H

theorem legF_pt {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {f : ℕ → ℝ} (f0 : f 0 = 0) (fN : f (N i v) = 0) {t : ℕ}
    (ht : t ≤ N i v) : legF W i v (N i v) f (W.pt i v t) = f t := by
  unfold legF
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    exact congrArg f (H.pt_inj hv ht h2.le h3).symm
  · push Not at h
    rcases Nat.eq_zero_or_pos t with h1 | h1
    · rw [h1, f0]
    · rcases ht.lt_or_eq with h2 | h2
      · exact absurd rfl (h t h1 h2)
      · rw [h2, fN]

theorem legF_other {v : V} (hv : v ∈ Cn a cen) {i j : Fin 3} (hij : i ≠ j) {f : ℕ → ℝ} {t : ℕ}
    (ht : t ≤ N j v) : legF W i v (N i v) f (W.pt j v t) = 0 := by
  unfold legF
  rw [dif_neg]
  rintro ⟨s, h1, h2, h3⟩
  exact H.pt_leg hv hij h2.le ht h1 h3.symm

omit H in
theorem legF_ne {v : V} {i : Fin 3} {f : ℕ → ℝ} {n : ℕ} {y : V} (h : legF W i v n f y ≠ 0) :
    ∃ t, 1 ≤ t ∧ t < n ∧ y = W.pt i v t ∧ f t ≠ 0 := by
  unfold legF at h
  split_ifs at h with h'
  · obtain ⟨h1, h2, h3⟩ := h'.choose_spec; exact ⟨_, h1, h2, h3, h⟩
  · exact absurd rfl h

omit H in
theorem legF_mem {v : V} {i : Fin 3} {f : ℕ → ℝ} {n : ℕ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) (y : V) :
    0 ≤ legF W i v n f y ∧ legF W i v n f y ≤ 1 := by
  unfold legF; split_ifs
  · exact ⟨h0 _, h1 _⟩
  · exact ⟨le_rfl, zero_le_one⟩

variable {m : V → ℝ} {M0 : ℝ} (K : Mass W cen N m M0)
include K

theorem energy_leg {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {f : ℕ → ℝ} (f0 : f 0 = 0) (fN : f (N i v) = 0)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) : En (cW W cen N m) (legF W i v (N i v) f) ≤
      mQ a cen m v + ∑ t ∈ range (N i v), wt W cen N m i v t * (f t - f (t + 1)) ^ 2 := by
  refine (K.energy_le H hv (fun x => (legF_mem h0 h1 x).1) (fun x => (legF_mem h0 h1 x).2) fun x hx => ?_).trans ?_
  · obtain ⟨t, h2, h3, rfl, -⟩ := legF_ne hx; exact H.pt_mem hv h3
  · refine add_le_add_right (le_of_eq ?_) _
    rw [sum_eq_single i]
    · refine sum_congr rfl fun t ht => ?_
      rw [mem_range] at ht
      rw [legF_pt H hv f0 fN ht.le, legF_pt H hv f0 fN (show t + 1 ≤ N i v from ht)]
    · intro j _ hj
      refine sum_eq_zero fun t ht => ?_
      rw [mem_range] at ht
      rw [legF_other H hv hj.symm ht.le, legF_other H hv hj.symm (show t + 1 ≤ N j v from ht)]; ring
    · simp

theorem inv_le_exp {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])

omit H K in
omit [Fintype V] in
theorem tele {g r M : ℝ} (hg : 0 < g) (hr : 0 < r) (hM : 0 < M) :
    g * (1 / (1 + M * r)) ≤ (g + r) * (1 / (1 + (M + 1 / g) * r)) := by
  rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : g * (1 + (M + 1 / g) * r) = g + g * M * r + r := by field_simp; ring
  rw [this]
  nlinarith [mul_pos hr hr, mul_pos (mul_pos hr hr) hM]

/-- straight in along one leg, from its end to place `t`; everything beyond `t'` is free -/
theorem straight {L0 : State V} {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {b : Fin 3} {L : State V}
    (hend : L (W.pt i v (N i v)) = some b) {t' t : ℕ} (htt : t' < t) (ht : t < N i v)
    (hnone : ∀ s, t' < s → s < N i v → L (W.pt i v s) = none) :
    ∃ L', Ext S (cW W cen N m) L0 (m (W.pt i v t) / mQ a cen m v * (Real.exp (-4) / 4)) L L' ∧ L' (W.pt i v t) = some b ∧
      (∀ x, L x ≠ none → L' x = L x) ∧
      ∀ x, L' x ≠ none → L x ≠ none ∨ ∃ s, t ≤ s ∧ s < N i v ∧ x = W.pt i v s := by
  have hc := K.cW_wt H
  set r : ℕ → ℝ := fun s => 1 / wt W cen N m i v s with hr
  have hrp : ∀ s, s < N i v → 0 < r s := fun s hs => one_div_pos.2 (K.wt_pos H hv hs)
  set g : ℕ → ℝ := fun s => ∑ u ∈ Ico t' s, r u with hg
  set M := mQ a cen m v with hM
  have hM1 : 1 ≤ M := K.mQ_pos H hv
  have hgs : ∀ s, t' ≤ s → g (s + 1) = g s + r s := fun s hs => sum_Ico_succ_top hs _
  have hgp : ∀ s, t' < s → s ≤ N i v → 0 < g s := fun s h1 h2 =>
    sum_pos (fun u hu => hrp u (by rw [mem_Ico] at hu; omega)) ⟨t', by rw [mem_Ico]; omega⟩
  have hg0 : ∀ s, 0 ≤ g s ∨ N i v < s := fun s => by
    by_cases h : s ≤ N i v
    · exact Or.inl (sum_nonneg fun u hu => (hrp u (by rw [mem_Ico] at hu; omega)).le)
    · exact Or.inr (by omega)
  have hgm : ∀ s u, s ≤ u → u ≤ N i v → g s ≤ g u := fun s u h1 h2 =>
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h1) fun x hx _ => (hrp x (by rw [mem_Ico] at hx; omega)).le
  have key : ∀ n, t + n ≤ N i v → ∀ s, s + n = N i v → ∃ L',
      Ext S (cW W cen N m) L0 (g s / g (N i v) * Real.exp (-(M * ∑ u ∈ Ico s (N i v), r u))) L L' ∧
      (∀ u, s ≤ u → u ≤ N i v → L' (W.pt i v u) = some b) ∧ (∀ x, L x ≠ none → L' x = L x) ∧
      ∀ x, L' x ≠ none → L x ≠ none ∨ ∃ u, s ≤ u ∧ u < N i v ∧ x = W.pt i v u := by
    intro n
    induction n with
    | zero =>
      intro _ s hs
      have hs : s = N i v := by omega
      subst hs
      refine ⟨L, ?_, fun u h1 h2 => by rw [show u = N i v by omega, hend], fun _ _ => rfl, fun x hx => Or.inl hx⟩
      have := hgp (N i v) (by omega) le_rfl
      rw [div_self this.ne']; simp only [Ico_self, sum_empty, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact Ext.refl L
    | succ n ih =>
      intro hn s hs
      obtain ⟨L1, hE, h1, h2, h3⟩ := ih (by omega) (s + 1) (by omega)
      have hsN : s < N i v := by omega
      have hts : t' < s := by omega
      have hx : L1 (W.pt i v s) = none := by
        by_contra h
        rcases h3 _ h with h4 | ⟨u, h4, h5, h6⟩
        · exact h4 (hnone s hts hsN)
        · have := H.pt_inj hv hsN.le h5.le h6; omega
      have hgs0 := hgp s hts hsN.le
      let f : ℕ → ℝ := fun u => if t' < u ∧ u ≤ s then g u / g s else 0
      have f0 : f 0 = 0 := by simp [f]
      have fN : f (N i v) = 0 := by simp only [f]; rw [if_neg]; omega
      have f1 : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := by
        intro u; simp only [f]; split_ifs with h
        · refine ⟨div_nonneg ?_ hgs0.le, (div_le_one hgs0).2 (hgm u s h.2 hsN.le)⟩
          exact (hg0 u).resolve_right (by omega)
        · exact ⟨le_rfl, zero_le_one⟩
      have hen := energy_leg H K hv f0 fN (fun u => (f1 u).1) (fun u => (f1 u).2)
      have hsum : ∑ u ∈ range (N i v), wt W cen N m i v u * (f u - f (u + 1)) ^ 2 ≤ 1 / g s + wt W cen N m i v s := by
        have h4 : ∀ u ∈ range (N i v), wt W cen N m i v u * (f u - f (u + 1)) ^ 2 =
            (if t' ≤ u ∧ u < s then r u / g s ^ 2 else 0) + if u = s then wt W cen N m i v s else 0 := by
          intro u hu
          rw [mem_range] at hu
          have hw := K.wt_pos H hv hu
          rcases lt_trichotomy u s with h5 | h5 | h5
          · rw [if_neg h5.ne, add_zero]
            by_cases h6 : t' ≤ u
            · rw [if_pos ⟨h6, h5⟩]
              have e1 : f u = g u / g s := by
                simp only [f]
                rcases h6.lt_or_eq with h7 | h7
                · rw [if_pos ⟨h7, h5.le⟩]
                · rw [if_neg (by omega), ← h7]; simp [hg]
              have e2 : f (u + 1) = (g u + r u) / g s := by
                simp only [f]; rw [if_pos ⟨by omega, by omega⟩, hgs u h6]
              rw [e1, e2, ← sub_div]
              have : wt W cen N m i v u = 1 / r u := by simp [hr]
              have hr0 := hrp u hu
              rw [this]; field_simp; ring
            · rw [if_neg (by omega)]
              have e1 : f u = 0 := by simp only [f]; rw [if_neg (by omega)]
              have e2 : f (u + 1) = 0 := by simp only [f]; rw [if_neg (by omega)]
              rw [e1, e2]; ring
          · subst h5
            have e1 : f u = 1 := by simp only [f]; rw [if_pos ⟨hts, le_rfl⟩, div_self hgs0.ne']
            have e2 : f (u + 1) = 0 := by simp only [f]; rw [if_neg (by omega)]
            rw [e1, e2, if_neg (by omega), if_pos rfl]; ring
          · have e1 : f u = 0 := by simp only [f]; rw [if_neg (by omega)]
            have e2 : f (u + 1) = 0 := by simp only [f]; rw [if_neg (by omega)]
            rw [e1, e2, if_neg (by omega), if_neg (by omega)]; ring
        rw [sum_congr rfl h4, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 hsN), ← sum_filter]
        have h5 : (range (N i v)).filter (fun u => t' ≤ u ∧ u < s) = Ico t' s := by
          ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [h5, ← sum_div]
        have : ∑ u ∈ Ico t' s, r u = g s := rfl
        rw [this]; apply le_of_eq; field_simp
      have hst := step_ext (L0 := L0) hc hx (h1 (s + 1) le_rfl hsN) (H.adj_pt hv hsN)
        (φ := legF W i v (N i v) f) (by
          rw [legF_pt H hv f0 fN hsN.le]; simp only [f]; rw [if_pos ⟨hts, le_rfl⟩, div_self hgs0.ne'])
        (fun z hz => by
          by_contra h
          obtain ⟨u, h4, h5, rfl, h7⟩ := legF_ne h
          have h8 : t' < u ∧ u ≤ s := by by_contra h9; simp only [f] at h7; rw [if_neg h9] at h7; exact h7 rfl
          rcases h3 _ hz with h9 | ⟨w, h9, h10, h11⟩
          · exact h9 (hnone u h8.1 h5)
          · have := H.pt_inj hv h5.le h10.le h11; omega)
        (K.wt_pos H hv hsN) (K.wt_le_cW H hv hsN) (F := M + 1 / g s) (by positivity) (by linarith)
      refine ⟨_, (hE.trans hst (by have := hrp s hsN; positivity)).mono hc ?_, ?_, ?_, ?_⟩
      · have hrs := hrp s hsN
        have hgN := hgp (N i v) (by omega) le_rfl
        rw [hgs s hts.le, sum_eq_sum_Ico_succ_bot hsN, mul_add, neg_add, Real.exp_add]
        set Z := Real.exp (-(M * ∑ u ∈ Ico (s + 1) (N i v), r u))
        have hZ : 0 < Z := Real.exp_pos _
        have h4 : g s * Real.exp (-(M * r s)) ≤ (g s + r s) * (1 / (1 + (M + 1 / g s) * r s)) := by
          refine (mul_le_mul_of_nonneg_left (inv_le_exp H K (x := M * r s) (by positivity)) hgs0.le).trans ?_
          exact tele hgs0 hrs (by linarith)
        calc g s / g (N i v) * (Real.exp (-(M * r s)) * Z) = g s * Real.exp (-(M * r s)) * (Z / g (N i v)) := by ring
          _ ≤ (g s + r s) * (1 / (1 + (M + 1 / g s) * r s)) * (Z / g (N i v)) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = _ := by ring
      · intro u h4 h5
        by_cases h6 : u = s
        · rw [h6, Function.update_self]
        · rw [Function.update_of_ne fun h => h6 (H.pt_inj hv h5 hsN.le h)]; exact h1 u (by omega) h5
      · intro x hx'
        have := h2 x hx'
        rw [Function.update_of_ne, this]
        rintro rfl; rw [hx] at this; exact hx' this.symm
      · intro x hx'
        by_cases h4 : x = W.pt i v s
        · exact Or.inr ⟨s, le_rfl, hsN, h4⟩
        · rw [Function.update_of_ne h4] at hx'
          rcases h3 x hx' with h5 | ⟨u, h5, h6, h7⟩
          · exact Or.inl h5
          · exact Or.inr ⟨u, by omega, h6, h7⟩
  obtain ⟨L', h1, h2, h3, h4⟩ := key (N i v - t) (by omega) t (by omega)
  refine ⟨L', h1.mono hc ?_, h2 t le_rfl ht.le, h3, h4⟩
  have hM0 : 0 < M := by linarith
  have hres : ∑ u ∈ range (N i v), r u ≤ 4 / M := K.res_sum H hv i
  have hsub : ∀ s, ∑ u ∈ Ico s (N i v), r u ≤ 4 / M := fun s =>
    (sum_le_sum_of_subset_of_nonneg (fun u hu => by rw [mem_Ico] at hu; rw [mem_range]; omega) fun u hu _ =>
      (hrp u (mem_range.1 hu)).le).trans hres
  have hgN := hgp (N i v) (by omega) le_rfl
  have h5 : m (W.pt i v t) / M ^ 2 ≤ g t := by
    obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    subst hu
    refine (K.res_ge H hv ht).trans ?_
    exact single_le_sum (f := r) (fun x hx => (hrp x (by rw [mem_Ico] at hx; omega)).le) (by rw [mem_Ico]; omega)
  have hmp := (K.one_le H (W.pt i v t)).2
  have h6 : m (W.pt i v t) / M / 4 ≤ g t / g (N i v) := by
    rw [div_le_div_iff₀ (by norm_num) hgN]
    have h7 : m (W.pt i v t) / M * g (N i v) ≤ m (W.pt i v t) / M * (4 / M) :=
      mul_le_mul_of_nonneg_left (hsub t') (by positivity)
    have h8 : m (W.pt i v t) / M * (4 / M) = m (W.pt i v t) / M ^ 2 * 4 := by field_simp
    linarith
  have h7 : Real.exp (-4) ≤ Real.exp (-(M * ∑ u ∈ Ico t (N i v), r u)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc M * ∑ u ∈ Ico t (N i v), r u ≤ M * (4 / M) := mul_le_mul_of_nonneg_left (hsub t) hM0.le
      _ = 4 := by field_simp
  calc _ = m (W.pt i v t) / M / 4 * Real.exp (-4) := by ring
    _ ≤ _ := mul_le_mul h6 h7 (Real.exp_pos _).le (div_nonneg ((hg0 t).resolve_right (by omega)) hgN.le)

/-- from the end of leg `j` through the centre to place `t` of leg `i` -/
theorem thru {L0 : State V} {v : V} (hv : v ∈ Cn a cen) {i j : Fin 3} (hij : j ≠ i) {b : Fin 3} {L : State V}
    (hend : L (W.pt j v (N j v)) = some b) {t : ℕ} (ht : t < N i v) (hnone : ∀ x ∈ Qs a cen v, L x = none) :
    ∃ L', Ext S (cW W cen N m) L0 (Real.exp (-20)) L L' ∧ L' (W.pt i v t) = some b ∧
      (∀ x, L x ≠ none → L' x = L x) ∧
      ∀ x, L' x ≠ none → L x ≠ none ∨ (∃ s, s < N j v ∧ x = W.pt j v s) ∨ ∃ s, s ≤ t ∧ x = W.pt i v s := by
  have hc := K.cW_wt H
  set M := mQ a cen m v with hM
  have hM1 : 1 ≤ M := K.mQ_pos H hv
  have hM0 : 0 < M := by linarith
  set r : Fin 3 → ℕ → ℝ := fun i s => 1 / wt W cen N m i v s with hr
  have hrp : ∀ i s, s < N i v → 0 < r i s := fun i s hs => one_div_pos.2 (K.wt_pos H hv hs)
  have hres : ∀ i, ∑ u ∈ range (N i v), r i u ≤ 4 / M := fun i => K.res_sum H hv i
  -- in to the centre
  have key1 : ∀ n s, s + n = N j v → ∃ L',
      Ext S (cW W cen N m) L0 (Real.exp (-(3 * M * ∑ u ∈ Ico s (N j v), r j u))) L L' ∧
      (∀ u, s ≤ u → u ≤ N j v → L' (W.pt j v u) = some b) ∧ (∀ x, L x ≠ none → L' x = L x) ∧
      ∀ x, L' x ≠ none → L x ≠ none ∨ ∃ u, s ≤ u ∧ u < N j v ∧ x = W.pt j v u := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hs : s = N j v := by omega
      subst hs
      refine ⟨L, ?_, fun u h1 h2 => by rw [show u = N j v by omega, hend], fun _ _ => rfl, fun x hx => Or.inl hx⟩
      simp only [Ico_self, sum_empty, mul_zero, neg_zero, Real.exp_zero]
      exact Ext.refl L
    | succ n ih =>
      intro s hs
      obtain ⟨L1, hE, h1, h2, h3⟩ := ih (s + 1) (by omega)
      have hsN : s < N j v := by omega
      have hfree : ∀ u, u ≤ s → L1 (W.pt j v u) = none := by
        intro u hu
        by_contra h
        rcases h3 _ h with h4 | ⟨w, h4, h5, h6⟩
        · exact h4 (hnone _ (H.pt_mem hv (by omega)))
        · have := H.pt_inj hv (by omega) h5.le h6; omega
      let φ : V → ℝ := fun y => if ∃ u, u ≤ s ∧ y = W.pt j v u then 1 else 0
      have p1 : ∀ u, u ≤ N j v → φ (W.pt j v u) = if u ≤ s then 1 else 0 := by
        intro u hu; simp only [φ]
        by_cases h : u ≤ s
        · rw [if_pos ⟨u, h, rfl⟩, if_pos h]
        · rw [if_neg h, if_neg]; rintro ⟨w, h4, h5⟩
          exact h (by rw [H.pt_inj hv hu (by omega) h5]; exact h4)
      have p2 : ∀ k, k ≠ j → ∀ u, u ≤ N k v → φ (W.pt k v u) = if u = 0 then 1 else 0 := by
        intro k hk u hu; simp only [φ]
        by_cases h : u = 0
        · rw [if_pos ⟨0, by omega, by rw [h, W.pt_zero, W.pt_zero]⟩, if_pos h]
        · rw [if_neg h, if_neg]; rintro ⟨w, h4, h5⟩
          exact H.pt_leg hv hk hu (by omega) (by omega) h5
      have hen := K.energy_le H hv (φ := φ) (fun x => by simp only [φ]; split_ifs <;> norm_num)
        (fun x => by simp only [φ]; split_ifs <;> norm_num) (fun x hx => by
          simp only [φ] at hx; split_ifs at hx with h
          · obtain ⟨u, h4, rfl⟩ := h; exact H.pt_mem hv (by omega)
          · exact absurd rfl hx)
      have hsum : ∑ k, ∑ u ∈ range (N k v), wt W cen N m k v u * (φ (W.pt k v u) - φ (W.pt k v (u + 1))) ^ 2 ≤
          2 * M + wt W cen N m j v s := by
        have q1 : ∑ u ∈ range (N j v), wt W cen N m j v u * (φ (W.pt j v u) - φ (W.pt j v (u + 1))) ^ 2 =
            wt W cen N m j v s := by
          rw [sum_eq_single s]
          · rw [p1 s hsN.le, p1 (s + 1) hsN, if_pos le_rfl, if_neg (by omega)]; ring
          · intro u hu hus
            rw [mem_range] at hu
            rw [p1 u hu.le, p1 (u + 1) hu]
            by_cases h : u ≤ s
            · rw [if_pos h, if_pos (by omega)]; ring
            · rw [if_neg h, if_neg (by omega)]; ring
          · intro h; exact absurd (mem_range.2 hsN) h
        have q2 : ∀ k, k ≠ j → ∑ u ∈ range (N k v), wt W cen N m k v u * (φ (W.pt k v u) - φ (W.pt k v (u + 1))) ^ 2 ≤ M := by
          intro k hk
          rw [sum_eq_single 0]
          · rw [p2 k hk 0 (by omega), p2 k hk (0 + 1) (H.pos_N hv k), if_pos rfl, if_neg (by omega)]
            have := K.wt_first H hv (i := k); rw [sub_zero, one_pow, mul_one]; exact this
          · intro u hu hu0
            rw [mem_range] at hu
            rw [p2 k hk u hu.le, p2 k hk (u + 1) hu, if_neg hu0, if_neg (by omega)]; ring
          · intro h; exact absurd (mem_range.2 (H.pos_N hv k)) h
        rw [← add_sum_erase _ _ (mem_univ j), q1]
        have q3 := sum_le_card_nsmul (univ.erase j) (fun k => ∑ u ∈ range (N k v), wt W cen N m k v u *
          (φ (W.pt k v u) - φ (W.pt k v (u + 1))) ^ 2) M (fun k hk => q2 k (ne_of_mem_erase hk))
        rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul] at q3
        rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num] at q3; linarith
      have hst := step_ext (L0 := L0) hc (hfree s le_rfl) (h1 (s + 1) le_rfl hsN) (H.adj_pt hv hsN)
        (φ := φ) (by rw [p1 s hsN.le, if_pos le_rfl])
        (fun z hz => by
          simp only [φ]; rw [if_neg]; rintro ⟨u, h4, rfl⟩; exact hz (hfree u h4))
        (K.wt_pos H hv hsN) (K.wt_le_cW H hv hsN) (F := 3 * M) (by positivity) (by linarith)
      refine ⟨_, (hE.trans hst (by have := hrp j s hsN; positivity)).mono hc ?_, ?_, ?_, ?_⟩
      · have hrs := hrp j s hsN
        rw [sum_eq_sum_Ico_succ_bot hsN, mul_add, neg_add, Real.exp_add, mul_comm]
        exact mul_le_mul_of_nonneg_left (inv_le_exp H K (by positivity)) (Real.exp_pos _).le
      · intro u h4 h5
        by_cases h6 : u = s
        · rw [h6, Function.update_self]
        · rw [Function.update_of_ne fun h => h6 (H.pt_inj hv h5 hsN.le h)]; exact h1 u (by omega) h5
      · intro x hx'
        have := h2 x hx'
        rw [Function.update_of_ne, this]
        rintro rfl; rw [hfree s le_rfl] at this; exact hx' this.symm
      · intro x hx'
        by_cases h4 : x = W.pt j v s
        · exact Or.inr ⟨s, le_rfl, hsN, h4⟩
        · rw [Function.update_of_ne h4] at hx'
          rcases h3 x hx' with h5 | ⟨u, h5, h6, h7⟩
          · exact Or.inl h5
          · exact Or.inr ⟨u, by omega, h6, h7⟩
  obtain ⟨L1, hE1, h1, h2, h3⟩ := key1 (N j v) 0 (by omega)
  -- out along the other leg
  have key2 : ∀ n, n ≤ t → ∃ L', Ext S (cW W cen N m) L0 (Real.exp (-(2 * M * ∑ u ∈ range n, r i u))) L1 L' ∧
      (∀ u, u ≤ n → L' (W.pt i v u) = some b) ∧ (∀ x, L1 x ≠ none → L' x = L1 x) ∧
      ∀ x, L' x ≠ none → L1 x ≠ none ∨ ∃ u, u ≤ n ∧ x = W.pt i v u := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨L1, ?_, fun u hu => ?_, fun _ _ => rfl, fun x hx => Or.inl hx⟩
      · simp only [range_zero, sum_empty, mul_zero, neg_zero, Real.exp_zero]; exact Ext.refl L1
      · rw [show u = 0 by omega, W.pt_zero, ← W.pt_zero j v]; exact h1 0 le_rfl (Nat.zero_le _)
    | succ n ih =>
      intro hn
      obtain ⟨L2, hE, k1, k2, k3⟩ := ih (by omega)
      have hnN : n + 1 < N i v := by omega
      have hfree : ∀ u, n + 1 ≤ u → u < N i v → L2 (W.pt i v u) = none := by
        intro u hu huN
        by_contra h
        rcases k3 _ h with h4 | ⟨w, h4, h5⟩
        · rcases h3 _ h4 with h6 | ⟨w, h6, h7, h8⟩
          · exact h6 (hnone _ (H.pt_mem hv huN))
          · exact H.pt_leg hv hij.symm huN.le h7.le (by omega) h8
        · have := H.pt_inj hv huN.le (by omega) h5; omega
      let f : ℕ → ℝ := fun u => if n + 1 ≤ u ∧ u < N i v then 1 else 0
      have f0 : f 0 = 0 := by simp [f]
      have fN : f (N i v) = 0 := by simp [f]
      have f1 : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := by intro u; simp only [f]; split_ifs <;> norm_num
      have hen := energy_leg H K hv f0 fN (fun u => (f1 u).1) (fun u => (f1 u).2)
      have hsum : ∑ u ∈ range (N i v), wt W cen N m i v u * (f u - f (u + 1)) ^ 2 ≤ M + wt W cen N m i v n := by
        have h4 : ∀ u ∈ range (N i v), wt W cen N m i v u * (f u - f (u + 1)) ^ 2 =
            (if u = n then wt W cen N m i v n else 0) + if u = N i v - 1 then wt W cen N m i v (N i v - 1) else 0 := by
          intro u hu
          rw [mem_range] at hu
          by_cases h5 : u = n
          · subst h5
            have e1 : f u = 0 := by simp only [f]; rw [if_neg (by omega)]
            have e2 : f (u + 1) = 1 := by simp only [f]; rw [if_pos (by omega)]
            rw [e1, e2, if_pos rfl, if_neg (by omega)]; ring
          · rw [if_neg h5]
            by_cases h6 : u = N i v - 1
            · have e1 : f u = 1 := by simp only [f]; rw [if_pos (by omega)]
              have e2 : f (u + 1) = 0 := by simp only [f]; rw [if_neg (by omega)]
              rw [e1, e2, if_pos h6, h6]; ring
            · rw [if_neg h6]
              have e : f (u + 1) = f u := by simp only [f]; congr 1; apply propext; omega
              rw [e]; ring
        rw [sum_congr rfl h4, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)),
          if_pos (mem_range.2 (by omega))]
        have := K.wt_last H hv (i := i) (t := N i v - 1) (by omega)
        linarith
      have hst := step_ext (L0 := L0) hc (hfree (n + 1) le_rfl hnN) (k1 n le_rfl) (H.adj_pt hv (show n < N i v by omega)).symm
        (φ := legF W i v (N i v) f) (by
          rw [legF_pt H hv f0 fN hnN.le]; simp only [f]; rw [if_pos ⟨le_rfl, hnN⟩])
        (fun z hz => by
          by_contra h
          obtain ⟨u, h4, h5, rfl, h7⟩ := legF_ne h
          have h8 : n + 1 ≤ u ∧ u < N i v := by by_contra h9; simp only [f] at h7; rw [if_neg h9] at h7; exact h7 rfl
          exact hz (hfree u h8.1 h8.2))
        (K.wt_pos H hv (show n < N i v by omega)) (by rw [hc.symm]; exact K.wt_le_cW H hv (show n < N i v by omega))
        (F := 2 * M) (by positivity) (by linarith)
      have hrs := hrp i n (by omega)
      refine ⟨_, (hE.trans hst (by positivity)).mono hc ?_, ?_, ?_, ?_⟩
      · rw [sum_range_succ, mul_add, neg_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (inv_le_exp H K (by positivity)) (Real.exp_pos _).le
      · intro u h4
        by_cases h6 : u = n + 1
        · rw [h6, Function.update_self]
        · rw [Function.update_of_ne fun h => h6 (H.pt_inj hv (by omega) hnN.le h)]; exact k1 u (by omega)
      · intro x hx'
        have := k2 x hx'
        rw [Function.update_of_ne, this]
        rintro rfl; rw [hfree _ le_rfl hnN] at this; exact hx' this.symm
      · intro x hx'
        by_cases h4 : x = W.pt i v (n + 1)
        · exact Or.inr ⟨n + 1, le_rfl, h4⟩
        · rw [Function.update_of_ne h4] at hx'
          rcases k3 x hx' with h5 | ⟨u, h5, h7⟩
          · exact Or.inl h5
          · exact Or.inr ⟨u, by omega, h7⟩
  obtain ⟨L2, hE2, k1, k2, k3⟩ := key2 t le_rfl
  refine ⟨L2, (hE1.trans hE2 (Real.exp_pos _).le).mono hc ?_, k1 t le_rfl, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have b1 : ∑ u ∈ Ico 0 (N j v), r j u ≤ 4 / M := by rw [← range_eq_Ico]; exact hres j
    have b2 : ∑ u ∈ range t, r i u ≤ 4 / M :=
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ht.le) fun u hu _ => (hrp i u (mem_range.1 hu)).le).trans (hres i)
    have b3 : M * ∑ u ∈ Ico 0 (N j v), r j u ≤ 4 := by
      calc _ ≤ M * (4 / M) := mul_le_mul_of_nonneg_left b1 hM0.le
        _ = 4 := by field_simp
    have b4 : M * ∑ u ∈ range t, r i u ≤ 4 := by
      calc _ ≤ M * (4 / M) := mul_le_mul_of_nonneg_left b2 hM0.le
        _ = 4 := by field_simp
    nlinarith
  · rw [k2 x (by rw [h2 x hx]; exact hx), h2 x hx]
  · rcases k3 x hx with h | h
    · rcases h3 x h with h | ⟨u, -, h5, h6⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨u, h5, h6⟩)
    · exact Or.inr (Or.inr h)

end

end Sphere

end PolyhedraGrid
