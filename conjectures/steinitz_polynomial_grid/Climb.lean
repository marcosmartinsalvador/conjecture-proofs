import conjectures.steinitz_polynomial_grid.Paths

/-! Sections 5 and 7.3 of `PROOF.md`: climbing from a triangle to the outer corners. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V} {ρ : Fin 3 → V → ℝ}
  {W : Wood S a ρ} {dep : V → ℕ} {cen : V → V} {reg : V → Finset V} {N : Fin 3 → V → ℕ} {D : ℕ}

/-- on a closed leg -/
def OnL (W : Wood S a ρ) (N : Fin 3 → V → ℕ) (v : V) (i : Fin 3) (x : V) : Prop := ∃ t, t ≤ N i v ∧ x = W.pt i v t

/-- all three on one closed leg -/
def Col (W : Wood S a ρ) (cen : V → V) (N : Fin 3 → V → ℕ) (p q r : V) : Prop :=
  ∃ v ∈ Cn a cen, ∃ i, OnL W N v i p ∧ OnL W N v i q ∧ OnL W N v i r

/-- a good triple -/
def Gd (W : Wood S a ρ) (cen : V → V) (reg : V → Finset V) (N : Fin 3 → V → ℕ) (p q r : V) : Prop :=
  p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ¬Col W cen N p q r ∧ ∃ z, (Inner a p → z ∈ reg p) ∧ (Inner a q → z ∈ reg q) ∧
    (Inner a r → z ∈ reg r)

theorem Gd.swap {p q r : V} (h : Gd W cen reg N p q r) : Gd W cen reg N q p r := by
  obtain ⟨h1, h2, h3, h4, z, h5, h6, h7⟩ := h
  exact ⟨h1.symm, h3, h2, fun ⟨v, hv, i, k1, k2, k3⟩ => h4 ⟨v, hv, i, k2, k1, k3⟩, z, h6, h5, h7⟩

theorem Gd.rot {p q r : V} (h : Gd W cen reg N p q r) : Gd W cen reg N q r p := by
  obtain ⟨h1, h2, h3, h4, z, h5, h6, h7⟩ := h
  exact ⟨h2, h3.symm, h1.symm, fun ⟨v, hv, i, k1, k2, k3⟩ => h4 ⟨v, hv, i, k3, k1, k2⟩, z, h6, h7, h5⟩

section
variable (H : Trip W dep cen reg N D)
include H

theorem leg_uniq {v v' : V} (hv : v ∈ Cn a cen) (hv' : v' ∈ Cn a cen) {i i' : Fin 3} {x y : V} (hxy : x ≠ y)
    (h1 : OnL W N v i x) (h2 : OnL W N v i y) (h3 : OnL W N v' i' x) (h4 : OnL W N v' i' y) : v = v' ∧ i = i' := by
  obtain ⟨s, hs, hsx⟩ := h1; obtain ⟨t, ht, hty⟩ := h2; obtain ⟨s', hs', hsx'⟩ := h3; obtain ⟨t', ht', hty'⟩ := h4
  have key : ∀ x y s t s' t', x ≠ y → s ≤ N i v → x = W.pt i v s → t ≤ N i v → y = W.pt i v t → s' ≤ N i' v' →
      x = W.pt i' v' s' → t' ≤ N i' v' → y = W.pt i' v' t' → s < t → v = v' ∧ i = i' := by
    intro x y s t s' t' hxy hs hsx ht hty hs' hsx' ht' hty' hst
    have hst' : s' < t' := by
      rcases lt_trichotomy s' t' with h | h | h
      · exact h
      · rw [h, ← hty'] at hsx'; exact absurd hsx' hxy
      · have c1 := H.pt_lt hv hst ht
        have c2 := H.pt_lt hv' h hs'
        rw [← hsx, ← hty] at c1; rw [← hsx', ← hty'] at c2
        exact (c1.not_rev c2).elim
    have m1 := H.pt_mem hv (show s < N i v by omega)
    have m2 := H.pt_mem hv' (show s' < N i' v' by omega)
    rw [← hsx] at m1; rw [← hsx'] at m2
    have hvv := (mem_Qs.1 m1).2.symm.trans (mem_Qs.1 m2).2
    subst hvv
    refine ⟨rfl, ?_⟩
    by_contra hii
    exact H.pt_leg hv hii ht ht' (by omega) (hty.symm.trans hty')
  rcases lt_trichotomy s t with h | h | h
  · exact key x y s t s' t' hxy hs hsx ht hty hs' hsx' ht' hty' h
  · rw [h, ← hty] at hsx; exact absurd hsx hxy
  · exact key y x t s t' s' hxy.symm ht hty hs hsx ht' hty' hs' hsx' h

theorem end_ne {v : V} (hv : v ∈ Cn a cen) {i j : Fin 3} (hij : i ≠ j) : W.pt i v (N i v) ≠ W.pt j v (N j v) :=
  H.pt_leg hv hij le_rfl le_rfl (H.pos_N hv i)

/-- (4.7) for the ends of a tripod -/
theorem ends_not {v u : V} (hv : v ∈ Cn a cen) {l : Fin 3} (h : ∀ i, OnL W N u l (W.pt i v (N i v))) : False := by
  have hc : ∀ i, Cone ρ i v (W.pt i v (N i v)) := fun i => by
    have := H.pt_lt hv (H.pos_N hv i) le_rfl; rwa [Wood.pt_zero] at this
  have ho : ∀ i, W.On l u (W.pt i v (N i v)) := fun i => by obtain ⟨t, -, ht⟩ := h i; exact ⟨t, ht⟩
  have key : ∀ l j k : Fin 3, l ≠ j → l ≠ k → j ≠ k → W.On l u (W.pt j v (N j v)) → W.On l u (W.pt k v (N k v)) → False :=
    fun l j k h1 h2 h3 h4 h5 => Wood.not_both_on h1 h2 h3 (hc j) (hc k) ⟨h4, h5⟩
  obtain ⟨j, k, h1, h2, h3⟩ : ∃ j k : Fin 3, l ≠ j ∧ l ≠ k ∧ j ≠ k :=
    (by decide : ∀ l : Fin 3, ∃ j k : Fin 3, l ≠ j ∧ l ≠ k ∧ j ≠ k) l
  exact key l j k h1 h2 h3 (ho j) (ho k)

theorem choose_one {v : V} (hv : v ∈ Cn a cen) {q r : V} (hqr : q ≠ r) :
    ∃ j, W.pt j v (N j v) ≠ q ∧ W.pt j v (N j v) ≠ r ∧ ¬Col W cen N (W.pt j v (N j v)) q r := by
  by_contra hcon
  push Not at hcon
  by_cases hl : ∃ u ∈ Cn a cen, ∃ l, OnL W N u l q ∧ OnL W N u l r
  · obtain ⟨u, hu, l, h1, h2⟩ := hl
    refine ends_not H hv (u := u) (l := l) fun i => ?_
    by_cases h3 : W.pt i v (N i v) = q
    · rwa [h3]
    · by_cases h4 : W.pt i v (N i v) = r
      · rwa [h4]
      · obtain ⟨u', hu', l', k1, k2, k3⟩ := hcon i h3 h4
        obtain ⟨rfl, rfl⟩ := leg_uniq H hu hu' hqr h1 h2 k2 k3; exact k1
  · have h1 : ∀ i, W.pt i v (N i v) = q ∨ W.pt i v (N i v) = r := by
      intro i; by_contra h; push Not at h
      obtain ⟨u, hu, l, -, k2, k3⟩ := hcon i h.1 h.2
      exact hl ⟨u, hu, l, k2, k3⟩
    have e01 := end_ne H hv (show (0 : Fin 3) ≠ 1 by decide)
    have e02 := end_ne H hv (show (0 : Fin 3) ≠ 2 by decide)
    have e12 := end_ne H hv (show (1 : Fin 3) ≠ 2 by decide)
    rcases h1 0 with h0 | h0 <;> rcases h1 1 with h2 | h2 <;> rcases h1 2 with h3 | h3 <;>
      first
      | exact e01 (h0.trans h2.symm)
      | exact e02 (h0.trans h3.symm)
      | exact e12 (h2.trans h3.symm)

theorem choose_two {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {q : V} (hq : W.pt i v (N i v) ≠ q) :
    ∃ j, j ≠ i ∧ W.pt j v (N j v) ≠ q ∧ ¬Col W cen N (W.pt i v (N i v)) (W.pt j v (N j v)) q := by
  obtain ⟨j, k, h1, h2, h3, h4⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k :=
    (by decide : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k) i
  have hall : ∀ u l, OnL W N u l (W.pt i v (N i v)) → OnL W N u l (W.pt j v (N j v)) → OnL W N u l (W.pt k v (N k v)) → False :=
    fun u l k1 k2 k3 => ends_not H hv (u := u) (l := l) fun m => by rcases h4 m with rfl | rfl | rfl <;> assumption
  by_contra hcon
  push Not at hcon
  have hj := hcon j h1; have hk := hcon k h2
  by_cases ej : W.pt j v (N j v) = q
  · by_cases ek : W.pt k v (N k v) = q
    · exact end_ne H hv h3 (ej.trans ek.symm)
    · obtain ⟨u, _, l, k1, k2, k3⟩ := hk ek
      exact hall u l k1 (by rwa [ej]) k2
  · obtain ⟨u, hu, l, k1, k2, k3⟩ := hj ej
    by_cases ek : W.pt k v (N k v) = q
    · exact hall u l k1 k2 (by rwa [ek])
    · obtain ⟨u', hu', l', q1, q2, q3⟩ := hk ek
      obtain ⟨rfl, rfl⟩ := leg_uniq H hu hu' hq k1 k3 q1 q3
      exact hall u l k1 k2 q2

/-- the places of two corners of one tripod, in a suitable order -/
theorem two_case {v : V} (hv : v ∈ Cn a cen) {p p' q : V} (hp : p ∈ Qs a cen v) (hp' : p' ∈ Qs a cen v)
    (hne : p ≠ p') (hcol : ¬Col W cen N p p' q) :
    (∃ i t i' t', p = W.pt i v t ∧ p' = W.pt i' v t' ∧ 1 ≤ t ∧ t < N i v ∧ t' < N i' v ∧ (i' = i → t' < t) ∧
      W.pt i v (N i v) ≠ q) ∨
    (∃ i t i' t', p' = W.pt i v t ∧ p = W.pt i' v t' ∧ 1 ≤ t ∧ t < N i v ∧ t' < N i' v ∧ (i' = i → t' < t) ∧
      W.pt i v (N i v) ≠ q) := by
  obtain ⟨hpi, hpc⟩ := mem_Qs.1 hp; obtain ⟨hpi', hpc'⟩ := mem_Qs.1 hp'
  obtain ⟨i, t, ht, hpt⟩ := H.leg p hpi; obtain ⟨i', t', ht', hpt'⟩ := H.leg p' hpi'
  rw [hpc] at ht hpt; rw [hpc'] at ht' hpt'
  have hsame : ∀ i s s', p = W.pt i v s → p' = W.pt i v s' → s < N i v → s' < N i v → W.pt i v (N i v) ≠ q :=
    fun i s s' h1 h2 h3 h4 h5 => hcol ⟨v, hv, i, ⟨s, h3.le, h1⟩, ⟨s', h4.le, h2⟩, ⟨N i v, le_rfl, h5.symm⟩⟩
  by_cases hii : i = i'
  · subst hii
    have hq := hsame i t t' hpt hpt' ht ht'
    rcases lt_trichotomy t t' with h | h | h
    · exact Or.inr ⟨i, t', i, t, hpt', hpt, by omega, ht', ht, fun _ => h, hq⟩
    · exact absurd (by rw [hpt, hpt', h]) hne
    · exact Or.inl ⟨i, t, i, t', hpt, hpt', by omega, ht, ht', fun _ => h, hq⟩
  · by_cases h0 : t = 0
    · have e : p = W.pt i' v 0 := by rw [hpt, h0]; rfl
      have h1 : 1 ≤ t' := by
        by_contra h; exact hne (by rw [e, hpt', show t' = 0 by omega])
      exact Or.inr ⟨i', t', i', 0, hpt', e, h1, ht', by omega, fun _ => h1, hsame i' 0 t' e hpt' (by omega) ht'⟩
    · by_cases h0' : t' = 0
      · have e : p' = W.pt i v 0 := by rw [hpt', h0']; rfl
        exact Or.inl ⟨i, t, i, 0, hpt, e, by omega, ht, by omega, fun _ => by omega, hsame i t 0 hpt e ht (by omega)⟩
      · by_cases hq : W.pt i v (N i v) = q
        · refine Or.inr ⟨i', t', i, t, hpt', hpt, by omega, ht', ht, fun h => absurd h hii, fun h => ?_⟩
          exact end_ne H hv hii (hq.trans h.symm)
        · exact Or.inl ⟨i, t, i', t', hpt, hpt', by omega, ht, ht', fun h => absurd h.symm hii, hq⟩

/-- `y` goes to the third end, `x` and `z` straight out -/
def P3 (W : Wood S a ρ) (N : Fin 3 → V → ℕ) (v x y z : V) : Prop := ∃ i t k s i' t', x = W.pt i v t ∧ z = W.pt k v s ∧
  y = W.pt i' v t' ∧ i ≠ k ∧ 1 ≤ t ∧ t < N i v ∧ 1 ≤ s ∧ s < N k v ∧ t' < N i' v ∧ (i' = i → t' < t) ∧ (i' = k → t' < s)

theorem three_case {v : V} (hv : v ∈ Cn a cen) {p q r : V} (hp : p ∈ Qs a cen v) (hq : q ∈ Qs a cen v)
    (hr : r ∈ Qs a cen v) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (hcol : ¬Col W cen N p q r) :
    P3 W N v p q r ∨ P3 W N v q p r ∨ P3 W N v p r q := by
  have hpl : ∀ x ∈ Qs a cen v, ∃ i t, t < N i v ∧ x = W.pt i v t := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_Qs.1 hx
    obtain ⟨i, t, ht, h⟩ := H.leg x h1; rw [h2] at ht h; exact ⟨i, t, ht, h⟩
  -- one of them is the centre
  have hcen : ∀ x y z, x ∈ Qs a cen v → z ∈ Qs a cen v → x ≠ y → y ≠ z → x ≠ z → ¬Col W cen N x y z → y = v → P3 W N v x y z := by
    intro x y z hx hz hxy hyz hxz hcol hy
    obtain ⟨i, t, ht, hxt⟩ := hpl x hx; obtain ⟨k, s, hs, hzs⟩ := hpl z hz
    have h1 : 1 ≤ t := by by_contra h; exact hxy (by rw [hxt, hy, show t = 0 by omega]; rfl)
    have h2 : 1 ≤ s := by by_contra h; exact hyz (by rw [hzs, hy, show s = 0 by omega]; rfl)
    have hik : i ≠ k := by
      rintro rfl
      exact hcol ⟨v, hv, i, ⟨t, ht.le, hxt⟩, ⟨0, by omega, hy⟩, ⟨s, hs.le, hzs⟩⟩
    exact ⟨i, t, k, s, i, 0, hxt, hzs, hy, hik, h1, ht, h2, hs, by omega, fun _ => h1, fun h => absurd h hik⟩
  by_cases hpv : p = v
  · exact Or.inr (Or.inl (hcen q p r hq hr hpq.symm hpr hqr (fun ⟨u, hu, i, k1, k2, k3⟩ => hcol ⟨u, hu, i, k2, k1, k3⟩) hpv))
  by_cases hqv : q = v
  · exact Or.inl (hcen p q r hp hr hpq hqr hpr hcol hqv)
  by_cases hrv : r = v
  · exact Or.inr (Or.inr (hcen p r q hp hq hpr hqr.symm hpq (fun ⟨u, hu, i, k1, k2, k3⟩ => hcol ⟨u, hu, i, k1, k3, k2⟩) hrv))
  obtain ⟨i, t, ht, hpt⟩ := hpl p hp; obtain ⟨j, s, hs, hqs⟩ := hpl q hq; obtain ⟨k, u, hu, hru⟩ := hpl r hr
  have h1 : 1 ≤ t := by by_contra h; exact hpv (by rw [hpt, show t = 0 by omega]; rfl)
  have h2 : 1 ≤ s := by by_contra h; exact hqv (by rw [hqs, show s = 0 by omega]; rfl)
  have h3 : 1 ≤ u := by by_contra h; exact hrv (by rw [hru, show u = 0 by omega]; rfl)
  by_cases hij : i = j
  · subst hij
    have hki : i ≠ k := by
      rintro rfl; exact hcol ⟨v, hv, i, ⟨t, ht.le, hpt⟩, ⟨s, hs.le, hqs⟩, ⟨u, hu.le, hru⟩⟩
    rcases lt_trichotomy t s with h | h | h
    · exact Or.inr (Or.inl ⟨i, s, k, u, i, t, hqs, hru, hpt, hki, h2, hs, h3, hu, ht, fun _ => h, fun h => absurd h hki⟩)
    · exact absurd (by rw [hpt, hqs, h]) hpq
    · exact Or.inl ⟨i, t, k, u, i, s, hpt, hru, hqs, hki, h1, ht, h3, hu, hs, fun _ => h, fun h => absurd h hki⟩
  · by_cases hik : i = k
    · subst hik
      rcases lt_trichotomy t u with h | h | h
      · exact Or.inr (Or.inl ⟨j, s, i, u, i, t, hqs, hru, hpt, Ne.symm hij, h2, hs, h3, hu, ht, fun h => absurd h hij, fun _ => h⟩)
      · exact absurd (by rw [hpt, hru, h]) hpr
      · exact Or.inr (Or.inr ⟨i, t, j, s, i, u, hpt, hqs, hru, hij, h1, ht, h2, hs, hu, fun _ => h, fun h => absurd h hij⟩)
    · by_cases hjk : j = k
      · subst hjk
        rcases lt_trichotomy s u with h | h | h
        · exact Or.inl ⟨i, t, j, u, j, s, hpt, hru, hqs, hij, h1, ht, h3, hu, hs, fun h => absurd h.symm hij, fun _ => h⟩
        · exact absurd (by rw [hqs, hru, h]) hqr
        · exact Or.inr (Or.inr ⟨i, t, j, s, j, u, hpt, hqs, hru, hij, h1, ht, h2, hs, hu, fun h => absurd h.symm hij, fun _ => h⟩)
      · exact Or.inl ⟨i, t, k, u, j, s, hpt, hru, hqs, hik, h1, ht, h3, hu, hs, fun h => absurd h.symm hij, fun h => absurd h hjk⟩

variable {m : V → ℝ} {M0 : ℝ} (K : Mass W cen N m M0)
include K

noncomputable def k1 : ℝ := Real.exp (-20)

omit H K in
omit [Fintype V] in
theorem k1_pos : 0 < k1 := Real.exp_pos _

omit H K in
omit [Fintype V] in
theorem k1_le : k1 ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)

omit H K in
omit [Fintype V] in
theorem k1_le' : k1 ≤ Real.exp (-4) / 4 := by
  have h1 : (4 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have h2 : Real.exp (-4) = Real.exp (-20) * Real.exp 16 := by rw [← Real.exp_add]; norm_num
  unfold k1; rw [h2]; have := Real.exp_pos (-20); nlinarith

/-- one corner to the end of a chosen leg -/
theorem reach_one {L0 : State V} {v : V} (hv : v ∈ Cn a cen) {i j : Fin 3} {b : Fin 3} {L : State V}
    (hend : L (W.pt j v (N j v)) = some b) {t : ℕ} (ht : t < N i v) (hnone : ∀ x ∈ Qs a cen v, L x = none) :
    ∃ L', Ext S (cW W cen N m) L0 (k1 * (m (W.pt i v t) / mQ a cen m v)) L L' ∧ L' (W.pt i v t) = some b ∧
      (∀ x, L x ≠ none → L' x = L x) ∧
      ∀ x, L' x ≠ none → L x ≠ none ∨ (∃ s, s < N j v ∧ x = W.pt j v s) ∨ ∃ s, s ≤ t ∧ x = W.pt i v s := by
  have hc := K.cW_wt H
  have hq := K.mQ_pos H hv
  have hm := (K.one_le H (W.pt i v t)).2
  have hle : m (W.pt i v t) / mQ a cen m v ≤ 1 := (div_le_one (by linarith)).2 (K.le_mQ H (H.pt_mem hv ht))
  have hr0 : 0 ≤ m (W.pt i v t) / mQ a cen m v := by positivity
  have hsmall : k1 * (m (W.pt i v t) / mQ a cen m v) ≤ Real.exp (-20) := by
    have := k1_pos; unfold k1 at *; nlinarith
  by_cases hij : j = i
  · subst hij
    by_cases h0 : t = 0
    · subst h0
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, j ≠ k := (by decide : ∀ j : Fin 3, ∃ k, j ≠ k) j
      obtain ⟨L', h1, h2, h3, h4⟩ := thru H K (L0 := L0) hv hk hend (t := 0) (H.pos_N hv k) hnone
      refine ⟨L', h1.mono hc hsmall, h2, h3, fun x hx => ?_⟩
      rcases h4 x hx with h | h | ⟨s, hs, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨0, le_rfl, ?_⟩); rw [h, show s = 0 by omega]; rfl
    · obtain ⟨L', h1, h2, h3, h4⟩ := straight H K (L0 := L0) hv hend (t' := 0) (t := t) (by omega) ht
        (fun s _ hs => hnone _ (H.pt_mem hv hs))
      refine ⟨L', h1.mono hc ?_, h2, h3, fun x hx => ?_⟩
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left k1_le' hr0
      · rcases h4 x hx with h | ⟨s, _, hs, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨s, hs, h⟩)
  · obtain ⟨L', h1, h2, h3, h4⟩ := thru H K (L0 := L0) hv hij hend ht hnone
    exact ⟨L', h1.mono hc hsmall, h2, h3, h4⟩

/-- one more corner straight out, when the paths so far use only the third leg and a part of this one -/
theorem reach_next {L0 : State V} {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {b : Fin 3} {L : State V}
    (hend : L (W.pt i v (N i v)) = some b) {t t' : ℕ} (htt : t' < t) (ht : t < N i v)
    (hnone : ∀ s, t' < s → s < N i v → L (W.pt i v s) = none) :
    ∃ L', Ext S (cW W cen N m) L0 (k1 * (m (W.pt i v t) / mQ a cen m v)) L L' ∧ L' (W.pt i v t) = some b ∧
      (∀ x, L x ≠ none → L' x = L x) ∧
      ∀ x, L' x ≠ none → L x ≠ none ∨ ∃ s, t ≤ s ∧ s < N i v ∧ x = W.pt i v s := by
  have hq := K.mQ_pos H hv
  have hm := (K.one_le H (W.pt i v t)).2
  obtain ⟨L', h1, h2⟩ := straight H K (L0 := L0) hv hend htt ht hnone
  refine ⟨L', h1.mono (K.cW_wt H) ?_, h2⟩
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left k1_le' (by positivity)

theorem reach_two {L0 : State V} {v : V} (hv : v ∈ Cn a cen) {i i' j : Fin 3} (hji : j ≠ i) {b b' : Fin 3} {L : State V}
    (hend : L (W.pt i v (N i v)) = some b) (hend' : L (W.pt j v (N j v)) = some b') {t t' : ℕ} (h1t : 1 ≤ t)
    (ht : t < N i v) (ht' : t' < N i' v) (hii : i' = i → t' < t) (hnone : ∀ x ∈ Qs a cen v, L x = none) :
    ∃ L', Ext S (cW W cen N m) L0 (k1 * (m (W.pt i' v t') / mQ a cen m v) * (k1 * (m (W.pt i v t) / mQ a cen m v))) L L' ∧
      L' (W.pt i v t) = some b ∧ L' (W.pt i' v t') = some b' ∧ (∀ x, L x ≠ none → L' x = L x) ∧
      ∀ x, L' x ≠ none → L x ≠ none ∨ (∃ s, s < N j v ∧ x = W.pt j v s) ∨ (∃ s, s ≤ t' ∧ x = W.pt i' v s) ∨
        ∃ s, 1 ≤ s ∧ s < N i v ∧ x = W.pt i v s := by
  have hq := K.mQ_pos H hv
  have hm := (K.one_le H (W.pt i v t)).2
  obtain ⟨L1, e1, l1, l2, l3⟩ := reach_one H K (L0 := L0) hv hend' ht' hnone
  have hU : ∀ x, L1 x ≠ none → L x = none → (∃ s, s < N j v ∧ x = W.pt j v s) ∨ ∃ s, s ≤ t' ∧ x = W.pt i' v s :=
    fun x h1 h2 => (l3 x h1).resolve_left (fun h => h h2)
  have hend2 : L1 (W.pt i v (N i v)) = some b := by rw [l2 _ (by rw [hend]; simp), hend]
  obtain ⟨L2, e2, l4, l5, l6⟩ := reach_next H K (L0 := L0) hv hend2 (t := t) (t' := if i' = i then t' else 0)
    (by split_ifs with h; exacts [hii h, h1t]) ht (fun s hs1 hs2 => by
      by_contra h
      rcases hU _ h (hnone _ (H.pt_mem hv hs2)) with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
      · exact H.pt_leg hv hji.symm hs2.le hu.le (by omega) e
      · split_ifs at hs1 with h'
        · subst h'; have := H.pt_inj hv hs2.le (by omega) e; omega
        · exact H.pt_leg hv (Ne.symm h') hs2.le (by omega) (by omega) e)
  refine ⟨L2, e1.trans e2 (by have := k1_pos; positivity), l4, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [l5 _ (by rw [l1]; simp), l1]
  · rw [l5 x (by rw [l2 x hx]; exact hx), l2 x hx]
  · rcases l6 x hx with h | ⟨s, h1, h2, h3⟩
    · rcases l3 x h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨s, by omega, h2, h3⟩))

/-- the mass, or the bound for the outer corners -/
noncomputable def ww (a : Fin 3 → V) (m : V → ℝ) (M0 : ℝ) (x : V) : ℝ := if Inner a x then m x else M0

theorem ww_bounds (x : V) : 1 ≤ ww a m M0 x ∧ ww a m M0 x ≤ M0 := by
  have h1 := K.one_le H x; have h2 := K.le_M0 H x
  unfold ww; split_ifs
  · exact ⟨h1.1, h2⟩
  · exact ⟨h1.1.trans h2, le_rfl⟩

theorem ww_end {v : V} (hv : v ∈ Cn a cen) (i : Fin 3) : mQ a cen m v ≤ ww a m M0 (W.pt i v (N i v)) := by
  unfold ww; split_ifs
  · exact K.end_le H hv i
  · exact K.mQ_le H v

/-- a corner of the tripod against the end it goes to -/
theorem ww_move {v x : V} (hv : v ∈ Cn a cen) (hx : x ∈ Qs a cen v) (i : Fin 3) :
    ww a m M0 x ≤ m x / mQ a cen m v * ww a m M0 (W.pt i v (N i v)) := by
  have h1 : ww a m M0 x = m x := by unfold ww; rw [if_pos (mem_Qs.1 hx).1]
  have h2 := ww_end H K hv i
  have h3 := K.mQ_pos H hv
  have h4 := (K.one_le H x).2
  rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left h2 h4.le

/-- what is to be proved by induction on the depth -/
def Cl (W : Wood S a ρ) (dep : V → ℕ) (cen : V → V) (N : Fin 3 → V → ℕ) (m : V → ℝ) (M0 : ℝ) (d : ℕ) (p q r : V) : Prop :=
  ∃ k L, Chain S (cW W cen N m) (base a) k L ∧
    (k1 ^ 3) ^ d * (ww a m M0 p * ww a m M0 q * ww a m M0 r) ≤ k * M0 ^ 3 ∧ (∀ x, L x ≠ none → dep x ≤ d) ∧ Three L p q r

omit H K in
theorem Three.swap {L : State V} {p q r : V} (h : Three L p q r) : Three L q p r := by
  obtain ⟨i, j, k, h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨j, i, k, h2, h1, h3, h4.symm, h6, h5⟩

omit H K in
theorem Three.rot {L : State V} {p q r : V} (h : Three L p q r) : Three L q r p := by
  obtain ⟨i, j, k, h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨j, k, i, h2, h3, h1, h5, h6.symm, h4.symm⟩

omit H K in
theorem Cl.swap {d : ℕ} {p q r : V} (h : Cl W dep cen N m M0 d p q r) : Cl W dep cen N m M0 d q p r := by
  obtain ⟨k, L, h1, h2, h3, h4⟩ := h
  exact ⟨k, L, h1, by rwa [mul_comm (ww a m M0 q)], h3, h4.swap⟩

omit H K in
theorem Cl.rot {d : ℕ} {p q r : V} (h : Cl W dep cen N m M0 d p q r) : Cl W dep cen N m M0 d q r p := by
  obtain ⟨k, L, h1, h2, h3, h4⟩ := h
  refine ⟨k, L, h1, ?_, h3, h4.rot⟩
  rwa [show ww a m M0 q * ww a m M0 r * ww a m M0 p = ww a m M0 p * ww a m M0 q * ww a m M0 r by ring]

theorem Cl.ext {d : ℕ} {p q r p' q' r' : V} (h : Cl W dep cen N m M0 d p' q' r')
    (hs : ∀ L, Three L p' q' r' → (∀ x, L x ≠ none → dep x ≤ d) → ∃ L' κ, Ext S (cW W cen N m) (base a) κ L L' ∧ 0 ≤ κ ∧
      k1 ^ 3 * (ww a m M0 p * ww a m M0 q * ww a m M0 r) ≤ κ * (ww a m M0 p' * ww a m M0 q' * ww a m M0 r') ∧
      L' p = L p' ∧ L' q = L q' ∧ L' r = L r' ∧ ∀ x, L' x ≠ none → dep x ≤ d + 1) :
    Cl W dep cen N m M0 (d + 1) p q r := by
  obtain ⟨k, L, h1, h2, h3, h4⟩ := h
  obtain ⟨L', κ, e, hκ, h5, e1, e2, e3, h6⟩ := hs L h4 h3
  obtain ⟨k', h7, h8⟩ := e k h1
  refine ⟨k', L', h7, ?_, h6, ?_⟩
  · have hk := k1_pos
    have hM := (ww_bounds H K p).1.trans (ww_bounds H K p).2
    calc (k1 ^ 3) ^ (d + 1) * (ww a m M0 p * ww a m M0 q * ww a m M0 r)
        = (k1 ^ 3) ^ d * (k1 ^ 3 * (ww a m M0 p * ww a m M0 q * ww a m M0 r)) := by ring
      _ ≤ (k1 ^ 3) ^ d * (κ * (ww a m M0 p' * ww a m M0 q' * ww a m M0 r')) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = κ * ((k1 ^ 3) ^ d * (ww a m M0 p' * ww a m M0 q' * ww a m M0 r')) := by ring
      _ ≤ κ * (k * M0 ^ 3) := mul_le_mul_of_nonneg_left h2 hκ
      _ = k * κ * M0 ^ 3 := by ring
      _ ≤ k' * M0 ^ 3 := mul_le_mul_of_nonneg_right h8 (by positivity)
  · obtain ⟨i, j, l, k1, k2, k3, k4⟩ := h4
    exact ⟨i, j, l, e1.trans k1, e2.trans k2, e3.trans k3, k4⟩

omit K in
theorem end_reg {v p : V} (hp : p ∈ Qs a cen v) {z : V} (hz : z ∈ reg p) (i : Fin 3)
    (h : Inner a (W.pt i v (N i v))) : z ∈ reg (W.pt i v (N i v)) := by
  obtain ⟨h1, h2⟩ := mem_Qs.1 hp
  have := H.endr p h1 i; rw [h2] at this; exact this h hz

omit H K in
theorem Three.some {L : State V} {p q r : V} (h : Three L p q r) :
    (∃ i, L p = some i) ∧ (∃ i, L q = some i) ∧ ∃ i, L r = some i := by
  obtain ⟨i, j, k, h1, h2, h3, -⟩ := h; exact ⟨⟨i, h1⟩, ⟨j, h2⟩, ⟨k, h3⟩⟩

theorem climb_one {d : ℕ} (ih : ∀ p q r, Gd W cen reg N p q r → dep p ≤ d → dep q ≤ d → dep r ≤ d →
    Cl W dep cen N m M0 d p q r) {p q r : V} (h : Gd W cen reg N p q r) (hp : dep p = d + 1) (hq : dep q ≤ d)
    (hr : dep r ≤ d) : Cl W dep cen N m M0 (d + 1) p q r := by
  obtain ⟨h1, h2, h3, h4, z, h5, h6, h7⟩ := h
  have hpi : Inner a p := by by_contra h; rw [H.out p h] at hp; omega
  have hv := H.cen_mem hpi
  have hpQ : p ∈ Qs a cen (cen p) := mem_Qs.2 ⟨hpi, rfl⟩
  obtain ⟨j, j1, j2, j3⟩ := choose_one H hv h2
  have hd := H.dep_cen hpi
  have hend : dep (W.pt j (cen p) (N j (cen p))) ≤ d := by have := H.end_dep hv j; omega
  refine Cl.ext H K (ih _ q r ⟨j1, h2, j2, j3, z, end_reg H hpQ (h5 hpi) j, h6, h7⟩ hend hq hr) fun L hL hLd => ?_
  obtain ⟨⟨b, hb⟩, ⟨b2, hb2⟩, b3, hb3⟩ := hL.some
  obtain ⟨i, t, ht, hpt⟩ := H.leg p hpi
  have hnone : ∀ x ∈ Qs a cen (cen p), L x = none := fun x hx => by
    by_contra h; have := hLd x h; rw [H.dep_Qs hx] at this; omega
  obtain ⟨L', e, l1, l2, l3⟩ := reach_one H K (L0 := base a) hv hb ht hnone
  rw [← hpt] at e l1
  have hmq := K.mQ_pos H hv
  have hmp := (K.one_le H p).2
  have hk := k1_pos
  refine ⟨L', _, e, by positivity, ?_, by rw [l1, hb], l2 q (by rw [hb2]; simp), l2 r (by rw [hb3]; simp), fun x hx => ?_⟩
  · have w1 := ww_move H K hv hpQ j
    have w2 := (ww_bounds H K q).1; have w3 := (ww_bounds H K r).1; have w4 := (ww_bounds H K p).1
    have w5 := (ww_bounds H K (W.pt j (cen p) (N j (cen p)))).1
    have hk3 : k1 ^ 3 ≤ k1 := by have := k1_le; nlinarith [mul_pos hk hk]
    calc _ ≤ k1 * (ww a m M0 p * ww a m M0 q * ww a m M0 r) := mul_le_mul_of_nonneg_right hk3 (by positivity)
      _ ≤ k1 * (m p / mQ a cen m (cen p) * ww a m M0 (W.pt j (cen p) (N j (cen p))) * ww a m M0 q * ww a m M0 r) := by gcongr
      _ = _ := by ring
  · rcases l3 x hx with h | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have := hLd x h; omega
    · rw [H.dep_Qs (H.pt_mem hv hs)]; omega
    · rw [H.dep_Qs (H.pt_mem hv (show s < N i (cen p) by omega))]; omega

theorem climb_two {d : ℕ} (ih : ∀ p q r, Gd W cen reg N p q r → dep p ≤ d → dep q ≤ d → dep r ≤ d →
    Cl W dep cen N m M0 d p q r) {p p' q : V} (h : Gd W cen reg N p p' q) (hp : dep p = d + 1) (hp' : dep p' = d + 1)
    (hq : dep q ≤ d) : Cl W dep cen N m M0 (d + 1) p p' q := by
  have key : ∀ v p p', Gd W cen reg N p p' q → dep p = d + 1 → v ∈ Cn a cen → p ∈ Qs a cen v → p' ∈ Qs a cen v →
      (∃ i t i' t', p = W.pt i v t ∧ p' = W.pt i' v t' ∧ 1 ≤ t ∧ t < N i v ∧ t' < N i' v ∧ (i' = i → t' < t) ∧
      W.pt i v (N i v) ≠ q) → Cl W dep cen N m M0 (d + 1) p p' q := by
    intro v p p' h hp hv hpQ hpQ' ⟨i, t, i', t', hpt, hpt', h1t, ht, ht', hii, hqi⟩
    obtain ⟨h1, h2, h3, h4, z, h5, h6, h7⟩ := h
    obtain ⟨j, j1, j2, j3⟩ := choose_two H hv hqi
    have hd := H.dep_Qs hpQ
    have hend : ∀ j, dep (W.pt j v (N j v)) ≤ d := fun j => by have := H.end_dep hv j; omega
    have hz := h5 (mem_Qs.1 hpQ).1
    refine Cl.ext H K (ih _ _ q ⟨end_ne H hv j1.symm, j2, hqi, j3, z, end_reg H hpQ hz i, end_reg H hpQ hz j, h7⟩
      (hend i) (hend j) hq) fun L hL hLd => ?_
    obtain ⟨⟨b, hb⟩, ⟨b2, hb2⟩, b3, hb3⟩ := hL.some
    have hnone : ∀ x ∈ Qs a cen v, L x = none := fun x hx => by
      by_contra h; have := hLd x h; rw [H.dep_Qs hx] at this; omega
    obtain ⟨L', e, l1, l1', l2, l3⟩ := reach_two H K (L0 := base a) hv j1 hb hb2 h1t ht ht' hii hnone
    rw [← hpt] at e l1; rw [← hpt'] at e l1'
    have hmq := K.mQ_pos H hv
    have hmp := (K.one_le H p).2; have hmp' := (K.one_le H p').2
    have hk := k1_pos
    refine ⟨L', _, e, by positivity, ?_, by rw [l1, hb], by rw [l1', hb2], l2 q (by rw [hb3]; simp), fun x hx => ?_⟩
    · have w1 := ww_move H K hv hpQ i
      have w1' := ww_move H K hv hpQ' j
      have w2 := (ww_bounds H K q).1; have w3 := (ww_bounds H K p').1; have w4 := (ww_bounds H K p).1
      have w5 := (ww_bounds H K (W.pt i v (N i v))).1; have w6 := (ww_bounds H K (W.pt j v (N j v))).1
      have hk3 : k1 ^ 3 ≤ k1 ^ 2 := by have := k1_le; nlinarith [mul_pos hk hk]
      calc _ ≤ k1 ^ 2 * (ww a m M0 p * ww a m M0 p' * ww a m M0 q) := mul_le_mul_of_nonneg_right hk3 (by positivity)
        _ ≤ k1 ^ 2 * (m p / mQ a cen m v * ww a m M0 (W.pt i v (N i v)) *
            (m p' / mQ a cen m v * ww a m M0 (W.pt j v (N j v))) * ww a m M0 q) := by gcongr
        _ = _ := by ring
    · rcases l3 x hx with h | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, -, hs, rfl⟩
      · have := hLd x h; omega
      · rw [H.dep_Qs (H.pt_mem hv hs)]; omega
      · rw [H.dep_Qs (H.pt_mem hv (show s < N i' v by omega))]; omega
      · rw [H.dep_Qs (H.pt_mem hv hs)]; omega
  have hpi : Inner a p := by by_contra h; rw [H.out p h] at hp; omega
  have hpi' : Inner a p' := by by_contra h; rw [H.out p' h] at hp'; omega
  have hcc : cen p' = cen p := by
    obtain ⟨-, -, -, -, z, h5, h6, -⟩ := h
    exact H.same p' p z hpi' hpi (h6 hpi') (h5 hpi) (by omega)
  have hv := H.cen_mem hpi
  have hpQ : p ∈ Qs a cen (cen p) := mem_Qs.2 ⟨hpi, rfl⟩
  have hpQ' : p' ∈ Qs a cen (cen p) := mem_Qs.2 ⟨hpi', hcc⟩
  rcases two_case H hv hpQ hpQ' h.1 h.2.2.2.1 with h' | h'
  · exact key _ p p' h hp hv hpQ hpQ' h'
  · exact (key _ p' p h.swap hp' hv hpQ' hpQ h').swap

theorem climb_three {d : ℕ} (ih : ∀ p q r, Gd W cen reg N p q r → dep p ≤ d → dep q ≤ d → dep r ≤ d →
    Cl W dep cen N m M0 d p q r) {p q r : V} (h : Gd W cen reg N p q r) (hp : dep p = d + 1) (hq : dep q = d + 1)
    (hr : dep r = d + 1) : Cl W dep cen N m M0 (d + 1) p q r := by
  have key : ∀ v x y w, Gd W cen reg N x y w → dep x = d + 1 → v ∈ Cn a cen → x ∈ Qs a cen v → y ∈ Qs a cen v →
      w ∈ Qs a cen v → P3 W N v x y w → Cl W dep cen N m M0 (d + 1) x y w := by
    intro v x y w h hx hv hxQ hyQ hwQ ⟨i, t, k, s, i', t', hxt, hws, hyt, hik, h1t, ht, h1s, hs, ht', hii, hik'⟩
    obtain ⟨h1, h2, h3, h4, z, h5, h6, h7⟩ := h
    obtain ⟨j, hji, hjk, hall⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k :=
      (by decide : ∀ i k : Fin 3, i ≠ k → ∃ j : Fin 3, j ≠ i ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k) i k hik
    have hd := H.dep_Qs hxQ
    have hend : ∀ j, dep (W.pt j v (N j v)) ≤ d := fun j => by have := H.end_dep hv j; omega
    have hz := h5 (mem_Qs.1 hxQ).1
    have hnc : ¬Col W cen N (W.pt i v (N i v)) (W.pt j v (N j v)) (W.pt k v (N k v)) := fun ⟨u, hu, l, q1, q2, q3⟩ =>
      ends_not H hv (u := u) (l := l) fun n => by rcases hall n with rfl | rfl | rfl <;> assumption
    refine Cl.ext H K (ih _ _ _ ⟨end_ne H hv hji.symm, end_ne H hv hjk, end_ne H hv hik, hnc, z, end_reg H hxQ hz i,
      end_reg H hxQ hz j, end_reg H hxQ hz k⟩ (hend i) (hend j) (hend k)) fun L hL hLd => ?_
    obtain ⟨⟨b, hb⟩, ⟨b2, hb2⟩, b3, hb3⟩ := hL.some
    have hnone : ∀ x ∈ Qs a cen v, L x = none := fun x hx => by
      by_contra h; have := hLd x h; rw [H.dep_Qs hx] at this; omega
    obtain ⟨L', e, l1, l1', l2, l3⟩ := reach_two H K (L0 := base a) hv hji hb hb2 h1t ht ht' hii hnone
    have hb3' : L' (W.pt k v (N k v)) = some b3 := by rw [l2 _ (by rw [hb3]; simp), hb3]
    obtain ⟨L2, e2, n1, n2, n3⟩ := reach_next H K (L0 := base a) hv hb3' (t := s) (t' := if i' = k then t' else 0)
      (by split_ifs with h; exacts [hik' h, h1s]) hs (fun u hu1 hu2 => by
        by_contra h
        rcases l3 _ h with h | ⟨u', hu, e⟩ | ⟨u', hu, e⟩ | ⟨u', -, hu, e⟩
        · exact h (hnone _ (H.pt_mem hv hu2))
        · exact H.pt_leg hv hjk.symm hu2.le hu.le (by omega) e
        · split_ifs at hu1 with h'
          · subst h'; have := H.pt_inj hv hu2.le (by omega) e; omega
          · exact H.pt_leg hv (Ne.symm h') hu2.le (by omega) (by omega) e
        · exact H.pt_leg hv hik.symm hu2.le hu.le (by omega) e)
    rw [← hxt] at e l1; rw [← hyt] at e l1'; rw [← hws] at e2 n1
    have hmq := K.mQ_pos H hv
    have hmx := (K.one_le H x).2; have hmy := (K.one_le H y).2; have hmw := (K.one_le H w).2
    have hk := k1_pos
    refine ⟨L2, _, e.trans e2 (by positivity), by positivity, ?_, ?_, ?_, by rw [n1, hb3], fun x hx => ?_⟩
    · have w1 := ww_move H K hv hxQ i
      have w1' := ww_move H K hv hyQ j
      have w1'' := ww_move H K hv hwQ k
      have w3 := (ww_bounds H K y).1; have w4 := (ww_bounds H K x).1; have w2 := (ww_bounds H K w).1
      have w5 := (ww_bounds H K (W.pt i v (N i v))).1; have w6 := (ww_bounds H K (W.pt j v (N j v))).1
      calc _ ≤ k1 ^ 3 * (m x / mQ a cen m v * ww a m M0 (W.pt i v (N i v)) *
            (m y / mQ a cen m v * ww a m M0 (W.pt j v (N j v))) * (m w / mQ a cen m v * ww a m M0 (W.pt k v (N k v)))) := by gcongr
        _ = _ := by ring
    · rw [n2 x (by rw [l1]; simp), l1, hb]
    · rw [n2 y (by rw [l1']; simp), l1', hb2]
    · rcases n3 x hx with h | ⟨u, -, hu, rfl⟩
      · rcases l3 x h with h | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, -, hs, rfl⟩
        · have := hLd x h; omega
        · rw [H.dep_Qs (H.pt_mem hv hs)]; omega
        · rw [H.dep_Qs (H.pt_mem hv (show s < N i' v by omega))]; omega
        · rw [H.dep_Qs (H.pt_mem hv hs)]; omega
      · rw [H.dep_Qs (H.pt_mem hv hu)]; omega
  have hpi : Inner a p := by by_contra h; rw [H.out p h] at hp; omega
  have hqi : Inner a q := by by_contra h; rw [H.out q h] at hq; omega
  have hri : Inner a r := by by_contra h; rw [H.out r h] at hr; omega
  have hv := H.cen_mem hpi
  have hpQ : p ∈ Qs a cen (cen p) := mem_Qs.2 ⟨hpi, rfl⟩
  obtain ⟨g1, g2, g3, g4, z, h5, h6, h7⟩ := id h
  have hqQ : q ∈ Qs a cen (cen p) := mem_Qs.2 ⟨hqi, H.same q p z hqi hpi (h6 hqi) (h5 hpi) (by omega)⟩
  have hrQ : r ∈ Qs a cen (cen p) := mem_Qs.2 ⟨hri, H.same r p z hri hpi (h7 hri) (h5 hpi) (by omega)⟩
  rcases three_case H hv hpQ hqQ hrQ g1 g2 g3 g4 with h' | h' | h'
  · exact key _ p q r h hp hv hpQ hqQ hrQ h'
  · exact (key _ q p r h.swap hq hv hqQ hpQ hrQ h').swap
  · exact (key _ p r q h.swap.rot hp hv hpQ hrQ hqQ h').rot.rot.swap

theorem climb (hT : S.T (a 0) (a 1) (a 2)) : ∀ d p q r, Gd W cen reg N p q r → dep p ≤ d → dep q ≤ d → dep r ≤ d →
    Cl W dep cen N m M0 d p q r := by
  intro d
  induction d with
  | zero =>
    intro p q r h hp hq hr
    have hout : ∀ x, dep x ≤ 0 → ∃ i, x = a i := fun x hx => by
      refine not_inn fun h => ?_
      have := H.pos x h; omega
    obtain ⟨i, rfl⟩ := hout p hp; obtain ⟨j, rfl⟩ := hout q hq; obtain ⟨k, rfl⟩ := hout r hr
    have hinj := a_inj hT
    refine ⟨1, base a, Chain.refl, ?_, fun x hx => ?_, i, j, k, base_a hinj i, base_a hinj j, base_a hinj k,
      fun e => h.1 (by rw [e]), fun e => h.2.1 (by rw [e]), fun e => h.2.2.1 (by rw [e])⟩
    · have : ∀ i, ww a m M0 (a i) = M0 := fun i => by unfold ww; rw [if_neg]; exact fun h => h i rfl
      rw [this, this, this]; apply le_of_eq; ring
    · obtain ⟨i, rfl⟩ := base_ne hx; rw [H.out _ (fun h => h i rfl)]
  | succ d ih =>
    intro p q r h hp hq hr
    rcases Nat.lt_or_ge d (dep p) with h1 | h1 <;> rcases Nat.lt_or_ge d (dep q) with h2 | h2 <;>
      rcases Nat.lt_or_ge d (dep r) with h3 | h3
    · exact climb_three H K ih h (by omega) (by omega) (by omega)
    · exact climb_two H K ih h (by omega) (by omega) h3
    · exact (climb_two H K ih h.rot.rot (by omega) (by omega) h2).rot
    · exact climb_one H K ih h (by omega) h2 h3
    · exact (climb_two H K ih h.rot (by omega) (by omega) h1).rot.rot
    · exact (climb_one H K ih h.rot (by omega) h3 h1).rot.rot
    · exact (climb_one H K ih h.rot.rot (by omega) h1 h2).rot
    · refine Cl.ext H K (ih p q r h h1 h2 h3) fun L _ hL => ⟨L, 1, Ext.refl L, zero_le_one, ?_, rfl, rfl, rfl,
        fun x hx => (hL x hx).trans (by omega)⟩
      refine mul_le_mul_of_nonneg_right (pow_le_one₀ k1_pos.le k1_le) ?_
      have w1 := (ww_bounds H K p).1; have w2 := (ww_bounds H K q).1; have w3 := (ww_bounds H K r).1
      positivity

end

end Sphere

end PolyhedraGrid
