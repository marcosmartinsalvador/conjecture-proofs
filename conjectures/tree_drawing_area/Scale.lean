import conjectures.tree_drawing_area.Greedy
import conjectures.tree_drawing_area.Num

/-! Section 4 of PROOF.md: children of all sizes in many triangles. -/

namespace TreeDrawingArea

open Real

variable {V : Type*}

/-- the mass of a tree -/
noncomputable def mass (C0 : ℝ) (t : Tr V) : ℝ := C0 * wT t

/-- the induction hypothesis: stars in strips of area less than `A` -/
def Hyp (V : Type*) (C0 A : ℝ) : Prop :=
  ∀ (a : V) (F : List (Tr V)) (l h : ℕ), (a :: vsF F).Nodup → 32 ≤ h → h ≤ l → l ≤ h ^ 4 →
    (l : ℝ) * h < A → gm (C0 * (1 + wF F)) ≤ l * h → BoxOK a F l h

theorem mass_kids (C0 : ℝ) (t : Tr V) : C0 * (1 + (wF t.kids : ℝ)) = mass C0 t := by
  unfold mass
  conv_rhs => rw [← t.eta, wT_node]
  push_cast; ring

theorem mass_ge {C0 : ℝ} (hC : 0 ≤ C0) (t : Tr V) : C0 ≤ mass C0 t := by
  have : (1 : ℝ) ≤ wT t := by exact_mod_cast wT_pos t
  unfold mass; nlinarith

/-- one big child in a triangle with legs `p, q` -/
theorem big_child {C0 A D : ℝ} (h : Big D) (hyp : Hyp V C0 A) (hA : D ^ (2.1 : ℝ) < A)
    (hC : 1 ≤ C0) {p q : ℝ} (hp : D ≤ p) (hp' : p ≤ D ^ (1.05 : ℝ)) (hq : D ≤ q)
    {t : Tr V} (hn : (t.root :: vsF t.kids).Nodup) (h1 : D ^ (1.4245 : ℝ) ≤ mass C0 t)
    (h2 : mass C0 t ≤ D ^ (1.85 : ℝ)) :
    0 < gm (mass C0 t) ∧ 2 * p ≤ D ^ (-0.05 : ℝ) / 2 * gm (mass C0 t) ∧
      2 * gm (mass C0 t) / (p * q * (D ^ (-0.024 : ℝ)) ^ 2) + 2 / (p * D ^ (-0.024 : ℝ)) ≤
        D ^ (-0.05 : ℝ) / 4 ∧
      ∀ l r : ℕ, gm (mass C0 t) ≤ l * r → gm (mass C0 t) / p ≤ r →
        r ≤ 2 * gm (mass C0 t) / (p * D ^ (-0.024 : ℝ)) → D ^ (-0.024 : ℝ) * p / 2 ≤ l →
          (l : ℝ) ≤ p → BoxOK t.root t.kids l r := by
  have hD : 0 < D := by linarith [h.one]
  have hx1 : 1 ≤ mass C0 t := hC.trans (mass_ge (by linarith) t)
  have g1 := gm_ge hx1
  have g2 := gm_le (by linarith : 0 ≤ mass C0 t)
  rw [← mass_kids]
  rw [← mass_kids] at h1 h2 g1 g2 hx1
  generalize hg : gm (C0 * (1 + (wF t.kids : ℝ))) = g at *
  have rp : ∀ a b : ℝ, D ^ a * D ^ b = D ^ (a + b) := fun a b => (rpow_add hD a b).symm
  have ps : ∀ a : ℝ, 0 < D ^ a := fun a => rpow_pos_of_pos hD a
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hD1 : D = D ^ (1 : ℝ) := (rpow_one D).symm
  have eη : (D ^ (-0.024 : ℝ)) ^ 2 = D ^ (-0.048 : ℝ) := by rw [pow_two, rp]; norm_num
  have g3 : g ≤ 2 * D ^ (1.85 : ℝ) := by linarith
  have d1 : D ^ (0.976 : ℝ) ≤ p * D ^ (-0.024 : ℝ) := by
    have : D * D ^ (-0.024 : ℝ) = D ^ (0.976 : ℝ) := by nth_rw 1 [hD1]; rw [rp]; norm_num
    rw [← this]; exact mul_le_mul_of_nonneg_right hp (ps _).le
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have e : D ^ (1.05 : ℝ) = D ^ (-0.05 : ℝ) * D ^ (1.1 : ℝ) := by rw [rp]; norm_num
    have k1 : D ^ (-0.05 : ℝ) * (8 * D ^ (1.1 : ℝ)) ≤ D ^ (-0.05 : ℝ) * g :=
      mul_le_mul_of_nonneg_left (h.a1.trans (h1.trans g1)) (ps _).le
    have := ps 1.05
    linarith
  · have k1 : 2 * g / (p * q * (D ^ (-0.024 : ℝ)) ^ 2) ≤ 4 * D ^ (-0.102 : ℝ) := by
      rw [eη, div_le_iff₀ (mul_pos (mul_pos hp0 hq0) (ps _))]
      have k2 : D ^ (1.952 : ℝ) ≤ p * q * D ^ (-0.048 : ℝ) := by
        have : D * D * D ^ (-0.048 : ℝ) = D ^ (1.952 : ℝ) := by
          nth_rw 1 2 [hD1]; rw [rp, rp]; norm_num
        rw [← this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hp hq hD.le hp0.le) (ps _).le
      have k3 : D ^ (-0.102 : ℝ) * D ^ (1.952 : ℝ) = D ^ (1.85 : ℝ) := by rw [rp]; norm_num
      have k4 := mul_le_mul_of_nonneg_left k2 (ps (-0.102)).le
      rw [k3] at k4
      linarith
    have k5 : 2 / (p * D ^ (-0.024 : ℝ)) ≤ 2 * D ^ (-0.976 : ℝ) := by
      have e : D ^ (-0.976 : ℝ) = (D ^ (0.976 : ℝ))⁻¹ := rpow_neg hD.le _
      rw [e, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (ps _) d1
    have := h.a2
    have := h.a3
    linarith
  · intro l r b1 b2 b3 b4 b5
    have r1 : D ^ (0.3745 : ℝ) ≤ r := by
      refine le_trans ?_ b2
      rw [le_div_iff₀ hp0]
      have e : D ^ (0.3745 : ℝ) * D ^ (1.05 : ℝ) = D ^ (1.4245 : ℝ) := by rw [rp]; norm_num
      have := mul_le_mul_of_nonneg_left hp' (ps 0.3745).le
      rw [e] at this
      linarith
    have r2 : (r : ℝ) ≤ 4 * D ^ (0.874 : ℝ) := by
      refine b3.trans ?_
      rw [div_le_iff₀ (mul_pos hp0 (ps _))]
      have e : D ^ (0.874 : ℝ) * D ^ (0.976 : ℝ) = D ^ (1.85 : ℝ) := by rw [rp]; norm_num
      have := mul_le_mul_of_nonneg_left d1 (ps 0.874).le
      rw [e] at this
      linarith
    have r3 : (r : ℝ) ≤ l := by have := h.a5; linarith
    have r4 : (l : ℝ) ≤ (r : ℝ) ^ 4 := by
      have e : (D ^ (0.3745 : ℝ)) ^ 4 = D ^ (1.498 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul hD.le]; norm_num
      calc (l : ℝ) ≤ D ^ (1.05 : ℝ) := b5.trans hp'
        _ ≤ D ^ (1.498 : ℝ) := rpow_le_rpow_of_exponent_le h.one (by norm_num)
        _ = (D ^ (0.3745 : ℝ)) ^ 4 := e.symm
        _ ≤ (r : ℝ) ^ 4 := pow_le_pow_left₀ (ps _).le r1 4
    refine hyp _ _ l r hn ?_ ?_ ?_ ?_ (by rw [hg]; exact b1)
    · have := h.a4.trans r1
      exact_mod_cast this
    · exact_mod_cast r3
    · exact_mod_cast r4
    · refine lt_of_le_of_lt ?_ hA
      have : (l : ℝ) * r ≤ D ^ (1.05 : ℝ) * (4 * D ^ (0.874 : ℝ)) :=
        mul_le_mul (b5.trans hp') r2 (by positivity) (ps _).le
      have e : D ^ (1.05 : ℝ) * (4 * D ^ (0.874 : ℝ)) = 4 * D ^ (1.924 : ℝ) := by
        rw [mul_left_comm, rp]; norm_num
      rw [e] at this
      exact this.trans h.a6

/-- the legs of a triangle are between `D` and `D K` -/
def Legs (D : ℝ) (p : ℝ × ℝ) : Prop :=
  1 / (D * D ^ (0.05 : ℝ)) ≤ p.1 ∧ p.1 ≤ 1 / D ∧ 1 / (D * D ^ (0.05 : ℝ)) ≤ p.2 ∧ p.2 ≤ 1 / D

/-- 4.1 -/
theorem scale {C0 A : ℝ} (hC : 1 ≤ C0) (hbig : ∀ D : ℝ, 1 ≤ D → C0 ≤ D ^ (1.85 : ℝ) → Big D)
    (hyp : Hyp V C0 A) (a : V) : ∀ (n : ℕ) (D : ℝ), 1 ≤ D → D ≤ 2 ^ n → D ^ (2.1 : ℝ) < A →
    ∀ (L : List (ℝ × ℝ)) (F : List (Tr V)), (a :: vsF F).Nodup → (∀ p ∈ L, Legs D p) →
      (∀ t ∈ F, mass C0 t ≤ D ^ (1.85 : ℝ)) →
      sm (fun t => GD D (mass C0 t)) F + 2 * D ^ (2.1 : ℝ) ≤ arL L →
      ∃ F', Fits a F' L ∧ (F'.flatMap Prod.fst).Perm F := by
  intro n
  induction n with
  | zero =>
    intro D h1 h2 _ L F _ _ hF _
    have hD : D = 1 := le_antisymm (by simpa using h2) h1
    subst hD
    rcases F with _ | ⟨t, F⟩
    · obtain ⟨F', h3, h4⟩ := Fits.nils a L
      exact ⟨F', h3, by rw [h4]⟩
    · exfalso
      have h3 := hF t (by simp)
      have h4 := mass_ge (by linarith : 0 ≤ C0) t
      rw [one_rpow] at h3
      have := (hbig 1 le_rfl (by rw [one_rpow]; linarith)).a4
      rw [one_rpow] at this
      norm_num at this
  | succ n ih =>
    intro D h1 h2 hA L F hn hL hF hS
    rcases F with _ | ⟨t0, F0⟩
    · obtain ⟨F', h3, h4⟩ := Fits.nils a L
      exact ⟨F', h3, by rw [h4]⟩
    have hB : Big D := hbig D h1
      ((mass_ge (by linarith : 0 ≤ C0) t0).trans (hF t0 (by simp)))
    generalize hFe : t0 :: F0 = F at *
    have hD : 0 < D := by linarith
    have rp : ∀ a b : ℝ, D ^ a * D ^ b = D ^ (a + b) := fun a b => (rpow_add hD a b).symm
    have ps : ∀ a : ℝ, 0 < D ^ a := fun a => rpow_pos_of_pos hD a
    have hD1 : D = D ^ (1 : ℝ) := (rpow_one D).symm
    have eη : (D ^ (-0.024 : ℝ)) ^ 2 = D ^ (-0.048 : ℝ) := by rw [pow_two, rp]; norm_num
    have m1 : ∀ t : Tr V, 1 ≤ mass C0 t := fun t => hC.trans (mass_ge (by linarith) t)
    have eDK : D * D ^ (0.05 : ℝ) = D ^ (1.05 : ℝ) := by nth_rw 1 [hD1]; rw [rp]; norm_num
    have ek : D ^ (-0.048 : ℝ) ≤ 1 / 32 := by
      have := hB.a10
      have : D ^ (-0.0185 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      linarith
    have ee : D ^ (-0.05 : ℝ) ≤ 1 / 16 := by
      have := hB.a8
      have : D ^ (-0.0185 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      linarith
    -- the legs
    have legs : ∀ p : ℝ × ℝ, Legs D p → 0 < p.1 ∧ 0 < p.2 ∧ D ≤ 1 / p.1 ∧
        1 / p.1 ≤ D ^ (1.05 : ℝ) ∧ D ≤ 1 / p.2 ∧ 1 / p.2 ≤ D ^ (1.05 : ℝ) := by
      rintro ⟨x, y⟩ ⟨k1, k2, k3, k4⟩
      rw [eDK] at k1 k3
      have x0 : 0 < x := lt_of_lt_of_le (by have := ps 1.05; positivity) k1
      have y0 : 0 < y := lt_of_lt_of_le (by have := ps 1.05; positivity) k3
      refine ⟨x0, y0, ?_, ?_, ?_, ?_⟩
      · exact (le_one_div hD x0).2 k2
      · exact (one_div_le x0 (ps _)).2 k1
      · exact (le_one_div hD y0).2 k4
      · exact (one_div_le y0 (ps _)).2 k3
    have ear : ∀ p : ℝ × ℝ, Legs D p → ar p = 1 / p.1 * (1 / p.2) / 2 := by
      intro p hp
      obtain ⟨k1, k2, _⟩ := legs p hp
      simp only [ar]; field_simp
    have ar1 : ∀ p : ℝ × ℝ, Legs D p → 1 / p.1 * D / 2 ≤ ar p ∧ D ^ (2 : ℝ) / 2 ≤ ar p ∧
        ar p ≤ D ^ (2.1 : ℝ) / 2 := by
      intro p hp
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := legs p hp
      rw [ear p hp]
      have e1 : D ^ (2 : ℝ) = D * D := by nth_rw 2 3 [hD1]; rw [rp]; norm_num
      have e2 : D ^ (2.1 : ℝ) = D ^ (1.05 : ℝ) * D ^ (1.05 : ℝ) := by rw [rp]; norm_num
      have j1 : 1 / p.1 * D ≤ 1 / p.1 * (1 / p.2) := mul_le_mul_of_nonneg_left k5 (by positivity)
      have j2 : D * D ≤ 1 / p.1 * D := mul_le_mul_of_nonneg_right k3 hD.le
      have j3 : 1 / p.1 * (1 / p.2) ≤ D ^ (1.05 : ℝ) * D ^ (1.05 : ℝ) :=
        mul_le_mul k4 k6 (by positivity) (ps _).le
      rw [e1, e2]
      refine ⟨by linarith, by linarith, by linarith⟩
    classical
    -- big and small children
    set Bg := F.filter fun t => decide (D ^ (1.4245 : ℝ) ≤ mass C0 t) with hBg
    set Sm := F.filter fun t => !decide (D ^ (1.4245 : ℝ) ≤ mass C0 t) with hSm
    have hperm : (Bg ++ Sm).Perm F := List.filter_append_perm _ _
    have hn' : (a :: vsF (Bg ++ Sm)).Nodup := nodup_perm hperm.symm hn
    obtain ⟨n1, n2, _⟩ := nodup_star_append hn'
    set G : Tr V → ℝ := fun t => GD D (mass C0 t) with hG
    have hsum : sm G F = sm G Bg + sm G Sm := by rw [← sm_append]; exact (sm_perm G hperm).symm
    have hG0 : ∀ t, 0 ≤ G t := fun t => GD_nonneg h1 (m1 t)
    have p21 := ps 2.1
    have hSm0 : 0 ≤ sm G Sm := sm_nonneg fun t _ => hG0 t
    set c : Tr V → ℝ := fun t => (1 + D ^ (-0.05 : ℝ)) * gm (mass C0 t) with hc
    obtain ⟨L1, L2, F1, hLe, i1, i2, i3⟩ := greedy (a := a)
      (fun t => t ∈ Bg) (Legs D) c G
      (fun p => (1 - (D ^ (-0.024 : ℝ)) ^ 2) * ar p - 1 / p.1) (D ^ (2.1 : ℝ) / 2) (by positivity)
      (fun t _ => hG0 t)
      (by
        intro p hp
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := legs p hp
        obtain ⟨j1, j2, j3⟩ := ar1 p hp
        refine ⟨?_, j3⟩
        rw [eη]
        have hD4 : 32 ≤ D := by
          have := hB.a4
          have h5 : D ^ (0.3745 : ℝ) ≤ D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h1 (by norm_num)
          rw [← hD1] at h5; linarith
        have j4 : 1 / p.1 * 32 ≤ 1 / p.1 * D := mul_le_mul_of_nonneg_left hD4 (by positivity)
        have j5 : 0 ≤ ar p := by have := ps 2; linarith
        have : 0 < 1 / p.1 := by positivity
        have := mul_le_mul_of_nonneg_right ek j5
        linarith)
      (by
        intro p hp S hnS hS hcap
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := legs p hp
        have := TriOK.of_stack (a := a) (p := 1 / p.1) (q := 1 / p.2) (ε := D ^ (-0.05 : ℝ))
          (η := D ^ (-0.024 : ℝ)) (F := S) (fun t => gm (mass C0 t)) (by linarith) (by linarith)
          (ps _) (by linarith) (ps _) (rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)) hnS
          (fun t ht => by
            have h3 := List.mem_filter.1 (hS t ht)
            exact big_child hB hyp hA hC k3 k4 k5 (nodup_kid hnS ht) (by simpa using h3.2)
              (hF t h3.1))
          (by
            rw [ear p hp] at hcap
            simp only [sm, hc] at hcap
            linarith)
        rwa [one_div_one_div, one_div_one_div] at this)
      (by
        intro p hp S t hS ht hcap
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := legs p hp
        obtain ⟨j1, j2, j3⟩ := ar1 p hp
        have h3 : sm c S ≤ (1 - 2 * D ^ (-0.048 : ℝ)) * sm G S := by
          rw [← sm_mul]
          exact sm_le fun s hs => hB.pays (m1 s) (hF s (List.mem_filter.1 (hS s hs)).1)
        have h4 : c t ≤ 4 * D ^ (1.85 : ℝ) := by
          have q1 := gm_le (by linarith [m1 t] : 0 ≤ mass C0 t)
          have q2 := gm_ge (m1 t)
          have q3 := hF t (List.mem_filter.1 ht).1
          have q4 := m1 t
          have q5 := ps (-0.05)
          have : c t ≤ (1 + 1) * gm (mass C0 t) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        have h5 : D ^ (1.05 : ℝ) ≤ D ^ (1.85 : ℝ) := rpow_le_rpow_of_exponent_le h1 (by norm_num)
        have h6 : 5 * D ^ (1.85 : ℝ) ≤ D ^ (-0.048 : ℝ) * ar p := by
          have e : D ^ (1.85 : ℝ) = D ^ (-0.15 : ℝ) * D ^ (2 : ℝ) := by rw [rp]; norm_num
          have q1 := mul_le_mul_of_nonneg_right hB.a7 (ps 2).le
          have q2 := mul_le_mul_of_nonneg_left j2 (ps (-0.048)).le
          rw [e]; linarith
        rw [eη] at hcap
        have h7 : (1 - 2 * D ^ (-0.048 : ℝ)) * ar p ≤ (1 - 2 * D ^ (-0.048 : ℝ)) * sm G S := by
          linarith
        exact le_of_mul_le_mul_left h7 (by linarith))
      L Bg hL (fun t ht => ht) n1 (by linarith)
    -- the triangles that are left
    have ha2 : sm G Sm + 3 / 2 * D ^ (2.1 : ℝ) ≤ arL L2 := by
      rw [hLe, arL_append] at hS; linarith
    set D' := D ^ (0.77 : ℝ) with hD'
    have hD'1 : 1 ≤ D' := one_le_rpow h1 (by norm_num)
    have hD'0 : 0 < D' := by linarith
    have eK' : D' ^ (0.05 : ℝ) = D ^ (0.0385 : ℝ) := by rw [hD', ← rpow_mul hD.le]; norm_num
    have hK' : 8 ≤ D' ^ (0.05 : ℝ) := by rw [eK']; exact hB.a13
    have hDK' : D' * D' ^ (0.05 : ℝ) ≤ D := by
      rw [eK', hD', rp]
      have := rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.77 + 0.0385 : ℝ) ≤ 1)
      rwa [← hD1] at this
    obtain ⟨L3, r1, r2, r3⟩ := refine_list V hD'0 (by linarith : (4 : ℝ) ≤ D' ^ (0.05 : ℝ)) L2
      (by
        intro p hp
        have hp' := hL p (by rw [hLe]; simp [hp])
        obtain ⟨k1, k2, _⟩ := legs p hp'
        have k7 : 1 / D ≤ 1 / (D' * D' ^ (0.05 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hDK'
        exact ⟨k1, hp'.2.1.trans k7, k2, hp'.2.2.2.trans k7⟩)
    have e21 : D' ^ (2.1 : ℝ) = D ^ (1.617 : ℝ) := by rw [hD', ← rpow_mul hD.le]; norm_num
    have e185 : D' ^ (1.85 : ℝ) = D ^ (1.4245 : ℝ) := by rw [hD', ← rpow_mul hD.le]; norm_num
    obtain ⟨F3, s1, s2⟩ := ih D' hD'1
      (by have := hB.a15; rw [pow_succ] at h2; linarith)
      (by rw [e21]; have := hB.a14; have := ps 1.617; linarith) L3 Sm n2 r1
      (by
        intro t ht
        have h3 := (List.mem_filter.1 ht).2
        rw [e185]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h3
        exact h3.le)
      (by
        refine le_trans ?_ r2
        rw [eK']
        have q1 : sm (fun t => GD D' (mass C0 t)) Sm ≤ (1 - 4 / D ^ (0.0385 : ℝ)) * sm G Sm := by
          rw [← sm_mul]
          exact sm_le fun t _ => hB.next (by linarith [m1 t])
        have q2 : 4 / D ^ (0.0385 : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (ps _)]; have := hB.a13; linarith
        have q3 := mul_le_mul_of_nonneg_left ha2 (by linarith : 0 ≤ 1 - 4 / D ^ (0.0385 : ℝ))
        have q4 := hB.a14
        rw [e21]
        have q5 : 1 / 2 * D ^ (2.1 : ℝ) ≤ (1 - 4 / D ^ (0.0385 : ℝ)) * D ^ (2.1 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (ps _).le
        have := ps 1.617
        linarith)
    obtain ⟨F2, t1, t2⟩ := r3 a F3 s1 (nodup_perm s2.symm n2)
    refine ⟨F1 ++ F2, hLe ▸ i1.glue t1, ?_⟩
    rw [List.flatMap_append, i2, t2]
    exact (s2.append_left Bg).trans hperm

end TreeDrawingArea
