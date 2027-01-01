import conjectures.dirac_motzkin_explicit.CubicB
import conjectures.dirac_motzkin_explicit.Statement

/-! From the configuration to the statement. -/

namespace DME

open Classical

abbrev Pt := EuclideanSpace ℝ (Fin 2)

lemma ext2 {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

def crp (p q x : Pt) : ℝ := (q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0)

lemma param {p q x : Pt} (hpq : p ≠ q) (h : crp p q x = 0) :
    ∃ l : ℝ, x 0 = p 0 + l * (q 0 - p 0) ∧ x 1 = p 1 + l * (q 1 - p 1) := by
  unfold crp at h
  by_cases h0 : q 0 - p 0 = 0
  · have h1 : q 1 - p 1 ≠ 0 := by
      intro h1; exact hpq (ext2 (by linarith) (by linarith))
    rw [h0] at h
    have hx : x 0 - p 0 = 0 := by
      have : (q 1 - p 1) * (x 0 - p 0) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h1
    refine ⟨(x 1 - p 1) / (q 1 - p 1), by rw [h0]; linarith, by field_simp; ring⟩
  · refine ⟨(x 0 - p 0) / (q 0 - p 0), by field_simp; ring, ?_⟩
    field_simp
    linarith

lemma collinear_of {T : Set Pt} {p q : Pt} (hpq : p ≠ q) (h : ∀ x ∈ T, crp p q x = 0) :
    Collinear ℝ T := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q - p, fun x hx => ?_⟩
  obtain ⟨l, l0, l1⟩ := param hpq (h x hx)
  refine ⟨l, ext2 ?_ ?_⟩
  · simp [l0]; ring
  · simp [l1]; ring

lemma mem_line {p q x : Pt} (hpq : p ≠ q) : x ∈ line[ℝ, p, q] ↔ crp p q x = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨l, rfl⟩
    unfold crp; simp [AffineMap.lineMap_apply]; ring
  · intro h
    obtain ⟨l, l0, l1⟩ := param hpq h
    refine ⟨l, ext2 ?_ ?_⟩
    · simp [AffineMap.lineMap_apply, l0]; ring
    · simp [AffineMap.lineMap_apply, l1]; ring

/-- a point of the plane as a vector, after a shear -/
def sh (c : ℝ) (p : Pt) : V := ![p 0 + c * p 1, p 1, 1]

lemma D_sh (c : ℝ) (p q x : Pt) : D (sh c p) (sh c q) (sh c x) = crp p q x := by
  simp only [D_eq, sh, crp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- a shear with different first coordinates -/
lemma exists_shear (S : Finset Pt) : ∃ c : ℝ, ∀ p ∈ S, ∀ q ∈ S, p 0 + c * p 1 = q 0 + c * q 1 → p = q := by
  obtain ⟨c, hc⟩ := (S.offDiag.image (fun x => - (x.1 0 - x.2 0) / (x.1 1 - x.2 1))).exists_notMem
  refine ⟨c, fun p hp q hq e => ?_⟩
  by_contra hne
  apply hc
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, ?_⟩
  have h1 : p 1 - q 1 ≠ 0 := by
    intro h1
    have h2 : p 1 = q 1 := by linarith
    rw [h2] at e
    exact hne (ext2 (by linarith) h2)
  simp only
  rw [div_eq_iff h1]; linarith

lemma main (S : Finset Pt) (hS : ¬ Collinear ℝ (S : Set Pt)) (hn : 5000 ≤ S.card) :
    S.card ≤ 2 * (ordinaryLines (S : Set Pt)).ncard := by
  obtain ⟨c, hc⟩ := exists_shear S
  have inj : Set.InjOn (sh c) (S : Set Pt) := by
    intro p hp q hq e
    apply hc p hp q hq
    simpa [sh] using congrFun e 0
  set P := S.image (sh c) with hP
  have cP : P.card = S.card := Finset.card_image_of_injOn inj
  have mP : ∀ {x : Pt}, x ∈ S → sh c x ∈ P := fun hx => Finset.mem_image_of_mem _ hx
  have h : Cfg P := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
      simp [sh]
    · intro p hp q hq e
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      rw [hc x hx y hy (by simpa [sh] using e)]
    · intro l l0
      by_contra hc'
      push Not at hc'
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      apply hS
      refine collinear_of hpq (fun x hx => ?_)
      rw [← D_sh c]
      exact D_of_lin l0 (hc' _ (mP hp)) (hc' _ (mP hq)) (hc' _ (mP hx))
  have key := half h (by omega)
  -- the two pictures have the same ordinary lines
  have hfin : (ordinaryLines (S : Set Pt)).Finite := by
    apply Set.Finite.of_finite_image (f := fun L : AffineSubspace ℝ Pt => (S : Set Pt) ∩ L)
    · exact (S.finite_toSet.finite_subsets).subset (by
        rintro _ ⟨L, _, rfl⟩; exact Set.inter_subset_left)
    · have key : ∀ L ∈ ordinaryLines (S : Set Pt),
          L = affineSpan ℝ ((S : Set Pt) ∩ L) := by
        rintro L ⟨h1, h2⟩
        obtain ⟨s, t, hst, he⟩ := Set.ncard_eq_two.mp h2
        have hs : s ∈ L := (he.ge (by simp : s ∈ ({s, t} : Set Pt))).2
        have ht : t ∈ L := (he.ge (by simp : t ∈ ({s, t} : Set Pt))).2
        rw [he]
        symm
        have hle : affineSpan ℝ ({s, t} : Set Pt) ≤ L := by
          rw [affineSpan_le]
          rintro x (rfl | rfl)
          · exact hs
          · exact ht
        refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
          ⟨s, subset_affineSpan _ _ (by simp)⟩ hle
        refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
        rw [h1, direction_affineSpan, vectorSpan_pair]
        exact finrank_span_singleton (vsub_ne_zero.mpr hst)
      intro L hL L' hL' h
      simp only at h
      rw [key L hL, key L' hL', h]
  have pull : ∀ u ∈ Two P, ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ u = {sh c s, sh c t} ∧
      {x | x ∈ S ∧ sh c x ∈ u} = ({s, t} : Set Pt) ∧ (S : Set Pt) ∩ line[ℝ, s, t] = {s, t} := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
    obtain ⟨x, hx, y, hy, hxy, e⟩ := mem_Ls.mp hu1
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have hst : s ≠ t := by rintro rfl; exact hxy rfl
    have hu3 : u = {sh c s, sh c t} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [← e]
        rcases hz with rfl | rfl
        · exact ln_self_left hx
        · exact ln_self_right hy
      · rw [hu2, Finset.card_pair hxy]
    have back : ∀ x ∈ S, sh c x ∈ u → x = s ∨ x = t := by
      intro x hx' hxu
      rw [hu3] at hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
      rcases hxu with h1 | h1
      · exact Or.inl (inj hx' hs h1)
      · exact Or.inr (inj hx' ht h1)
    refine ⟨s, hs, t, ht, hst, hu3, ?_, ?_⟩
    · ext x
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact back x h1 h2
      · rintro (rfl | rfl)
        · exact ⟨hs, by rw [hu3]; simp⟩
        · exact ⟨ht, by rw [hu3]; simp⟩
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, SetLike.mem_coe]
      constructor
      · rintro ⟨h1, h2⟩
        refine back x h1 ?_
        rw [← e, mem_ln]
        exact ⟨mP h1, by rw [D_sh]; exact (mem_line hst).mp h2⟩
      · rintro (rfl | rfl)
        · exact ⟨hs, left_mem_affineSpan_pair ℝ _ _⟩
        · exact ⟨ht, right_mem_affineSpan_pair ℝ _ _⟩
  have le : (Two P).card ≤ (ordinaryLines (S : Set Pt)).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun u : Finset V => affineSpan ℝ {x | x ∈ S ∧ sh c x ∈ u}) ?_ ?_ hfin
    · intro u hu
      obtain ⟨s, hs, t, ht, hst, -, e2, e3⟩ := pull u hu
      simp only [e2]
      refine ⟨?_, ?_⟩
      · rw [direction_affineSpan, vectorSpan_pair]
        exact finrank_span_singleton (vsub_ne_zero.mpr hst)
      · rw [e3]; exact Set.ncard_pair hst
    · intro u hu u' hu' e
      obtain ⟨s, hs, t, ht, hst, e1, e2, e3⟩ := pull u hu
      obtain ⟨s', hs', t', ht', hst', e1', e2', e3'⟩ := pull u' hu'
      simp only [e2, e2'] at e
      rw [e, e3'] at e3
      rw [e1, e1']
      have e4 : ({s', t'} : Finset Pt) = {s, t} := by
        apply Finset.coe_injective; simpa using e3
      have : ({s', t'} : Finset Pt).image (sh c) = ({s, t} : Finset Pt).image (sh c) := by rw [e4]
      simpa [Finset.image_insert] using this.symm
  omega

end DME

theorem result : Claim := fun S hS hn => DME.main S hS hn
