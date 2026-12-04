import conjectures.schwartz_eisenstein_isoperimetric.SumDist

/-!
# Every edge class lies in at most two of the `3n` rings (PROOF.md Lemma B (ii), (v))

`ringMult n q` is the number of pairs `(X, r)`, `r ≤ n - 1`, with `q ∈ R(X, r)`.
`mult_le_two`: at most `2` (rings of one cone point are disjoint because the levels
`{r, r + 1}` of `embed_ring_levels` determine `r`; an edge with no end at a cone point is
radial for at most two cone points by `sumdist`, as the three level differences lie in
`{-1, 0, 1}` (`vdist_edge`, `vdist_tri`) and add up to `0`; an edge with an end at the cone
point `X` is in no ring of `Y ≠ X`, as `d_Y(X) ≥ n + 1`, `vdist_cone`).
`mult_cone`: the edges of `R(X, 0)` (the two edges at the cone point `X`) lie in exactly
one ring. Tested by program for `n ≤ 4`.
-/

namespace Schwartz

/-- The number of rings `R(X, r)`, `r ≤ n - 1`, containing the class `q`. -/
noncomputable def ringMult (n : ℕ) (q : Cell (bN n)) : ℕ :=
  @Finset.card _ (@Finset.filter _ (fun Xr : Fin 3 × ℕ => q ∈ ringCls (bN n) (coneLift n Xr.1) Xr.2)
    (fun _ => Classical.propDecidable _) (Finset.univ ×ˢ Finset.range n))

/-- A point of hex norm `0` is `0`. -/
theorem mult_aux_hnorm_eq_zero {z : Pt} (h : hnorm z = 0) : z = 0 := by
  obtain ⟨x, y⟩ := z
  have h1 : x.natAbs ≤ hnorm (x, y) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : y.natAbs ≤ hnorm (x, y) := le_trans (le_max_right _ _) (le_max_left _ _)
  rw [h] at h1 h2
  ext <;> simp <;> omega

/-- A vertex at distance `0` from the cone point `X` is the cone point `X`. -/
theorem mult_aux_dX_zero {n : ℕ} {X : Fin 3} {z : Pt} (h : dX n X z = 0) :
    vcls (bN n) z = vcls (bN n) (coneLift n X) := by
  obtain ⟨a, b, ha, hb, hab⟩ := dist_attained (bN n) (vcls (bN n) (coneLift n X)) (vcls (bN n) z)
  have h0 : hnorm (b - a) = 0 := by rw [hab]; exact h
  have hba : b = a := sub_eq_zero.1 (mult_aux_hnorm_eq_zero h0)
  rw [← hb, hba, ha]

/-- Two different cone points are at distance at least `n + 1`. -/
theorem mult_aux_cone_far {n : ℕ} {X Y : Fin 3} (hXY : X ≠ Y) :
    n + 1 ≤ vdist (bN n) (vcls (bN n) (coneLift n X)) (vcls (bN n) (coneLift n Y)) := by
  obtain ⟨h1, h2, h3⟩ := vdist_cone (bN_ne_zero n)
  rw [hnorm_bN] at h1 h2 h3
  have h1' := vdist_symm (bN n) (vcls (bN n) 0) (vcls (bN n) (bN n))
  have h2' := vdist_symm (bN n) (vcls (bN n) (bN n)) (vcls (bN n) (-bN n))
  have h3' := vdist_symm (bN n) (vcls (bN n) (-bN n)) (vcls (bN n) 0)
  fin_cases X <;> fin_cases Y <;> simp [coneLift] at hXY ⊢ <;> omega

/-- A vertex at the cone point `Y` is at distance at least `n + 1` from every other cone point. -/
theorem mult_aux_far {n : ℕ} {X Y : Fin 3} (hXY : X ≠ Y) {z : Pt}
    (hz : vcls (bN n) z = vcls (bN n) (coneLift n Y)) : n + 1 ≤ dX n X z := by
  unfold dX
  rw [hz]
  exact mult_aux_cone_far hXY

theorem mult_aux_mem {n : ℕ} {q : Cell (bN n)} {Xr : Fin 3 × ℕ} :
    Xr ∈ @Finset.filter _ (fun Xr : Fin 3 × ℕ => q ∈ ringCls (bN n) (coneLift n Xr.1) Xr.2)
      (fun _ => Classical.propDecidable _) (Finset.univ ×ˢ Finset.range n) ↔
      Xr.2 < n ∧ q ∈ ringCls (bN n) (coneLift n Xr.1) Xr.2 := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]

/-- The levels of the ends of a representative of `q`, for a ring containing `q`. -/
theorem mult_aux_levels {n : ℕ} (hn : 1 ≤ n) {q : Cell (bN n)} {e : EIdx}
    (he : cls (bN n) (edgeSet e) = q) {X : Fin 3} {r : ℕ} (hr : r < n)
    (hq : q ∈ ringCls (bN n) (coneLift n X) r) :
    (dX n X (edgeA e) = r ∧ dX n X (edgeB e) = r + 1) ∨
      (dX n X (edgeA e) = r + 1 ∧ dX n X (edgeB e) = r) := by
  subst he
  exact embed_ring_levels hn X hr e hq

/-- Not all three cone points have a ring containing the class of `e`. -/
theorem mult_aux_not_three {n : ℕ} (hn : 1 ≤ n) (e : EIdx)
    (h : ∀ X : Fin 3, ∃ r, r < n ∧ cls (bN n) (edgeSet e) ∈ ringCls (bN n) (coneLift n X) r) :
    False := by
  have hl : ∀ X : Fin 3, ∃ r, r < n ∧ ((dX n X (edgeA e) = r ∧ dX n X (edgeB e) = r + 1) ∨
      (dX n X (edgeA e) = r + 1 ∧ dX n X (edgeB e) = r)) := by
    intro X
    obtain ⟨r, hr, hq⟩ := h X
    exact ⟨r, hr, embed_ring_levels hn X hr e hq⟩
  have hc : ∀ z : Pt, (dX n 0 z ≤ n ∧ dX n 1 z ≤ n ∧ dX n 2 z ≤ n) →
      ∀ Y : Fin 3, vcls (bN n) z ≠ vcls (bN n) (coneLift n Y) := by
    intro z hz Y hY
    have h1 := mult_aux_far (X := Y + 1) (by fin_cases Y <;> decide) hY
    fin_cases Y <;> simp at h1 <;> omega
  obtain ⟨r0, hr0, h0⟩ := hl 0
  obtain ⟨r1, hr1, h1⟩ := hl 1
  obtain ⟨r2, hr2, h2⟩ := hl 2
  have ha := sumdist hn (edgeA e) (hc _ (by omega))
  have hb := sumdist hn (edgeB e) (hc _ (by omega))
  omega

theorem mult_le_two {n : ℕ} (hn : 1 ≤ n) (q : Cell (bN n)) : ringMult n q ≤ 2 := by
  classical
  unfold ringMult
  set F := @Finset.filter _ (fun Xr : Fin 3 × ℕ => q ∈ ringCls (bN n) (coneLift n Xr.1) Xr.2)
    (fun _ => Classical.propDecidable _) (Finset.univ ×ˢ Finset.range n) with hF
  rcases F.eq_empty_or_nonempty with hE | ⟨⟨X0, r0⟩, h0⟩
  · rw [hE]; simp
  obtain ⟨hr0, hq0⟩ := mult_aux_mem.1 h0
  obtain ⟨j, -, he⟩ := (mem_ringCls _ _ _ _).1 hq0
  have hinj : Set.InjOn Prod.fst (F : Set (Fin 3 × ℕ)) := by
    rintro ⟨X, r⟩ h1 ⟨X', r'⟩ h2 h12
    simp only at h12
    subst h12
    obtain ⟨hr, hq⟩ := mult_aux_mem.1 (Finset.mem_coe.1 h1)
    obtain ⟨hr', hq'⟩ := mult_aux_mem.1 (Finset.mem_coe.1 h2)
    have l1 := mult_aux_levels hn he hr hq
    have l2 := mult_aux_levels hn he hr' hq'
    simp only at l1 l2
    ext
    · rfl
    · simp only; omega
  rw [← Finset.card_image_of_injOn hinj]
  by_contra hlt
  have h3 : (F.image Prod.fst).card = Fintype.card (Fin 3) := by
    have := Finset.card_le_univ (F.image Prod.fst)
    simp only [Fintype.card_fin] at this ⊢
    omega
  have hU := Finset.eq_univ_of_card (F.image Prod.fst) h3
  apply mult_aux_not_three hn (ringEdge (coneLift n X0) r0 j)
  intro X
  have hX : X ∈ F.image Prod.fst := by rw [hU]; exact Finset.mem_univ X
  obtain ⟨⟨X', r⟩, hm, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨hr, hq⟩ := mult_aux_mem.1 hm
  exact ⟨r, hr, by rw [he]; exact hq⟩

theorem mult_cone {n : ℕ} (hn : 1 ≤ n) (X : Fin 3) (q : Cell (bN n))
    (hq : q ∈ ringCls (bN n) (coneLift n X) 0) : ringMult n q ≤ 1 := by
  classical
  unfold ringMult
  obtain ⟨j, -, he⟩ := (mem_ringCls _ _ _ _).1 hq
  have l0 := mult_aux_levels hn he (by omega) hq
  refine le_trans (Finset.card_le_card (t := {(X, 0)}) ?_) (by simp)
  intro ⟨Y, s⟩ hm
  obtain ⟨hs, hq'⟩ := mult_aux_mem.1 hm
  have l1 := mult_aux_levels hn he hs hq'
  simp only at l1
  by_cases hXY : Y = X
  · subst hXY
    rw [Finset.mem_singleton]
    ext
    · rfl
    · simp only; omega
  · exfalso
    rcases l0 with ⟨ha, -⟩ | ⟨-, hb⟩
    · have := mult_aux_far hXY (mult_aux_dX_zero ha)
      omega
    · have := mult_aux_far hXY (mult_aux_dX_zero hb)
      omega

end Schwartz
