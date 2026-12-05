import conjectures.schwartz_eisenstein_isoperimetric.Main
import conjectures.schwartz_eisenstein_isoperimetric.Statement
import conjectures.schwartz_eisenstein_isoperimetric.FaceCount

/-!
# Counting on the faces and edges of `𝒯(β)` for the parity `f ≡ N`

No developing map here: these are statements about classes only.

* `pc_fold_parity`: for every colouring, `f ≡ #black faces (mod 2)`. Each edge class has one
  up face class and one down face class (`upOf`, `downOf` commute with `G_β`, `upOf_gE`,
  `downOf_gE`; `G_β` keeps up faces up); each up (down) face class has exactly three edge
  classes having it as up (down) face, and they are pairwise different. So
  `f ≡ Σ_q (col(up q) + col(down q)) = 3 B_up + 3 B_down ≡ B (mod 2)`.
* `pc_signed_zero`: for every `G_β`-invariant `Fv : Pt → Pt`, the sum over the face classes
  of `triCr Fv` (twice the signed area of the image of the face, corners counterclockwise)
  is `0`: grouping by edges, each edge class contributes `cr (Fv a) (Fv b)` from one side
  and `cr (Fv b) (Fv a)` from the other.
* `pc_black_white`, `pc_total`: bookkeeping.

`FaceCount.lean` has the quotient by `Λ` as the finite type `Pt ⧸ fcLam β` and counting
tools (`fc_card_fibers`, `fc_pi_of_cls`, …) that may help.
-/

namespace Schwartz

/-- The cross product (in the coordinates `(x, y)`), twice a signed area up to `√3/2`. -/
def cr (a b : Pt) : ℤ := a.1 * b.2 - a.2 * b.1

/-- The corners of a face in counterclockwise order: up `(x, y), (x + 1, y), (x, y + 1)`;
down `(x + 1, y), (x + 1, y + 1), (x, y + 1)`. -/
def corners (f : FIdx) : Pt × Pt × Pt :=
  if f.2.2 = false then ((f.1, f.2.1), (f.1 + 1, f.2.1), (f.1, f.2.1 + 1))
  else ((f.1 + 1, f.2.1), (f.1 + 1, f.2.1 + 1), (f.1, f.2.1 + 1))

/-- Twice the signed area (in units of a lattice triangle) of the image of the face `f`
under `Fv`. -/
def triCr (Fv : Pt → Pt) (f : FIdx) : ℤ :=
  cr (Fv (corners f).1) (Fv (corners f).2.1) + cr (Fv (corners f).2.1) (Fv (corners f).2.2) +
    cr (Fv (corners f).2.2) (Fv (corners f).1)

def colSign (b : Bool) : ℤ := if b then 1 else -1

/-- The number of black faces of `𝒯(β)`. -/
noncomputable def blackCount (β : Pt) (c : Cell β → Bool) : ℕ :=
  (faceCells β ∩ {q | c q = true}).ncard

/-- The number of white faces of `𝒯(β)`. -/
noncomputable def whiteCount (β : Pt) (c : Cell β → Bool) : ℕ :=
  (faceCells β ∩ {q | c q = false}).ncard

/-! ## Generic counting: a map whose fibres are the orbits of a free action of `Fin 3` -/

theorem pc_sum_three {X Y I : Type*} [Fintype X] [DecidableEq Y] (π : I → X) (s : X → I)
    (hs : ∀ x, π (s x) = x) (C : I → Y) (r : Fin 3 → I → I)
    (h1 : ∀ i j, π i = π j → C i = C j) (h2 : ∀ k i, C (r k i) = C i)
    (h3 : ∀ i j, C i = C j → ∃ k, π j = π (r k i))
    (h4 : ∀ i k k', π (r k i) = π (r k' i) → k = k')
    (T : Finset Y) (hT : ∀ y, y ∈ T ↔ ∃ i, C i = y) (φ : Y → ℤ) :
    ∑ x, φ (C (s x)) = 3 * ∑ y ∈ T, φ y := by
  classical
  rw [Finset.sum_comp]
  have himg : Finset.univ.image (fun x => C (s x)) = T := by
    ext y
    rw [Finset.mem_image, hT]
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨π i, Finset.mem_univ _, h1 _ _ (hs _)⟩
  rw [himg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨i, rfl⟩ := (hT y).1 hy
  have hfib : (Finset.univ.filter fun x => C (s x) = C i) =
      Finset.univ.image (fun k => π (r k i)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h3 i (s x) h.symm
      exact ⟨k, by rw [← hk, hs]⟩
    · rintro ⟨k, rfl⟩
      rw [h1 _ _ (hs _), h2]
  rw [hfib, Finset.card_image_of_injective _ (fun k k' h => h4 i k k' h), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ## Lifts of the classes modulo `Λ` and translation invariance of sums -/

/-- A lift to `Pt` of a class modulo `Λ`. -/
noncomputable def pcL (β : Pt) : (Pt ⧸ fcLam β) → Pt :=
  Function.surjInv (Submodule.Quotient.mk_surjective (fcLam β))

theorem pcL_spec (β : Pt) (q : Pt ⧸ fcLam β) :
    (Submodule.Quotient.mk (pcL β q) : Pt ⧸ fcLam β) = q :=
  Function.surjInv_eq _ q

theorem pc_shift {β : Pt} [Fintype (Pt ⧸ fcLam β)] (h : Pt → ℤ)
    (hper : ∀ z l, l ∈ fcLam β → h (z + l) = h z) (t : Pt) :
    ∑ q, h (pcL β q + t) = ∑ q, h (pcL β q) := by
  have e : ∀ q, h (pcL β q + t) = h (pcL β (q + Submodule.Quotient.mk t)) := by
    intro q
    have hm : pcL β (q + Submodule.Quotient.mk t) - (pcL β q + t) ∈ fcLam β := by
      rw [← Submodule.Quotient.eq, pcL_spec, Submodule.Quotient.mk_add, pcL_spec]
    rw [← hper (pcL β q + t) _ hm]
    congr 1
    abel
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addRight _) (fun q => h (pcL β q))

/-! ## Faces modulo `Λ` -/

theorem pc_face_per (β : Pt) (b : Bool) (z l : Pt) (hl : l ∈ fcLam β) :
    cls β (faceSet ((z + l).1, (z + l).2, b)) = cls β (faceSet (z.1, z.2, b)) := by
  apply fc_cls_of_pi
  rw [fcPi_eq_iff]
  refine ⟨?_, rfl⟩
  have : (((z + l).1, (z + l).2) : Pt) - (z.1, z.2) = l := by
    ext <;> simp
  simpa only [this] using hl

theorem pc_faceCells_mem (β : Pt) (q : Cell β) :
    q ∈ faceCells β ↔ ∃ f : FIdx, cls β (faceSet f) = q := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨f, rfl⟩ := (isFace_iff s).1 hs
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, isFace_faceSet f, rfl⟩

theorem pc_fcPi_s (β : Pt) (x : (Pt ⧸ fcLam β) × Bool) :
    fcPi β ((pcL β x.1).1, (pcL β x.1).2, x.2) = x := by
  obtain ⟨q, b⟩ := x
  simp [fcPi, pcL_spec]

theorem pc_faceCells_finite {β : Pt} (hβ : β ≠ 0) : (faceCells β).Finite := by
  have := fc_finite_lam hβ
  refine (Set.finite_range (fun x : (Pt ⧸ fcLam β) × Bool =>
    cls β (faceSet ((pcL β x.1).1, (pcL β x.1).2, x.2)))).subset ?_
  intro q hq
  obtain ⟨f, rfl⟩ := (pc_faceCells_mem β q).1 hq
  exact ⟨fcPi β f, fc_cls_of_pi (pc_fcPi_s β _)⟩

/-- Sums over the face classes, as sums over the faces modulo `Λ`. -/
theorem pc_face_sum {β : Pt} (hβ : β ≠ 0) [Fintype (Pt ⧸ fcLam β)] (φ : Cell β → ℤ) :
    ∑ q, (φ (cls β (faceSet ((pcL β q).1, (pcL β q).2, false))) +
      φ (cls β (faceSet ((pcL β q).1, (pcL β q).2, true)))) =
      3 * ∑ y ∈ (pc_faceCells_finite hβ).toFinset, φ y := by
  classical
  have h := pc_sum_three (fcPi β) (fun x => ((pcL β x.1).1, (pcL β x.1).2, x.2))
    (pc_fcPi_s β) (fun f => cls β (faceSet f)) (fun k f => gF (k, 0) f)
    (fun i j h => fc_cls_of_pi h) (fun k i => fc_cls_rot β k i)
    (fun i j h => fc_pi_of_cls h) (fun i k k' h => fc_rot_distinct β i k k' h)
    (pc_faceCells_finite hβ).toFinset
    (fun y => by rw [Set.Finite.mem_toFinset, pc_faceCells_mem]) φ
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Fintype.sum_bool]
  exact add_comm _ _

/-! ## Edges modulo `Λ` -/

/-- The class of an edge of `𝒯` modulo the translations by `Λ`. -/
def pcEPi (β : Pt) (e : EIdx) : (Pt ⧸ fcLam β) × Fin 3 :=
  (Submodule.Quotient.mk (e.1, e.2.1), e.2.2)

theorem pcEPi_eq_iff (β : Pt) (e e' : EIdx) :
    pcEPi β e = pcEPi β e' ↔ (e.1, e.2.1) - (e'.1, e'.2.1) ∈ fcLam β ∧ e.2.2 = e'.2.2 := by
  simp only [pcEPi, Prod.mk.injEq, Submodule.Quotient.eq]

theorem pc_epi_s (β : Pt) (x : (Pt ⧸ fcLam β) × Fin 3) :
    pcEPi β ((pcL β x.1).1, (pcL β x.1).2, x.2) = x := by
  obtain ⟨q, d⟩ := x
  simp [pcEPi, pcL_spec]

theorem pc_ecls_of_pi {β : Pt} {e e' : EIdx} (h : pcEPi β e = pcEPi β e') :
    cls β (edgeSet e) = cls β (edgeSet e') := by
  rw [pcEPi_eq_iff, fc_mem_fcLam] at h
  obtain ⟨⟨v, hv⟩, hb⟩ := h
  have hg : InG β ((0 : Fin 3), emul (emul (2, -1) β) v) := ⟨v, rfl⟩
  have e : gE ((0 : Fin 3), emul (emul (2, -1) β) v) e' = e := by
    rw [group_gE_0, ← hv]
    obtain ⟨x, y, b⟩ := e
    obtain ⟨x', y', b'⟩ := e'
    simp only at hb ⊢
    subst hb
    simp
  rw [← e, cls_edgeSet_gE hg]

theorem pc_epi_gE (β : Pt) (k : Fin 3) (v : Pt) (e : EIdx) :
    pcEPi β (gE (k, emul (emul (2, -1) β) v) e) = pcEPi β (gE (k, 0) e) := by
  rw [pcEPi_eq_iff, fc_mem_fcLam]
  refine ⟨⟨v, ?_⟩, rfl⟩
  simp only [gE]
  ext <;> simp

theorem pc_epi_of_cls {β : Pt} {e e' : EIdx} (h : cls β (edgeSet e) = cls β (edgeSet e')) :
    ∃ k : Fin 3, pcEPi β e' = pcEPi β (gE (k, 0) e) := by
  obtain ⟨⟨k, t⟩, ⟨v, hv⟩, ht⟩ := (cls_eq_iff β _ _).1 h
  simp only at hv
  subst hv
  rw [← edgeSet_gE] at ht
  have := edgeSet_injective ht
  subst this
  exact ⟨k, pc_epi_gE β k v e⟩

theorem pc_erot_distinct (β : Pt) (e : EIdx) (k k' : Fin 3)
    (h : pcEPi β (gE (k, 0) e) = pcEPi β (gE (k', 0) e)) : k = k' := by
  have h2 := congrArg Prod.snd h
  simp only [pcEPi] at h2
  rw [gE_class, gE_class] at h2
  exact sub_right_injective h2

theorem pc_ecls_rot (β : Pt) (k : Fin 3) (e : EIdx) :
    cls β (edgeSet (gE (k, 0) e)) = cls β (edgeSet e) :=
  cls_edgeSet_gE ⟨0, by rw [emul_zero]⟩ e

/-- Sums over the edge classes, as sums over the edges modulo `Λ`. -/
theorem pc_edge_sum {β : Pt} (hβ : β ≠ 0) [Fintype (Pt ⧸ fcLam β)] (φ : Cell β → ℤ) :
    ∑ q, ∑ d : Fin 3, φ (cls β (edgeSet ((pcL β q).1, (pcL β q).2, d))) =
      3 * ∑ y ∈ (edgeClasses_finite hβ).toFinset, φ y := by
  classical
  have h := pc_sum_three (pcEPi β) (fun x => ((pcL β x.1).1, (pcL β x.1).2, x.2))
    (pc_epi_s β) (fun e => cls β (edgeSet e)) (fun k e => gE (k, 0) e)
    (fun i j h => pc_ecls_of_pi h) (fun k i => pc_ecls_rot β k i)
    (fun i j h => pc_epi_of_cls h) (fun i k k' h => pc_erot_distinct β i k k' h)
    (edgeClasses_finite hβ).toFinset
    (fun y => by rw [Set.Finite.mem_toFinset]; rfl) φ
  rw [← h, Fintype.sum_prod_type]

/-! ## Counts as sums -/

theorem pc_fold_card {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) [DecidablePred (IsFold β c)] :
    (foldCount β c : ℤ) =
      ∑ y ∈ (edgeClasses_finite hβ).toFinset, (if IsFold β c y then 1 else 0 : ℤ) := by
  have e : foldSet β c = (edgeClasses_finite hβ).toFinset.filter (IsFold β c) := by
    ext q
    rw [mem_foldSet hβ, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · intro h
      obtain ⟨e, he, -⟩ := (isFold_iff β c q).1 h
      exact ⟨⟨e, he⟩, h⟩
    · exact fun h => h.2
  rw [Finset.sum_boole, foldCount_eq hβ, e]

theorem pc_black_card {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) :
    (blackCount β c : ℤ) =
      ∑ y ∈ (pc_faceCells_finite hβ).toFinset, (if c y = true then 1 else 0 : ℤ) := by
  have e : faceCells β ∩ {q | c q = true} =
      ↑((pc_faceCells_finite hβ).toFinset.filter (fun q => c q = true)) := by
    ext q
    simp
  rw [Finset.sum_boole, blackCount, e, Set.ncard_coe_finset]

theorem pc_white_card {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) :
    (whiteCount β c : ℤ) =
      ∑ y ∈ (pc_faceCells_finite hβ).toFinset, (if c y = false then 1 else 0 : ℤ) := by
  have e : faceCells β ∩ {q | c q = false} =
      ↑((pc_faceCells_finite hβ).toFinset.filter (fun q => c q = false)) := by
    ext q
    simp
  rw [Finset.sum_boole, whiteCount, e, Set.ncard_coe_finset]

theorem pc_isFold_cls (β : Pt) (c : Cell β → Bool) (e : EIdx) :
    IsFold β c (cls β (edgeSet e)) ↔ foldE β c e := by
  rw [isFold_iff]
  constructor
  · rintro ⟨e', he', hf⟩
    exact (foldE_of_cls_eq c he').1 hf
  · exact fun h => ⟨e, rfl, h⟩

/-! ## Colours of faces as integers -/

/-- `1` on black faces, `0` on white ones. -/
def pcCol (β : Pt) (c : Cell β → Bool) (f : FIdx) : ℤ :=
  if c (cls β (faceSet f)) = true then 1 else 0

/-- The colour of the face of type `b` at the point `z`. -/
def pcK (β : Pt) (c : Cell β → Bool) (b : Bool) (z : Pt) : ℤ := pcCol β c (z.1, z.2, b)

theorem pc_K_per (β : Pt) (c : Cell β → Bool) (b : Bool) :
    ∀ z l, l ∈ fcLam β → pcK β c b (z + l) = pcK β c b z := by
  intro z l hl
  simp only [pcK, pcCol, pc_face_per β b z l hl]

/-- `[fold] + 2 [up black] [down black] = [up black] + [down black]`. -/
theorem pc_fold_pt (β : Pt) (c : Cell β → Bool) (e : EIdx)
    [Decidable (IsFold β c (cls β (edgeSet e)))] :
    (if IsFold β c (cls β (edgeSet e)) then 1 else 0 : ℤ) +
        2 * (pcCol β c (upOf e) * pcCol β c (downOf e)) =
      pcCol β c (upOf e) + pcCol β c (downOf e) := by
  unfold pcCol
  by_cases h : IsFold β c (cls β (edgeSet e))
  · simp only [h, ↓reduceIte]
    rw [pc_isFold_cls] at h
    unfold foldE at h
    revert h
    generalize c (cls β (faceSet (upOf e))) = a
    generalize c (cls β (faceSet (downOf e))) = b
    cases a <;> cases b <;> simp
  · simp only [h, ↓reduceIte]
    rw [pc_isFold_cls] at h
    unfold foldE at h
    revert h
    generalize c (cls β (faceSet (upOf e))) = a
    generalize c (cls β (faceSet (downOf e))) = b
    cases a <;> cases b <;> simp

theorem pc_up_sum (β : Pt) (c : Cell β → Bool) (z : Pt) :
    ∑ d : Fin 3, pcCol β c (upOf (z.1, z.2, d)) = 3 * pcK β c false z := by
  simp only [Fin.sum_univ_three, upOf, pcK]
  ring

theorem pc_down_sum (β : Pt) (c : Cell β → Bool) (z : Pt) :
    ∑ d : Fin 3, pcCol β c (downOf (z.1, z.2, d)) =
      pcK β c true (z + (0, -1)) + pcK β c true (z + (-1, 0)) + pcK β c true z := by
  obtain ⟨x, y⟩ := z
  simp [Fin.sum_univ_three, downOf, pcK, sub_eq_add_neg]

theorem pc_fold_parity {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) :
    (foldCount β c : ℤ) ≡ (blackCount β c : ℤ) [ZMOD 2] := by
  classical
  have := fc_finite_lam hβ
  let _ : Fintype (Pt ⧸ fcLam β) := Fintype.ofFinite _
  have hB := pc_face_sum hβ (fun y => if c y = true then (1 : ℤ) else 0)
  rw [← pc_black_card hβ c] at hB
  have hB' : ∑ q, pcK β c false (pcL β q) + ∑ q, pcK β c true (pcL β q) =
      3 * (blackCount β c : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact hB
  have hF := pc_edge_sum hβ (fun y => if IsFold β c y then (1 : ℤ) else 0)
  rw [← pc_fold_card hβ c] at hF
  have hsum : ∀ q, ∑ d : Fin 3,
      (if IsFold β c (cls β (edgeSet ((pcL β q).1, (pcL β q).2, d))) then (1 : ℤ) else 0) +
      2 * ∑ d : Fin 3, pcCol β c (upOf ((pcL β q).1, (pcL β q).2, d)) *
        pcCol β c (downOf ((pcL β q).1, (pcL β q).2, d)) =
      3 * pcK β c false (pcL β q) + (pcK β c true (pcL β q + (0, -1)) +
        pcK β c true (pcL β q + (-1, 0)) + pcK β c true (pcL β q)) := by
    intro q
    rw [Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun d _ => pc_fold_pt β c _, Finset.sum_add_distrib, pc_up_sum,
      pc_down_sum]
  have htot := Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => hsum q)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  rw [hF, pc_shift _ (pc_K_per β c true), pc_shift _ (pc_K_per β c true)] at htot
  unfold Int.ModEq
  omega

/-! ## Signed areas -/

def pcA (Fv : Pt → Pt) (z : Pt) : ℤ := cr (Fv z) (Fv (z + (1, 0)))
def pcB (Fv : Pt → Pt) (z : Pt) : ℤ := cr (Fv (z + (1, 0))) (Fv (z + (0, 1)))
def pcC (Fv : Pt → Pt) (z : Pt) : ℤ := cr (Fv (z + (0, 1))) (Fv z)

/-- The up face and the down face at `z`: their signed areas, edge by edge. -/
theorem pc_triCr_pair (Fv : Pt → Pt) (z : Pt) :
    triCr Fv (z.1, z.2, false) + triCr Fv (z.1, z.2, true) =
      (pcC Fv z - pcC Fv (z + (1, 0))) + (pcA Fv z - pcA Fv (z + (0, 1))) := by
  obtain ⟨x, y⟩ := z
  simp only [triCr, corners, pcA, pcC, cr, Prod.mk_add_mk, add_zero, ite_true]
  simp
  ring

theorem pc_signed_zero {β : Pt} (hβ : β ≠ 0) (Fv : Pt → Pt)
    (hinv : ∀ g : GE, InG β g → ∀ z, Fv (gact g z) = Fv z) (w : Cell β → ℤ)
    (hw : ∀ f : FIdx, w (cls β (faceSet f)) = triCr Fv f) :
    ∑ᶠ q ∈ faceCells β, w q = 0 := by
  classical
  have := fc_finite_lam hβ
  let _ : Fintype (Pt ⧸ fcLam β) := Fintype.ofFinite _
  have hFv : ∀ z l, l ∈ fcLam β → Fv (z + l) = Fv z := by
    intro z l hl
    obtain ⟨v, rfl⟩ := (fc_mem_fcLam β l).1 hl
    rw [← hinv ((0 : Fin 3), emul (emul (2, -1) β) v) ⟨v, rfl⟩ z]
    simp [gact, rotPow_zero]
  have hA : ∀ z l, l ∈ fcLam β → pcA Fv (z + l) = pcA Fv z := by
    intro z l hl
    simp only [pcA]
    rw [hFv z l hl, show z + l + (1, 0) = z + (1, 0) + l by abel, hFv _ l hl]
  have hC : ∀ z l, l ∈ fcLam β → pcC Fv (z + l) = pcC Fv z := by
    intro z l hl
    simp only [pcC]
    rw [hFv z l hl, show z + l + (0, 1) = z + (0, 1) + l by abel, hFv _ l hl]
  rw [finsum_mem_eq_finite_toFinset_sum w (pc_faceCells_finite hβ)]
  have h3 := pc_face_sum hβ w
  simp only [hw, pc_triCr_pair] at h3
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, pc_shift _ hC,
    pc_shift _ hA] at h3
  linarith

theorem pc_black_white {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hsum : ∑ᶠ q ∈ faceCells β, σ * colSign (c q) = 0) :
    blackCount β c = whiteCount β c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (pc_faceCells_finite hβ), ← Finset.mul_sum] at hsum
  have hs : ∑ q ∈ (pc_faceCells_finite hβ).toFinset, colSign (c q) =
      (blackCount β c : ℤ) - whiteCount β c := by
    rw [pc_black_card hβ, pc_white_card hβ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases c q <;> simp [colSign]
  rw [hs] at hsum
  rcases hσ with rfl | rfl <;> omega

theorem pc_total {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) :
    blackCount β c + whiteCount β c = (faceCells β).ncard := by
  have h3 : ((faceCells β).ncard : ℤ) =
      ∑ y ∈ (pc_faceCells_finite hβ).toFinset, (1 : ℤ) := by
    rw [Set.ncard_eq_toFinset_card _ (pc_faceCells_finite hβ)]
    simp
  have h : (blackCount β c : ℤ) + whiteCount β c = (faceCells β).ncard := by
    rw [pc_black_card hβ, pc_white_card hβ, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases c q <;> simp
  exact_mod_cast h

end Schwartz
