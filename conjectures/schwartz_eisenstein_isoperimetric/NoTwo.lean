import conjectures.schwartz_eisenstein_isoperimetric.Poincare
import conjectures.schwartz_eisenstein_isoperimetric.Holonomy

/-!
# No union of fold components contains exactly two of the three cone points

This replaces Lemmas 2 to 4 of `PROOF.md` (folding map, regions are discs, the fold graph
is connected), which use plane topology, by a finite holonomy argument.

Let `K` be a `G_β`-invariant set of plane fold edges which, at every lattice point, contains
either all the folds there or none of them. Put `τ e = sref (class e)` on `K` and `1`
elsewhere; the product round each vertex is `1` (`cocycle6`), so `poincare` gives
`Φ : FIdx → S3`. For `g ∈ G_β`, `M g = Φ (g f) * Rk k * (Φ f)⁻¹` does not depend on the face
`f` (`face_connected`) and is multiplicative. At a cone lift `q`, `M (rotAt q) = 1` if `K`
contains the six edges at `q` (`star_third`), and `≠ 1` if it contains none of them
(`conj_Rk_ne_one`). The relation `rotAt β · rotAt p₀ · rotAt (-β) = 1`, with
`p₀ = β (1 - ω) ω` a lift of the same cone point as `0`, then shows that any two of the
three cone points in `K` force the third.
-/

namespace Schwartz

/-- `K` contains the six edges at `p`. -/
def starK (K : EIdx → Prop) (p : Pt) : Prop := ∀ i : Fin 6, K (edgeAround p i)

/-- The lift `p₀ = β (1 - ω) ω` of the cone point `[0]`. -/
def pA (β : Pt) : Pt := emul β (emul (2, -1) omg)

/-! ## The relation between the three rotations -/

theorem noTwo_rotPow_one (z : Pt) : rotPow 1 z = (-z.1 - z.2, z.1) := by
  simp [rotPow]

theorem rot_relation (β : Pt) :
    gmul (rotAt β) (gmul (rotAt (pA β)) (rotAt (-β))) = gone := by
  simp only [gmul, rotAt, gone, pA, emul, omg, noTwo_rotPow_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact rfl
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.snd_add, Prod.fst_zero]
    ring
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.snd_add, Prod.snd_zero]
    ring

/-! ## The edge elements -/

open Classical in
/-- The element carried by an edge: the reflection `sref` of its class if it is in `K`,
else `1`. -/
noncomputable def ntTau (K : EIdx → Prop) (e : EIdx) : S3 := if K e then sref e.2.2 else 1

theorem ntTau_pos {K : EIdx → Prop} {e : EIdx} (h : K e) : ntTau K e = sref e.2.2 := by
  unfold ntTau
  simp [h]

theorem ntTau_neg {K : EIdx → Prop} {e : EIdx} (h : ¬ K e) : ntTau K e = 1 := by
  unfold ntTau
  simp [h]

theorem ntTau_mul_self (K : EIdx → Prop) (e : EIdx) : ntTau K e * ntTau K e = 1 := by
  by_cases h : K e
  · rw [ntTau_pos h, sref_mul_self]
  · rw [ntTau_neg h, mul_one]

theorem noTwo_bne_true {a b : Bool} (h : a ≠ b) : (a != b) = true := by
  cases a <;> cases b <;> simp_all

theorem noTwo_bne_false {a b : Bool} (h : ¬ a ≠ b) : (a != b) = false := by
  cases a <;> cases b <;> simp_all

theorem noTwo_stepS_true (d : Fin 3) : stepS true d = sref d := by
  simp [stepS]

theorem noTwo_stepS_false (d : Fin 3) : stepS false d = 1 := by
  simp [stepS]

/-- At a point where `K` contains all the folds, the edge element is the step of the
colour pattern. -/
theorem ntTau_around_all {β : Pt} {c : Cell β → Bool} {K : EIdx → Prop}
    (hKfold : ∀ e, K e → foldE β c e) {p : Pt}
    (hall : ∀ i, foldE β c (edgeAround p i) → K (edgeAround p i)) (i : Fin 6) :
    ntTau K (edgeAround p i) =
      stepS (colAround β c p (i - 1) != colAround β c p i) (cl6 i) := by
  by_cases h : K (edgeAround p i)
  · rw [ntTau_pos h, edgeAround_class,
      noTwo_bne_true ((foldE_around β c p i).1 (hKfold _ h)), noTwo_stepS_true]
  · rw [ntTau_neg h, noTwo_bne_false (fun h' => h (hall i ((foldE_around β c p i).2 h'))),
      noTwo_stepS_false]

/-- The product of the edge elements round every vertex is `1`. -/
theorem ntTau_cocycle {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c)
    {K : EIdx → Prop} (hKfold : ∀ e, K e → foldE β c e)
    (hKall : ∀ p : Pt, (∀ i, foldE β c (edgeAround p i) → K (edgeAround p i)) ∨
      (∀ i, ¬ K (edgeAround p i))) (p : Pt) :
    ntTau K (edgeAround p 1) * ntTau K (edgeAround p 2) * ntTau K (edgeAround p 3) *
      ntTau K (edgeAround p 4) * ntTau K (edgeAround p 5) * ntTau K (edgeAround p 0) = 1 := by
  rcases hKall p with hall | hnone
  · rw [ntTau_around_all hKfold hall 1, ntTau_around_all hKfold hall 2,
      ntTau_around_all hKfold hall 3, ntTau_around_all hKfold hall 4,
      ntTau_around_all hKfold hall 5, ntTau_around_all hKfold hall 0]
    exact cocycle6 _ (good6_around hβ hc p)
  · simp only [ntTau_neg (hnone _), mul_one]

/-! ## The developing map round a vertex -/

theorem noTwo_up {Γ : Type*} [Group Γ] {τ : EIdx → Γ} (hinv : ∀ e, τ e * τ e = 1)
    {Φ : FIdx → Γ} (hΦ : ∀ e, Φ (downOf e) = Φ (upOf e) * τ e) (e : EIdx) :
    Φ (upOf e) = Φ (downOf e) * τ e := by
  rw [hΦ, mul_assoc, hinv, mul_one]

theorem noTwo_round {Γ : Type*} [Group Γ] {τ : EIdx → Γ} (hinv : ∀ e, τ e * τ e = 1)
    {Φ : FIdx → Γ} (hΦ : ∀ e, Φ (downOf e) = Φ (upOf e) * τ e) (p : Pt) (i : Fin 6) :
    Φ (faceAround p i) = Φ (faceAround p (i - 1)) * τ (edgeAround p i) := by
  rcases sides_edgeAround p i with ⟨hu, hd⟩ | ⟨hu, hd⟩
  · rw [← hu, ← hd]
    exact hΦ _
  · rw [← hu, ← hd]
    exact noTwo_up hinv hΦ _

/-! ## The holonomy `M g` -/

/-- `M g f = Φ (g f) * Rk k * (Φ f)⁻¹`. -/
def ntM (Φ : FIdx → S3) (g : GE) (f : FIdx) : S3 := Φ (gF g f) * Rk g.1 * (Φ f)⁻¹

theorem ntTau_gE {β : Pt} {K : EIdx → Prop}
    (hKinv : ∀ g : GE, InG β g → ∀ e, K (gE g e) ↔ K e) {g : GE} (hg : InG β g)
    (e : EIdx) : ntTau K (gE g e) = Rk g.1 * ntTau K e * (Rk g.1)⁻¹ := by
  by_cases h : K e
  · rw [ntTau_pos ((hKinv g hg e).2 h), ntTau_pos h, gE_class, conj_sref]
  · rw [ntTau_neg (fun h' => h ((hKinv g hg e).1 h')), ntTau_neg h, mul_one, mul_inv_cancel]

theorem ntM_edge {β : Pt} {K : EIdx → Prop}
    (hKinv : ∀ g : GE, InG β g → ∀ e, K (gE g e) ↔ K e) {Φ : FIdx → S3}
    (hΦ : ∀ e, Φ (downOf e) = Φ (upOf e) * ntTau K e) {g : GE} (hg : InG β g) (e : EIdx) :
    ntM Φ g (downOf e) = ntM Φ g (upOf e) := by
  unfold ntM
  rw [← downOf_gE g e, ← upOf_gE g e, hΦ (gE g e), hΦ e, ntTau_gE hKinv hg e]
  group

theorem ntM_const {β : Pt} {K : EIdx → Prop}
    (hKinv : ∀ g : GE, InG β g → ∀ e, K (gE g e) ↔ K e) {Φ : FIdx → S3}
    (hΦ : ∀ e, Φ (downOf e) = Φ (upOf e) * ntTau K e) {g : GE} (hg : InG β g)
    (f f' : FIdx) : ntM Φ g f = ntM Φ g f' :=
  face_connected (ntM Φ g) (ntM_edge hKinv hΦ hg) f f'

theorem ntM_mul (Φ : FIdx → S3) (g h : GE) (f : FIdx) :
    ntM Φ (gmul g h) f = ntM Φ g (gF h f) * ntM Φ h f := by
  unfold ntM
  rw [gF_gmul, show (gmul g h).1 = g.1 + h.1 from rfl, Rk_add]
  group

theorem ntM_gone (Φ : FIdx → S3) (f : FIdx) : ntM Φ gone f = 1 := by
  unfold ntM
  rw [gF_gone, show gone.1 = 0 from rfl, Rk_zero, mul_one, mul_inv_cancel]

/-! ## The holonomy of a rotation about a cone lift -/

theorem noTwo_gact_rotAt_self (q : Pt) : gact (rotAt q) q = q := by
  simp [gact, rotAt]

theorem noTwo_gF_rotAt (q : Pt) : gF (rotAt q) (faceAround q 0) = faceAround q 2 := by
  rw [gF_faceAround, noTwo_gact_rotAt_self]
  rfl

theorem ntM_rotAt_eq {K : EIdx → Prop} {Φ : FIdx → S3}
    (hround : ∀ p i, Φ (faceAround p i) = Φ (faceAround p (i - 1)) * ntTau K (edgeAround p i))
    (q : Pt) :
    ntM Φ (rotAt q) (faceAround q 0) =
      Φ (faceAround q 0) * (ntTau K (edgeAround q 1) * ntTau K (edgeAround q 2) * Rk 1) *
        (Φ (faceAround q 0))⁻¹ := by
  have h2 : Φ (faceAround q 2) = Φ (faceAround q 1) * ntTau K (edgeAround q 2) := hround q 2
  have h1 : Φ (faceAround q 1) = Φ (faceAround q 0) * ntTau K (edgeAround q 1) := hround q 1
  unfold ntM
  rw [noTwo_gF_rotAt, h2, h1, show (rotAt q).1 = 1 from rfl]
  simp only [mul_assoc]

theorem ntM_rotAt_star {K : EIdx → Prop} {Φ : FIdx → S3}
    (hround : ∀ p i, Φ (faceAround p i) = Φ (faceAround p (i - 1)) * ntTau K (edgeAround p i))
    {q : Pt} (hstar : starK K q) : ntM Φ (rotAt q) (faceAround q 0) = 1 := by
  have h3 := star_third 0
  simp only [zero_add] at h3
  rw [ntM_rotAt_eq hround q, ntTau_pos (hstar 1), ntTau_pos (hstar 2), edgeAround_class,
    edgeAround_class, h3, mul_one, mul_inv_cancel]

theorem ntM_rotAt_none {K : EIdx → Prop} {Φ : FIdx → S3}
    (hround : ∀ p i, Φ (faceAround p i) = Φ (faceAround p (i - 1)) * ntTau K (edgeAround p i))
    {q : Pt} (hnone : ∀ i, ¬ K (edgeAround q i)) : ntM Φ (rotAt q) (faceAround q 0) ≠ 1 := by
  rw [ntM_rotAt_eq hround q, ntTau_neg (hnone 1), ntTau_neg (hnone 2), one_mul, one_mul]
  exact conj_Rk_ne_one _

theorem ntM_rotAt_iff {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c)
    {K : EIdx → Prop}
    (hKall : ∀ p : Pt, (∀ i, foldE β c (edgeAround p i) → K (edgeAround p i)) ∨
      (∀ i, ¬ K (edgeAround p i))) {Φ : FIdx → S3}
    (hround : ∀ p i, Φ (faceAround p i) = Φ (faceAround p (i - 1)) * ntTau K (edgeAround p i))
    {q : Pt} (hq : IsCone β q) :
    ntM Φ (rotAt q) (faceAround q 0) = 1 ↔ starK K q := by
  constructor
  · intro h
    rcases hKall q with hall | hnone
    · exact fun i => hall i (cone_folds hβ hc hq i)
    · exact absurd h (ntM_rotAt_none hround hnone)
  · exact ntM_rotAt_star hround

/-! ## The three cone lifts -/

theorem noTwo_InG_pA (β : Pt) : InG β (0, pA β) := by
  refine ⟨omg, ?_⟩
  show pA β = emul (emul (2, -1) β) omg
  simp only [pA, emul, omg]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem noTwo_gact_pA (β : Pt) : gact (0, pA β) 0 = pA β := by
  simp [gact, rotPow]

theorem noTwo_edgeAround_pA (β : Pt) (i : Fin 6) :
    edgeAround (pA β) i = gE (0, pA β) (edgeAround 0 i) := by
  rw [gE_edgeAround, noTwo_gact_pA, show sh (0, pA β).1 = 0 from rfl, add_zero]

theorem noTwo_starK_pA {β : Pt} {K : EIdx → Prop}
    (hKinv : ∀ g : GE, InG β g → ∀ e, K (gE g e) ↔ K e) : starK K (pA β) ↔ starK K 0 := by
  unfold starK
  constructor
  · intro h i
    rw [← hKinv _ (noTwo_InG_pA β), ← noTwo_edgeAround_pA]
    exact h i
  · intro h i
    rw [noTwo_edgeAround_pA, hKinv _ (noTwo_InG_pA β)]
    exact h i

theorem noTwo_cone_self (β : Pt) : IsCone β β := ⟨(1, 0), (emul_one β).symm⟩

theorem noTwo_cone_neg (β : Pt) : IsCone β (-β) := ⟨-(1, 0), by rw [emul_neg, emul_one]⟩

theorem noTwo_cone_pA (β : Pt) : IsCone β (pA β) := ⟨emul (2, -1) omg, rfl⟩

/-- Three elements of a group with product `1`: any two equal to `1` force the third. -/
theorem noTwo_three {G : Type*} [Group G] {a b c : G} (h : a * (b * c) = 1) :
    (b = 1 → a = 1 → c = 1) ∧ (b = 1 → c = 1 → a = 1) ∧ (a = 1 → c = 1 → b = 1) := by
  refine ⟨fun hb ha => ?_, fun hb hc => ?_, fun ha hc => ?_⟩
  · rw [ha, hb, one_mul, one_mul] at h
    exact h
  · rw [hb, hc, mul_one, mul_one] at h
    exact h
  · rw [ha, hc, one_mul, mul_one] at h
    exact h

theorem no_two {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) (K : EIdx → Prop)
    (hKfold : ∀ e, K e → foldE β c e)
    (hKinv : ∀ g : GE, InG β g → ∀ e, K (gE g e) ↔ K e)
    (hKall : ∀ p : Pt, (∀ i, foldE β c (edgeAround p i) → K (edgeAround p i)) ∨
      (∀ i, ¬ K (edgeAround p i))) :
    (starK K 0 → starK K β → starK K (-β)) ∧ (starK K 0 → starK K (-β) → starK K β) ∧
      (starK K β → starK K (-β) → starK K 0) := by
  obtain ⟨Φ, hΦ⟩ := poincare (ntTau K) (ntTau_mul_self K) (ntTau_cocycle hβ hc hKfold hKall)
  have hround := noTwo_round (ntTau_mul_self K) hΦ
  have hconst : ∀ g, InG β g → ∀ f f', ntM Φ g f = ntM Φ g f' :=
    fun g hg f f' => ntM_const hKinv hΦ hg f f'
  have hiff : ∀ q, IsCone β q → (ntM Φ (rotAt q) (0, 0, false) = 1 ↔ starK K q) := by
    intro q hq
    rw [hconst _ (IsCone_rotAt hq) _ (faceAround q 0)]
    exact ntM_rotAt_iff hβ hc hKall hround hq
  have hmul : ∀ g h, InG β g →
      ntM Φ (gmul g h) (0, 0, false) = ntM Φ g (0, 0, false) * ntM Φ h (0, 0, false) := by
    intro g h hg
    rw [ntM_mul, hconst g hg (gF h (0, 0, false)) (0, 0, false)]
  have ga := IsCone_rotAt (noTwo_cone_self β)
  have gb := IsCone_rotAt (noTwo_cone_pA β)
  have hrel : ntM Φ (rotAt β) (0, 0, false) *
      (ntM Φ (rotAt (pA β)) (0, 0, false) * ntM Φ (rotAt (-β)) (0, 0, false)) = 1 := by
    rw [← hmul _ _ gb, ← hmul _ _ ga, rot_relation, ntM_gone]
  rw [← noTwo_starK_pA hKinv, ← hiff _ (noTwo_cone_self β), ← hiff _ (noTwo_cone_neg β),
    ← hiff _ (noTwo_cone_pA β)]
  exact noTwo_three hrel

end Schwartz
