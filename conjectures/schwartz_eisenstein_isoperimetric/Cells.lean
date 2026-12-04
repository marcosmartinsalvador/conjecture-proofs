import conjectures.schwartz_eisenstein_isoperimetric.Lattice

/-!
# Faces and edges of the triangulation `𝒯`, by coordinates

Faces: `(x, y, false)` is the up triangle `{(x,y), (x+1,y), (x,y+1)}`, `(x, y, true)` the
down triangle `{(x+1,y), (x,y+1), (x+1,y+1)}`. Edges: `(x, y, d)` with `d = 0` the edge
`{(x,y), (x+1,y)}` (direction `1`), `d = 1` the edge `{(x,y), (x,y+1)}` (direction `α`),
`d = 2` the edge `{(x+1,y), (x,y+1)}` (direction `ω`). `d` is the *class* of the edge.

Round a vertex `p = (x, y)` the six faces `faceAround p 0, ..., faceAround p 5` are listed
counterclockwise starting with the sector between the directions `1` and `α`, and
`edgeAround p i` is the edge between `faceAround p (i - 1)` and `faceAround p i`, on the
ray from `p` at angle `60 i` degrees; its class is `i mod 3`.
-/

namespace Schwartz

abbrev FIdx := ℤ × ℤ × Bool
abbrev EIdx := ℤ × ℤ × Fin 3

/-- The set of vertices of a face. -/
def faceSet (f : FIdx) : Finset Pt :=
  if f.2.2 = false then {(f.1, f.2.1), (f.1 + 1, f.2.1), (f.1, f.2.1 + 1)}
  else {(f.1 + 1, f.2.1), (f.1, f.2.1 + 1), (f.1 + 1, f.2.1 + 1)}

/-- First endpoint of an edge. -/
def edgeA (e : EIdx) : Pt :=
  if e.2.2 = 2 then (e.1 + 1, e.2.1) else (e.1, e.2.1)

/-- Second endpoint of an edge. -/
def edgeB (e : EIdx) : Pt :=
  if e.2.2 = 0 then (e.1 + 1, e.2.1) else (e.1, e.2.1 + 1)

/-- The set of endpoints of an edge. -/
def edgeSet (e : EIdx) : Finset Pt := {edgeA e, edgeB e}

/-- The up face containing an edge. -/
def upOf (e : EIdx) : FIdx := (e.1, e.2.1, false)

/-- The down face containing an edge. -/
def downOf (e : EIdx) : FIdx :=
  if e.2.2 = 0 then (e.1, e.2.1 - 1, true)
  else if e.2.2 = 1 then (e.1 - 1, e.2.1, true) else (e.1, e.2.1, true)

/-- The six faces round `p`, counterclockwise. -/
def faceAround (p : Pt) (i : Fin 6) : FIdx :=
  ![(p.1, p.2, false), (p.1 - 1, p.2, true), (p.1 - 1, p.2, false),
    (p.1 - 1, p.2 - 1, true), (p.1, p.2 - 1, false), (p.1, p.2 - 1, true)] i

/-- The six edges at `p`; `edgeAround p i` separates `faceAround p (i - 1)` and
`faceAround p i`. -/
def edgeAround (p : Pt) (i : Fin 6) : EIdx :=
  ![(p.1, p.2, 0), (p.1, p.2, 1), (p.1 - 1, p.2, 2),
    (p.1 - 1, p.2, 0), (p.1, p.2 - 1, 1), (p.1, p.2 - 1, 2)] i

/-- `i mod 3`. -/
def cl6 (i : Fin 6) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-! ### Coordinate descriptions of adjacency and membership -/

theorem cells_adj_iff (z w : Pt) : Adj z w ↔
    (w.1 = z.1 + 1 ∧ w.2 = z.2) ∨ (w.1 = z.1 - 1 ∧ w.2 = z.2) ∨
    (w.1 = z.1 ∧ w.2 = z.2 + 1) ∨ (w.1 = z.1 ∧ w.2 = z.2 - 1) ∨
    (w.1 = z.1 - 1 ∧ w.2 = z.2 + 1) ∨ (w.1 = z.1 + 1 ∧ w.2 = z.2 - 1) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [Adj, unitSteps, Finset.mem_insert, Finset.mem_singleton, Prod.mk_sub_mk,
    Prod.mk.injEq]
  omega

theorem cells_mem_up (p : Pt) (x y : ℤ) : p ∈ faceSet (x, y, false) ↔
    (p.1 = x ∧ p.2 = y) ∨ (p.1 = x + 1 ∧ p.2 = y) ∨ (p.1 = x ∧ p.2 = y + 1) := by
  obtain ⟨p1, p2⟩ := p
  simp [faceSet]

theorem cells_mem_down (p : Pt) (x y : ℤ) : p ∈ faceSet (x, y, true) ↔
    (p.1 = x + 1 ∧ p.2 = y) ∨ (p.1 = x ∧ p.2 = y + 1) ∨ (p.1 = x + 1 ∧ p.2 = y + 1) := by
  obtain ⟨p1, p2⟩ := p
  simp [faceSet]

theorem cells_mem_edge0 (p : Pt) (x y : ℤ) : p ∈ edgeSet (x, y, 0) ↔
    (p.1 = x ∧ p.2 = y) ∨ (p.1 = x + 1 ∧ p.2 = y) := by
  obtain ⟨p1, p2⟩ := p
  simp [edgeSet, edgeA, edgeB]

theorem cells_mem_edge1 (p : Pt) (x y : ℤ) : p ∈ edgeSet (x, y, 1) ↔
    (p.1 = x ∧ p.2 = y) ∨ (p.1 = x ∧ p.2 = y + 1) := by
  obtain ⟨p1, p2⟩ := p
  simp [edgeSet, edgeA, edgeB]

theorem cells_mem_edge2 (p : Pt) (x y : ℤ) : p ∈ edgeSet (x, y, 2) ↔
    (p.1 = x + 1 ∧ p.2 = y) ∨ (p.1 = x ∧ p.2 = y + 1) := by
  obtain ⟨p1, p2⟩ := p
  simp [edgeSet, edgeA, edgeB]

theorem cells_ne_of (z w : Pt) (h : ¬ (z.1 = w.1 ∧ z.2 = w.2)) : z ≠ w :=
  fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem cells_fin3_cases (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by
  fin_cases d <;> simp

theorem cells_not_of (z w : Pt) (h : z ≠ w) : ¬ (z.1 = w.1 ∧ z.2 = w.2) :=
  fun e => h (Prod.ext e.1 e.2)

/-! ### The statements -/

theorem edgeAround_class (p : Pt) (i : Fin 6) : (edgeAround p i).2.2 = cl6 i := by
  fin_cases i <;> rfl

theorem isFace_faceSet (f : FIdx) : IsFace (faceSet f) := by
  obtain ⟨x, y, b⟩ := f
  refine ⟨?_, ?_⟩
  · rw [Finset.card_eq_three]
    cases b
    · exact ⟨(x, y), (x + 1, y), (x, y + 1), cells_ne_of _ _ (by simp),
        cells_ne_of _ _ (by simp), cells_ne_of _ _ (by simp <;> omega), rfl⟩
    · exact ⟨(x + 1, y), (x, y + 1), (x + 1, y + 1), cells_ne_of _ _ (by simp <;> omega),
        cells_ne_of _ _ (by simp), cells_ne_of _ _ (by simp), rfl⟩
  · intro z hz w hw hzw
    have hzw' := cells_not_of z w hzw
    rw [cells_adj_iff]
    cases b
    · rw [cells_mem_up] at hz hw
      omega
    · rw [cells_mem_down] at hz hw
      omega

theorem isEdge_edgeSet (e : EIdx) : IsEdge (edgeSet e) := by
  obtain ⟨x, y, d⟩ := e
  refine ⟨?_, ?_⟩
  · rw [Finset.card_eq_two]
    rcases cells_fin3_cases d with rfl | rfl | rfl
    · exact ⟨(x, y), (x + 1, y), cells_ne_of _ _ (by simp), rfl⟩
    · exact ⟨(x, y), (x, y + 1), cells_ne_of _ _ (by simp), rfl⟩
    · exact ⟨(x + 1, y), (x, y + 1), cells_ne_of _ _ (by simp <;> omega), rfl⟩
  · intro z hz w hw hzw
    have hzw' := cells_not_of z w hzw
    rw [cells_adj_iff]
    rcases cells_fin3_cases d with rfl | rfl | rfl
    · rw [cells_mem_edge0] at hz hw
      omega
    · rw [cells_mem_edge1] at hz hw
      omega
    · rw [cells_mem_edge2] at hz hw
      omega

theorem isFace_iff (s : Finset Pt) : IsFace s ↔ ∃ f, s = faceSet f := by
  constructor
  · rintro ⟨hcard, hadj⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 := hadj a (by simp) b (by simp) hab
    have h2 := hadj a (by simp) c (by simp) hac
    have h3 := hadj b (by simp) c (by simp) hbc
    have hbc' := cells_not_of b c hbc
    rw [cells_adj_iff] at h1 h2 h3
    suffices ∃ f, ({a, b, c} : Finset Pt) ⊆ faceSet f by
      obtain ⟨f, hf⟩ := this
      refine ⟨f, Finset.eq_of_subset_of_card_le hf ?_⟩
      rw [(isFace_faceSet f).1, hcard]
    obtain ⟨a1, a2⟩ := a
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
    first
    | (exfalso; omega)
    | (refine ⟨(a1, a2, false), ?_⟩; simp only [cells_mem_up, true_and, and_true, true_or, or_true, and_self] <;> omega)
    | (refine ⟨(a1 - 1, a2, true), ?_⟩; simp only [cells_mem_down, true_and, and_true, true_or, or_true, and_self] <;> omega)
    | (refine ⟨(a1 - 1, a2, false), ?_⟩; simp only [cells_mem_up, true_and, and_true, true_or, or_true, and_self] <;> omega)
    | (refine ⟨(a1 - 1, a2 - 1, true), ?_⟩; simp only [cells_mem_down, true_and, and_true, true_or, or_true, and_self] <;> omega)
    | (refine ⟨(a1, a2 - 1, false), ?_⟩; simp only [cells_mem_up, true_and, and_true, true_or, or_true, and_self] <;> omega)
    | (refine ⟨(a1, a2 - 1, true), ?_⟩; simp only [cells_mem_down, true_and, and_true, true_or, or_true, and_self] <;> omega)
  · rintro ⟨f, rfl⟩
    exact isFace_faceSet f

theorem faceSet_injective : Function.Injective faceSet := by
  rintro ⟨x, y, b⟩ ⟨x', y', b'⟩ h
  have h1 : ∀ p, p ∈ faceSet (x, y, b) → p ∈ faceSet (x', y', b') := fun p hp => h ▸ hp
  cases b <;> cases b'
  · have q1 := h1 (x, y) (by simp [cells_mem_up])
    have q2 := h1 (x + 1, y) (by simp [cells_mem_up])
    have q3 := h1 (x, y + 1) (by simp [cells_mem_up])
    simp only [cells_mem_up] at q1 q2 q3
    simp only [Prod.mk.injEq, and_true]
    omega
  · have q1 := h1 (x, y) (by simp [cells_mem_up])
    have q2 := h1 (x + 1, y) (by simp [cells_mem_up])
    have q3 := h1 (x, y + 1) (by simp [cells_mem_up])
    simp only [cells_mem_down] at q1 q2 q3
    exfalso
    omega
  · have q1 := h1 (x + 1, y) (by simp [cells_mem_down])
    have q2 := h1 (x, y + 1) (by simp [cells_mem_down])
    have q3 := h1 (x + 1, y + 1) (by simp [cells_mem_down])
    simp only [cells_mem_up] at q1 q2 q3
    exfalso
    omega
  · have q1 := h1 (x + 1, y) (by simp [cells_mem_down])
    have q2 := h1 (x, y + 1) (by simp [cells_mem_down])
    have q3 := h1 (x + 1, y + 1) (by simp [cells_mem_down])
    simp only [cells_mem_down] at q1 q2 q3
    simp only [Prod.mk.injEq, and_true]
    omega

theorem isEdge_iff (s : Finset Pt) : IsEdge s ↔ ∃ e, s = edgeSet e := by
  constructor
  · rintro ⟨hcard, hadj⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have h1 := hadj a (by simp) b (by simp) hab
    rw [cells_adj_iff] at h1
    suffices ∃ e, ({a, b} : Finset Pt) ⊆ edgeSet e by
      obtain ⟨e, he⟩ := this
      refine ⟨e, Finset.eq_of_subset_of_card_le he ?_⟩
      rw [(isEdge_edgeSet e).1, hcard]
    obtain ⟨a1, a2⟩ := a
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
    · exact ⟨(a1, a2, 0), by simp only [cells_mem_edge0, true_and, and_true, true_or, or_true, and_self] <;> omega⟩
    · exact ⟨(a1 - 1, a2, 0), by simp only [cells_mem_edge0, true_and, and_true, true_or, or_true, and_self] <;> omega⟩
    · exact ⟨(a1, a2, 1), by simp only [cells_mem_edge1, true_and, and_true, true_or, or_true, and_self] <;> omega⟩
    · exact ⟨(a1, a2 - 1, 1), by simp only [cells_mem_edge1, true_and, and_true, true_or, or_true, and_self] <;> omega⟩
    · exact ⟨(a1 - 1, a2, 2), by simp only [cells_mem_edge2, true_and, and_true, true_or, or_true, and_self] <;> omega⟩
    · exact ⟨(a1, a2 - 1, 2), by simp only [cells_mem_edge2, true_and, and_true, true_or, or_true, and_self] <;> omega⟩
  · rintro ⟨e, rfl⟩
    exact isEdge_edgeSet e

theorem edgeSet_injective : Function.Injective edgeSet := by
  rintro ⟨x, y, d⟩ ⟨x', y', d'⟩ h
  have h1 : ∀ p, p ∈ edgeSet (x, y, d) → p ∈ edgeSet (x', y', d') := fun p hp => h ▸ hp
  have hA := h1 _ (show edgeA (x, y, d) ∈ edgeSet (x, y, d) by simp [edgeSet])
  have hB := h1 _ (show edgeB (x, y, d) ∈ edgeSet (x, y, d) by simp [edgeSet])
  rcases cells_fin3_cases d with rfl | rfl | rfl <;>
    rcases cells_fin3_cases d' with rfl | rfl | rfl <;>
    simp [edgeA, edgeB, cells_mem_edge0, cells_mem_edge1, cells_mem_edge2] at hA hB ⊢ <;>
    omega

theorem adj_edge (e : EIdx) : Adj (edgeA e) (edgeB e) := by
  obtain ⟨x, y, d⟩ := e
  rw [cells_adj_iff]
  rcases cells_fin3_cases d with rfl | rfl | rfl <;> simp [edgeA, edgeB]

theorem edgeA_ne_edgeB (e : EIdx) : edgeA e ≠ edgeB e := by
  obtain ⟨x, y, d⟩ := e
  apply cells_ne_of
  rcases cells_fin3_cases d with rfl | rfl | rfl <;> simp [edgeA, edgeB] <;> omega

theorem upOf_ne_downOf (e : EIdx) : upOf e ≠ downOf e := by
  obtain ⟨x, y, d⟩ := e
  simp only [upOf, downOf]
  split_ifs <;> simp

/-- The faces containing an edge are its up face and its down face. -/
theorem edge_sub_face_iff (e : EIdx) (f : FIdx) :
    edgeSet e ⊆ faceSet f ↔ f = upOf e ∨ f = downOf e := by
  obtain ⟨x, y, d⟩ := e
  obtain ⟨x', y', b⟩ := f
  simp only [edgeSet, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rcases cells_fin3_cases d with rfl | rfl | rfl <;> cases b <;>
    simp [edgeA, edgeB, upOf, downOf, cells_mem_up, cells_mem_down] <;> omega

theorem mem_faceSet_iff (p : Pt) (f : FIdx) : p ∈ faceSet f ↔ ∃ i, f = faceAround p i := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x, y, b⟩ := f
  constructor
  · intro h
    cases b
    · rw [cells_mem_up] at h
      rcases h with h | h | h
      · exact ⟨0, by simp [faceAround]; omega⟩
      · exact ⟨2, by simp [faceAround]; omega⟩
      · exact ⟨4, by simp [faceAround]; omega⟩
    · rw [cells_mem_down] at h
      rcases h with h | h | h
      · exact ⟨1, by simp [faceAround]; omega⟩
      · exact ⟨5, by simp [faceAround]; omega⟩
      · exact ⟨3, by simp [faceAround]; omega⟩
  · rintro ⟨i, hi⟩
    rw [hi]
    fin_cases i <;> simp [faceAround, faceSet]

theorem mem_edgeSet_iff (p : Pt) (e : EIdx) : p ∈ edgeSet e ↔ ∃ i, e = edgeAround p i := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x, y, d⟩ := e
  constructor
  · intro h
    rcases cells_fin3_cases d with rfl | rfl | rfl
    · rw [cells_mem_edge0] at h
      rcases h with h | h
      · exact ⟨0, by simp [edgeAround]; omega⟩
      · exact ⟨3, by simp [edgeAround]; omega⟩
    · rw [cells_mem_edge1] at h
      rcases h with h | h
      · exact ⟨1, by simp [edgeAround]; omega⟩
      · exact ⟨4, by simp [edgeAround]; omega⟩
    · rw [cells_mem_edge2] at h
      rcases h with h | h
      · exact ⟨2, by simp [edgeAround]; omega⟩
      · exact ⟨5, by simp [edgeAround]; omega⟩
  · rintro ⟨i, hi⟩
    rw [hi]
    fin_cases i <;> simp [edgeAround, edgeSet, edgeA, edgeB]

theorem faceAround_injective (p : Pt) : Function.Injective (faceAround p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [faceAround] at h ⊢ <;> omega

theorem edgeAround_injective (p : Pt) : Function.Injective (edgeAround p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [edgeAround] at h ⊢ <;> omega

theorem mem_faceAround (p : Pt) (i : Fin 6) : p ∈ faceSet (faceAround p i) := by
  rw [mem_faceSet_iff]
  exact ⟨i, rfl⟩

theorem mem_edgeAround (p : Pt) (i : Fin 6) : p ∈ edgeSet (edgeAround p i) := by
  rw [mem_edgeSet_iff]
  exact ⟨i, rfl⟩

/-- The two sides of `edgeAround p i` are `faceAround p (i - 1)` and `faceAround p i`
(up face first for odd `i`, down face first for even `i`). -/
theorem sides_edgeAround (p : Pt) (i : Fin 6) :
    (upOf (edgeAround p i) = faceAround p (i - 1) ∧ downOf (edgeAround p i) = faceAround p i) ∨
    (upOf (edgeAround p i) = faceAround p i ∧ downOf (edgeAround p i) = faceAround p (i - 1)) := by
  fin_cases i
  · right; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩

/-- The endpoint of `edgeAround p i` other than `p`. -/
theorem edgeAround_ends (p : Pt) (i : Fin 6) :
    (edgeA (edgeAround p i) = p ∧ Adj p (edgeB (edgeAround p i))) ∨
    (edgeB (edgeAround p i) = p ∧ Adj p (edgeA (edgeAround p i))) := by
  obtain ⟨p1, p2⟩ := p
  simp only [cells_adj_iff]
  fin_cases i <;> simp [edgeAround, edgeA, edgeB]

end Schwartz
