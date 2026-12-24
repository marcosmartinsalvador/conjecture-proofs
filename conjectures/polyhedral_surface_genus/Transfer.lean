import conjectures.polyhedral_surface_genus.Statement
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! # From the pattern to points of space -/

namespace PolyhedralSurface

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The image of a family of faces under an injective map. -/
def push (φ : α ↪ β) (F : Set (Finset α)) : Set (Finset β) := Finset.map φ '' F

omit [DecidableEq α] [DecidableEq β] in
theorem mem_push {φ : α ↪ β} {F : Set (Finset α)} {s : Finset α} :
    s.map φ ∈ push φ F ↔ s ∈ F :=
  (Finset.map_injective φ).mem_set_image

omit [DecidableEq α] [DecidableEq β] in
theorem push_sep (φ : α ↪ β) (F : Set (Finset α)) (k : ℕ) :
    {s ∈ push φ F | s.card = k} = Finset.map φ '' {s ∈ F | s.card = k} := by
  ext s
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ⟨ht, by simpa using h⟩, rfl⟩
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, by simpa using h⟩

omit [DecidableEq α] [DecidableEq β] in
theorem push_ncard (φ : α ↪ β) (F : Set (Finset α)) (k : ℕ) :
    {s ∈ push φ F | s.card = k}.ncard = {s ∈ F | s.card = k}.ncard := by
  rw [push_sep, Set.ncard_image_of_injective _ (Finset.map_injective φ)]

omit [DecidableEq α] [DecidableEq β] in
theorem of_mem_push {φ : α ↪ β} {F : Set (Finset α)} {s : Finset β} (h : s ∈ push φ F) {x : β}
    (hx : x ∈ s) : ∃ a, φ a = x := by
  obtain ⟨t, -, rfl⟩ := h
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
  exact ⟨a, rfl⟩

theorem push_edge {φ : α ↪ β} {F : Set (Finset α)} {a b : α} :
    (edgeGraph (push φ F)).Adj (φ a) (φ b) ↔ (edgeGraph F).Adj a b := by
  have : ({φ a, φ b} : Finset β) = ({a, b} : Finset α).map φ := by simp
  simp only [edgeGraph, this, mem_push, ne_eq, φ.injective.eq_iff]

theorem push_link {φ : α ↪ β} {F : Set (Finset α)} {v a b : α} :
    (linkGraph (push φ F) (φ v)).Adj (φ a) (φ b) ↔ (linkGraph F v).Adj a b := by
  have : ({φ v, φ a, φ b} : Finset β) = ({v, a, b} : Finset α).map φ := by simp
  simp only [linkGraph, this, mem_push, Finset.card_map]

theorem push_closed (φ : α ↪ β) {F : Set (Finset α)} (h : IsClosedSurface F) :
    IsClosedSurface (push φ F) where
  finite := h.finite.image _
  nonempty := h.nonempty.image _
  pure := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst, h3⟩ := h.pure s hs
    exact ⟨t.map φ, ⟨t, ht, rfl⟩, Finset.map_subset_map.2 hst, by simpa using h3⟩
  two_triangles := by
    rintro _ ⟨e, he, rfl⟩ h2
    rw [← h.two_triangles e he (by simpa using h2),
      ← Set.ncard_image_of_injective _ (Finset.map_injective φ)]
    congr 1
    ext s
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h3, h4⟩
      exact ⟨t, ⟨ht, by simpa using h3, Finset.map_subset_map.1 h4⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h3, h4⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, by simpa using h3, Finset.map_subset_map.2 h4⟩
  link_connected := by
    intro v a b ha hb
    obtain ⟨v, rfl⟩ := of_mem_push ha.2 (x := v) (by simp)
    obtain ⟨a, rfl⟩ := of_mem_push ha.2 (x := a) (by simp)
    obtain ⟨b, rfl⟩ := of_mem_push hb.2 (x := b) (by simp)
    have := h.link_connected v a b (push_edge.1 ha) (push_edge.1 hb)
    exact this.map (⟨φ, fun h => push_link.2 h⟩ : linkGraph F v →g linkGraph (push φ F) (φ v))
  connected := by
    intro a b ha hb
    obtain ⟨a, rfl⟩ := of_mem_push ha (x := a) (by simp)
    obtain ⟨b, rfl⟩ := of_mem_push hb (x := b) (by simp)
    rw [← Finset.map_singleton, mem_push] at ha hb
    exact (h.connected a b ha hb).map
      (⟨φ, fun h => push_edge.2 h⟩ : edgeGraph F →g edgeGraph (push φ F))
  orientable := by
    obtain ⟨O, h1, h2, h3⟩ := h.orientable
    refine ⟨fun x y z => ∃ a b c, φ a = x ∧ φ b = y ∧ φ c = z ∧ O a b c, ?_, ?_, ?_⟩
    · intro a b c hc habc
      obtain ⟨a, rfl⟩ := of_mem_push habc (x := a) (by simp)
      obtain ⟨b, rfl⟩ := of_mem_push habc (x := b) (by simp)
      obtain ⟨c, rfl⟩ := of_mem_push habc (x := c) (by simp)
      have e : ({φ a, φ b, φ c} : Finset β) = ({a, b, c} : Finset α).map φ := by simp
      rw [e, mem_push] at habc
      rw [e, Finset.card_map] at hc
      exact (h1 a b c hc habc).imp (fun h => ⟨a, b, c, rfl, rfl, rfl, h⟩)
        fun h => ⟨a, c, b, rfl, rfl, rfl, h⟩
    · rintro _ _ _ ⟨a, b, c, rfl, rfl, rfl, h⟩
      exact ⟨b, c, a, rfl, rfl, rfl, h2 _ _ _ h⟩
    · rintro _ _ _ _ ⟨a, b, c, rfl, rfl, rfl, h⟩ ⟨a', b', d, ha, hb, rfl, h'⟩
      obtain rfl := φ.injective ha
      obtain rfl := φ.injective hb
      rw [h3 _ _ _ _ h h']

theorem push_genus (φ : α ↪ β) {F : Set (Finset α)} {n g : ℕ} (h : HasGenus F n g) :
    HasGenus (push φ F) n g := by
  refine ⟨push_closed φ h.1, ?_, ?_⟩
  · rw [push_ncard]; exact h.2.1
  · rw [eulerChar, push_ncard, push_ncard, push_ncard]; exact h.2.2

end

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open Classical in
/-- If non-negative weights on two faces can only balance when they are the same weights, then the
faces form a simplicial complex. -/
theorem exists_complex (F : Set (Finset E)) (hne : ∀ s ∈ F, s.Nonempty)
    (hdown : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F)
    (hU : ∀ s ∈ F, ∀ t ∈ F, ∀ f g : E → ℝ, (∀ y ∈ s, 0 ≤ f y) → (∀ y ∈ t, 0 ≤ g y) →
      ∑ y ∈ s, f y = ∑ y ∈ t, g y → ∑ y ∈ s, f y • y = ∑ y ∈ t, g y • y →
      ∀ y, (if y ∈ s then f y else 0) = if y ∈ t then g y else 0) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces = F := by
  refine ⟨{ faces := F, isRelLowerSet_faces := ?_, indep := ?_, inter_subset_convexHull := ?_ },
    rfl⟩
  · intro s hs
    exact ⟨hne s hs, fun t hts ht => hdown s hs t hts ht⟩
  · intro s hs
    rw [affineIndependent_iff]
    intro u w hw0 hw1 e he
    let W : E → ℝ := fun y => if h : y ∈ s then (if (⟨y, h⟩ : s) ∈ u then w ⟨y, h⟩ else 0) else 0
    have hW : ∀ y : s, W y = if y ∈ u then w y else 0 := by
      intro y; simp [W, y.2]
    have s0 : ∑ y ∈ s, W y = 0 := by
      rw [← Finset.sum_coe_sort s W, ← hw0]
      simp only [hW]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have s1 : ∑ y ∈ s, W y • y = 0 := by
      rw [← Finset.sum_coe_sort s (fun y => W y • y), ← hw1]
      simp only [hW, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hd : ∀ y, W y = max (W y) 0 - max (-W y) 0 := by
      intro y
      rcases le_total 0 (W y) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have key := hU s hs s hs (fun y => max (W y) 0) (fun y => max (-W y) 0)
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) (by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        exact (Finset.sum_congr rfl fun y _ => (hd y).symm).trans s0) (by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        refine (Finset.sum_congr rfl fun y _ => ?_).trans s1
        rw [← sub_smul, ← hd y]) e
    simp only [e.2, ite_true] at key
    have h0 : W e = 0 := by rw [hd e, key, sub_self]
    rw [hW e, ite_eq_left he] at h0
    exact h0
  · rintro s t hs ht x ⟨hxs, hxt⟩
    rw [Finset.mem_convexHull'] at hxs hxt
    obtain ⟨f, hf0, hf1, hf2⟩ := hxs
    obtain ⟨g, hg0, hg1, hg2⟩ := hxt
    have key := hU s hs t ht f g hf0 hg0 (hf1.trans hg1.symm) (hf2.trans hg2.symm)
    rw [← Finset.coe_inter, Finset.mem_convexHull']
    have hz : ∀ y ∈ s, y ∉ s ∩ t → f y = 0 := by
      intro y hy hyt
      have := key y
      rw [ite_eq_left hy, ite_eq_right (fun h => hyt (Finset.mem_inter.2 ⟨hy, h⟩))] at this
      exact this
    refine ⟨f, fun y hy => hf0 y (Finset.mem_inter.1 hy).1, ?_, ?_⟩
    · rw [← hf1]
      exact Finset.sum_subset Finset.inter_subset_left hz
    · rw [← hf2]
      exact Finset.sum_subset Finset.inter_subset_left fun y hy hyt => by
        rw [hz y hy hyt, zero_smul]

end

end PolyhedralSurface
