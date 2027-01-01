import conjectures.polyhedral_genus_half.Orient
import conjectures.polyhedral_genus_half.Counting
import conjectures.polyhedral_genus_half.Place
import conjectures.polyhedral_genus_half.Transfer
import conjectures.polyhedral_genus_half.Count

/-! # Polyhedral surfaces with about half of the largest genus that counting allows -/

namespace PolyhedralSurface

open Vtx

theorem pat_down {m : ℕ} : ∀ s ∈ Pat m, ∀ t ⊆ s, t.Nonempty → t ∈ Pat m := by
  rintro s ⟨-, x, y, z, h, hs⟩ t hts ht
  exact ⟨ht, x, y, z, h, hts.trans hs⟩

/-- The pattern has `12m` vertices and genus `6m(m - 1) + 1`. -/
theorem pat_genus {m : ℕ} (hm : 2 ≤ m) : HasGenus (Pat m) (12 * m) (6 * m * (m - 1) + 1) := by
  refine ⟨pat_closed hm, pat_vertices, ?_⟩
  have h3 := pat_triangles hm
  have h2 := three_mul_triangles (pat_closed hm) pat_down
  have h1 := pat_vertices (m := m)
  unfold eulerChar
  have e : {s ∈ Pat m | s.card = 2}.ncard = 36 * m ^ 2 := by rw [h3] at h2; omega
  rw [h1, e, h3]
  push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
  ring

open Classical in
/-- The points of space carry the pattern without self-intersections. -/
theorem exists_surface {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      HasGenus K.faces (12 * m) (6 * m * (m - 1) + 1) := by
  let φ : Vtx ↪ EuclideanSpace ℝ (Fin 3) := ⟨pos m, pos_injective m⟩
  obtain ⟨K, hK⟩ := exists_complex (push φ (Pat m))
    (by rintro _ ⟨s, hs, rfl⟩; exact hs.1.map)
    (by
      rintro _ ⟨s, hs, rfl⟩ t ht hne
      obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 ht
      exact ⟨u, pat_down s hs u hu (Finset.map_nonempty.1 hne), rfl⟩)
    (by
      rintro _ ⟨s, ⟨-, x, y, z, h, hs⟩, rfl⟩ _ ⟨t, ⟨-, x', y', z', h', ht⟩, rfl⟩ f g hf hg h1 h2 w
      have three : ∀ {M : Type} [AddCommMonoid M] {x y z : Vtx} (s : Finset Vtx) (G : Vtx → M),
          Tri m x y z → s ⊆ {x, y, z} → ∑ v ∈ s, G v = (if x ∈ s then G x else 0)
            + (if y ∈ s then G y else 0) + (if z ∈ s then G z else 0) := by
        intro M _ x y z s G h hs
        obtain ⟨n1, n2, n3⟩ := h.ne
        rw [← Finset.inter_eq_right.2 hs, ← Finset.sum_ite_mem, Finset.sum_insert (by simp [n1, n2]),
          Finset.sum_insert (by simp [n3]), Finset.sum_singleton, add_assoc,
          Finset.inter_eq_right.2 hs]
      let f' : Vtx → ℝ := fun v => if v ∈ s then f (φ v) else 0
      let g' : Vtx → ℝ := fun v => if v ∈ t then g (φ v) else 0
      have key : f' = g' := by
        refine points_unique hm ?_ ?_ h h' ?_ ?_ ?_ ?_
        · intro v
          by_cases hv : v ∈ s
          · simp only [f', hv, ite_true]; exact hf _ (Finset.mem_map_of_mem φ hv)
          · simp only [f', hv, ite_false]; exact le_rfl
        · intro v
          by_cases hv : v ∈ t
          · simp only [g', hv, ite_true]; exact hg _ (Finset.mem_map_of_mem φ hv)
          · simp only [g', hv, ite_false]; exact le_rfl
        · intro v a b c
          have : v ∉ s := fun hv => by have := hs hv; simp [a, b, c] at this
          simp only [f', this, ite_false]
        · intro v a b c
          have : v ∉ t := fun hv => by have := ht hv; simp [a, b, c] at this
          simp only [g', this, ite_false]
        · rw [Finset.sum_map, Finset.sum_map, three s _ h hs, three t _ h' ht] at h1
          exact h1
        · rw [Finset.sum_map, Finset.sum_map, three s _ h hs, three t _ h' ht] at h2
          simp only [f', g', ite_smul, zero_smul]
          exact h2
      by_cases hw : ∃ v, φ v = w
      · obtain ⟨v, rfl⟩ := hw
        have := congrFun key v
        simp only [Finset.mem_map' φ]
        exact this
      · have a : w ∉ s.map φ := fun h => by
          obtain ⟨v, -, hv⟩ := Finset.mem_map.1 h
          exact hw ⟨v, hv⟩
        have b : w ∉ t.map φ := fun h => by
          obtain ⟨v, -, hv⟩ := Finset.mem_map.1 h
          exact hw ⟨v, hv⟩
        simp only [a, b, ite_false])
  refine ⟨K, ?_⟩
  rw [hK]
  convert push_genus φ (pat_genus hm)

end PolyhedralSurface

theorem result : Claim := by
  classical
  refine ⟨fun m hm => ?_, fun K n g h => ?_⟩
  · obtain ⟨K, hK⟩ := PolyhedralSurface.exists_surface hm
    exact ⟨K, by convert hK⟩
  · exact PolyhedralSurface.genus_le h fun s hs t hts ht => K.down_closed hs hts ht
