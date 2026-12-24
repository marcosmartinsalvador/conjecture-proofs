import conjectures.polyhedral_surface_genus.Orient
import conjectures.polyhedral_surface_genus.Place
import conjectures.polyhedral_surface_genus.Count

/-! # The largest genus of a polyhedral surface has order `n²` -/

namespace PolyhedralSurface

open Vtx

theorem pat_down {m : ℕ} : ∀ s ∈ Pat m, ∀ t ⊆ s, t.Nonempty → t ∈ Pat m := by
  rintro s ⟨-, x, y, z, h, hs⟩ t hts ht
  exact ⟨ht, x, y, z, h, hts.trans hs⟩

/-- The pattern has `6m` vertices and genus `(m - 1)²`. -/
theorem pat_genus {m : ℕ} (hm : 1 ≤ m) : HasGenus (Pat m) (6 * m) ((m - 1) ^ 2) := by
  refine ⟨pat_closed hm, pat_vertices hm, ?_⟩
  have h3 := pat_triangles hm
  have h2 := three_mul_triangles (pat_closed hm) pat_down
  have h1 := pat_vertices hm
  unfold eulerChar
  have e : {s ∈ Pat m | s.card = 2}.ncard = 6 * m ^ 2 + 6 * m := by rw [h3] at h2; omega
  rw [h1, e, h3]
  push_cast [Nat.cast_sub hm]
  ring

theorem pos_injective {q : ℝ} (hq : 1 < q) : Function.Injective (pos q) := by
  have hq0 : 0 < q := by linarith
  have inj : ∀ {n n' : ℕ}, q ^ n = q ^ n' → n = n' := fun h => pow_right_injective₀ hq0 hq.ne' h
  intro u v h
  have hu := denom_pos hq0 u
  have hv := denom_pos hq0 v
  have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  simp only [pos, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at c0 c1 c2
  rw [div_eq_div_iff hu.ne' hv.ne'] at c0 c1 c2
  rcases u with i | ⟨j, e⟩ | ⟨k, e⟩ <;> rcases v with i' | ⟨j', e'⟩ | ⟨k', e'⟩ <;>
    simp only [cw, cs, cx, cz, zero_add, add_zero, mul_one, one_mul, zero_mul]
      at c0 c1 c2 hu hv
  · have := inj c2
    rw [show i = i' by omega]
  · exact absurd c1 one_ne_zero
  · exfalso
    have : (0 : ℝ) < ((4 * k' + e'.toNat : ℕ) : ℝ) + 1 := by positivity
    linarith
  · exact absurd c1.symm one_ne_zero
  · have h1 : ((4 * j + 2 + e.toNat : ℕ) : ℝ) = ((4 * j' + 2 + e'.toNat : ℕ) : ℝ) := by linarith
    have h1 : 4 * j + 2 + e.toNat = 4 * j' + 2 + e'.toNat := by exact_mod_cast h1
    rcases e with _ | _ <;> rcases e' with _ | _ <;> simp at h1 ⊢ <;> omega
  · exfalso
    have h1 : (0 : ℝ) < ((4 * k' + e'.toNat : ℕ) : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((4 * j + 2 + e.toNat : ℕ) : ℝ) + 1 := by positivity
    have h3 := mul_pos h2 hv
    linarith
  · exfalso
    have : (0 : ℝ) < ((4 * k + e.toNat : ℕ) : ℝ) + 1 := by positivity
    linarith
  · exfalso
    have h1 : (0 : ℝ) < ((4 * k + e.toNat : ℕ) : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((4 * j' + 2 + e'.toNat : ℕ) : ℝ) + 1 := by positivity
    have h3 := mul_pos h2 hu
    linarith
  · have h1 : q ^ (4 * k + e.toNat) = q ^ (4 * k' + e'.toNat) := by linarith
    have h1 := inj h1
    rcases e with _ | _ <;> rcases e' with _ | _ <;> simp at h1 ⊢ <;> omega

open Classical in
/-- The points of space carry the pattern without self-intersections. -/
theorem exists_surface {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      HasGenus K.faces (6 * m) ((m - 1) ^ 2) := by
  let φ : Vtx ↪ EuclideanSpace ℝ (Fin 3) := ⟨pos (big m), pos_injective (big_pos hm).1⟩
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
