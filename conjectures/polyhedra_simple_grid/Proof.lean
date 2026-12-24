import conjectures.polyhedra_simple_grid.Checks
import conjectures.polyhedra_simple_grid.Points
import conjectures.polyhedra_simple_grid.Dual
import conjectures.polyhedra_simple_grid.Euler
import conjectures.polyhedra_simple_grid.Round

/-! The whole proof put together: a polyhedron with `n` corners and three sides at each corner can be redrawn with
whole-number corners between `0` and `n ^ C`. The plan is in `PROOF.md`. -/

namespace PolyhedraGrid

open Finset Classical Sphere

theorem ip_cast (u v : Fin 3 → ℤ) : ip (fun k => (u k : ℝ)) (fun k => (v k : ℝ)) = ((ip u v : ℤ) : ℝ) := by
  unfold ip; push_cast; ring

theorem d3_cast (u v w : Fin 3 → ℤ) : d3 (fun k => (u k : ℝ)) (fun k => (v k : ℝ)) (fun k => (w k : ℝ)) = ((d3 u v w : ℤ) : ℝ) := by
  unfold d3 ip; simp only [cr_0, cr_1, cr_2]; push_cast; ring

/-- the triangles of the dual polyhedron, and whole-number points `v x y z` for them, give the redrawn polyhedron -/
theorem redraw_of {n N : ℕ} {p : Fin n → Fin 3 → ℝ} (H : IsSimplePolyhedron p) (hn : 0 < n) {I : Fin n → Finset (Fin N)} {S : Sphere (Fin N)}
    (h1 : ∀ i, ∃ x y z, S.T x y z ∧ I i = {x, y, z}) (h2 : ∀ x y z, S.T x y z → ∃ i, I i = {x, y, z})
    (hS : ∀ S : Finset (Fin n), IsFace p S ↔ ∃ A : Finset (Fin N), S = univ.filter fun i => A ⊆ I i)
    {R : ℤ} {m : Fin N → Fin 3 → ℤ} {d : Fin N → ℤ} {v : Fin N → Fin N → Fin N → Fin 3 → ℤ}
    (hv : ∀ x y z, S.T x y z → d3 (m x) (m y) (m z) ≠ 0 ∧
      ip (m x) (v x y z) = d x ∧ ip (m y) (v x y z) = d y ∧ ip (m z) (v x y z) = d z ∧
      (∀ w, w ≠ x → w ≠ y → w ≠ z → ip (m w) (v x y z) < d w) ∧ ∀ k, |v x y z k| ≤ R) :
    ∃ q : Fin n → Fin 3 → ℤ, (∀ i k, 0 ≤ q i k ∧ q i k ≤ 2 * R) ∧ IsSimplePolyhedron (fun i k => (q i k : ℝ)) ∧
      ∀ S, IsFace p S ↔ IsFace (fun i k => (q i k : ℝ)) S := by
  choose X Y Z hT hI using h1
  let q : Fin n → Fin 3 → ℤ := fun i k => v (X i) (Y i) (Z i) k + R
  let e : Fin N → ℤ := fun f => d f + R * (m f 0 + m f 1 + m f 2)
  have hq : ∀ i f, (fun k => (m f k : ℝ)) ⬝ᵥ (fun k => (q i k : ℝ)) = ((ip (m f) (v (X i) (Y i) (Z i)) + R * (m f 0 + m f 1 + m f 2) : ℤ) : ℝ) := fun i f => by
    rw [dot_ip, ip_cast]; congr 1; unfold ip; simp only [q]; ring
  have P : Planes (fun i k => (q i k : ℝ)) (fun f k => (m f k : ℝ)) (fun f => (e f : ℝ)) I := by
    refine ⟨fun i f hf => ?_, fun i f hf => ?_⟩
    · obtain ⟨-, a1, a2, a3, -⟩ := hv _ _ _ (hT i)
      rw [hq]; simp only [e]; congr 2
      rw [hI, mem_insert, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      exacts [a1, a2, a3]
    · obtain ⟨-, -, -, -, a, -⟩ := hv _ _ _ (hT i)
      rw [hI, mem_insert, mem_insert, mem_singleton, not_or, not_or] at hf
      rw [hq]; simp only [e]
      exact_mod_cast add_lt_add_left (a f hf.1 hf.2.1 hf.2.2) _
  have key : ∀ {x y z}, S.T x y z → ∃ j, x ∈ I j ∧ y ∈ I j ∧ z ∉ I j := fun {x y z} h => by
    obtain ⟨w, hw, hw'⟩ := S.back h
    obtain ⟨j, hj⟩ := h2 _ _ _ hw'
    refine ⟨j, by rw [hj]; simp, by rw [hj]; simp, ?_⟩
    rw [hj, mem_insert, mem_insert, mem_singleton, not_or, not_or]
    exact ⟨(irr₂ h).symm, irr₃ h, hw.symm⟩
  have T : P.Three := ⟨fun i => ⟨X i, Y i, Z i, by rw [hI]; ext; simp, by rw [d3_cast]; exact_mod_cast (hv _ _ _ (hT i)).1,
    key (hT i), key (S.cyc (hT i)), key (cyc' (hT i))⟩⟩
  have hiff : ∀ S, IsFace p S ↔ IsFace (fun i k => (q i k : ℝ)) S := fun S => by
    by_cases h0 : S.Nonempty
    · rw [hS, P.face_iff T h0]
      refine exists_congr fun A => ?_
      rw [show (univ.filter fun i => A ⊆ I i) = _ from rfl]
      constructor <;> intro h <;> rw [h] <;> ext i <;> simp
    · rw [not_nonempty_iff_eq_empty.1 h0]; exact ⟨fun _ => isFace_empty _, fun _ => isFace_empty _⟩
  have hside : ∀ S, IsSide p S ↔ IsSide (fun i k => (q i k : ℝ)) S := fun S => by
    unfold IsSide; simp only [hiff]
  refine ⟨q, fun i k => ?_, ⟨P.solid T ⟨0, hn⟩, fun i => (hiff _).1 (H.corner i), fun i => ?_⟩, hiff⟩
  · have := abs_le.1 ((hv _ _ _ (hT i)).2.2.2.2.2 k)
    simp only [q]; constructor <;> linarith
  · have := H.three i
    simp only [hside] at this; exact this

theorem redraw : ∃ C : ℕ, ∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ), IsSimplePolyhedron p →
    ∃ q : Fin n → Fin 3 → ℤ, (∀ i k, 0 ≤ q i k ∧ q i k ≤ (n : ℤ) ^ C) ∧
      IsSimplePolyhedron (fun i k => (q i k : ℝ)) ∧
      ∀ S, IsFace p S ↔ IsFace (fun i k => (q i k : ℝ)) S := by
  obtain ⟨C, hC⟩ := exists_points
  refine ⟨3 * C + 1, fun n p H => ?_⟩
  have hn : 0 < n := by
    by_contra hcon
    obtain rfl : n = 0 := by omega
    have := H.solid
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact AffineSubspace.bot_ne_top ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) this
  obtain ⟨N, M, I, HM, hc, hIf, hA, hS⟩ := exists_dual H hn
  obtain ⟨x, -⟩ := card_pos.1 (by rw [hc ⟨0, hn⟩]; norm_num : 0 < (I ⟨0, hn⟩).card)
  obtain ⟨S, hST⟩ := exists_sphere HM x
  obtain ⟨y, z, hf⟩ := exists_fac HM x
  obtain ⟨w, hwz, hf'⟩ := fac_back HM hf
  have hw : Inner ![x, y, z] w := by
    intro k; fin_cases k
    exacts [hf'.2.1.symm, hf'.2.2.1, hwz]
  have hN : 4 ≤ N := by
    have h4 : #({x, y, z, w} : Finset (Fin N)) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using hwz.symm
      · simpa using ⟨hf.2.1, hf'.2.2.1.symm⟩
      · simpa using ⟨hf.1, hf.2.2.1.symm, hf'.2.1⟩
    rw [← h4]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hne : ∀ A : Finset (Fin N), #A ≤ 3 → A ≠ univ := fun A h he => by
    rw [he, card_univ, Fintype.card_fin] at h; omega
  have hcard : ∀ {x y z}, S.T x y z → #({x, y, z} : Finset (Fin N)) = 3 := fun h =>
    card_eq_three.2 ⟨_, _, _, S.irr h, (irr₃ h).symm, irr₂ h, rfl⟩
  have h1 : ∀ i, ∃ x y z, S.T x y z ∧ I i = {x, y, z} := fun i => by
    rcases (faces_iff (fun h => (hST _ _ _).1 h) (I i)).1 (hIf i) with h | h | ⟨x, y, z, h, h'⟩
    · have := hc i; rw [h, card_empty] at this; omega
    · exact absurd h (hne _ (hc i).le)
    · exact ⟨x, y, z, h, eq_of_subset_of_card_le h' (by rw [hcard h, hc i])⟩
  have h2 : ∀ x y z, S.T x y z → ∃ i, I i = {x, y, z} := fun x y z h => by
    obtain ⟨i, hi⟩ := hA _ ((hST _ _ _).1 h).isFace (hne _ (hcard h).le)
    exact ⟨i, (eq_of_subset_of_card_le hi (by rw [hcard h, hc i])).symm⟩
  have hNn : N ≤ 3 * n := by
    have hu : (univ : Finset (Fin N)) ⊆ univ.biUnion I := fun f _ => by
      obtain ⟨i, hi⟩ := hA {f} (HM.corner f) (hne _ (by rw [card_singleton]; norm_num))
      exact mem_biUnion.2 ⟨i, mem_univ i, hi (mem_singleton_self f)⟩
    have := (card_le_card hu).trans card_biUnion_le
    simp only [hc, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this; omega
  obtain ⟨q, hq, hv⟩ := exists_grid (S := S) (a := ![x, y, z]) ((hST x y z).2 hf) ⟨w, hw⟩
  obtain ⟨m, d, v, hmv⟩ := hC (Fin N) S x y z q (by rw [Fintype.card_fin]; exact hN) ((hST x y z).2 hf) hq hv
  obtain ⟨q', b1, b2, b3⟩ := redraw_of H hn h1 h2 hS hmv
  refine ⟨q', fun i k => ⟨(b1 i k).1, (b1 i k).2.trans ?_⟩, b2, b3⟩
  rw [Fintype.card_fin]
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 * n ≤ n ^ 3 := by have := Nat.mul_le_mul hn2 hn2; nlinarith
  have h3 : N ^ C ≤ (n ^ 3) ^ C := Nat.pow_le_pow_left (hNn.trans hn3) C
  have h5 : 2 * N ^ C ≤ n ^ (3 * C + 1) := by
    rw [pow_succ', pow_mul]; exact Nat.mul_le_mul (by omega) h3
  exact_mod_cast h5

end PolyhedraGrid

theorem result : Claim := PolyhedraGrid.redraw
