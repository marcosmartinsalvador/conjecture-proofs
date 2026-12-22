import conjectures.steinitz_polynomial_grid.Checks
import conjectures.steinitz_polynomial_grid.Euler

/-! The whole proof put together: a polyhedron with `n` corners and triangular faces can be redrawn with whole-number
corners between `0` and `n ^ 2281`. The plan is in `PROOF.md`. -/

namespace PolyhedraGrid

open Finset Sphere

/-- four corners that are not in one plane span the space -/
theorem solid_of {n : ℕ} {p : Fin n → Fin 3 → ℝ} {x y z w : Fin n} (h : vol p x y z w ≠ 0) :
    affineSpan ℝ (Set.range p) = ⊤ := by
  have hx : p x ∈ Set.range p := ⟨x, rfl⟩
  refine (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p x, subset_affineSpan ℝ _ hx⟩).1 ?_
  rw [direction_affineSpan, Submodule.eq_top_iff']
  intro t
  have hd : ∀ i, p i - p x ∈ vectorSpan ℝ (Set.range p) := fun i => vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ hx
  let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b c =>
    a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)
  have hD : D (p y - p x) (p z - p x) (p w - p x) = vol p x y z w := by simp only [D, Pi.sub_apply]; unfold vol; ring
  have e : t = (D t (p z - p x) (p w - p x) / vol p x y z w) • (p y - p x) +
      (D (p y - p x) t (p w - p x) / vol p x y z w) • (p z - p x) +
      (D (p y - p x) (p z - p x) t / vol p x y z w) • (p w - p x) := by
    have key : ∀ k, vol p x y z w * t k = D t (p z - p x) (p w - p x) * (p y - p x) k + D (p y - p x) t (p w - p x) * (p z - p x) k +
        D (p y - p x) (p z - p x) t * (p w - p x) k := by
      rw [← hD]
      generalize p y - p x = a
      generalize p z - p x = b
      generalize p w - p x = c
      intro k; simp only [D]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := key k
    field_simp
    linarith
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hd y)) (Submodule.smul_mem _ _ (hd z)))
    (Submodule.smul_mem _ _ (hd w))

theorem redraw (n : ℕ) (p : Fin n → Fin 3 → ℝ) (H : IsTriangulatedPolyhedron p) :
    ∃ q : Fin n → Fin 3 → ℤ, (∀ i k, 0 ≤ q i k ∧ q i k ≤ (n : ℤ) ^ 2281) ∧
      IsTriangulatedPolyhedron (fun i k => (q i k : ℝ)) ∧
      ∀ S, IsFace p S ↔ IsFace (fun i k => (q i k : ℝ)) S := by
  obtain ⟨x⟩ : Nonempty (Fin n) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := H.solid
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact AffineSubspace.bot_ne_top ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) this
  obtain ⟨S, hS⟩ := exists_sphere H x
  obtain ⟨y, z, hf⟩ := exists_fac H x
  obtain ⟨w, hwz, hf'⟩ := fac_back H hf
  have hw : Inner ![x, y, z] w := by
    intro k; fin_cases k
    exacts [hf'.2.1.symm, hf'.2.2.1, hwz]
  obtain ⟨q, hq, hv⟩ := exists_grid (S := S) (a := ![x, y, z]) ((hS x y z).2 hf) ⟨w, hw⟩
  rw [Fintype.card_fin] at hq
  have hq' : ∀ {x y z}, S.T x y z → Fac (fun i k => (q i k : ℝ)) x y z := fun {x y z} h =>
    ⟨S.irr h, irr₂ h, irr₃ h, fun w h1 h2 h3 => by rw [vol_cast]; exact_mod_cast hv x y z w h h1 h2 h3⟩
  have hiff : ∀ Q, IsFace p Q ↔ IsFace (fun i k => (q i k : ℝ)) Q := fun Q =>
    (faces_iff (fun h => (hS _ _ _).1 h) Q).trans (faces_iff hq' Q).symm
  refine ⟨q, hq, ⟨?_, fun i => (hiff _).1 (H.corner i), fun Q h => H.triangle Q ((hiff Q).2 h)⟩, hiff⟩
  exact solid_of ((hq' ((hS x y z).2 hf)).2.2.2 w hf'.2.1.symm hf'.2.2.1 hwz).ne'

end PolyhedraGrid

theorem result : Claim := ⟨2281, PolyhedraGrid.redraw⟩
