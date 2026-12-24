import conjectures.polyhedra_simple_grid.Statement
import conjectures.polyhedra_simple_grid.Heights

/-! (2.3) of `PROOF.md`: points and planes with three planes at each point. The incidences alone determine the faces. -/

namespace PolyhedraGrid

open Finset Classical

theorem dot_ip (u v : Fin 3 → ℝ) : u ⬝ᵥ v = ip u v := by
  simp only [dotProduct, Fin.sum_univ_three]; rfl

theorem isFace_empty {n : ℕ} (p : Fin n → Fin 3 → ℝ) : IsFace p ∅ :=
  ⟨0, 1, fun i hi => absurd hi (notMem_empty i), fun i _ => by rw [zero_dotProduct]; norm_num⟩

/-- if no linear function is constant on the points, they span the space -/
theorem solid_of_const {n : ℕ} {p : Fin n → Fin 3 → ℝ} (x : Fin n) (h : ∀ u : Fin 3 → ℝ, (∀ i, u ⬝ᵥ p i = u ⬝ᵥ p x) → u = 0) :
    affineSpan ℝ (Set.range p) = ⊤ := by
  have hx : p x ∈ Set.range p := ⟨x, rfl⟩
  refine (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p x, subset_affineSpan ℝ _ hx⟩).1 ?_
  rw [direction_affineSpan]
  by_contra hcon
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hcon)
  let u : Fin 3 → ℝ := fun k => f (Pi.single k 1)
  have hu : ∀ v, f v = u ⬝ᵥ v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
  apply hf
  have h0 := h u (fun i => by
    have h1 : p i -ᵥ p x ∈ vectorSpan ℝ (Set.range p) := vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ hx
    have h2 := LinearMap.mem_ker.1 (hle h1)
    rw [hu, vsub_eq_sub, dotProduct_sub] at h2; linarith)
  refine LinearMap.ext fun v => ?_
  rw [hu, h0]; simp

theorem const_of_solid {n : ℕ} {p : Fin n → Fin 3 → ℝ} (H : affineSpan ℝ (Set.range p) = ⊤) {u : Fin 3 → ℝ} {c : ℝ}
    (h : ∀ i, u ⬝ᵥ p i = c) : u = 0 := by
  have key : ∀ q : Fin 3 → ℝ, u ⬝ᵥ q = c := by
    intro q
    have hq : q ∈ affineSpan ℝ (Set.range p) := by rw [H]; exact AffineSubspace.mem_top _ _ _
    refine affineSpan_induction (p := fun q => u ⬝ᵥ q = c) hq ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact h i
    · intro t a b d ha hb hd
      simp only [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      rw [ha, hb, hd]; ring
  funext k
  have e1 := key 0; have e2 := key (Pi.single k 1)
  rw [dotProduct_zero] at e1; rw [dotProduct_single, mul_one] at e2
  rw [e2, ← e1]; rfl

/-- the points `p i` are inside all planes `N f`, and `I i` are the planes on which `p i` lies -/
structure Planes {n : ℕ} {W : Type} (p : Fin n → Fin 3 → ℝ) (N : W → Fin 3 → ℝ) (d : W → ℝ) (I : Fin n → Finset W) : Prop where
  on : ∀ i, ∀ f ∈ I i, N f ⬝ᵥ p i = d f
  inside : ∀ i, ∀ f ∉ I i, N f ⬝ᵥ p i < d f

namespace Planes

variable {n : ℕ} {W : Type} {p : Fin n → Fin 3 → ℝ} {N : W → Fin 3 → ℝ} {d : W → ℝ} {I : Fin n → Finset W}

theorem le (P : Planes p N d I) (i : Fin n) (f : W) : N f ⬝ᵥ p i ≤ d f := by
  by_cases h : f ∈ I i
  exacts [(P.on i f h).le, (P.inside i f h).le]

/-- the corners on given planes are a face -/
theorem isFace (P : Planes p N d I) (A : Finset W) : IsFace p (univ.filter fun i => A ⊆ I i) := by
  have e : ∀ i, (∑ f ∈ A, N f) ⬝ᵥ p i = ∑ f ∈ A, N f ⬝ᵥ p i := fun i => sum_dotProduct _ _ _
  refine ⟨∑ f ∈ A, N f, ∑ f ∈ A, d f, fun i hi => ?_, fun i hi => ?_⟩
  · rw [mem_filter] at hi; rw [e]; exact sum_congr rfl fun f hf => P.on i f (hi.2 hf)
  · simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨f, hf, hf'⟩ := not_subset.1 hi
    rw [e]; exact sum_lt_sum (fun f _ => P.le i f) ⟨f, hf, P.inside i f hf'⟩

/-- three independent planes at each corner, and at any two of them another corner that is not on the third -/
structure Three (P : Planes p N d I) : Prop where
  ex : ∀ i, ∃ x y z, I i = {x, y, z} ∧ d3 (N x) (N y) (N z) ≠ 0 ∧ (∃ j, x ∈ I j ∧ y ∈ I j ∧ z ∉ I j) ∧
    (∃ j, y ∈ I j ∧ z ∈ I j ∧ x ∉ I j) ∧ ∃ j, z ∈ I j ∧ x ∈ I j ∧ y ∉ I j

theorem coords {x y z : Fin 3 → ℝ} (h : d3 x y z ≠ 0) (u : Fin 3 → ℝ) : ∃ a b c : ℝ, ∀ v, u ⬝ᵥ v = a * (x ⬝ᵥ v) + b * (y ⬝ᵥ v) + c * (z ⬝ᵥ v) := by
  refine ⟨d3 u y z / d3 x y z, d3 x u z / d3 x y z, d3 x y u / d3 x y z, fun v => ?_⟩
  field_simp
  simp only [dot_ip]
  unfold d3 ip; simp only [cr_0, cr_1, cr_2]; ring

theorem solid (P : Planes p N d I) (T : P.Three) (i : Fin n) : affineSpan ℝ (Set.range p) = ⊤ := by
  refine solid_of_const i fun u hu => ?_
  obtain ⟨x, y, z, hI, hD, ⟨j1, a1, a2, a3⟩, ⟨j2, b1, b2, b3⟩, ⟨j3, c1, c2, c3⟩⟩ := T.ex i
  obtain ⟨a, b, c, h⟩ := coords hD u
  have hx := P.on i x (by rw [hI]; simp); have hy := P.on i y (by rw [hI]; simp); have hz := P.on i z (by rw [hI]; simp)
  have e1 := hu j1; have e2 := hu j2; have e3 := hu j3
  rw [h, h, hx, hy, hz] at e1 e2 e3
  rw [P.on _ _ a1, P.on _ _ a2] at e1; rw [P.on _ _ b1, P.on _ _ b2] at e2; rw [P.on _ _ c1, P.on _ _ c2] at e3
  have k1 := P.inside _ _ a3; have k2 := P.inside _ _ b3; have k3 := P.inside _ _ c3
  have hc : c = 0 := (mul_eq_zero.1 (by linarith : c * (N z ⬝ᵥ p j1 - d z) = 0)).resolve_right (by linarith)
  have ha : a = 0 := (mul_eq_zero.1 (by linarith : a * (N x ⬝ᵥ p j2 - d x) = 0)).resolve_right (by linarith)
  have hb : b = 0 := (mul_eq_zero.1 (by linarith : b * (N y ⬝ᵥ p j3 - d y) = 0)).resolve_right (by linarith)
  funext k
  have := h (Pi.single k 1)
  rw [ha, hb, hc, dotProduct_single, mul_one] at this
  simpa using this

theorem face_iff (P : Planes p N d I) (T : P.Three) {S : Finset (Fin n)} (hS : S.Nonempty) :
    IsFace p S ↔ ∃ A : Finset W, S = univ.filter fun i => A ⊆ I i := by
  constructor
  · rintro ⟨u, e, h1, h2⟩
    obtain ⟨i, hi⟩ := hS
    obtain ⟨x, y, z, hI, hD, ⟨j1, a1, a2, a3⟩, ⟨j2, b1, b2, b3⟩, ⟨j3, c1, c2, c3⟩⟩ := T.ex i
    obtain ⟨a, b, c, h⟩ := coords hD u
    have hx := P.on i x (by rw [hI]; simp); have hy := P.on i y (by rw [hI]; simp); have hz := P.on i z (by rw [hI]; simp)
    have hle : ∀ j, u ⬝ᵥ p j ≤ e := fun j => by by_cases hj : j ∈ S; exacts [(h1 j hj).le, (h2 j hj).le]
    have he := h1 i hi
    rw [h, hx, hy, hz] at he
    have e1 := hle j1; have e2 := hle j2; have e3 := hle j3
    rw [h] at e1 e2 e3
    rw [P.on _ _ a1, P.on _ _ a2] at e1; rw [P.on _ _ b1, P.on _ _ b2] at e2; rw [P.on _ _ c1, P.on _ _ c2] at e3
    have k1 := P.inside _ _ a3; have k2 := P.inside _ _ b3; have k3 := P.inside _ _ c3
    have nn : ∀ {a s t : ℝ}, s < t → a * s ≤ a * t → 0 ≤ a := fun {a s t} h h' => by
      by_contra hcon; push Not at hcon
      have := mul_lt_mul_of_neg_left h hcon; linarith
    have hc : 0 ≤ c := nn k1 (by linarith)
    have ha : 0 ≤ a := nn k2 (by linarith)
    have hb : 0 ≤ b := nn k3 (by linarith)
    refine ⟨({x, y, z} : Finset W).filter fun f => (f = x ∧ a ≠ 0) ∨ (f = y ∧ b ≠ 0) ∨ (f = z ∧ c ≠ 0), ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and]
    have key : ∀ {a : ℝ} {f : W}, 0 ≤ a → a * (N f ⬝ᵥ p j) ≤ a * d f ∧ (a * (N f ⬝ᵥ p j) = a * d f ↔ (a ≠ 0 → f ∈ I j)) := by
      intro a f ha
      refine ⟨mul_le_mul_of_nonneg_left (P.le j f) ha, fun h ha' => ?_, fun h => ?_⟩
      · by_contra hf
        have := mul_lt_mul_of_pos_left (P.inside j f hf) (lt_of_le_of_ne ha ha'.symm); linarith
      · by_cases ha' : a = 0
        · rw [ha']; ring
        · rw [P.on j f (h ha')]
    obtain ⟨p1, p2⟩ := key (f := x) ha; obtain ⟨q1, q2⟩ := key (f := y) hb; obtain ⟨r1, r2⟩ := key (f := z) hc
    constructor
    · intro hj f hf
      have hj' := h1 j hj
      rw [h] at hj'
      have m1 := p2.1 (by linarith); have m2 := q2.1 (by linarith); have m3 := r2.1 (by linarith)
      simp only [mem_filter] at hf
      rcases hf.2 with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      exacts [m1 h', m2 h', m3 h']
    · intro hj
      by_contra hjS
      have hj' := h2 j hjS
      rw [h] at hj'
      have m1 := p2.2 fun h' => hj (by simp [h'])
      have m2 := q2.2 fun h' => hj (by simp [h'])
      have m3 := r2.2 fun h' => hj (by simp [h'])
      linarith
  · rintro ⟨A, rfl⟩; exact P.isFace A

end Planes

end PolyhedraGrid
