import conjectures.boolean_dimension_planar.LeftArms

/-!
PROOF.md, C1 to C3 together: for a family with (AX), and nested arms, the relation "an arm
of `x` covers `b`" has bounded cost.
-/

namespace BDP

open Classical

variable {X Y U : Type*} {S : X → U → Prop} {m f : U → ℤ} {ρ : X → ℤ}

theorem PF.arms [Finite U] [Finite X] (F : PF S m ρ) (mf : ∀ u, m u < f u)
    (lam : ∀ u v, m u < m v → f u < m v ∨ f v < f u) (b : Y → ℤ) (hb : ∀ y, Good m f (b y)) :
    Cost 74 (fun x y => ∃ e, S x e ∧ m e < b y ∧ b y < f e) := by
  obtain ⟨L, hL, -⟩ := exMin m (fun _ => True) 0
  obtain ⟨H, hH, -⟩ := exMax m (fun _ => True) 0
  obtain ⟨γ, -, r1, r2, r3⟩ := F.right (L - 1) (fun u => by have := hL u trivial; omega)
  obtain ⟨g, -, l1, l2, l3⟩ := F.left (H + 1) (fun u => by have := hH u trivial; omega)
  have R : RP (fun n (u : {u // ∃ n, Rt S m n u}) => Rt S m n u.1) (fun u => 2 * m u.1) (fun u => 2 * f u.1)
      (fun n => 2 * γ n + 1) :=
    { us := fun u => u.2
      inj := fun u v h => Subtype.ext (F.inj _ _ (by beta_reduce at h; omega))
      mf := fun u => by have := mf u.1; beta_reduce; omega
      lam := fun u v h => by beta_reduce at *; rcases lam u.1 v.1 (by omega) with h | h <;> omega
      lt := fun n u h => by have := r1 n u.1 h; beta_reduce; omega
      gm := fun n u => by beta_reduce; omega
      gf := fun n u => by beta_reduce; omega
      cr := fun x y e q r h1 h2 h3 h4 h5 h6 => r2 x y e.1 q.1 r.1 h1 h2 h3 (by beta_reduce at *; omega)
        (by beta_reduce at *; omega) (by beta_reduce at *; omega)
      ar := fun x y e q h1 h2 h3 h4 h5 => r3 x y e.1 q.1 h1 h2 (by beta_reduce at *; omega)
        (by beta_reduce at *; omega) (by beta_reduce at *; omega) }
  have Q : LP (fun n u => Lt S m n u) (fun u => 2 * m u) (fun u => 2 * f u) (fun n => 2 * g n - 1) :=
    { inj := fun u v h => F.inj _ _ (by beta_reduce at h; omega)
      mf := fun u => by have := mf u; beta_reduce; omega
      lam := fun u v h => by beta_reduce at *; rcases lam u v (by omega) with h | h <;> omega
      lt := fun n u h => by have := l1 n u h; beta_reduce; omega
      gf := fun n u => by beta_reduce; omega
      cr := fun x y e q r h1 h2 h3 h4 h5 h6 => l2 x y e q r h1 h2 h3 (by beta_reduce at *; omega)
        (by beta_reduce at *; omega) (by beta_reduce at *; omega)
      ar := fun x y e q h1 h2 h3 h4 h5 => l3 x y e q h1 h2 (by beta_reduce at *; omega)
        (by beta_reduce at *; omega) (by beta_reduce at *; omega) }
  have c1 := R.cost (fun y => 2 * b y) (fun y u => by have := hb y u.1; beta_reduce; omega)
  have c2 := Q.cost (fun y => 2 * b y) (fun y u => by have := hb y u; beta_reduce; omega)
  refine (c1.or c2).congr fun x y => ?_
  constructor
  · rintro ⟨e, h1, h2, h3⟩
    rcases (F.split x e).1 h1 with h | h
    · exact Or.inl ⟨⟨e, x, h⟩, h, show 2 * m e < 2 * b y by omega, show 2 * b y < 2 * f e by omega⟩
    · exact Or.inr ⟨e, h, by beta_reduce; omega, by beta_reduce; omega⟩
  · rintro (⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩)
    · exact ⟨e.1, h1.1, by beta_reduce at *; omega, by beta_reduce at *; omega⟩
    · exact ⟨e, h1.1, by beta_reduce at *; omega, by beta_reduce at *; omega⟩

/-- the same for arms to the left -/
theorem PF.arms' [Finite U] [Finite X] (F : PF S m ρ) (mf : ∀ u, f u < m u)
    (lam : ∀ u v, m u < m v → m u < f v ∨ f v < f u) (b : Y → ℤ) (hb : ∀ y, Good m f (b y)) :
    Cost 74 (fun x y => ∃ e, S x e ∧ f e < b y ∧ b y < m e) := by
  have := F.neg.arms (f := fun u => - f u) (fun u => by have := mf u; beta_reduce; omega) ?_
    (fun y => - b y) (fun y u => by have := hb y u; beta_reduce; omega)
  · exact this.congr fun x y => ⟨fun ⟨e, h1, h2, h3⟩ => ⟨e, h1, by beta_reduce; omega, by beta_reduce; omega⟩,
      fun ⟨e, h1, h2, h3⟩ => ⟨e, h1, by beta_reduce at *; omega, by beta_reduce at *; omega⟩⟩
  · intro u v h
    beta_reduce at *
    -- here `m v < m u`
    have h' : m v < m u := by omega
    rcases lam v u h' with q | q
    · left; omega
    · -- `f u < f v`
      right; omega

end BDP
