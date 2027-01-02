import conjectures.boolean_dimension_planar.StarMap
import conjectures.boolean_dimension_planar.Four

/-!
PROOF.md, C6 and C7: the relation "`a` outside `B` lies above `b` inside `B`" has bounded
cost; then many such relations at once.
-/

namespace BDP

open Classical

universe u

variable {X Y : Type*} {n : ℕ}

theorem Cost.swap {R : X → Y → Prop} (h : Cost n R) : Cost n (fun y x => R x y) := by
  obtain ⟨Φ, α, β, h⟩ := h
  refine ⟨fun p => Φ fun i => ¬ p i, β, fun i x => α i x + 1, fun y x => ?_⟩
  refine (h x y).trans ?_
  have : (fun i => α i x < β i y) = fun i => ¬ β i y < α i x + 1 := by
    funext i; exact propext (by omega)
  exact iff_of_eq (congrArg Φ this)

variable {V : Type u} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {B : V → Prop}

theorem Dig.cost (D : Dig P E root) : Cost 22 (fun u b : V => Reach E u b) := by
  obtain ⟨f, hf⟩ := one_source P D
  have c1 : Cost 20 (fun u b : V => Phi fun i => f i u < f i b) :=
    ⟨Phi, fun i u => f i u, fun i b => f i b, fun u b => by simp only [Nat.cast_lt]⟩
  have c2 := (Cost.lt (fun u : V => ((Fintype.equivFin V u : ℕ) : ℤ)) (fun u : V => ((Fintype.equivFin V u : ℕ) : ℤ))).not.and
    (Cost.gt (fun u : V => ((Fintype.equivFin V u : ℕ) : ℤ)) (fun u : V => ((Fintype.equivFin V u : ℕ) : ℤ))).not
  refine (c1.or c2).congr fun u b => ?_
  have e : u = b ↔ ¬ ((Fintype.equivFin V u : ℕ) : ℤ) < ((Fintype.equivFin V b : ℕ) : ℤ) ∧
      ¬ ((Fintype.equivFin V b : ℕ) : ℤ) < ((Fintype.equivFin V u : ℕ) : ℤ) := by
    constructor
    · rintro rfl; simp
    · intro h; exact (Fintype.equivFin V).injective (Fin.ext (by omega))
  rw [← e]
  by_cases h : u = b
  · subst h; exact iff_of_true Relation.ReflTransGen.refl (Or.inr rfl)
  · rw [hf u b h]; simp [h]

/-- **From outside to inside** -/
theorem Dig.cross (D : Dig P E root) (hB : ∀ u v, E u v → B v → B u) (hr : B root) :
    Cost 954 (fun (a : {v // ¬ B v}) (b : {v // B v}) => ∃ t, Cn E B a.1 t ∧ Reach E t b.1) := by
  obtain ⟨T, ent, a1, a2, a3⟩ := D.tree
  obtain ⟨T', ent', b1, b2, b3⟩ := D.mirror.tree
  have S : TE P E root T ent := ⟨a1, a2, a3⟩
  have S' : TE P.mirror E root T' ent' := ⟨b1, b2, b3⟩
  have H : Two E (rkk P ent) (rkk P.mirror ent') root T T' _ :=
    ⟨D.ac, S.stree D, S'.stree D.mirror, rot D S S'⟩
  have cn : ∀ a : {v // ¬ B v}, ∃ s, Lw E B a.1 s := by
    intro a
    obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := first_edge (P := fun v => ¬ B v) (D.src a.1) (by simpa using hr) a.2
    obtain ⟨s, hs, -⟩ := lowest D (a := a.1) (t := x) ⟨y, ⟨h2, by simpa using h4, h5⟩, h3⟩
    exact ⟨s, hs⟩
  have mn : ∀ (g : V → ℕ) (a : {v // ¬ B v}), ∃ s, Lw E B a.1 s ∧ ∀ s', Lw E B a.1 s' → g s ≤ g s' := fun g a => by
    obtain ⟨s, h1, h2⟩ := Set.exists_min_image {s | Lw E B a.1 s} g (Set.toFinite _) (cn a)
    exact ⟨s, h1, h2⟩
  have mx : ∀ (g : V → ℕ) (a : {v // ¬ B v}), ∃ s, Lw E B a.1 s ∧ ∀ s', Lw E B a.1 s' → g s' ≤ g s := fun g a => by
    obtain ⟨s, h1, h2⟩ := Set.exists_max_image {s | Lw E B a.1 s} g (Set.toFinite _) (cn a)
    exact ⟨s, h1, h2⟩
  choose s1 p1 q1 using mn T.pre
  choose s2 p2 q2 using mx T.pre
  choose s3 p3 q3 using mx T'.pre
  have c1 := (S.rel D hB hr).comp id (fun b : {v // B v} => b.1)
  have c2 := (S'.rel D.mirror hB hr).comp id (fun b : {v // B v} => b.1)
  have c3 := D.cost.comp s1 (fun b : {v // B v} => b.1)
  have c4 := D.cost.comp s2 (fun b : {v // B v} => b.1)
  have c5 := D.cost.comp s3 (fun b : {v // B v} => b.1)
  refine (c1.or (c2.or (c3.or (c4.or c5)))).congr fun a b => ?_
  rw [extreme D S D.mirror S' H hB b.2 (p1 a) (q1 a) (p2 a) (q2 a) (p3 a) (q3 a)]
  have k : ∀ T0 : SData V, (∃ t, Cn E B a.1 t ∧ AE T0 t b.1) ↔
      ∃ c : Ct E B, Reach E c.1.2 a.1 ∧ AE T0 c.1.1 b.1 := by
    intro T0
    constructor
    · rintro ⟨t, ⟨a', h1, h2⟩, h3⟩; exact ⟨⟨(t, a'), h1⟩, h2, h3⟩
    · rintro ⟨c, h2, h3⟩; exact ⟨c.1.1, ⟨c.1.2, c.2, h2⟩, h3⟩
  rw [k, k]
  rfl

end BDP
