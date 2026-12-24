import Mathlib

/-!
Triples of points with bounded degrees, and how many small patterns of triples contain one point.
-/

open Finset

namespace AngRes

universe u

variable {V : Type u}

/-- A symmetric set of triples of different points: each point is in at most `D` ordered triples, and
each pair in at most `E`. -/
structure Triples (T : V → V → V → Prop) (D E : ℕ) : Prop where
  swap : ∀ {a b c}, T a b c → T b a c
  rot : ∀ {a b c}, T a b c → T a c b
  ne : ∀ {a b c}, T a b c → a ≠ b
  deg : ∀ a (S : Finset (V × V)), (∀ p ∈ S, T a p.1 p.2) → #S ≤ D
  codeg : ∀ a b (S : Finset V), (∀ c ∈ S, T a b c) → #S ≤ E

namespace Triples

variable {T : V → V → V → Prop} {D E : ℕ} (h : Triples T D E)
include h

theorem ne13 {a b c : V} (t : T a b c) : a ≠ c := h.ne (h.rot t)
theorem ne23 {a b c : V} (t : T a b c) : b ≠ c := h.ne (h.rot (h.swap t))
/-- `c a b` -/
theorem cab {a b c : V} (t : T a b c) : T c a b := h.swap (h.rot t)
/-- `b c a` -/
theorem bca {a b c : V} (t : T a b c) : T b c a := h.rot (h.swap t)
/-- `c b a` -/
theorem cba {a b c : V} (t : T a b c) : T c b a := h.rot (h.cab t)

theorem count_pair [DecidableEq V] {ι : Type*} (S : Finset ι) (v : V) (g : ι → V × V)
    (h1 : ∀ i ∈ S, T v (g i).1 (g i).2) : #(S.image g) ≤ D :=
  h.deg v _ (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    exact h1 i hi)

theorem count_third [DecidableEq V] {ι : Type*} (S : Finset ι) (v : V) (g : ι → V × V)
    (q : V × V → V × V) (k : ι → V)
    (h1 : ∀ i ∈ S, T v (g i).1 (g i).2) (h2 : ∀ i ∈ S, T (q (g i)).1 (q (g i)).2 (k i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, g i = g j → k i = k j → i = j) : #S ≤ D * E := by
  classical
  have h3 := Finset.card_le_mul_card_image (f := g) S E (by
    intro p hp
    have h4 : #{i ∈ S | g i = p} = #({i ∈ S | g i = p}.image k) := by
      rw [card_image_of_injOn]
      intro i hi j hj hij
      rw [mem_coe, mem_filter] at hi hj
      exact hinj i hi.1 j hj.1 (hi.2.trans hj.2.symm) hij
    rw [h4]
    refine h.codeg (q p).1 (q p).2 _ ?_
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    rw [mem_filter] at hi
    have := h2 i hi.1
    rwa [hi.2] at this)
  calc #S ≤ E * #(S.image g) := h3
    _ ≤ E * D := Nat.mul_le_mul_left _ (h.count_pair S v g h1)
    _ = D * E := mul_comm _ _

theorem count_six [DecidableEq V] {ι : Type*} (S : Finset ι) (v : V) (g g2 : ι → V × V)
    (r : V × V → V) (q : (V × V) × (V × V) → V × V) (k : ι → V)
    (h1 : ∀ i ∈ S, T v (g i).1 (g i).2) (h2 : ∀ i ∈ S, T (r (g i)) (g2 i).1 (g2 i).2)
    (h3 : ∀ i ∈ S, T (q (g i, g2 i)).1 (q (g i, g2 i)).2 (k i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, g i = g j → g2 i = g2 j → k i = k j → i = j) :
    #S ≤ D * D * E := by
  classical
  have h4 := Finset.card_le_mul_card_image (f := g) S (D * E) (by
    intro p hp
    refine h.count_third _ (r p) g2 (fun x => q (p, x)) k ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi
      have := h2 i hi.1
      rwa [hi.2] at this
    · intro i hi
      rw [mem_filter] at hi
      have := h3 i hi.1
      rwa [hi.2] at this
    · intro i hi j hj
      rw [mem_filter] at hi hj
      exact hinj i hi.1 j hj.1 (hi.2.trans hj.2.symm))
  calc #S ≤ D * E * #(S.image g) := h4
    _ ≤ D * E * D := Nat.mul_le_mul_left _ (h.count_pair S v g h1)
    _ = D * D * E := by ring

omit h in
theorem card_by_pos [DecidableEq V] {ι : Type*} (S : Finset ι) (n : ℕ) (pos : Fin n → ι → V)
    (v : V) (M : ℕ) (h1 : ∀ i ∈ S, ∃ j, pos j i = v) (hM : ∀ j, #{i ∈ S | pos j i = v} ≤ M) :
    #S ≤ n * M := by
  classical
  have hsub : S ⊆ univ.biUnion fun j : Fin n => {i ∈ S | pos j i = v} := by
    intro i hi
    obtain ⟨j, hj⟩ := h1 i hi
    exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hi, hj⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun j _ => hM j).trans ?_
  simp

theorem count1 [DecidableEq V] (v : V) (S : Finset (V × V × V))
    (hS : ∀ i ∈ S, T i.1 i.2.1 i.2.2 ∧ v ∈ ({i.1, i.2.1, i.2.2} : Finset V)) : #S ≤ 3 * D := by
  classical
  refine card_by_pos S 3 ![fun i => i.1, fun i => i.2.1, fun i => i.2.2] v D ?_ ?_
  · intro i hi
    have := (hS i hi).2
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    exacts [⟨0, h1.symm⟩, ⟨1, h1.symm⟩, ⟨2, h1.symm⟩]
  · have key : ∀ (S' : Finset (V × V × V)) (g : V × V × V → V × V),
        (∀ i ∈ S', T v (g i).1 (g i).2) → (∀ i ∈ S', ∀ j ∈ S', g i = g j → i = j) → #S' ≤ D := by
      intro S' g h1 h2
      rw [← card_image_of_injOn (f := g) (fun i hi j hj => h2 i hi j hj)]
      exact h.count_pair S' v g h1
    intro j
    fin_cases j
    · refine key _ (fun i => (i.2.1, i.2.2)) ?_ ?_
      · rintro ⟨a, b, c⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1
      · rintro ⟨a, b, c⟩ hi ⟨a', b', c'⟩ hj e
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine key _ (fun i => (i.1, i.2.2)) ?_ ?_
      · rintro ⟨a, b, c⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.swap (hS _ h1).1
      · rintro ⟨a, b, c⟩ hi ⟨a', b', c'⟩ hj e
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine key _ (fun i => (i.1, i.2.1)) ?_ ?_
      · rintro ⟨a, b, c⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.cab (hS _ h1).1
      · rintro ⟨a, b, c⟩ hi ⟨a', b', c'⟩ hj e
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all

theorem count2 [DecidableEq V] (v : V) (S : Finset (V × V × V × V))
    (hS : ∀ i ∈ S, (T i.1 i.2.1 i.2.2.1 ∧ T i.1 i.2.1 i.2.2.2) ∧
      v ∈ ({i.1, i.2.1, i.2.2.1, i.2.2.2} : Finset V)) : #S ≤ 4 * (D * E) := by
  classical
  refine card_by_pos S 4 ![fun i => i.1, fun i => i.2.1, fun i => i.2.2.1, fun i => i.2.2.2] v _
    ?_ ?_
  · intro i hi
    have := (hS i hi).2
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1 | h1
    exacts [⟨0, h1.symm⟩, ⟨1, h1.symm⟩, ⟨2, h1.symm⟩, ⟨3, h1.symm⟩]
  · intro j
    fin_cases j
    · refine h.count_third _ v (fun i => (i.2.1, i.2.2.1)) (fun x => (v, x.1))
        (fun i => i.2.2.2) ?_ ?_ ?_
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.1
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2
      · rintro ⟨a, b, c, d⟩ hi ⟨a', b', c', d'⟩ hj e e'
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_third _ v (fun i => (i.1, i.2.2.1)) (fun x => (v, x.1))
        (fun i => i.2.2.2) ?_ ?_ ?_
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.swap (hS _ h1).1.1
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.swap (hS _ h1).1.2
      · rintro ⟨a, b, c, d⟩ hi ⟨a', b', c', d'⟩ hj e e'
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_third _ v (fun i => (i.1, i.2.1)) (fun x => x)
        (fun i => i.2.2.2) ?_ ?_ ?_
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.cab (hS _ h1).1.1
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2
      · rintro ⟨a, b, c, d⟩ hi ⟨a', b', c', d'⟩ hj e e'
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_third _ v (fun i => (i.1, i.2.1)) (fun x => x)
        (fun i => i.2.2.1) ?_ ?_ ?_
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.cab (hS _ h1).1.2
      · rintro ⟨a, b, c, d⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.1
      · rintro ⟨a, b, c, d⟩ hi ⟨a', b', c', d'⟩ hj e e'
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all

/-- `(p, q, r, x, y, z)`: a triangle `p q r` of pairs, with third points `x`, `y`, `z`. -/
theorem count3 [DecidableEq V] (v : V) (S : Finset (V × V × V × V × V × V))
    (hS : ∀ i ∈ S, (T i.2.1 i.1 i.2.2.2.1 ∧ T i.2.1 i.2.2.1 i.2.2.2.2.1 ∧
      T i.1 i.2.2.1 i.2.2.2.2.2) ∧
      v ∈ ({i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2} : Finset V)) :
    #S ≤ 6 * (D * D * E) := by
  classical
  refine card_by_pos S 6 ![fun i => i.1, fun i => i.2.1, fun i => i.2.2.1, fun i => i.2.2.2.1,
    fun i => i.2.2.2.2.1, fun i => i.2.2.2.2.2] v _ ?_ ?_
  · intro i hi
    have := (hS i hi).2
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1 | h1 | h1 | h1
    exacts [⟨0, h1.symm⟩, ⟨1, h1.symm⟩, ⟨2, h1.symm⟩, ⟨3, h1.symm⟩, ⟨4, h1.symm⟩, ⟨5, h1.symm⟩]
  · intro j
    fin_cases j
    · refine h.count_six _ v (fun i => (i.2.1, i.2.2.2.1)) (fun i => (i.2.2.1, i.2.2.2.2.1))
        (fun x => x.1) (fun x => (v, x.2.1)) (fun i => i.2.2.2.2.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.swap (hS _ h1).1.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.2
      · rintro ⟨p, q, r, x, y, z⟩ hi ⟨p', q', r', x', y', z'⟩ hj e e' e''
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_six _ v (fun i => (i.1, i.2.2.2.1)) (fun i => (i.2.2.1, i.2.2.2.2.1))
        (fun _ => v) (fun x => (x.1.1, x.2.1)) (fun i => i.2.2.2.2.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.2
      · rintro ⟨p, q, r, x, y, z⟩ hi ⟨p', q', r', x', y', z'⟩ hj e e' e''
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_six _ v (fun i => (i.2.1, i.2.2.2.2.1)) (fun i => (i.1, i.2.2.2.1))
        (fun x => x.1) (fun x => (x.2.1, v)) (fun i => i.2.2.2.2.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.swap (hS _ h1).1.2.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.2
      · rintro ⟨p, q, r, x, y, z⟩ hi ⟨p', q', r', x', y', z'⟩ hj e e' e''
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_six _ v (fun i => (i.2.1, i.1)) (fun i => (i.2.2.1, i.2.2.2.2.1))
        (fun x => x.1) (fun x => (x.1.2, x.2.1)) (fun i => i.2.2.2.2.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.cab (hS _ h1).1.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.2
      · rintro ⟨p, q, r, x, y, z⟩ hi ⟨p', q', r', x', y', z'⟩ hj e e' e''
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_six _ v (fun i => (i.2.1, i.2.2.1)) (fun i => (i.1, i.2.2.2.1))
        (fun x => x.1) (fun x => (x.2.1, x.1.2)) (fun i => i.2.2.2.2.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.cab (hS _ h1).1.2.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.2
      · rintro ⟨p, q, r, x, y, z⟩ hi ⟨p', q', r', x', y', z'⟩ hj e e' e''
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all
    · refine h.count_six _ v (fun i => (i.1, i.2.2.1)) (fun i => (i.2.1, i.2.2.2.1))
        (fun x => x.1) (fun x => (x.2.1, x.1.2)) (fun i => i.2.2.2.2.1) ?_ ?_ ?_ ?_
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.cab (hS _ h1).1.2.2
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact h.swap (hS _ h1).1.1
      · rintro ⟨p, q, r, x, y, z⟩ hi
        obtain ⟨h1, rfl⟩ := mem_filter.1 hi
        exact (hS _ h1).1.2.1
      · rintro ⟨p, q, r, x, y, z⟩ hi ⟨p', q', r', x', y', z'⟩ hj e e' e''
        obtain ⟨-, rfl⟩ := mem_filter.1 hi
        obtain ⟨-, h2⟩ := mem_filter.1 hj
        simp_all

end Triples

end AngRes
