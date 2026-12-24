import Mathlib
import conjectures.berge_fulkerson_surfaces.Defs

/-!
# Nets: cubic graphs with some vertices of degree 2, and labels on the sides of the edges

Darts (ends of edges) are the elements of a finite type `D`; `a : D → D` sends a dart to the other end
of its edge and never changes. A net is a set `S` of live darts, a map `v` from darts to vertices, and
for each dart the unordered pair of the labels on the two sides of its edge.
-/

namespace BFS

open Finset Classical

variable {D V L : Type}

/-- The live darts at the vertex `x`. -/
noncomputable def star (S : Finset D) (v : D → V) (x : V) : Finset D := S.filter (fun d => v d = x)

/-- The darts that leave the set `A` of vertices. -/
noncomputable def cut (S : Finset D) (a : D → D) (v : D → V) (A : Set V) : Finset D :=
  S.filter (fun d => v d ∈ A ∧ v (a d) ∉ A)

/-- A net. -/
structure Net (S : Finset D) (a : D → D) (v : D → V) (lam : D → Sym2 L) : Prop where
  inv : ∀ d, a (a d) = d
  ne : ∀ d, a d ≠ d
  mem : ∀ d ∈ S, a d ∈ S
  deg : ∀ d ∈ S, (star S v (v d)).card = 2 ∨ (star S v (v d)).card = 3
  lama : ∀ d ∈ S, lam (a d) = lam d
  lam2 : ∀ p q, p ≠ q → ∀ x, star S v x = {p, q} → lam p = lam q
  lam3 : ∀ p q r, p ≠ q → p ≠ r → q ≠ r → ∀ x, star S v x = {p, q, r} →
    ∃ i j k, lam p = s(j, k) ∧ lam q = s(i, k) ∧ lam r = s(i, j)

/-- Every set of vertices with live darts inside and outside is left by at least two edges. -/
def Con (S : Finset D) (a : D → D) (v : D → V) : Prop :=
  ∀ A : Set V, (∃ d ∈ S, v d ∈ A) → (∃ d ∈ S, v d ∉ A) → 2 ≤ (cut S a v A).card

/-- The labels in use. -/
noncomputable def used [Fintype L] (S : Finset D) (lam : D → Sym2 L) : Finset L :=
  univ.filter (fun l => ∃ d ∈ S, l ∈ lam d)

/-- The vertices of degree 3. -/
noncomputable def cub [Fintype V] (S : Finset D) (v : D → V) : Finset V :=
  univ.filter (fun x => (star S v x).card = 3)

/-- At the vertex `x` every colour is on as many darts as the degree says, modulo 2. -/
def VOK (S : Finset D) (v : D → V) (c : D → Finset (Fin 6)) (x : V) : Prop :=
  ∀ i : Fin 6, ((star S v x).filter (fun d => i ∈ c d)).card % 2 = (star S v x).card % 2

/-- `c` gives each edge two of six colours, correctly at the vertices in `X`. -/
structure Col (S : Finset D) (a : D → D) (v : D → V) (X : Set V) (c : D → Finset (Fin 6)) : Prop where
  two : ∀ d ∈ S, (c d).card = 2
  sym : ∀ d ∈ S, c (a d) = c d
  ok : ∀ x ∈ X, VOK S v c x

/-- The net has a colouring. -/
def Colourable (S : Finset D) (a : D → D) (v : D → V) : Prop := ∃ c, Col S a v Set.univ c

theorem mem_star {S : Finset D} {v : D → V} {x : V} {d : D} : d ∈ star S v x ↔ d ∈ S ∧ v d = x := by
  simp [star]

theorem mem_cut {S : Finset D} {a : D → D} {v : D → V} {A : Set V} {d : D} :
    d ∈ cut S a v A ↔ d ∈ S ∧ v d ∈ A ∧ v (a d) ∉ A := by simp [cut]

/-! ### The two forms of the condition at a vertex -/

/-- Degree 2: the same colours on both darts. -/
theorem vok_two {S : Finset D} {v : D → V} {c : D → Finset (Fin 6)} {x : V} {p q : D} (hpq : p ≠ q)
    (hs : star S v x = {p, q}) : VOK S v c x ↔ c p = c q := by
  unfold VOK
  rw [hs, card_pair hpq]
  constructor
  · intro h
    ext i
    have := h i
    rw [filter_insert, filter_singleton] at this
    by_cases h1 : i ∈ c p <;> by_cases h2 : i ∈ c q <;> simp_all
  · intro h i
    rw [filter_insert, filter_singleton]
    by_cases h1 : i ∈ c q <;> simp [h, h1, hpq]

/-- Three pairs of colours that use each colour exactly once. -/
def Part (P Q R : Finset (Fin 6)) : Prop := Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R

theorem part_iff {P Q R : Finset (Fin 6)} (hP : P.card = 2) (hQ : Q.card = 2) (hR : R.card = 2) :
    Part P Q R ↔ ∀ i : Fin 6, ((if i ∈ P then 1 else 0) + (if i ∈ Q then 1 else 0) +
      (if i ∈ R then 1 else 0)) % 2 = 1 := by
  revert P Q R
  have key : ∀ P ∈ powersetCard 2 (univ : Finset (Fin 6)), ∀ Q ∈ powersetCard 2 (univ : Finset (Fin 6)),
      ∀ R ∈ powersetCard 2 (univ : Finset (Fin 6)),
      ((Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R) ↔ ∀ i : Fin 6, ((if i ∈ P then 1 else 0) +
        (if i ∈ Q then 1 else 0) + (if i ∈ R then 1 else 0)) % 2 = 1) := by decide +kernel
  intro P Q R hP hQ hR
  exact key P (by simp [mem_powersetCard, hP]) Q (by simp [mem_powersetCard, hQ]) R
    (by simp [mem_powersetCard, hR])

/-- Degree 3: the three pairs are disjoint. -/
theorem vok_three {S : Finset D} {v : D → V} {c : D → Finset (Fin 6)} {x : V} {p q r : D}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hs : star S v x = {p, q, r})
    (hp : (c p).card = 2) (hq : (c q).card = 2) (hr : (c r).card = 2) :
    VOK S v c x ↔ Part (c p) (c q) (c r) := by
  unfold VOK
  rw [part_iff hp hq hr, hs]
  have h3 : ({p, q, r} : Finset D).card = 3 := by
    rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
  rw [h3]
  refine forall_congr' fun i => ?_
  have : (filter (fun d => i ∈ c d) {p, q, r}).card = (if i ∈ c p then 1 else 0) +
      (if i ∈ c q then 1 else 0) + (if i ∈ c r then 1 else 0) := by
    rw [card_filter, sum_insert (by simp [hpq, hpr]), sum_pair hqr]
    ring
  rw [this]

theorem star_card_three {S : Finset D} {v : D → V} {x : V} (h : (star S v x).card = 3) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ star S v x = {p, q, r} := by
  obtain ⟨p, q, r, h1, h2, h3, h4⟩ := card_eq_three.mp h
  exact ⟨p, q, r, h1, h2, h3, h4⟩

theorem star_card_two {S : Finset D} {v : D → V} {x : V} (h : (star S v x).card = 2) :
    ∃ p q, p ≠ q ∧ star S v x = {p, q} := by
  obtain ⟨p, q, h1, h2⟩ := card_eq_two.mp h
  exact ⟨p, q, h1, h2⟩

end BFS
