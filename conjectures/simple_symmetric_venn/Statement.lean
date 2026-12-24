import Mathlib

open Set Bornology

/-- A simple closed curve in the plane: the image of the circle under a continuous injective map. -/
def IsSimpleClosedCurve (C : Set ℂ) : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = C

/-- The inside of `C`: the points off `C` whose component in the complement of `C` is bounded. -/
def inside (C : Set ℂ) : Set ℂ :=
  {z | z ∉ C ∧ IsBounded (connectedComponentIn Cᶜ z)}

/-- The outside of `C`: the points off `C` whose component in the complement of `C` is unbounded. -/
def outside (C : Set ℂ) : Set ℂ :=
  {z | z ∉ C ∧ ¬ IsBounded (connectedComponentIn Cᶜ z)}

/-- The region of the plane inside the curves `C i` with `i ∈ S` and outside all the others. -/
def region {n : ℕ} (C : Fin n → Set ℂ) (S : Set (Fin n)) : Set ℂ :=
  {z | ∀ i, (i ∈ S → z ∈ inside (C i)) ∧ (i ∉ S → z ∈ outside (C i))}

/-- A Venn diagram of `n` curves: simple closed curves, two of them with finitely many common points,
such that all `2 ^ n` regions are nonempty and connected (`IsConnected` includes nonempty). -/
structure IsVennDiagram {n : ℕ} (C : Fin n → Set ℂ) : Prop where
  curve : ∀ i, IsSimpleClosedCurve (C i)
  finite : ∀ i j, i ≠ j → (C i ∩ C j).Finite
  connected : ∀ S : Set (Fin n), IsConnected (region C S)

/-- The diagram is simple: no point lies on three curves, and where two curves meet they cross, that is,
all four combinations of inside and outside come arbitrarily close to the common point. -/
structure IsSimple {n : ℕ} (C : Fin n → Set ℂ) : Prop where
  no_three : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → C i ∩ C j ∩ C k = ∅
  crossing : ∀ i j, i ≠ j → ∀ z ∈ C i ∩ C j,
    z ∈ closure (inside (C i) ∩ inside (C j)) ∧ z ∈ closure (inside (C i) ∩ outside (C j)) ∧
    z ∈ closure (outside (C i) ∩ inside (C j)) ∧ z ∈ closure (outside (C i) ∩ outside (C j))

/-- The curve `C₀` and its rotations about the origin through the multiples of `2 * π / n`. -/
noncomputable def rotations (n : ℕ) (C₀ : Set ℂ) (i : Fin n) : Set ℂ :=
  (fun z => Complex.exp (2 * Real.pi * Complex.I * i / n) * z) '' C₀

/-- **Simple symmetric Venn diagrams exist for every prime number of curves** (the question of
Ruskey and Weston, 2005, and of Ruskey, Savage and Wagon, 2006). -/
def Claim : Prop :=
  ∀ n : ℕ, n.Prime → ∃ C₀ : Set ℂ, IsVennDiagram (rotations n C₀) ∧ IsSimple (rotations n C₀)
