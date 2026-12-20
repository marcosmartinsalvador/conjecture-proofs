import conjectures.erdos_579_density.Frame
import Mathlib.Tactic.Ring

open Finset SimpleGraph Classical
noncomputable section
namespace Oct

variable {U V I X B : Type}

lemma short_relabel (e : U ≃ V) {G : SimpleGraph V} (hg : ShortFree G) :
    ShortFree (G.comap e) := by
  constructor
  · intro x y z xy xz yz
    exact hg.1 (e x) (e y) (e z) xy xz yz
  intro x y u v ne a b c d
  exact e.injective (hg.2 (e x) (e y) _ _ (fun h => ne (e.injective h)) a b c d)

lemma small_relabel [Fintype U] [Fintype V] (e : U ≃ V)
    {G : SimpleGraph V} {h r : ℕ} (hg : Small G h r) :
    Small (G.comap e) h r := by
  intro f hf
  have b := hg (fun v => f (e.symm v)) (by
    intro x y hx hy he
    apply hf _ _ hx hy
    change G.Adj (e (e.symm x)) (e (e.symm y))
    simpa using he)
  rw [count_sum, ← Equiv.sum_comp e] at b
  rw [count_sum, Fintype.card_congr e]
  simpa only [Equiv.symm_apply_apply] using b

abbrev LeftSide (X I : Type) (L : ℕ) := (X × I) × Fin L
abbrev Half (X I B : Type) (L : ℕ) := LeftSide X I L × B

variable {L t : ℕ}

def sees (S : B → Finset I) (Y : X → Finset B) (a b : Half X I B L) : Prop :=
  b.2 ∈ Y a.1.1.1 ∧ a.1.1.2 ∈ S b.2

lemma avoids {R : SimpleGraph B} {S : B → Finset I} {Y : X → Finset B}
    {A : SimpleGraph (LeftSide X I L)}
    (proj : ∀ a u, A.Adj a u → (template R S Y t).Adj a.1 u.1) :
    Avoid ((copies A B).comap (Equiv.prodComm _ _)) (copies R (LeftSide X I L))
      (sees S Y) := by
  intro a u z z' w au zw zw' diff az az' aw uz uz'
  have ne : z.2 ≠ z'.2 := fun e => diff (Prod.ext (zw.1.trans zw'.1.symm) e)
  have he := proj a.1 u.1 au.2
  apply he.2.2.1
  apply mem_biUnion.mpr
  refine ⟨(z.2,z'.2), mem_product.mpr ⟨mem_inter.mpr ⟨az.1,uz.1⟩,
    mem_inter.mpr ⟨az'.1,uz'.1⟩⟩, ?_⟩
  exact mem_filter.mpr ⟨az.2, ne, w.2, zw.2, zw'.2, aw.2, az'.2⟩

variable [Fintype I] [Fintype X] [Fintype B]

omit [Fintype X] in
lemma incidence {S : B → Finset I} {Y : X → Finset B}
    (hs : ∀ b, 3 * (S b).card = Fintype.card I)
    (hy : ∀ x, 3 * (Y x).card = Fintype.card B) (x : X) :
    9 * (∑ i : I, ∑ b : B, if b ∈ Y x ∧ i ∈ S b then 1 else 0)
      = Fintype.card I * Fintype.card B := by
  rw [sum_comm]
  have aux (b : B) : 3 * (∑ i : I, if b ∈ Y x ∧ i ∈ S b then 1 else 0)
      = if b ∈ Y x then Fintype.card I else 0 := by
    by_cases h : b ∈ Y x
    · simpa [h, sum_boole] using hs b
    · simp [h]
  rw [show (9:ℕ) = 3 * 3 from rfl, mul_assoc, mul_sum, sum_congr rfl (fun b _ => aux b)]
  rw [← hy x]
  simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

lemma cross_count {S : B → Finset I} {Y : X → Finset B}
    (hs : ∀ b, 3 * (S b).card = Fintype.card I)
    (hy : ∀ x, 3 * (Y x).card = Fintype.card B) :
    9 * countP (fun p : Half X I B L × Half X I B L => sees S Y p.1 p.2)
      = Fintype.card (Half X I B L) ^ 2 := by
  let val (x : X) (i : I) (b : B) : ℕ := if b ∈ Y x ∧ i ∈ S b then 1 else 0
  rw [count_sum]
  have ind (p : Half X I B L × Half X I B L) : (if sees S Y p.1 p.2 then 1 else 0 : ℕ) = val p.1.1.1.1 p.1.1.1.2 p.2.2 := by
    by_cases h : sees S Y p.1 p.2
    · rw [ite_eq_left h]; exact (ite_eq_left (show p.2.2 ∈ Y p.1.1.1.1 ∧ p.1.1.1.2 ∈ S p.2.2 from h)).symm
    · rw [ite_eq_right h]; exact (ite_eq_right (show ¬ (p.2.2 ∈ Y p.1.1.1.1 ∧ p.1.1.1.2 ∈ S p.2.2) from h)).symm
  rw [sum_congr rfl (fun p _ => ind p)]
  simp only [Half, LeftSide, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum, Fintype.card_fin]
  have main : 9 * (∑ x : X, ∑ i : I, ∑ b : B, val x i b)
      = Fintype.card X * (Fintype.card I * Fintype.card B) := by
    rw [mul_sum, sum_const_nat (fun x _ => incidence hs hy x), card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin]
  generalize (∑ x : X, ∑ i : I, ∑ b : B, val x i b) = m at *
  calc
    _ = (9 * m) * (Fintype.card B * L * (Fintype.card X * Fintype.card I * L)) := by ring
    _ = _ := by rw [main]; ring

end Oct
