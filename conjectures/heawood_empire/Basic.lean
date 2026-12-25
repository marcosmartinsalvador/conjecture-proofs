import conjectures.heawood_empire.Statement

/-! Counting: borders are orbits of four flags, corner points have at least six flags. -/

namespace HeawoodEmpire

open Function

/-- The orbit of a flag. -/
def cell {Φ : Type} (a b : Equiv.Perm Φ) (x : Φ) : Cells a b := Quotient.mk _ x

section cells
variable {Φ Ψ : Type} {a b : Equiv.Perm Φ}

theorem cell_eq_iff {x y : Φ} :
    cell a b x = cell a b y ↔ ∃ g ∈ Subgroup.closure {a, b}, g y = x := by
  unfold cell
  rw [Quotient.eq]
  change x ∈ MulAction.orbit _ y ↔ _
  constructor
  · rintro ⟨⟨g, hg⟩, h⟩; exact ⟨g, hg, h⟩
  · rintro ⟨g, hg, h⟩; exact ⟨⟨g, hg⟩, h⟩

@[simp] theorem cell_left (x : Φ) : cell a b (a x) = cell a b x :=
  cell_eq_iff.2 ⟨a, Subgroup.subset_closure (by simp), rfl⟩

@[simp] theorem cell_right (x : Φ) : cell a b (b x) = cell a b x :=
  cell_eq_iff.2 ⟨b, Subgroup.subset_closure (by simp), rfl⟩

theorem inv_of_closure {C : Sort*} (S : Set (Equiv.Perm Φ)) (g : Φ → C)
    (h : ∀ p ∈ S, ∀ x, g (p x) = g x) {p : Equiv.Perm Φ} (hp : p ∈ Subgroup.closure S) :
    ∀ x, g (p x) = g x := by
  induction hp using Subgroup.closure_induction with
  | mem p hp => exact h p hp
  | one => intro x; rfl
  | mul p q _ _ hp hq => intro x; rw [Equiv.Perm.mul_apply, hp, hq]
  | inv p _ hp => intro x; have := hp (p⁻¹ x); simpa using this.symm

/-- A function that does not change under the two moves is a function on the orbits. -/
def cellLift {C : Sort*} (g : Φ → C) (ha : ∀ x, g (a x) = g x) (hb : ∀ x, g (b x) = g x) :
    Cells a b → C :=
  Quotient.lift g (by
    intro x y hxy
    change x ∈ MulAction.orbit _ y at hxy
    obtain ⟨⟨p, hp⟩, h⟩ := hxy
    rw [← h]
    exact inv_of_closure {a, b} g (by rintro p (rfl | rfl); exacts [ha, hb]) hp y)

@[simp] theorem cellLift_cell {C : Sort*} (g : Φ → C) (ha : ∀ x, g (a x) = g x)
    (hb : ∀ x, g (b x) = g x) (x : Φ) : cellLift g ha hb (cell a b x) = g x := rfl

theorem cell_ind {P : Cells a b → Prop} (h : ∀ x, P (cell a b x)) (q : Cells a b) : P q :=
  Quotient.inductionOn q h

/-- An invariant function that separates the orbits counts them. -/
noncomputable def cellEquiv {C : Type} (g : Φ → C) (ha : ∀ x, g (a x) = g x)
    (hb : ∀ x, g (b x) = g x) (hs : Surjective g)
    (hsep : ∀ x y, g x = g y → cell a b x = cell a b y) : Cells a b ≃ C :=
  Equiv.ofBijective (cellLift g ha hb) (by
    constructor
    · intro p q
      induction p using cell_ind with | _ x => induction q using cell_ind with | _ y => exact hsep x y
    · intro c; obtain ⟨x, hx⟩ := hs c; exact ⟨cell a b x, hx⟩)

@[simp] theorem cellEquiv_cell {C : Type} (g : Φ → C) (ha : ∀ x, g (a x) = g x)
    (hb : ∀ x, g (b x) = g x) (hs : Surjective g)
    (hsep : ∀ x y, g x = g y → cell a b x = cell a b y) (x : Φ) :
    cellEquiv g ha hb hs hsep (cell a b x) = g x := rfl

/-- A set closed under both moves contains the whole orbit of each of its elements. -/
theorem mem_of_cell_eq {S : Set Φ} (ha : ∀ x, a x ∈ S ↔ x ∈ S) (hb : ∀ x, b x ∈ S ↔ x ∈ S)
    {x y : Φ} (h : cell a b x = cell a b y) (hx : x ∈ S) : y ∈ S := by
  have := congrArg (cellLift (a := a) (b := b) (fun x => x ∈ S) (fun x => propext (ha x))
    (fun x => propext (hb x))) h
  simp only [cellLift_cell] at this
  exact this ▸ hx

/-- Connected means: every property that the three moves keep holds everywhere once it holds
somewhere. -/
theorem connected_of_inv {v e f : Equiv.Perm Φ} (x0 : Φ)
    (H : ∀ g : Φ → Prop, (∀ x, g (v x) = g x) → (∀ x, g (e x) = g x) → (∀ x, g (f x) = g x) →
      ∀ x, g x = g x0) : ∀ x y, ∃ p ∈ Subgroup.closure {v, e, f}, p x = y := by
  have key : ∀ s ∈ ({v, e, f} : Set (Equiv.Perm Φ)), ∀ y,
      (∃ p ∈ Subgroup.closure {v, e, f}, p x0 = s y) = ∃ p ∈ Subgroup.closure {v, e, f}, p x0 = y := by
    intro s hs y
    refine propext ⟨?_, ?_⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨s⁻¹ * p, mul_mem (inv_mem (Subgroup.subset_closure hs)) hp, by simp [h]⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨s * p, mul_mem (Subgroup.subset_closure hs) hp, by simp [h]⟩
  have all : ∀ y, ∃ p ∈ Subgroup.closure {v, e, f}, p x0 = y := by
    intro y
    rw [H (fun y => ∃ p ∈ Subgroup.closure {v, e, f}, p x0 = y) (key v (by simp)) (key e (by simp))
      (key f (by simp)) y]
    exact ⟨1, one_mem _, rfl⟩
  intro x y
  obtain ⟨p, hp, h⟩ := all x
  obtain ⟨q, hq, h'⟩ := all y
  exact ⟨q * p⁻¹, mul_mem hq (inv_mem hp), by rw [← h]; simp [h']⟩

end cells

namespace SurfaceMap
variable {Φ : Type} (M : SurfaceMap Φ)

theorem v_inj {x y : Φ} : M.v x = M.v y ↔ x = y := M.v.injective.eq_iff
theorem e_inj {x y : Φ} : M.e x = M.e y ↔ x = y := M.e.injective.eq_iff

theorem inv_const {C : Sort*} (g : Φ → C) (hv : ∀ x, g (M.v x) = g x) (he : ∀ x, g (M.e x) = g x)
    (hf : ∀ x, g (M.f x) = g x) (x y : Φ) : g x = g y := by
  obtain ⟨p, hp, h⟩ := M.connected y x
  rw [← h]
  refine inv_of_closure _ g ?_ hp y
  rintro p (rfl | rfl | rfl)
  exacts [hv, he, hf]

/-- Every face is a triangle: three borders meet at every corner point. -/
def Tri : Prop := ∀ x, M.v (M.e (M.v (M.e (M.v (M.e x))))) = x

theorem card_border [Fintype Φ] : Fintype.card Φ = 4 * Nat.card (Cells M.v M.f) := by
  classical
  have : Fintype (Cells M.v M.f) := Fintype.ofFinite _
  have key : ∀ q : Cells M.v M.f, (Finset.univ.filter fun x => cell M.v M.f x = q).card = 4 := by
    intro q
    induction q using cell_ind with | _ x => ?_
    have : (Finset.univ.filter fun y => cell M.v M.f y = cell M.v M.f x)
        = {x, M.v x, M.f x, M.v (M.f x)} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        refine mem_of_cell_eq (S := {y | y = x ∨ y = M.v x ∨ y = M.f x ∨ y = M.v (M.f x)})
          ?_ ?_ h.symm (Or.inl rfl)
        · have : ∀ y, y ∈ ({y | y = x ∨ y = M.v x ∨ y = M.f x ∨ y = M.v (M.f x)} : Set Φ) →
              M.v y ∈ ({y | y = x ∨ y = M.v x ∨ y = M.f x ∨ y = M.v (M.f x)} : Set Φ) := by
            rintro y (rfl | rfl | rfl | rfl) <;> simp [M.v_sq]
          exact fun y => ⟨fun h => by simpa [M.v_sq] using this _ h, this y⟩
        · have : ∀ y, y ∈ ({y | y = x ∨ y = M.v x ∨ y = M.f x ∨ y = M.v (M.f x)} : Set Φ) →
              M.f y ∈ ({y | y = x ∨ y = M.v x ∨ y = M.f x ∨ y = M.v (M.f x)} : Set Φ) := by
            rintro y (rfl | rfl | rfl | rfl) <;> simp [M.f_sq, ← M.vf_comm]
          exact fun y => ⟨fun h => by simpa [M.f_sq] using this _ h, this y⟩
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    rw [this]
    have h1 : x ≠ M.v x := (M.v_ne x).symm
    have h2 : x ≠ M.f x := (M.f_ne x).symm
    have h3 : x ≠ M.v (M.f x) := (M.vf_ne x).symm
    have h4 : M.v x ≠ M.f x := fun h => M.vf_ne x (by rw [← h, M.v_sq])
    have h5 : M.v x ≠ M.v (M.f x) := fun h => h2 (M.v.injective h)
    have h6 : M.f x ≠ M.v (M.f x) := (M.v_ne _).symm
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_insert_of_notMem (by simp [h4, h5]),
      Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Φ))
    (t := (Finset.univ : Finset (Cells M.v M.f))) (f := cell M.v M.f) (by intro x _; simp)
  rw [Finset.card_univ] at this
  rw [this, Finset.sum_congr rfl (fun q _ => key q)]
  simp [Nat.card_eq_fintype_card, mul_comm]

/-- The six flags at a corner point. -/
def six (x : Φ) : List Φ :=
  [x, M.e x, M.v (M.e x), M.e (M.v (M.e x)), M.v (M.e (M.v (M.e x))),
    M.e (M.v (M.e (M.v (M.e x))))]

theorem six_nodup (x : Φ) : (M.six x).Nodup := by
  have e' : ∀ y, y ≠ M.e y := fun y => (M.e_ne y).symm
  have v' : ∀ y, y ≠ M.v y := fun y => (M.v_ne y).symm
  have c1 : ∀ y, y ≠ M.v (M.e y) := fun y => (M.corner y).1.symm
  have c2 : ∀ y, y ≠ M.v (M.e (M.v (M.e y))) := fun y => (M.corner y).2.symm
  have hve : ∀ y z, M.e y = M.v z → y = M.e (M.v z) := fun y z h => by rw [← h, M.e_sq]
  have hev : ∀ y z, y = M.e z → M.e y = z := fun y z h => by rw [h, M.e_sq]
  have hvv : ∀ y z, y = M.v z → M.v y = z := fun y z h => by rw [h, M.v_sq]
  have a03 : x ≠ M.e (M.v (M.e x)) := fun h => v' _ (hev _ _ h)
  have a05 : x ≠ M.e (M.v (M.e (M.v (M.e x)))) := fun h => e' _ (hvv _ _ (hev _ _ h))
  have a14 : M.e x ≠ M.v (M.e (M.v (M.e x))) := fun h => e' _ (hvv _ _ h)
  have a25 : M.v (M.e x) ≠ M.e (M.v (M.e (M.v (M.e x)))) := fun h => v' _ (hev _ _ h)
  simp only [six, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨e' _, c1 _, a03, c2 _, a05⟩, ⟨v' _, fun h => c1 x (M.e.injective h), a14,
    fun h => c2 x (M.e.injective h)⟩, ⟨e' _, fun h => c1 x (M.e.injective (M.v.injective h)), a25⟩,
    ⟨v' _, fun h => c1 x (M.e.injective (M.v.injective (M.e.injective h)))⟩, e' _⟩

theorem six_cell (x y : Φ) (h : y ∈ M.six x) : cell M.v M.e y = cell M.v M.e x := by
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem card_corner_le [Fintype Φ] : 6 * Nat.card (Cells M.v M.e) ≤ Fintype.card Φ := by
  classical
  have : Fintype (Cells M.v M.e) := Fintype.ofFinite _
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Φ))
    (t := (Finset.univ : Finset (Cells M.v M.e))) (f := cell M.v M.e) (by intro x _; simp)
  rw [Finset.card_univ] at this
  rw [this, Nat.card_eq_fintype_card, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
  refine Finset.card_nsmul_le_sum _ _ _ fun q _ => ?_
  induction q using cell_ind with | _ x => ?_
  calc 6 = (M.six x).toFinset.card := by rw [List.toFinset_card_of_nodup (M.six_nodup x)]; rfl
    _ ≤ _ := Finset.card_le_card fun y hy => by simpa using M.six_cell x y (by simpa using hy)

theorem card_corner [Fintype Φ] (hT : M.Tri) :
    Fintype.card Φ = 6 * Nat.card (Cells M.v M.e) := by
  classical
  have : Fintype (Cells M.v M.e) := Fintype.ofFinite _
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Φ))
    (t := (Finset.univ : Finset (Cells M.v M.e))) (f := cell M.v M.e) (by intro x _; simp)
  rw [Finset.card_univ] at this
  have key : ∀ q : Cells M.v M.e, (Finset.univ.filter fun x => cell M.v M.e x = q).card = 6 := by
    intro q
    induction q using cell_ind with | _ x => ?_
    have : (Finset.univ.filter fun y => cell M.v M.e y = cell M.v M.e x) = (M.six x).toFinset := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · intro h
        have hT' : M.e (M.v (M.e (M.v (M.e x)))) = M.v x := by
          rw [← M.v_inj, M.v_sq]; exact hT x
        have hv : ∀ y ∈ M.six x, M.v y ∈ M.six x := by
          intro y hy
          simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M.v_sq, hT']
        have he : ∀ y ∈ M.six x, M.e y ∈ M.six x := by
          intro y hy
          simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M.e_sq]
        exact mem_of_cell_eq (S := {y | y ∈ M.six x})
          (fun y => ⟨fun h => by simpa [M.v_sq] using hv _ h, hv y⟩)
          (fun y => ⟨fun h => by simpa [M.e_sq] using he _ h, he y⟩) h.symm (by simp [six])
      · exact M.six_cell x y
    rw [this, List.toFinset_card_of_nodup (M.six_nodup x)]; rfl
  rw [this, Finset.sum_congr rfl (fun q _ => key q)]
  simp [Nat.card_eq_fintype_card, mul_comm]

end SurfaceMap
end HeawoodEmpire
