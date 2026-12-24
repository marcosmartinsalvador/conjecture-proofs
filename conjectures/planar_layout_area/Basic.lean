import conjectures.planar_layout_area.Statement

/-! Lattice paths inside a set of lattice points. -/

namespace PlanarLayout

/-- `p` and `q` are joined by a lattice path inside `S`. -/
def Joined (S : Set (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  p ∈ S ∧ Relation.ReflTransGen (fun a b => GridStep a b ∧ b ∈ S) p q

theorem GridStep.symm {p q : ℤ × ℤ} (h : GridStep p q) : GridStep q p := by
  unfold GridStep at *; omega

namespace Joined

variable {S T : Set (ℤ × ℤ)} {p q r : ℤ × ℤ}

theorem refl (h : p ∈ S) : Joined S p p := ⟨h, .refl⟩

theorem left_mem (h : Joined S p q) : p ∈ S := h.1

theorem right_mem (h : Joined S p q) : q ∈ S := by
  rcases Relation.ReflTransGen.cases_tail h.2 with rfl | ⟨c, _, _, h⟩
  · exact h.1
  · exact h

theorem trans (h : Joined S p q) (h' : Joined S q r) : Joined S p r := ⟨h.1, h.2.trans h'.2⟩

theorem step (h : Joined S p q) (hs : GridStep q r) (hr : r ∈ S) : Joined S p r := ⟨h.1, h.2.tail ⟨hs, hr⟩⟩

theorem symm (h : Joined S p q) : Joined S q p := by
  obtain ⟨h0, h⟩ := h
  induction h with
  | refl => exact refl h0
  | @tail b c hb hbc ih =>
    have hb' : b ∈ S := right_mem ⟨h0, hb⟩
    exact ((refl hbc.2).step hbc.1.symm hb').trans ih

theorem mono (hST : S ⊆ T) (h : Joined S p q) : Joined T p q :=
  by
  obtain ⟨h0, h⟩ := h
  refine ⟨hST h0, ?_⟩
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hST hbc.2⟩

/-- A horizontal run. -/
theorem row {x x' y : ℤ} (h : ∀ z, min x x' ≤ z → z ≤ max x x' → (z, y) ∈ S) : Joined S (x, y) (x', y) := by
  wlog hx : x ≤ x' generalizing x x'
  · exact (this (fun z h1 h2 => h z (by rwa [min_comm]) (by rwa [max_comm])) (by omega)).symm
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x' = x + n := ⟨(x' - x).toNat, by omega⟩
  have key : ∀ m : ℕ, m ≤ n → Joined S (x, y) (x + m, y) := by
    intro m
    induction m with
    | zero => intro _; simpa using refl (h x (by omega) (by omega))
    | succ m ih =>
      intro hm
      refine (ih (by omega)).step ?_ (h _ (by push_cast; omega) (by push_cast; omega))
      right; exact ⟨rfl, Or.inl (by push_cast; ring)⟩
  exact key n le_rfl

/-- A vertical run. -/
theorem col {x y y' : ℤ} (h : ∀ z, min y y' ≤ z → z ≤ max y y' → (x, z) ∈ S) : Joined S (x, y) (x, y') := by
  wlog hx : y ≤ y' generalizing y y'
  · exact (this (fun z h1 h2 => h z (by rwa [min_comm]) (by rwa [max_comm])) (by omega)).symm
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y' = y + n := ⟨(y' - y).toNat, by omega⟩
  have key : ∀ m : ℕ, m ≤ n → Joined S (x, y) (x, y + m) := by
    intro m
    induction m with
    | zero => intro _; simpa using refl (h y (by omega) (by omega))
    | succ m ih =>
      intro hm
      refine (ih (by omega)).step ?_ (h _ (by push_cast; omega) (by push_cast; omega))
      left; exact ⟨rfl, Or.inl (by push_cast; ring)⟩
  exact key n le_rfl

end Joined

end PlanarLayout
