import conjectures.heawood_empire.Basic

/-! One more cross-cap: draw a twisted border from a country to itself inside one of its corners. -/

namespace HeawoodEmpire
open Function

section loop
variable {Φ : Type} (M : SurfaceMap Φ) (a : Φ)

open Classical in
/-- The new turning move. -/
noncomputable def loopE : Φ ⊕ Fin 4 → Φ ⊕ Fin 4
  | .inl x => if x = a then .inr 0 else if x = M.e a then .inr 3 else .inl (M.e x)
  | .inr 0 => .inl a
  | .inr 1 => .inr 2
  | .inr 2 => .inr 1
  | .inr 3 => .inl (M.e a)

def loopV : Φ ⊕ Fin 4 → Φ ⊕ Fin 4
  | .inl x => .inl (M.v x)
  | .inr 0 => .inr 2
  | .inr 1 => .inr 3
  | .inr 2 => .inr 0
  | .inr 3 => .inr 1

def loopF : Φ ⊕ Fin 4 → Φ ⊕ Fin 4
  | .inl x => .inl (M.f x)
  | .inr 0 => .inr 1
  | .inr 1 => .inr 0
  | .inr 2 => .inr 3
  | .inr 3 => .inr 2

theorem loopE_sq (x) : loopE M a (loopE M a x) = x := by
  have h := M.e_ne a
  rcases x with x | i
  · by_cases h1 : x = a
    · simp [loopE, h1]
    · by_cases h2 : x = M.e a
      · simp [loopE, h2, h]
      · have h3 : M.e x ≠ a := fun h => h2 (by rw [← h, M.e_sq])
        have h4 : M.e x ≠ M.e a := fun h => h1 (M.e.injective h)
        simp [loopE, h1, h2, h3, h4, M.e_sq]
  · fin_cases i <;> simp [loopE, h]

theorem loopV_sq (x) : loopV M (loopV M x) = x := by
  rcases x with x | i
  · simp [loopV, M.v_sq]
  · fin_cases i <;> rfl

theorem loopF_sq (x) : loopF M (loopF M x) = x := by
  rcases x with x | i
  · simp [loopF, M.f_sq]
  · fin_cases i <;> rfl

theorem loopE_inl {x : Φ} (h1 : x ≠ a) (h2 : x ≠ M.e a) : loopE M a (.inl x) = .inl (M.e x) := by
  simp [loopE, h1, h2]
theorem loopE_a : loopE M a (.inl a) = .inr 0 := by simp [loopE]
theorem loopE_ea : loopE M a (.inl (M.e a)) = .inr 3 := by simp [loopE, M.e_ne a]

/-- Invariance of a function under the new turning move. -/
theorem loop_inv {C : Sort*} (g : Φ ⊕ Fin 4 → C) (h0 : g (.inr 0) = g (.inl a))
    (h1 : g (.inr 1) = g (.inr 2)) (h3 : g (.inr 3) = g (.inl (M.e a)))
    (h : ∀ x, g (.inl (M.e x)) = g (.inl x)) (x) : g (loopE M a x) = g x := by
  rcases x with x | i
  · by_cases h1 : x = a
    · subst h1; rw [loopE_a, h0]
    · by_cases h2 : x = M.e a
      · subst h2; rw [loopE_ea, h3]
      · rw [loopE_inl M a h1 h2, h]
  · fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h1
    · exact h3.symm

/-- The map with one more cross-cap. -/
noncomputable def loopMap : SurfaceMap (Φ ⊕ Fin 4) where
  nonempty := ⟨.inl a⟩
  v := (show Involutive (loopV M) from loopV_sq M).toPerm
  e := (show Involutive (loopE M a) from loopE_sq M a).toPerm
  f := (show Involutive (loopF M) from loopF_sq M).toPerm
  v_sq := loopV_sq M
  e_sq := loopE_sq M a
  f_sq := loopF_sq M
  v_ne := by
    rintro (x | i)
    · simpa [loopV] using M.v_ne x
    · fin_cases i <;> simp [loopV]
  e_ne := by
    rintro (x | i)
    · by_cases h1 : x = a
      · simp [loopE, h1]
      · by_cases h2 : x = M.e a
        · simp [loopE, h2, M.e_ne a]
        · simpa [loopE, h1, h2] using M.e_ne x
    · fin_cases i <;> simp [loopE]
  f_ne := by
    rintro (x | i)
    · simpa [loopF] using M.f_ne x
    · fin_cases i <;> simp [loopF]
  vf_comm := by
    rintro (x | i)
    · simp [loopF, loopV, M.vf_comm]
    · fin_cases i <;> rfl
  vf_ne := by
    rintro (x | i)
    · simpa [loopF, loopV] using M.vf_ne x
    · fin_cases i <;> simp [loopF, loopV]
  corner := by
    have hc := M.corner
    rintro (x | i)
    · simp only [Involutive.coe_toPerm]
      by_cases h1 : x = a
      · subst h1; simp [loopV, loopE]
      · by_cases h2 : x = M.e a
        · subst h2; simp [loopV, loopE, M.e_ne a]
        · rw [loopE_inl M a h1 h2]
          refine ⟨by simpa [loopV] using (hc x).1, ?_⟩
          simp only [loopV]
          by_cases h3 : M.v (M.e x) = a
          · simp [h3, loopE_a]
          · by_cases h4 : M.v (M.e x) = M.e a
            · simp [h4, loopE_ea]
            · rw [loopE_inl M a h3 h4]; simpa [loopV] using (hc x).2
    · fin_cases i
      · refine ⟨by simp [loopE, loopV], ?_⟩
        simp only [Involutive.coe_toPerm]
        change loopV M (loopE M a (loopV M (.inl a))) ≠ _
        simp only [loopV]
        by_cases h1 : M.v a = a
        · exact absurd h1 (M.v_ne a)
        · by_cases h2 : M.v a = M.e a
          · simp [h2, loopE_ea]
          · rw [loopE_inl M a h1 h2]; simp
      · simp [loopE, loopV]
      · simp [loopE, loopV]
      · refine ⟨by simp [loopE, loopV], ?_⟩
        simp only [Involutive.coe_toPerm]
        change loopV M (loopE M a (loopV M (.inl (M.e a)))) ≠ _
        simp only [loopV]
        by_cases h1 : M.v (M.e a) = a
        · exact absurd h1 (hc a).1
        · by_cases h2 : M.v (M.e a) = M.e a
          · exact absurd h2 (M.v_ne _)
          · rw [loopE_inl M a h1 h2]; simp
  connected := by
    refine connected_of_inv (.inl a) ?_
    intro g hv he hf
    have r0 : g (.inr 0) = g (.inl a) := (he (.inr 0)).symm
    have r2 : g (.inr 2) = g (.inr 0) := hv (.inr 0)
    have r1 : g (.inr 1) = g (.inr 0) := hf (.inr 0)
    have r3 : g (.inr 3) = g (.inr 2) := hf (.inr 2)
    have r4 : g (.inl (M.e a)) = g (.inl a) := (he (.inr 3)).trans (r3.trans (r2.trans r0))
    have hi : ∀ x, g (.inl x) = g (.inl a) := fun x =>
      M.inv_const (fun x => g (.inl x)) (fun x => hv (.inl x)) (fun x => by
        by_cases h1 : x = a
        · rw [h1, r4]
        · by_cases h2 : x = M.e a
          · rw [h2, M.e_sq, r4]
          · rw [← he (.inl x)]; exact congrArg g (loopE_inl M a h1 h2).symm) (fun x => hf (.inl x)) x a
    rintro (x | i)
    · exact hi x
    · fin_cases i
      · exact r0
      · exact r1.trans r0
      · exact r2.trans r0
      · exact r3.trans (r2.trans r0)

@[simp] theorem loopMap_v (x) : (loopMap M a).v x = loopV M x := rfl
@[simp] theorem loopMap_e (x) : (loopMap M a).e x = loopE M a x := rfl
@[simp] theorem loopMap_f (x) : (loopMap M a).f x = loopF M x := rfl

theorem loop_oneSided : ¬ (loopMap M a).TwoSided := by
  rintro ⟨c, hc⟩
  have h1 := (hc (.inr 0)).1
  have h2 := (hc (.inr 0)).2.2
  have h3 := (hc (.inr 1)).2.1
  simp only [loopMap_v, loopMap_e, loopMap_f, loopV, loopE, loopF] at h1 h2 h3
  revert h1 h2 h3
  cases c (.inr 0) <;> cases c (.inr 1) <;> cases c (.inr 2) <;> simp

/-- The country of a flag of the new map, in the old map. -/
def back : Φ ⊕ Fin 4 → Φ
  | .inl x => x
  | .inr _ => a

theorem loop_back {b : Equiv.Perm Φ} (x) :
    cell M.e b (back a (loopE M a x)) = cell M.e b (back a x) :=
  loop_inv M a (fun x => cell M.e b (back a x)) rfl rfl (by simp [back]) (by simp [back]) x

theorem loop_back' {b : Equiv.Perm Φ} (x) :
    cell b M.e (back a (loopE M a x)) = cell b M.e (back a x) :=
  loop_inv M a (fun x => cell b M.e (back a x)) rfl rfl (by simp [back]) (by simp [back]) x

/-- The countries stay the same. -/
noncomputable def loopCountry : (loopMap M a).Country ≃ M.Country :=
  cellEquiv (fun x => M.country (back a x)) (loop_back M a)
    (by rintro (x | i)
        · exact cell_right (a := M.e) (b := M.f) x
        · fin_cases i <;> rfl)
    (fun c => by induction c using cell_ind with | _ x => exact ⟨.inl x, rfl⟩)
    (by
      have r : ∀ i, (loopMap M a).country (.inr i) = (loopMap M a).country (.inl a) := by
        have c0 : (loopMap M a).country (.inr 0) = (loopMap M a).country (.inl a) :=
          (cell_left (a := (loopMap M a).e) (b := (loopMap M a).f) (.inr 0)).symm
        have c1 : (loopMap M a).country (.inr 1) = (loopMap M a).country (.inr 0) :=
          cell_right (a := (loopMap M a).e) (b := (loopMap M a).f) (.inr 0)
        have c2 : (loopMap M a).country (.inr 2) = (loopMap M a).country (.inr 1) :=
          cell_left (a := (loopMap M a).e) (b := (loopMap M a).f) (.inr 1)
        have c3 : (loopMap M a).country (.inr 3) = (loopMap M a).country (.inr 2) :=
          cell_right (a := (loopMap M a).e) (b := (loopMap M a).f) (.inr 2)
        intro i; fin_cases i
        exacts [c0, c1.trans c0, c2.trans (c1.trans c0), c3.trans (c2.trans (c1.trans c0))]
      have k : ∀ x, (loopMap M a).country x = (loopMap M a).country (.inl (back a x)) := by
        rintro (x | i)
        exacts [rfl, r i]
      have hl : ∀ x y, M.country x = M.country y →
          (loopMap M a).country (.inl x) = (loopMap M a).country (.inl y) := by
        intro x y h
        have := congrArg (cellLift (a := M.e) (b := M.f)
          (fun x => (loopMap M a).country (.inl x)) (fun x => ?_) (fun x => ?_)) h
        · exact this
        · have ea : (loopMap M a).country (.inl (M.e a)) = (loopMap M a).country (.inl a) :=
            (cell_left (a := (loopMap M a).e) (b := (loopMap M a).f) (.inr 3)).trans (r 3)
          by_cases h1 : x = a
          · rw [h1, ea]
          · by_cases h2 : x = M.e a
            · rw [h2, M.e_sq, ea]
            · have := cell_left (a := (loopMap M a).e) (b := (loopMap M a).f) (.inl x)
              rwa [loopMap_e, loopE_inl M a h1 h2] at this
        · exact cell_right (a := (loopMap M a).e) (b := (loopMap M a).f) (.inl x)
      intro x y h
      change (loopMap M a).country x = (loopMap M a).country y
      rw [k x, k y]; exact hl _ _ h)

/-- The corner points stay the same. -/
noncomputable def loopCorner : Cells (loopMap M a).v (loopMap M a).e ≃ Cells M.v M.e :=
  cellEquiv (fun x => cell M.v M.e (back a x))
    (by rintro (x | i)
        · exact cell_left (a := M.v) (b := M.e) x
        · fin_cases i <;> rfl) (loop_back' M a)
    (fun c => by induction c using cell_ind with | _ x => exact ⟨.inl x, rfl⟩)
    (by
      let P := fun x => cell (loopMap M a).v (loopMap M a).e x
      have sv : ∀ x, P (loopV M x) = P x := fun x => cell_left (a := (loopMap M a).v) _
      have se : ∀ x, P (loopE M a x) = P x := fun x => cell_right (b := (loopMap M a).e) _
      have r : ∀ i, P (.inr i) = P (.inl a) := by
        have c0 : P (.inr 0) = P (.inl a) := (se (.inr 0)).symm
        have c2 : P (.inr 2) = P (.inr 0) := sv (.inr 0)
        have c1 : P (.inr 1) = P (.inr 2) := se (.inr 2)
        have c3 : P (.inr 3) = P (.inr 1) := sv (.inr 1)
        intro i; fin_cases i
        exacts [c0, c1.trans (c2.trans c0), c2.trans c0, c3.trans (c1.trans (c2.trans c0))]
      have k : ∀ x, P x = P (.inl (back a x)) := by
        rintro (x | i)
        exacts [rfl, r i]
      have hl : ∀ x y, cell M.v M.e x = cell M.v M.e y → P (.inl x) = P (.inl y) := by
        intro x y h
        have := congrArg (cellLift (a := M.v) (b := M.e) (fun x => P (.inl x))
          (fun x => sv (.inl x)) (fun x => ?_)) h
        · exact this
        · have ea : P (.inl (M.e a)) = P (.inl a) := (se (.inr 3)).trans (r 3)
          by_cases h1 : x = a
          · rw [h1, ea]
          · by_cases h2 : x = M.e a
            · rw [h2, M.e_sq, ea]
            · have := se (.inl x)
              rwa [loopE_inl M a h1 h2] at this
      intro x y h
      change P x = P y
      rw [k x, k y]; exact hl _ _ h)

end loop

/-- One cross-cap more, with the same empires and all their common borders. -/
theorem Possible.crosscap {two : Bool} {χ : ℤ} {m n : ℕ} (h : Possible two χ m n) :
    Possible false (χ - 1) m n := by
  classical
  obtain ⟨Φ, hΦ, M, hχ, -, emp, h1, h2⟩ := h
  obtain ⟨a⟩ := M.nonempty
  · refine ⟨Φ ⊕ Fin 4, inferInstance, loopMap M a, ?_, by simp [loop_oneSided],
      fun c => emp (loopCountry M a c), fun i => ?_, fun i j hij => ?_⟩
    · have e1 := M.card_border
      have e2 := (loopMap M a).card_border
      simp only [Fintype.card_sum, Fintype.card_fin] at e2
      have e3 := Nat.card_congr (loopCountry M a)
      have e4 := Nat.card_congr (loopCorner M a)
      simp only [SurfaceMap.euler] at hχ ⊢
      rw [e3, e4]; omega
    · refine le_trans (le_of_eq (Nat.card_congr ?_)) (h1 i)
      exact (loopCountry M a).subtypeEquiv fun c => Iff.rfl
    · obtain ⟨x, hx, hy⟩ := h2 i j hij
      exact ⟨.inl x, hx, hy⟩
end HeawoodEmpire
