import conjectures.boyer_moore_automaton.Statement

/-! The source's own example: "consider the pattern `a b a c b a b a` [...]; exactly 41 distinguishable
states can arise" (p. 346). With the definitions of `Statement.lean` it has 41 states too. -/

namespace BoyerMoore

/-- The pattern `a b a c b a b a`. -/
def kmp : Fin 8 → Fin 3 := ![0, 1, 0, 2, 1, 0, 1, 0]

/-- A set of places, written as a number in binary. -/
def ofMask (n : ℕ) : Finset (Fin 8) := Finset.univ.filter fun i => n.testBit i

/-- The 41 states, each one after a state from which it is reached in one step. -/
def masks : List ℕ := [0, 128, 64, 8, 192, 1, 136, 2, 224, 56, 129, 200, 130, 16, 240, 7, 184, 193, 232, 194, 144, 18, 248, 135, 225, 226, 208, 146, 252, 199, 241, 242, 210, 254, 231, 57, 249, 250, 247, 185, 253]

/-- `Fits`, for finite sets. -/
def FitsF (K : Finset (Fin 8)) (i : Fin 8) (x : Fin 3) (s : ℕ) : Prop :=
  ∀ a ∈ insert i K, ∀ j : Fin 8, (j : ℕ) + s = a → kmp j = Function.update kmp i x a

instance (K i x s) : Decidable (FitsF K i x s) := by unfold FitsF; infer_instance

/-- `moved`, for finite sets. -/
def movedF (K : Finset (Fin 8)) (s : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter fun j => ∃ i ∈ K, (j : ℕ) + s = i

theorem coe_movedF (K : Finset (Fin 8)) (s : ℕ) : (movedF K s : Set (Fin 8)) = moved K s := by
  ext j; simp [movedF, moved]

/-- One step, for finite sets. -/
def StepF (K L : Finset (Fin 8)) : Prop :=
  ∃ i : Fin 8, i ∉ K ∧ (∀ j, j ∉ K → j ≤ i) ∧
    ((insert i K ≠ Finset.univ ∧ L = insert i K) ∨
      ∃ x : Fin 3, (x = kmp i → insert i K = Finset.univ) ∧ ∃ s : Fin 9, 1 ≤ (s : ℕ) ∧ FitsF K i x s ∧
        (∀ s' : Fin 9, 1 ≤ (s' : ℕ) → FitsF K i x s' → s ≤ s') ∧ L = movedF (insert i K) s)

instance (K L) : Decidable (StepF K L) := by unfold StepF; infer_instance

theorem step_iff (K : Finset (Fin 8)) (X : Set (Fin 8)) :
    Step kmp K X ↔ ∃ L : Finset (Fin 8), StepF K L ∧ X = L := by
  have hg : ∀ i, IsGreatest (K : Set (Fin 8))ᶜ i ↔ i ∉ K ∧ ∀ j, j ∉ K → j ≤ i := by
    intro i; simp [IsGreatest, upperBounds]
  have hu : ∀ i, insert i (K : Set (Fin 8)) = Set.univ ↔ insert i K = Finset.univ := by
    intro i; rw [← Finset.coe_insert, ← Finset.coe_univ, Finset.coe_inj]
  have hf : ∀ i x s, Fits kmp (Function.update kmp i x) (insert i (K : Set (Fin 8))) s ↔
      FitsF K i x s := by
    intro i x s; simp only [Fits, FitsF, ← Finset.coe_insert, Finset.mem_coe]
  constructor
  · rintro (⟨i, h1, h2⟩ | ⟨i, x, s, h1, h2, h3⟩)
    · exact ⟨insert i K, ⟨i, ((hg i).1 h1).1, ((hg i).1 h1).2, Or.inl ⟨fun h => h2 ((hu i).2 h), rfl⟩⟩,
        by simp⟩
    · have hs : s ≤ 8 := h3.2 ⟨by norm_num, fun a _ j hj => by omega⟩
      refine ⟨movedF (insert i K) s, ⟨i, ((hg i).1 h1).1, ((hg i).1 h1).2, Or.inr ⟨x,
        fun h => (hu i).1 (h2 h), ⟨s, by omega⟩, h3.1.1, (hf i x s).1 h3.1.2, fun s' h4 h5 => ?_, rfl⟩⟩, ?_⟩
      · exact h3.2 ⟨h4, (hf i x s').2 h5⟩
      · rw [coe_movedF, Finset.coe_insert]
  · rintro ⟨L, ⟨i, h1, h2, ⟨h3, rfl⟩ | ⟨x, h3, s, h4, h5, h6, rfl⟩⟩, rfl⟩
    · rw [Finset.coe_insert]
      exact Step.hit _ i ((hg i).2 ⟨h1, h2⟩) fun h => h3 ((hu i).1 h)
    · rw [coe_movedF, Finset.coe_insert]
      refine Step.move _ i x s ((hg i).2 ⟨h1, h2⟩) (fun h => (hu i).2 (h3 h))
        ⟨⟨h4, (hf i x s).2 h5⟩, fun s' h7 => ?_⟩
      by_contra hlt
      have := h6 ⟨s', by omega⟩ h7.1 ((hf i x s').1 h7.2)
      rw [Fin.le_def] at this
      simp only at this; omega

/-- The states, as a finite set. -/
def R : Finset (Finset (Fin 8)) := (masks.map ofMask).toFinset

theorem card_R : R.card = 41 := by decide +kernel

theorem reached : ∀ n : Fin 41, (n : ℕ) = 0 ∧ ofMask (masks.getD n 0) = ∅ ∨
    ∃ n' : Fin 41, n' < n ∧ StepF (ofMask (masks.getD n' 0)) (ofMask (masks.getD n 0)) := by
  decide +kernel

/-- No step leaves the list. -/
theorem closed : ∀ K ∈ R, ∀ i : Fin 8, i ∉ K → (∀ j, j ∉ K → j ≤ i) →
    (insert i K ≠ Finset.univ → insert i K ∈ R) ∧
      ∀ x : Fin 3, (x = kmp i → insert i K = Finset.univ) → ∀ s : Fin 9, 1 ≤ (s : ℕ) → FitsF K i x s →
        (∀ s' : Fin 9, 1 ≤ (s' : ℕ) → FitsF K i x s' → s ≤ s') → movedF (insert i K) s ∈ R := by
  decide +kernel

theorem states_kmp : States kmp = (fun K : Finset (Fin 8) => (K : Set (Fin 8))) '' R := by
  ext X
  constructor
  · intro h
    induction h with
    | refl => exact ⟨∅, by decide +kernel, by simp⟩
    | tail _ h ih =>
      obtain ⟨K, hK, rfl⟩ := ih
      obtain ⟨L, ⟨i, h1, h2, ⟨h3, rfl⟩ | ⟨x, h3, s, h4, h5, h6, rfl⟩⟩, rfl⟩ := (step_iff K _).1 h
      · exact ⟨_, (closed K hK i h1 h2).1 h3, rfl⟩
      · exact ⟨_, (closed K hK i h1 h2).2 x h3 s h4 h5 h6, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    have key : ∀ n : ℕ, ∀ hn : n < 41, ((ofMask (masks.getD n 0) : Finset (Fin 8)) : Set (Fin 8)) ∈
        States kmp := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rcases reached ⟨n, hn⟩ with ⟨-, h⟩ | ⟨n', h, h'⟩
        · simp only at h; rw [h, Finset.coe_empty]; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.tail (ih n' h n'.2) ((step_iff _ _).2 ⟨_, h', rfl⟩)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hK))
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    have := key n hn
    rwa [List.getD_eq_getElem _ _ hn] at this

/-- The example of the source has exactly 41 states. -/
theorem kmp_example : (States kmp).ncard = 41 := by
  rw [states_kmp, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, card_R]

end BoyerMoore
