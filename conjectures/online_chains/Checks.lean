import conjectures.online_chains.Statement

/-! Two small facts that would fail if the definitions were wrong. The first says that a colour
depends only on the points shown so far. The second says that the game really is on-line: two
chains are enough for a finished order of width two (Dilworth), but no on-line algorithm manages
with two colours. -/

namespace OnlineChains

theorem colour_eq_of_same_past (A : Algorithm) {n m : ℕ} (P : PartialOrder (Fin n))
    (Q : PartialOrder (Fin m)) (i : ℕ) (hn : i < n) (hm : i < m)
    (h : ∀ a b : ℕ, ∀ (ha : a ≤ i) (hb : b ≤ i),
      P.le ⟨a, by omega⟩ ⟨b, by omega⟩ ↔ Q.le ⟨a, by omega⟩ ⟨b, by omega⟩) :
    colour A P ⟨i, hn⟩ = colour A Q ⟨i, hm⟩ := by
  unfold colour
  congr 1
  funext a b
  exact propext (h a b (Nat.lt_succ_iff.1 a.isLt) (Nat.lt_succ_iff.1 b.isLt))

/-- `0, 1 < 2` and `x < 3`, where `x` is `0` or `1`. -/
def rel (x : Fin 2) (a b : Fin 4) : Prop :=
  a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = x.castLE (by decide) ∧ b = 3)

instance (x : Fin 2) (a b : Fin 4) : Decidable (rel x a b) := by unfold rel; infer_instance

@[reducible] def tail (x : Fin 2) : PartialOrder (Fin 4) where
  le := rel x
  lt a b := rel x a b ∧ ¬ rel x b a
  le_refl a := Or.inl rfl
  le_trans := by revert x; decide
  le_antisymm := by revert x; decide
  lt_iff_le_not_ge _ _ := Iff.rfl

theorem tail_width (x : Fin 2) (s : Finset (Fin 4))
    (hs : IsAntichain (tail x).le (s : Set (Fin 4))) : s.card ≤ 2 := by
  have : ∀ (x : Fin 2) (s : Finset (Fin 4)),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ rel x a b) → s.card ≤ 2 := by decide
  exact this x s fun a ha b hb hab => hs ha hb hab

theorem two_colours_not_enough : ¬ ∃ A : Algorithm, ∀ (n : ℕ) (P : PartialOrder (Fin n)),
    (∀ s : Finset (Fin n), IsAntichain P.le (s : Set (Fin n)) → s.card ≤ 2) →
      (∀ i, colour A P i < 2) ∧ ∀ i j, colour A P i = colour A P j → P.le i j ∨ P.le j i := by
  rintro ⟨A, hA⟩
  obtain ⟨b, p⟩ := hA 4 (tail 0) (tail_width 0)
  obtain ⟨b', p'⟩ := hA 4 (tail 1) (tail_width 1)
  have same : ∀ i : Fin 4, i ≠ 3 → colour A (tail 0) i = colour A (tail 1) i := by
    intro i hi
    unfold colour
    congr 1
    funext a c
    have : ∀ i a c : Fin 4, i ≠ 3 → a ≤ i → c ≤ i → (rel 0 a c ↔ rel 1 a c) := by decide
    exact propext (this i _ _ hi (Nat.lt_succ_iff.1 a.isLt) (Nat.lt_succ_iff.1 c.isLt))
  have e0 := same 0 (by decide)
  have e1 := same 1 (by decide)
  have e2 := same 2 (by decide)
  have n01 : colour A (tail 0) 0 ≠ colour A (tail 0) 1 := fun h => absurd (p 0 1 h) (show ¬ (rel 0 0 1 ∨ rel 0 1 0) by decide)
  have n13 : colour A (tail 0) 1 ≠ colour A (tail 0) 3 := fun h => absurd (p 1 3 h) (show ¬ (rel 0 1 3 ∨ rel 0 3 1) by decide)
  have n23 : colour A (tail 0) 2 ≠ colour A (tail 0) 3 := fun h => absurd (p 2 3 h) (show ¬ (rel 0 2 3 ∨ rel 0 3 2) by decide)
  have m03 : colour A (tail 1) 0 ≠ colour A (tail 1) 3 := fun h => absurd (p' 0 3 h) (show ¬ (rel 1 0 3 ∨ rel 1 3 0) by decide)
  have m23 : colour A (tail 1) 2 ≠ colour A (tail 1) 3 := fun h => absurd (p' 2 3 h) (show ¬ (rel 1 2 3 ∨ rel 1 3 2) by decide)
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have b3 := b 3
  have c3 := b' 3
  omega

end OnlineChains
