import conjectures.round_sorting.Step

/-!
The orders that the adversary keeps: blocks `b` in a row; every block has two sides `sd`, and each side has levels `lv`.
Nothing is said about two things of one level, and nothing about the two sides of one block.
-/

namespace Rounds

open Finset

variable {n : ℕ} {L : Type} [LinearOrder L]

structure Fam (b : Fin n → L) (sd : Fin n → Bool) (lv : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Prop where
  blk : ∀ x y, b x < b y → σ x < σ y
  lev : ∀ x y, b x = b y → sd x = sd y → lv x < lv y → σ x < σ y

/-- The order by block, then phase, then level. -/
lemma fam_of_phase (b : Fin n → L) (sd : Fin n → Bool) (lv ph : Fin n → ℕ)
    (h : ∀ x y, b x = b y → sd x = sd y → lv x < lv y → ph x ≤ ph y) :
    ∃ σ : Equiv.Perm (Fin n), Fam b sd lv σ ∧ ∀ x y, σ x < σ y ↔ b x < b y ∨ b x = b y ∧ (ph x < ph y ∨
      ph x = ph y ∧ (lv x < lv y ∨ lv x = lv y ∧ x < y)) := by
  obtain ⟨σ, hσ⟩ := perm_of_key (fun x => (toLex (b x, toLex (ph x, toLex (lv x, x))) : L ×ₗ ℕ ×ₗ ℕ ×ₗ Fin n))
    (fun x y hxy => by
      have := congrArg (fun p => (ofLex (ofLex (ofLex p).2).2).2) hxy
      simpa using this)
  have key : ∀ x y, σ x < σ y ↔ b x < b y ∨ b x = b y ∧ (ph x < ph y ∨
      ph x = ph y ∧ (lv x < lv y ∨ lv x = lv y ∧ x < y)) := fun x y => by
    rw [hσ]; simp only [Prod.Lex.toLex_lt_toLex]
  refine ⟨σ, ⟨fun x y hxy => (key x y).mpr (Or.inl hxy), fun x y h1 h2 h3 => (key x y).mpr (Or.inr ⟨h1, ?_⟩)⟩, key⟩
  rcases (h x y h1 h2 h3).lt_or_eq with h4 | h4
  · exact Or.inl h4
  · exact Or.inr ⟨h4, Or.inl h3⟩

lemma fam_nonempty (b : Fin n → L) (sd : Fin n → Bool) (lv : Fin n → ℕ) : ∃ σ, Fam b sd lv σ := by
  obtain ⟨σ, h, _⟩ := fam_of_phase b sd lv (fun _ => 0) fun _ _ _ _ _ => le_rfl
  exact ⟨σ, h⟩

/-- Two things from the two sides of a block can be neighbours, either one first. -/
lemma two_orders (b : Fin n → L) (sd : Fin n → Bool) (lv : Fin n → ℕ) {x y : Fin n} (hxy : b x = b y)
    (hx : sd x = false) (hy : sd y = true) : ∃ σ τ, Fam b sd lv σ ∧ Fam b sd lv τ ∧ σ ≠ τ ∧
      ∀ z w, ¬ (z = x ∧ w = y) → ¬ (z = y ∧ w = x) → (σ z < σ w ↔ τ z < τ w) := by
  classical
  have hne : x ≠ y := fun h => by rw [h, hy] at hx; exact absurd hx (by simp)
  set ph : Fin n → ℕ := fun z => if z = x then 1 else if z = y then 2 else
    if sd z = false then (if lv z ≤ lv x then 0 else 3) else (if lv z ≤ lv y then 0 else 3) with hph
  obtain ⟨σ, hσ, key⟩ := fam_of_phase b sd lv ph (fun z w _ h2 h3 => by
    by_cases a1 : z = x
    · subst a1
      have b1 : w ≠ z := fun h => by subst h; exact lt_irrefl _ h3
      have b2 : w ≠ y := fun h => by subst h; rw [hx, hy] at h2; exact absurd h2 (by simp)
      have b3 : ¬ lv w ≤ lv z := not_le.mpr h3
      simp [hph, b1, b2, ← h2, hx, b3]
    by_cases a2 : z = y
    · subst a2
      have b1 : w ≠ z := fun h => by subst h; exact lt_irrefl _ h3
      have b2 : w ≠ x := fun h => by subst h; rw [hx, hy] at h2; exact absurd h2 (by simp)
      have b3 : ¬ lv w ≤ lv z := not_le.mpr h3
      simp [hph, b1, b2, a1, ← h2, hy, b3]
    by_cases a3 : w = x
    · subst a3
      simp [hph, a1, a2, h2, hx, h3.le]
    by_cases a4 : w = y
    · subst a4
      simp [hph, a1, a2, a3, h2, hy, h3.le]
    simp only [hph, a1, a2, a3, a4, ite_false, h2]
    split_ifs <;> omega)
  have h12 : σ x < σ y := (key x y).mpr (Or.inr ⟨hxy, Or.inl (by simp [hph, hne.symm])⟩)
  -- nothing stands between the two
  have hbet : ∀ z, z ≠ x → z ≠ y → (σ z < σ x ↔ σ z < σ y) := by
    intro z hz1 hz2
    refine ⟨fun h => h.trans h12, fun h => ?_⟩
    rw [key] at h ⊢
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl (hxy ▸ h)
    · refine Or.inr ⟨h.trans hxy.symm, Or.inl ?_⟩
      have e1 : ph x = 1 := by simp [hph]
      have e2 : ph y = 2 := by simp [hph, hne.symm]
      have e3 : ph z = 0 ∨ ph z = 3 := by
        simp only [hph, hz1, hz2, ite_false]; split_ifs <;> simp
      omega
  have hbet' : ∀ z, z ≠ x → z ≠ y → (σ x < σ z ↔ σ y < σ z) := by
    intro z hz1 hz2
    have h1 := hbet z hz1 hz2
    have h2 : σ z ≠ σ x := fun h => hz1 (σ.injective h)
    have h3 : σ z ≠ σ y := fun h => hz2 (σ.injective h)
    rw [← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, le_iff_lt_or_eq]
    simp only [h2, h3, or_false]; exact h1
  have hsame : ∀ z w, ¬ (z = x ∧ w = y) → ¬ (z = y ∧ w = x) →
      (σ z < σ w ↔ (Equiv.swap x y).trans σ z < (Equiv.swap x y).trans σ w) := by
    intro z w h1 h2
    simp only [Equiv.trans_apply]
    by_cases a1 : z = x
    · subst a1
      have a2 : w ≠ y := fun h => h1 ⟨rfl, h⟩
      by_cases a3 : w = z
      · subst a3; simp
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne a3 a2]; exact hbet' w a3 a2
    by_cases a2 : z = y
    · subst a2
      have a3 : w ≠ x := fun h => h2 ⟨rfl, h⟩
      by_cases a4 : w = z
      · subst a4; simp
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne a3 a4]; exact (hbet' w a3 a4).symm
    rw [Equiv.swap_apply_of_ne_of_ne a1 a2]
    by_cases a3 : w = x
    · subst a3; rw [Equiv.swap_apply_left]; exact hbet z a1 a2
    by_cases a4 : w = y
    · subst a4; rw [Equiv.swap_apply_right]; exact (hbet z a1 a2).symm
    rw [Equiv.swap_apply_of_ne_of_ne a3 a4]
  refine ⟨σ, (Equiv.swap x y).trans σ, hσ, ⟨fun z w h => ?_, fun z w h1 h2 h3 => ?_⟩, fun h => ?_, hsame⟩
  · refine (hsame z w ?_ ?_).mp (hσ.blk z w h)
    · rintro ⟨rfl, rfl⟩; exact absurd hxy h.ne
    · rintro ⟨rfl, rfl⟩; exact absurd hxy h.ne'
  · refine (hsame z w ?_ ?_).mp (hσ.lev z w h1 h2 h3)
    · rintro ⟨rfl, rfl⟩; rw [hx, hy] at h2; exact absurd h2 (by simp)
    · rintro ⟨rfl, rfl⟩; rw [hx, hy] at h2; exact absurd h2 (by simp)
  · have := congrArg (fun τ : Equiv.Perm (Fin n) => τ x) h
    simp only [Equiv.trans_apply, Equiv.swap_apply_left] at this
    exact h12.ne this

/-- If the first rounds tell the same for all orders of the family, the last one asks every pair from the two sides of a block. -/
lemma must_ask {k : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ)
    (h2 : ∀ σ τ, (∀ i, SameAnswers (Q i σ) σ τ) → σ = τ) {b : Fin n → L} {sd : Fin n → Bool} {lv : Fin n → ℕ}
    (hall : ∀ j, j < Fin.last k → ∀ σ τ, Fam b sd lv σ → Fam b sd lv τ → SameAnswers (Q j σ) σ τ) :
    ∃ σ, ∀ x y, b x = b y → sd x = false → sd y = true → (Q (Fin.last k) σ).Adj x y := by
  obtain ⟨σ0, h0⟩ := fam_nonempty b sd lv
  refine ⟨σ0, fun x y hxy hx hy => ?_⟩
  by_contra hadj
  obtain ⟨σ, τ, hσ, hτ, hne, hsame⟩ := two_orders b sd lv hxy hx hy
  refine hne (h2 σ τ fun i => ?_)
  rcases (Fin.le_last i).lt_or_eq with h | rfl
  · exact hall i h σ τ hσ hτ
  · rw [← h1 _ σ0 σ fun j hj => hall j hj σ0 σ h0 hσ]
    intro z w hzw
    refine hsame z w ?_ ?_
    · rintro ⟨rfl, rfl⟩; exact hadj hzw
    · rintro ⟨rfl, rfl⟩; exact hadj hzw.symm

end Rounds
