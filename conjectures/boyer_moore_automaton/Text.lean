import conjectures.boyer_moore_automaton.Statement

/-! The pattern, and the search told in places of the text instead of places of the window. -/

namespace BoyerMoore
open Relation

/-- The distances from the right end at which the pattern has the letter `true`. -/
def B (k T d : ℤ) : Prop :=
  d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ (11 ≤ d ∧ d < 11 + 8 * k ∧ (d - 11) % 8 ≤ 2) ∨
    d = 12 + 8 * k ∨ d = 13 + 8 * k ∨ d = T ∨ d = T + 1 ∨ d = T + 3

instance (k T d : ℤ) : Decidable (B k T d) := by unfold B; infer_instance

/-- The pattern of length `T + 8`. -/
def pat (k T : ℕ) : Fin (T + 8) → Bool := fun i => decide (B k T (T + 7 - i))

/-- What is known about the text: `L y r` means that the letter at the place `r` is known to be `y`. -/
abbrev Txt := Bool → ℤ → Prop

/-- The known places of the window that ends at `e`. -/
def win (T : ℕ) (L : Txt) (e : ℤ) : Set (Fin (T + 8)) := {i | ∃ y, L y (e - (T + 7) + i)}

/-- The pattern, ending at `e`, agrees with all that is known. -/
def Ok (k T : ℕ) (L : Txt) (e : ℤ) : Prop :=
  ∀ y r, L y r → e - (T + 8) < r → (y = true ↔ B k T (e - r))

/-- One more letter. -/
def add (L : Txt) (j : ℤ) (x : Bool) : Txt := fun y r => L y r ∨ (y = x ∧ r = j)

variable {k T : ℕ} {L : Txt} {e j : ℤ} {x : Bool}

theorem win_add (hj : j ≤ e) (hj0 : e - (T + 8) < j) :
    win T (add L j x) e = insert ⟨(j - e + (T + 7)).toNat, by omega⟩ (win T L e) := by
  ext i
  simp only [win, add, Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
  constructor
  · rintro ⟨y, h | ⟨rfl, h⟩⟩
    · exact Or.inr ⟨y, h⟩
    · left; omega
  · rintro (h | ⟨y, h⟩)
    · exact ⟨x, Or.inr ⟨rfl, by omega⟩⟩
    · exact ⟨y, Or.inl h⟩

theorem greatest (hj : j ≤ e) (hj0 : e - (T + 8) < j) (hn : ∀ y, ¬ L y j)
    (hr : ∀ r, j < r → r ≤ e → ∃ y, L y r) :
    IsGreatest (win T L e)ᶜ ⟨(j - e + (T + 7)).toNat, by omega⟩ := by
  constructor
  · rintro ⟨y, h⟩
    refine hn y ?_
    convert h using 1
    simp only; omega
  · intro i hi
    by_contra hlt
    rw [Fin.le_def, not_le] at hlt
    simp only at hlt
    exact hi (hr _ (by omega) (by omega))

theorem step_hit (hj : j ≤ e) (hj0 : e - (T + 8) < j) (hn : ∀ y, ¬ L y j)
    (hr : ∀ r, j < r → r ≤ e → ∃ y, L y r) {q : ℤ} (hq : q < j) (hq0 : e - (T + 8) < q)
    (hqn : ∀ y, ¬ L y q) : Step (pat k T) (win T L e) (win T (add L j x) e) := by
  have h := greatest (T := T) hj hj0 hn hr
  rw [win_add hj hj0]
  refine Step.hit _ _ h fun hu => ?_
  have : (⟨(q - e + (T + 7)).toNat, by omega⟩ : Fin (T + 8)) ∈
      insert (⟨(j - e + (T + 7)).toNat, by omega⟩ : Fin (T + 8)) (win T L e) := by rw [hu]; trivial
  rcases this with h1 | ⟨y, h1⟩
  · simp only [Fin.ext_iff] at h1; omega
  · refine hqn y ?_
    convert h1 using 1
    simp only; omega

theorem fits_iff (hl : ∀ y r, L y r → r ≤ e) (hok : Ok k T L e) (hj : j ≤ e)
    (hj0 : e - (T + 8) < j) (hn : ∀ y, ¬ L y j) (s : ℕ) :
    Fits (pat k T) (Function.update (pat k T) ⟨(j - e + (T + 7)).toNat, by omega⟩ x)
      (insert ⟨(j - e + (T + 7)).toNat, by omega⟩ (win T L e)) s ↔ Ok k T (add L j x) (e + s) := by
  constructor
  · intro h y r hy hr
    have hre : r ≤ e := by
      rcases hy with hy | ⟨-, rfl⟩
      exacts [hl y r hy, hj]
    have h1 := h ⟨(r - e + (T + 7)).toNat, by omega⟩ ?_
      ⟨(r - e + (T + 7) - s).toNat, by omega⟩ (by simp only; omega)
    · have h2 : (T + 7 : ℤ) - ((r - e + (T + 7) - s).toNat : ℕ) = e + s - r := by omega
      rcases hy with hy | ⟨rfl, rfl⟩
      · have hrj : r ≠ j := fun hrj => hn y (hrj ▸ hy)
        rw [Function.update_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)] at h1
        have h3 := hok y r hy (by omega)
        have h4 : (T + 7 : ℤ) - ((r - e + (T + 7)).toNat : ℕ) = e - r := by omega
        simp only [pat, h2, h4, decide_eq_decide] at h1
        rw [h3, h1]
      · rw [Function.update_self] at h1
        simp only [pat, h2] at h1
        rw [← h1]; simp
    · rcases hy with hy | ⟨rfl, rfl⟩
      · exact Or.inr ⟨y, by convert hy using 1; simp only; omega⟩
      · exact Or.inl rfl
  · rintro h i hi i' hs
    have h2 : (e + s : ℤ) - (e - (T + 7) + i) = T + 7 - i' := by omega
    rcases hi with rfl | ⟨y, hy⟩
    · have h1 := h x j (Or.inr ⟨rfl, rfl⟩) (by simp only at hs; omega)
      have h3 : (e + s : ℤ) - j = T + 7 - i' := by simp only at hs; omega
      rw [Function.update_self]
      simp only [pat]
      rw [h3] at h1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, h1]
    · have hij : i ≠ ⟨(j - e + (T + 7)).toNat, by omega⟩ := by
        intro hij
        have hij' := Fin.ext_iff.1 hij
        refine hn y ?_
        convert hy using 1
        simp only at hij'; omega
      rw [Function.update_of_ne hij]
      have h1 := h y _ (Or.inl hy) (by omega)
      have h3 := hok y _ hy (by omega)
      have h4 : (e : ℤ) - (e - (T + 7) + i) = T + 7 - i := by omega
      simp only [pat]
      rw [h2] at h1; rw [h4] at h3
      rw [decide_eq_decide, ← h1, ← h3]

theorem step_move (hl : ∀ y r, L y r → r ≤ e) (hok : Ok k T L e) (hj : j ≤ e)
    (hj0 : e - (T + 8) < j) (hn : ∀ y, ¬ L y j) (hr : ∀ r, j < r → r ≤ e → ∃ y, L y r)
    (hx : ¬ (x = true ↔ B k T (e - j))) {e' : ℤ} (he : e < e') (hok' : Ok k T (add L j x) e')
    (hmin : ∀ e'', e < e'' → e'' < e' → ¬ Ok k T (add L j x) e'') :
    Step (pat k T) (win T L e) (win T (add L j x) e') := by
  have h := greatest (T := T) hj hj0 hn hr
  have hw : win T (add L j x) e' = moved (insert ⟨(j - e + (T + 7)).toNat, by omega⟩ (win T L e))
      (e' - e).toNat := by
    rw [← win_add (x := x) hj hj0]
    ext i
    simp only [win, moved, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      have : e' - (T + 7) + i ≤ e := by
        rcases hy with hy | ⟨-, hy⟩
        exacts [hl _ _ hy, hy ▸ hj]
      refine ⟨⟨(i + (e' - e)).toNat, by omega⟩, ⟨y, ?_⟩, by simp only; omega⟩
      convert hy using 1
      simp only; omega
    · rintro ⟨i', ⟨y, hy⟩, hs⟩
      refine ⟨y, ?_⟩
      convert hy using 1
      omega
  rw [hw]
  refine Step.move _ _ x _ h (fun hxp => (hx ?_).elim) ⟨⟨by omega, ?_⟩, ?_⟩
  · have : (T + 7 : ℤ) - ((j - e + (T + 7)).toNat : ℕ) = e - j := by omega
    rw [hxp]; simp only [pat, this, decide_eq_true_iff]
  · rw [fits_iff hl hok hj hj0 hn]
    convert hok' using 1; omega
  · rintro s ⟨hs, hf⟩
    rw [fits_iff hl hok hj hj0 hn] at hf
    by_contra hlt
    exact hmin (e + s) (by omega) (by omega) hf

end BoyerMoore
