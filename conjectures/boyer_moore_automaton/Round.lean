import conjectures.boyer_moore_automaton.Run

/-! One round turns one memory into the next. -/

namespace BoyerMoore
open Relation

variable {k T : ℕ} {o : Prop} {x : ℤ → Prop}

/-- The state only depends on the places of the window. -/
theorem win_shift {L L' : Txt} {e : ℤ}
    (h : ∀ r, e - (T + 8) < r → r ≤ e → ((∃ y, L y r) ↔ ∃ y, L' y (r - e))) :
    win T L e = win T L' 0 := by
  ext i
  simp only [win, Set.mem_ofPred_eq]
  rw [h _ (by omega) (by omega)]
  constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, ?_⟩ <;> convert hy using 1 <;> ring

/-- The places read as `false` in a round of the first type. -/
def S1 (k : ℕ) (x : ℤ → Prop) (e : ℤ) : Prop := ∃ i : ℤ, 0 ≤ i ∧ i ≤ k ∧ ¬ x i ∧ e = 3 + 8 * i

/-- The places read as `false` in a round of the second type. -/
def S2 (k : ℕ) (x : ℤ → Prop) (e : ℤ) : Prop :=
  e = 5 ∨ (∃ j : ℤ, 0 ≤ j ∧ j < k ∧ ¬ x (j + 1) ∧ e = 12 + 8 * j) ∨ e = 12 + 8 * k

theorem ok_one (hT : 16 * k + 17 ≤ T) {e : ℤ} (h0 : 0 < e) (h1 : e ≤ T + 7) :
    Ok k T (fill (one k T o x) (S1 k x) 0 (e - 1)) e ↔ S1 k x e := by
  constructor
  · intro h
    have b0 := h true 0 (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩)))) (by omega)
    have b1 := h true (-1) (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩)))
    have b2 := h true (-2) (Or.inl (Or.inr ⟨rfl, rfl⟩))
    simp only [B, true_iff] at b0 b1 b2
    have key : e = 4 ∨ ∃ i : ℤ, 0 ≤ i ∧ i ≤ k ∧ e = 3 + 8 * i := by
      by_cases h4 : e = 4
      · exact Or.inl h4
      · refine Or.inr ⟨(e - 3) / 8, ?_, ?_, ?_⟩ <;> omega
    rcases key with rfl | ⟨i, hi, hik, rfl⟩
    · exfalso
      by_cases hx : x 0
      · have := h false (3 - T) (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨rfl, Or.inr ⟨0, by omega, by omega, hx, by ring⟩⟩)))) (by omega)
        simp only [Bool.false_eq_true, false_iff, B] at this; omega
      · have := h false 3 (Or.inr ⟨rfl, by omega, by omega, 0, le_rfl, by omega, hx, by ring⟩)
          (by omega)
        simp only [Bool.false_eq_true, false_iff, B] at this; omega
    · refine ⟨i, hi, hik, fun hx => ?_, rfl⟩
      have := h false (3 + 8 * i - T) (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨rfl, Or.inr ⟨i, by omega, by omega, hx, rfl⟩⟩)))) (by omega)
      simp only [Bool.false_eq_true, false_iff, B] at this; omega
  · rintro ⟨i, hi, hik, hx, rfl⟩ y r hy hr
    rcases hy with (((⟨rfl, ⟨-, rfl⟩ | ⟨j, hj, hjk, hxj, rfl⟩⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
      ⟨rfl, h2, h3, i', hi', hik', -, rfl⟩
    · simp only [Bool.false_eq_true, false_iff, B]; omega
    · have hij : i ≠ j := fun hij => hx (hij ▸ hxj)
      simp only [Bool.false_eq_true, false_iff, B]; omega
    · simp only [true_iff, B]; omega
    · simp only [true_iff, B]; omega
    · simp only [true_iff, B]; omega
    · simp only [Bool.false_eq_true, false_iff, B]; omega

theorem ok_two (hT : 16 * k + 17 ≤ T) {e : ℤ} (h0 : 0 < e) (h1 : e ≤ T + 8) :
    Ok k T (fill (two k T o x) (S2 k x) 0 (e - 1)) e ↔ S2 k x e := by
  constructor
  · intro h
    by_cases h8 : e = T + 8
    · exfalso
      subst h8
      have := h false 5 (Or.inr ⟨rfl, by omega, by omega, Or.inl rfl⟩) (by omega)
      simp only [Bool.false_eq_true, false_iff, B] at this; omega
    have b0 := h true 0 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))))) (by omega)
    have b1 := h true (-1) (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))))
    have b2 := h false (-2) (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩)))
    have b3 := h false (-3) (Or.inl (Or.inr ⟨rfl, rfl⟩))
    simp only [B, true_iff, Bool.false_eq_true, false_iff] at b0 b1 b2 b3
    have key : e = 5 ∨ (∃ j : ℤ, 0 ≤ j ∧ j < k ∧ e = 12 + 8 * j) ∨ e = 12 + 8 * k := by
      by_cases h5 : e = 5
      · exact Or.inl h5
      · by_cases h6 : e = 12 + 8 * k
        · exact Or.inr (Or.inr h6)
        · refine Or.inr (Or.inl ⟨(e - 12) / 8, ?_, ?_, ?_⟩) <;> omega
    rcases key with rfl | ⟨j, hj, hjk, rfl⟩ | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨j, hj, hjk, fun hx => ?_, rfl⟩)
      have := h false (3 + 8 * (j + 1) - T) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨rfl, Or.inr ⟨j + 1, by omega, by omega, hx, rfl⟩⟩))))) (by omega)
      simp only [Bool.false_eq_true, false_iff, B] at this; omega
    · exact Or.inr (Or.inr rfl)
  · intro hS y r hy hr
    rcases hy with ((((⟨rfl, ⟨-, rfl⟩ | ⟨j, hj, hjk, hxj, rfl⟩⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩) | ⟨rfl, h2, h3, h4⟩
    · rcases hS with rfl | ⟨i, hi, hik, -, rfl⟩ | rfl <;>
        simp only [Bool.false_eq_true, false_iff, B] <;> omega
    · rcases hS with rfl | ⟨i, hi, hik, hx, rfl⟩ | rfl
      · simp only [Bool.false_eq_true, false_iff, B]; omega
      · have hij : i + 1 ≠ j := fun hij => hx (hij ▸ hxj)
        simp only [Bool.false_eq_true, false_iff, B]; omega
      · simp only [Bool.false_eq_true, false_iff, B]; omega
    · rcases hS with rfl | ⟨i, hi, hik, -, rfl⟩ | rfl <;> simp only [true_iff, B] <;> omega
    · rcases hS with rfl | ⟨i, hi, hik, -, rfl⟩ | rfl <;> simp only [true_iff, B] <;> omega
    · rcases hS with rfl | ⟨i, hi, hik, -, rfl⟩ | rfl <;>
        simp only [Bool.false_eq_true, false_iff, B] <;> omega
    · rcases hS with rfl | ⟨i, hi, hik, -, rfl⟩ | rfl <;>
        simp only [Bool.false_eq_true, false_iff, B] <;> omega
    · rcases hS with rfl | ⟨i, hi, hik, -, rfl⟩ | rfl <;>
        rcases h4 with rfl | ⟨i', hi', hik', -, rfl⟩ | rfl <;>
        simp only [Bool.false_eq_true, false_iff, B] <;> omega

theorem round_one (hT : 16 * k + 17 ≤ T) (h : Hit k T (old k T o x) 0) :
    Hit k T (old k T False fun j => j < k ∧ ¬ x (j + 1)) 0 := by
  have h1 := run (next_one hT h) (S := S1 k x) (T + 7) fun e h0 h1 => ok_one hT h0 (by push_cast at h1; omega)
  have h2 := h1.2 (T + 8) (by push_cast; omega) ?_ (fun e' _ _ => by push_cast at *; omega)
  · unfold Hit at h2 ⊢
    convert h2 using 1
    refine (win_shift fun r hr hr' => ?_).symm
    constructor
    · rintro ⟨y, (((hy | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, h2, h3, i, hi, hik, hx, rfl⟩⟩
      · have := old_le hT hy; omega
      · omega
      · omega
      · omega
      · exact ⟨false, rfl, Or.inr ⟨i - 1, by omega, by omega,
          ⟨by omega, by rwa [sub_add_cancel]⟩, by ring⟩⟩
    · rintro ⟨y, rfl, ⟨h, -⟩ | ⟨j, hj, hjk, ⟨hjk', hx⟩, h⟩⟩
      · exact h.elim
      · exact ⟨false, Or.inr ⟨rfl, by omega, by push_cast; omega, j + 1, by omega, by omega, hx, by omega⟩⟩
  · rintro y r ((((hy | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨rfl, h2, h3, i, hi, hik, hx, rfl⟩) hr
    · have := old_le hT hy; omega
    · omega
    · omega
    · omega
    · simp only [Bool.false_eq_true, false_iff, B]; omega

theorem round_two (hT : 16 * k + 17 ≤ T) (h : Hit k T (old k T o x) 0) :
    Hit k T (old k T True fun j => 0 ≤ j ∧ (j = k ∨ ¬ x (j + 1))) 0 := by
  have h1 := run (next_two hT h) (S := S2 k x) (T + 8) fun e h0 h1 => ok_two hT h0 (by push_cast at h1; omega)
  have h2 := h1.2 (T + 9) (by push_cast; omega) ?_ (fun e' _ _ => by push_cast at *; omega)
  · unfold Hit at h2 ⊢
    convert h2 using 1
    refine (win_shift fun r hr hr' => ?_).symm
    constructor
    · rintro ⟨y, ((((hy | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩) |
        ⟨-, h2, h3, rfl | ⟨i, hi, hik, hx, rfl⟩ | rfl⟩⟩
      · have := old_le hT hy; omega
      · omega
      · omega
      · omega
      · omega
      · exact ⟨false, rfl, Or.inl ⟨trivial, by ring⟩⟩
      · exact ⟨false, rfl, Or.inr ⟨i, by omega, by omega, ⟨hi, Or.inr hx⟩, by ring⟩⟩
      · exact ⟨false, rfl, Or.inr ⟨k, by omega, le_rfl, ⟨by omega, Or.inl rfl⟩, by ring⟩⟩
    · rintro ⟨y, rfl, ⟨-, h⟩ | ⟨j, hj, hjk, ⟨hj0, hx⟩, h⟩⟩
      · exact ⟨false, Or.inr ⟨rfl, by omega, by push_cast; omega, Or.inl (by omega)⟩⟩
      · refine ⟨false, Or.inr ⟨rfl, by omega, by push_cast; omega, Or.inr ?_⟩⟩
        by_cases hk : j = k
        · exact Or.inr (by omega)
        · exact Or.inl ⟨j, hj0, by omega, hx.resolve_left hk, by omega⟩
  · rintro y r (((((hy | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩) |
      ⟨rfl, h2, h3, rfl | ⟨i, hi, hik, hx, rfl⟩ | rfl⟩) hr
    · have := old_le hT hy; omega
    · omega
    · omega
    · omega
    · omega
    all_goals simp only [Bool.false_eq_true, false_iff, B]; omega

/-- Every word of `k + 1` bits is remembered by some state. -/
theorem all_words (hT : 16 * k + 17 ≤ T) (n : ℕ) (z : ℤ → Prop) :
    ∃ o x, Hit k T (old k T o x) 0 ∧ ∀ j : ℤ, 0 ≤ j → k + 1 - n ≤ j → j ≤ k → (x j ↔ z j) := by
  induction n generalizing z with
  | zero =>
    refine ⟨False, fun _ => False, ?_, fun j h0 h1 h2 => by push_cast at h1; omega⟩
    have : win T (old k T False fun _ => False) 0 = ∅ := by
      ext i; simp [win, old]
    unfold Hit
    rw [this]
    exact ReflTransGen.refl
  | succ n ih =>
    obtain ⟨o, x, h, hx⟩ := ih fun i => ¬ z (i - 1)
    by_cases hz : z k
    · refine ⟨_, _, round_two hT h, fun j h0 h1 h2 => ?_⟩
      by_cases hj : j = k
      · subst hj; simp [hz]
      · have := hx (j + 1) (by omega) (by push_cast at h1; omega) (by omega)
        simp [this, h0, hj]
    · refine ⟨_, _, round_one hT h, fun j h0 h1 h2 => ?_⟩
      by_cases hj : j = k
      · subst hj; simp [hz]
      · have := hx (j + 1) (by omega) (by push_cast at h1; omega) (by omega)
        have hjk : j < k := by omega
        simp [this, hjk]

/-- There are at least `2 ^ (k + 1)` states. -/
theorem many (hT : 16 * k + 17 ≤ T) : 2 ^ (k + 1) ≤ (States (pat k T)).ncard := by
  choose o x h hx using fun z : Fin (k + 1) → Bool =>
    all_words hT (k + 1) fun j => ∃ i : Fin (k + 1), (i : ℤ) = j ∧ z i = true
  have hz : ∀ z (i : Fin (k + 1)), x z i ↔ z i = true := by
    intro z i
    rw [hx z i (by omega) (by push_cast; omega) (by omega)]
    constructor
    · rintro ⟨i', h1, h2⟩
      have : i' = i := by ext; exact_mod_cast h1
      exact this ▸ h2
    · exact fun h => ⟨i, rfl, h⟩
  let f : (Fin (k + 1) → Bool) → Set (Fin (T + 8)) := fun z => win T (old k T (o z) (x z)) 0
  have hf : Function.Injective f := by
    intro z z' hzz
    funext i
    rw [Bool.eq_iff_iff, ← hz, ← hz]
    have key : ∀ z, x z i ↔ (⟨(10 + 8 * (i : ℤ)).toNat, by omega⟩ : Fin (T + 8)) ∈ f z := by
      intro z
      simp only [f, win, old, Set.mem_ofPred_eq]
      constructor
      · exact fun h => ⟨false, rfl, Or.inr ⟨i, by omega, by omega, h, by omega⟩⟩
      · rintro ⟨y, -, ⟨-, h⟩ | ⟨j, -, -, h, hj⟩⟩
        · omega
        · have : j = i := by omega
          exact this ▸ h
    rw [key, key, hzz]
  calc 2 ^ (k + 1) = Nat.card (Fin (k + 1) → Bool) := by simp
    _ = (Set.range f).ncard := by rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]
    _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨z, rfl⟩; exact h z) (Set.toFinite _)

end BoyerMoore
