import conjectures.hales_jewett_pairing.Proof

/-! Small facts that would fail if a definition in the statement were wrong, and the game itself. -/

namespace HJ

open Finset

/-- The number of winning lines is `((n + 2) ^ d - n ^ d) / 2`, the classical count. -/
theorem card_winningLines {n d : ℕ} (hn : 2 ≤ n) :
    2 * (winningLines n d).card + n ^ d = (n + 2) ^ d := by
  have h1 := card_words_le (n := n) (d := d) hn
  have h2 : 2 * (winningLines n d).card ≤ (words n d).card := by
    rw [winningLines_eq]
    refine mul_card_image_le_card _ 2 ?_
    intro L hL
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hL
    have hne := flip_ne (mem_words.1 hw)
    rw [← card_pair hne]
    refine card_le_card ?_
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.2 ⟨by rw [mem_words, act_flip]; exact mem_words.1 hw, line_flip w⟩
    · exact mem_filter.2 ⟨hw, rfl⟩
  have h3 := card_words (n := n) (d := d)
  omega

/-- Ordinary tic-tac-toe has eight winning lines. -/
example : (winningLines 3 2).card = 8 := by
  have := card_winningLines (n := 3) (d := 2) (by norm_num); norm_num at this; omega

/-- The cube of side 4 has 76 winning lines. -/
example : (winningLines 4 3).card = 76 := by
  have := card_winningLines (n := 4) (d := 3) (by norm_num); norm_num at this; omega

/-- The condition in the form of Golomb and Hales. -/
theorem pairingDraw_iff {n d : ℕ} (hn : 2 ≤ n) : PairingDraw n d ↔ (n + 2) ^ d ≤ 2 * n ^ d := by
  have := card_winningLines (n := n) (d := d) hn
  rw [result n d]; omega

/-- The smallest boards: side 5 in the plane, side 8 in space, and not less. -/
example : PairingDraw 5 2 ∧ ¬ PairingDraw 4 2 ∧ PairingDraw 8 3 ∧ ¬ PairingDraw 7 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pairingDraw_iff (by norm_num)] <;> norm_num

/-! ### The game
The first player's moves are a list, the latest one first. A strategy of the second player looks at the
latest move, the earlier moves and its own earlier answers, and gives the next answer. -/

/-- The answers of the strategy `σ` to the moves `xs`. -/
def answers {C : Type} (σ : C → List C → List C → C) : List C → List C
  | [] => []
  | x :: xs => σ x xs (answers σ xs) :: answers σ xs

/-- The first player only takes free cells. -/
def Legal {C : Type} (σ : C → List C → List C → C) : List C → Prop
  | [] => True
  | x :: xs => Legal σ xs ∧ x ∉ xs ∧ x ∉ answers σ xs

/-- The second player has a strategy that takes a free cell whenever there is one, and against which
the first player never fills a winning line. -/
def SecondPlayerHolds (n d : ℕ) : Prop :=
  ∃ σ : Cell n d → List (Cell n d) → List (Cell n d) → Cell n d,
    (∀ xs, Legal σ xs → ∀ L ∈ winningLines n d, ¬ ∀ c ∈ L, c ∈ xs) ∧
    (∀ x xs ys, (∃ c, c ≠ x ∧ c ∉ xs ∧ c ∉ ys) → σ x xs ys ≠ x ∧ σ x xs ys ∉ xs ∧ σ x xs ys ∉ ys)

theorem holds_of_pairing {n d : ℕ} (h : PairingDraw n d) : SecondPlayerHolds n d := by
  classical
  obtain ⟨pair, h1, h2⟩ := h
  -- `partner x y`: the cells `x` and `y` form a pair
  let partner : Cell n d → Cell n d → Prop := fun x y =>
    x ≠ y ∧ ∃ L ∈ winningLines n d, x ∈ pair L ∧ y ∈ pair L
  have hsymm : ∀ {x y}, partner x y → partner y x := fun ⟨a, L, b, c, e⟩ => ⟨a.symm, L, b, e, c⟩
  have huniq : ∀ {x y z}, partner x y → partner x z → y = z := by
    rintro x y z ⟨a, L, hL, b, c⟩ ⟨a', L', hL', b', c'⟩
    have hLL : L = L' := by
      by_contra hne
      exact (disjoint_left.1 (h2 hL hL' hne)) b b'
    subst hLL
    obtain ⟨u, v, _, huv⟩ := card_eq_two.1 (h1 L hL).2
    rw [huv] at b c c'
    simp only [mem_insert, mem_singleton] at b c c'
    rcases b with rfl | rfl <;> rcases c with rfl | rfl <;> rcases c' with rfl | rfl <;> simp_all
  let σ : Cell n d → List (Cell n d) → List (Cell n d) → Cell n d := fun x xs ys =>
    if h : ∃ y, partner x y ∧ y ∉ xs ∧ y ∉ ys then h.choose
    else if h : ∃ y, y ≠ x ∧ y ∉ xs ∧ y ∉ ys then h.choose
    else x
  have hσ : ∀ x xs ys y, partner x y → y ∉ xs → y ∉ ys → σ x xs ys = y := by
    intro x xs ys y h3 h4 h5
    have h : ∃ y, partner x y ∧ y ∉ xs ∧ y ∉ ys := ⟨y, h3, h4, h5⟩
    simp only [σ, h, dite_true]
    exact huniq h.choose_spec.1 h3
  -- a pair is never split in favour of the first player
  have hinv : ∀ xs, Legal σ xs → ∀ a ∈ xs, ∀ b, partner a b → b ∉ xs ∧ b ∈ answers σ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rintro ⟨hl, hx, hx'⟩ a ha b hab
      have ih := ih hl
      rcases List.mem_cons.1 ha with rfl | ha
      · have hb : b ∉ xs := fun hb => hx' (ih b hb a (hsymm hab)).2
        refine ⟨?_, ?_⟩
        · rw [List.mem_cons, not_or]; exact ⟨fun e => hab.1 e.symm, hb⟩
        · by_cases hb' : b ∈ answers σ xs
          · exact List.mem_cons_of_mem _ hb'
          · simp only [answers, hσ a xs _ b hab hb hb', List.mem_cons, true_or]
      · obtain ⟨h3, h4⟩ := ih a ha b hab
        refine ⟨?_, List.mem_cons_of_mem _ h4⟩
        rw [List.mem_cons, not_or]
        exact ⟨fun e => hx' (e ▸ h4), h3⟩
  refine ⟨σ, ?_, ?_⟩
  · intro xs hl L hL hall
    obtain ⟨hsub, hcard⟩ := h1 L hL
    obtain ⟨u, v, huv, hp⟩ := card_eq_two.1 hcard
    have hu : u ∈ pair L := by rw [hp]; simp
    have hv : v ∈ pair L := by rw [hp]; simp
    exact (hinv xs hl u (hall u (hsub hu)) v ⟨huv, L, hL, hu, hv⟩).1 (hall v (hsub hv))
  · intro x xs ys hex
    by_cases h : ∃ y, partner x y ∧ y ∉ xs ∧ y ∉ ys
    · simp only [σ, h, dite_true]
      exact ⟨h.choose_spec.1.1.symm, h.choose_spec.2⟩
    · simp only [σ, h, hex, dite_true, dite_false]
      exact hex.choose_spec

/-- **The conjecture as first stated.** If the board has at least twice as many cells as winning lines,
the second player can always avoid losing. -/
theorem second_player_holds {n d : ℕ} (h : 2 * (winningLines n d).card ≤ n ^ d) :
    SecondPlayerHolds n d :=
  holds_of_pairing ((result n d).2 h)

/-- The definition of the game is not empty: on the line of side 1 the first player wins at once. -/
example : ¬ SecondPlayerHolds 1 1 := by
  rintro ⟨σ, h, _⟩
  refine h [fun _ => 0] ⟨trivial, by simp, by simp [answers]⟩ {fun _ => 0} ?_ ?_
  · rw [winningLines_eq]
    refine mem_image.2 ⟨fun _ => .inr true, mem_words.2 ⟨0, mem_act.2 ⟨true, rfl⟩⟩, ?_⟩
    ext p; simp only [line, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _; exact ⟨0, Subsingleton.elim _ _⟩
  · intro c _; simp only [List.mem_singleton]; exact Subsingleton.elim _ _

end HJ
