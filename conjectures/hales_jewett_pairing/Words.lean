import conjectures.hales_jewett_pairing.Statement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Words: a line with a direction. Every winning line comes from exactly two words. -/

namespace HJ

open Finset

abbrev Cell (n d : ℕ) := Fin d → Fin n
/-- A word: each coordinate is a constant, or runs up (`true`), or runs down (`false`). -/
abbrev Word (n d : ℕ) := Fin d → Fin n ⊕ Bool

variable {n d : ℕ}

/-- The value of a letter at time `v`. -/
def ev (v : Fin n) : Fin n ⊕ Bool → Fin n
  | .inl c => c
  | .inr true => v
  | .inr false => Fin.rev v

/-- The cell of the word `w` at time `v`. -/
def pt (w : Word n d) (v : Fin n) : Cell n d := fun i => ev v (w i)

/-- The coordinates that run. -/
def act (w : Word n d) : Finset (Fin d) := univ.filter fun i => (w i).isRight = true

/-- The words with at least one running coordinate. -/
def words (n d : ℕ) : Finset (Word n d) := univ.filter fun w => (act w).Nonempty

def line (w : Word n d) : Finset (Cell n d) := univ.image (pt w)

def flipL : Fin n ⊕ Bool → Fin n ⊕ Bool
  | .inl c => .inl c
  | .inr b => .inr (!b)

def flip (w : Word n d) : Word n d := fun i => flipL (w i)

@[simp] lemma mem_act {w : Word n d} {i : Fin d} : i ∈ act w ↔ ∃ b, w i = .inr b := by
  simp [act, Sum.isRight_iff]

lemma mem_words {w : Word n d} : w ∈ words n d ↔ (act w).Nonempty := by simp [words]

lemma ev_flipL (v : Fin n) (x : Fin n ⊕ Bool) : ev v (flipL x) = ev (Fin.rev v) x := by
  rcases x with c | b
  · rfl
  · cases b <;> simp [ev, flipL]

lemma pt_flip (w : Word n d) (v : Fin n) : pt (flip w) v = pt w (Fin.rev v) := by
  funext i; exact ev_flipL v (w i)

lemma line_flip (w : Word n d) : line (flip w) = line w := by
  ext p
  simp only [line, mem_image, mem_univ, true_and, pt_flip]
  constructor
  · rintro ⟨v, h⟩; exact ⟨_, h⟩
  · rintro ⟨v, h⟩; exact ⟨Fin.rev v, by simpa using h⟩

lemma act_flip (w : Word n d) : act (flip w) = act w := by
  ext i
  simp only [mem_act, flip]
  rcases w i with c | b
  · simp [flipL]
  · simp [flipL]

lemma flip_ne {w : Word n d} (h : (act w).Nonempty) : flip w ≠ w := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨b, hb⟩ := mem_act.1 hi
  intro e
  have := congrFun e i
  simp [flip, hb, flipL] at this

lemma isWinningLine_iff {L : Finset (Cell n d)} :
    IsWinningLine L ↔ ∃ w ∈ words n d, line w = L := by
  constructor
  · rintro ⟨f, hf, ⟨i₀, hi₀⟩, rfl⟩
    classical
    let w : Word n d := fun i =>
      if ∀ t, f t i = t then .inr true else if ∀ t, f t i = Fin.rev t then .inr false
      else if h : ∃ c, ∀ t, f t i = c then .inl h.choose else .inr true
    have hw : ∀ t, pt w t = f t := by
      intro t; funext i
      simp only [pt, w]
      split_ifs with h1 h2 h3
      · simp [ev, h1]
      · simp [ev, h2]
      · simp only [ev]; exact (h3.choose_spec t).symm
      · exact absurd (hf i) (by simp only [not_or]; exact ⟨h3, h1, h2⟩)
    refine ⟨w, mem_words.2 ⟨i₀, mem_act.2 ?_⟩, ?_⟩
    · simp only [w]
      split_ifs with h1 h2 h3
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact absurd hi₀ (by simp only [not_or]; exact ⟨h1, h2⟩)
      · exact ⟨_, rfl⟩
    · unfold line; congr 1; funext t; exact hw t
  · rintro ⟨w, hw, rfl⟩
    refine ⟨pt w, ?_, ?_, rfl⟩
    · intro i
      rcases h : w i with c | b
      · left; exact ⟨c, fun t => by simp [pt, h, ev]⟩
      · right; cases b
        · right; intro t; simp [pt, h, ev]
        · left; intro t; simp [pt, h, ev]
    · obtain ⟨i, hi⟩ := mem_words.1 hw
      obtain ⟨b, hb⟩ := mem_act.1 hi
      refine ⟨i, ?_⟩
      cases b
      · right; intro t; simp [pt, hb, ev]
      · left; intro t; simp [pt, hb, ev]

lemma winningLines_eq : winningLines n d = (words n d).image line := by
  ext L
  simp only [winningLines, mem_filter, mem_univ, true_and, mem_image]
  exact isWinningLine_iff

/-- A letter is determined by its values. -/
lemma ev_inj (hn : 2 ≤ n) {x y : Fin n ⊕ Bool} (h : ∀ t, ev t x = ev t y) : x = y := by
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨n - 1, by omega⟩
  rcases x with c | b <;> rcases y with c' | b'
  · simpa [ev] using h0
  · cases b' <;> simp only [ev, Fin.ext_iff, Fin.val_rev] at h0 h1 <;> omega
  · cases b <;> simp only [ev, Fin.ext_iff, Fin.val_rev] at h0 h1 <;> omega
  · cases b <;> cases b' <;> simp only [ev, Fin.ext_iff, Fin.val_rev] at h0 h1 ⊢ <;> omega

/-- Two words with the same line are equal or opposite. -/
lemma eq_or_eq_flip (hn : 2 ≤ n) {w w' : Word n d} (hw' : (act w').Nonempty)
    (h : line w' = line w) : w' = w ∨ w' = flip w := by
  obtain ⟨i, hi⟩ := hw'
  obtain ⟨b', hb'⟩ := mem_act.1 hi
  have hex : ∀ t, ∃ s, pt w s = pt w' t := by
    intro t
    have : pt w' t ∈ line w := h ▸ mem_image_of_mem _ (mem_univ t)
    simpa [line] using this
  -- coordinate `i` runs in `w` too
  have hact : ∃ b, w i = .inr b := by
    rcases hc : w i with c | b
    · exfalso
      obtain ⟨s0, h0⟩ := hex ⟨0, by omega⟩
      obtain ⟨s1, h1⟩ := hex ⟨n - 1, by omega⟩
      have e0 := congrFun h0 i
      have e1 := congrFun h1 i
      simp only [pt, hc, hb'] at e0 e1
      cases b' <;> simp only [ev, Fin.ext_iff, Fin.val_rev] at e0 e1 <;> omega
    · exact ⟨b, rfl⟩
  obtain ⟨b, hb⟩ := hact
  by_cases hbb : b = b'
  · left
    subst hbb
    funext j
    refine ev_inj hn fun t => ?_
    obtain ⟨s, hs⟩ := hex t
    have e := congrFun hs i
    have : s = t := by
      simp only [pt, hb, hb'] at e
      cases b
      · simpa [ev] using e
      · simpa [ev] using e
    subst this
    exact (congrFun hs j).symm
  · right
    funext j
    refine ev_inj hn fun t => ?_
    obtain ⟨s, hs⟩ := hex t
    have e := congrFun hs i
    have : s = Fin.rev t := by
      simp only [pt, hb, hb'] at e
      cases b <;> cases b' <;> simp_all [ev]
      exact Fin.rev_eq_iff.1 e
    subst this
    have := (congrFun hs j).symm
    simp only [flip, ev_flipL]
    exact this

lemma card_words_le (hn : 2 ≤ n) : (words n d).card ≤ 2 * (winningLines n d).card := by
  rw [winningLines_eq]
  refine card_le_mul_card_image _ 2 ?_
  intro L hL
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hL
  refine (card_le_card (t := {w, flip w}) ?_).trans card_le_two
  intro w' hw'
  rw [mem_filter] at hw'
  simpa using eq_or_eq_flip hn (mem_words.1 hw'.1) hw'.2

lemma card_words : (words n d).card + n ^ d = (n + 2) ^ d := by
  have h1 : (univ.filter fun w : Word n d => ¬ (act w).Nonempty).card = n ^ d := by
    have : (univ.filter fun w : Word n d => ¬ (act w).Nonempty)
        = univ.image (fun (p : Cell n d) i => (Sum.inl (p i) : Fin n ⊕ Bool)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_image, not_nonempty_iff_eq_empty]
      constructor
      · intro h
        have hc : ∀ i, ∃ c, w i = .inl c := by
          intro i
          rcases hi : w i with c | b
          · exact ⟨c, rfl⟩
          · have : i ∈ act w := mem_act.2 ⟨b, hi⟩
            simp [h] at this
        choose p hp using hc
        exact ⟨p, by funext i; simp [hp]⟩
      · rintro ⟨p, rfl⟩
        ext i; simp
    rw [this, card_image_of_injective]
    · simp
    · intro p q h
      funext i
      simpa using congrFun h i
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Word n d)))
    (fun w => (act w).Nonempty)
  rw [h1] at h2
  unfold words
  rw [h2]
  simp

end HJ
