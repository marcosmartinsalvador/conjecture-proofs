import conjectures.polyomino_upper_procedure.Shapes

/-! Small tests of the definitions. The cut sets `C 1, ..., C 4` have 5, 21, 93, 409 elements, as in Table 1
of the paper (page 602), and there are 1 and 2 polyominoes with one and two cells. -/

namespace KlarnerRivest

/-- All words of length `n`. -/
def words : ℕ → List (List L)
  | 0 => [[]]
  | n + 1 => [L.L1, .L2, .L3, .L4, .L5].flatMap fun x => (words n).map (x :: ·)

theorem mem_words {n : ℕ} : ∀ {w : List L}, w ∈ words n ↔ w.length = n := by
  induction n with
  | zero => intro w; simp [words]
  | succ n ih =>
    intro w
    rcases w with _ | ⟨x, w⟩
    · simp [words]
    · cases x <;> simp [words, ih]

/-- Whether the word `w` belongs to `C i`. -/
def inC (i : ℕ) (w : List L) : Bool :=
  match grow w with
  | none => false
  | some T => w.length = i ∨ w.length < i ∧ T.openCells.length = 0

theorem inC_iff {i : ℕ} {w : List L} : inC i w ↔ w ∈ C i := by
  unfold inC C HasOpen
  cases h : grow w <;> simp [h]

/-- The elements of `C i`, one after the other. -/
def listC (i : ℕ) : List (List L) := ((List.range (i + 1)).flatMap words).filter (inC i)

theorem mem_listC {i : ℕ} {w : List L} : w ∈ listC i ↔ w ∈ C i := by
  simp only [listC, List.mem_filter, List.mem_flatMap, List.mem_range, mem_words, inC_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨w.length, ?_, rfl⟩, h⟩
    rcases h with h | h <;> omega

theorem card_C {i n : ℕ} (h : (listC i).Nodup) (hn : (listC i).length = n) : (C i).encard = n := by
  have : C i = ((listC i).toFinset : Set (List L)) := by ext w; simp [mem_listC]
  rw [this, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup h, hn]

theorem table : (C 1).encard = 5 ∧ (C 2).encard = 21 ∧ (C 3).encard = 93 ∧ (C 4).encard = 409 :=
  ⟨card_C (by decide +kernel) (by decide +kernel), card_C (by decide +kernel) (by decide +kernel),
    card_C (by decide +kernel) (by decide +kernel), card_C (by decide +kernel) (by decide +kernel)⟩

theorem t_one : t 1 = 1 := by
  have : {X : Finset Cell | Placed X ∧ X.card = 1} = {{(0, 0)}} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, h1⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      rw [Finset.mem_singleton.1 h.2.1]
    · rintro rfl
      exact ⟨⟨connected_of_reach (a := (0, 0)) (by simp) (by simp; exact .refl), by simp, by simp⟩, rfl⟩
  rw [t, this, Set.encard_singleton]

theorem t_two : t 2 = 2 := by
  have h0 : Connected {(0, 0)} := connected_of_reach (a := (0, 0)) (by simp) (by simp; exact .refl)
  have : {X : Finset Cell | Placed X ∧ X.card = 2} = {{(1, 0), (0, 0)}, {(0, 1), (0, 0)}} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, h1⟩
      obtain ⟨b, hb, hne⟩ : ∃ b ∈ X, b ≠ (0, 0) := by
        by_contra hc
        push Not at hc
        have : X ⊆ {(0, 0)} := fun x hx => Finset.mem_singleton.2 (hc x hx)
        have := Finset.card_le_card this
        simp at this; omega
      obtain ⟨c, hc, hcX⟩ : ∃ c, Adj (0, 0) c ∧ c ∈ X := by
        rcases Relation.ReflTransGen.cases_head (h.1 _ h.2.1 _ hb) with e | ⟨c, hc, -⟩
        · exact absurd e.symm hne
        · exact ⟨c, hc⟩
      have hc0 : c ≠ (0, 0) := by rintro rfl; simp [Adj] at hc
      have e : X = {c, (0, 0)} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hc0, h1])
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hcX
        · rw [Finset.mem_singleton.1 hx]; exact h.2.1
      have h2 := h.2.2 c hcX
      obtain ⟨c1, c2⟩ := c
      simp only [Adj, zero_sub, abs_neg] at hc h2
      have : (c1 = 1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = 1) := by
        rcases abs_cases c1 with h3 | h3 <;> rcases abs_cases c2 with h4 | h4 <;> omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl e
      · exact Or.inr e
    · rintro (rfl | rfl)
      · exact ⟨⟨h0.insert (a := (0, 0)) (by simp) (by simp [Adj]), by simp, by simp⟩, by simp⟩
      · exact ⟨⟨h0.insert (a := (0, 0)) (by simp) (by simp [Adj]), by simp, by simp⟩, by simp⟩
  rw [t, this, Set.encard_pair]
  intro h
  have : ((1, 0) : Cell) ∈ ({(0, 1), (0, 0)} : Finset Cell) := by rw [← h]; simp
  simp at this

end KlarnerRivest
