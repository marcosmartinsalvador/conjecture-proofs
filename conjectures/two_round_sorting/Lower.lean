import conjectures.two_round_sorting.Statement

/-!
The lower bound (Alon, Azar, Vishkin 1986). In a graph with few edges we find many pairs of blocks with no edge
between the two blocks of a pair, and put the two blocks of each pair next to each other.
-/

namespace TwoRound

open Finset

variable {n : ℕ}

/-- An injective key gives an order. -/
lemma perm_of_key {L : Type*} [LinearOrder L] (f : Fin n → L) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x y, σ x < σ y ↔ f x < f y := by
  classical
  have h0 : ∀ x, #{z | f z < f x} < n := fun x => by
    have : ({z | f z < f x} : Finset (Fin n)) ⊂ univ :=
      (ssubset_univ_iff).mpr fun h => by have := h ▸ mem_univ x; simp at this
    simpa using card_lt_card this
  have h1 : ∀ x y, f x < f y → #{z | f z < f x} < #{z | f z < f y} := by
    intro x y hxy
    refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans hxy
    · have := h (show x ∈ ({z | f z < f y} : Finset (Fin n)) by simp [hxy]); simp at this
  let g : Fin n → Fin n := fun x => ⟨#{z | f z < f x}, h0 x⟩
  have h2 : ∀ x y, g x < g y ↔ f x < f y := by
    intro x y
    refine ⟨fun h => ?_, fun h => h1 x y h⟩
    by_contra h'
    rcases (not_lt.mp h').eq_or_lt with e | e
    · have := hf e; subst this; exact lt_irrefl _ h
    · exact absurd (h1 y x e) (not_lt.mpr (le_of_lt h))
  have h3 : Function.Injective g := by
    intro x y h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hf e)) with e | e
    · exact absurd h ((h2 x y).mpr e).ne
    · exact absurd h ((h2 y x).mpr e).ne'
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp h3), h2⟩

/-- `b` names the block, `sd` its side; between the two sides of a block below `k` there is no edge. -/
structure Blocks (G : SimpleGraph (Fin n)) (b : Fin n → ℕ) (sd : Fin n → Bool) (k : ℕ) : Prop where
  noedge : ∀ x y, b x = b y → b x < k → sd x = false → sd y = true → ¬ G.Adj x y

/-- The key of the order in which the blocks follow each other. -/
def key (b : Fin n → ℕ) (ph : Fin n → ℕ) (x : Fin n) : ℕ ×ₗ ℕ ×ₗ Fin n := toLex (b x, toLex (ph x, x))

lemma key_inj (b ph : Fin n → ℕ) : Function.Injective (key b ph) := by
  intro x y h
  have := congrArg (fun p => (ofLex (ofLex p).2).2) h
  simpa [key] using this

lemma key_lt (b ph : Fin n → ℕ) (x y : Fin n) :
    key b ph x < key b ph y ↔ b x < b y ∨ b x = b y ∧ (ph x < ph y ∨ ph x = ph y ∧ x < y) := by
  simp [key, Prod.Lex.toLex_lt_toLex]

/-- Closes the small cases below. -/
macro "small_case" : tactic => `(tactic| first | contradiction | omega |
  (simp only [true_and, false_and, false_or, or_false, lt_irrefl, iff_true, iff_false, true_or, or_true]; omega) |
  simp_all)

set_option linter.unusedSimpArgs false in
/-- Round two must ask every pair of places from the two sides of one block. -/
lemma must_ask {G : SimpleGraph (Fin n)} {H : Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ σ τ, SameAnswers G σ τ → H σ = H τ)
    (h2 : ∀ σ τ, SameAnswers G σ τ → SameAnswers (H σ) σ τ → σ = τ)
    {b : Fin n → ℕ} {sd : Fin n → Bool} {k : ℕ} (hB : Blocks G b sd k) :
    ∃ σ, ∀ x y, b x = b y → b x < k → sd x = false → sd y = true → (H σ).Adj x y := by
  classical
  obtain ⟨σ, hσ⟩ := perm_of_key _ (key_inj b fun z => if sd z then 1 else 0)
  refine ⟨σ, fun x y hxy hk hx hy => ?_⟩
  by_contra hadj
  -- two orders in which `x` and `y` are neighbours
  let ph (a a' : ℕ) (z : Fin n) : ℕ :=
    if b z = b x then (if z = x then a else if z = y then a' else
      if sd z then (if z < y then 1 else 5) else (if z < x then 0 else 4)) else if sd z then 1 else 0
  have hne : x ≠ y := fun h => by rw [h, hy] at hx; exact absurd hx (by simp)
  obtain ⟨σ1, hσ1⟩ := perm_of_key _ (key_inj b (ph 2 3))
  obtain ⟨σ2, hσ2⟩ := perm_of_key _ (key_inj b (ph 3 2))
  -- away from the pairs between the two sides nothing changes
  have hsame : ∀ a a', (a = 2 ∧ a' = 3 ∨ a = 3 ∧ a' = 2) → ∀ z w, ¬ (b z = b w ∧ b z = b x ∧ sd z ≠ sd w) →
      (key b (fun z => if sd z then 1 else 0) z < key b (fun z => if sd z then 1 else 0) w ↔
        key b (ph a a') z < key b (ph a a') w) := by
    intro a a' ha z w hzw
    rw [key_lt, key_lt]
    by_cases e : b z = b w
    swap
    · simp [e]
    simp only [e, lt_irrefl, true_and, false_or]
    by_cases e2 : b w = b x
    swap
    · simp only [ph, e, ite_eq_right e2]
    have e3 : sd z = sd w := by
      by_contra h; exact hzw ⟨e, e.trans e2, h⟩
    simp only [ph, e, e2, ite_true, e3]
    rcases hs : sd w with _ | _
    · have a1 : z ≠ y := fun h => by rw [h, hy, hs] at e3; exact absurd e3 (by simp)
      have a2 : w ≠ y := fun h => by rw [h, hy] at hs; exact absurd hs (by simp)
      simp only [a1, a2, ite_false]
      simp only [Fin.lt_def, Fin.ext_iff]
      split_ifs <;> small_case
    · have a1 : z ≠ x := fun h => by rw [h, hx, hs] at e3; exact absurd e3 (by simp)
      have a2 : w ≠ x := fun h => by rw [h, hx] at hs; exact absurd hs (by simp)
      simp only [a1, a2, ite_false]
      simp only [Fin.lt_def, Fin.ext_iff]
      split_ifs <;> small_case
  have hedge : ∀ z w, G.Adj z w → ¬ (b z = b w ∧ b z = b x ∧ sd z ≠ sd w) := by
    rintro z w hzw ⟨e1, e2, e3⟩
    rcases hz : sd z with _ | _ <;> rcases hw : sd w with _ | _
    · exact e3 (hz.trans hw.symm)
    · exact hB.noedge z w e1 (e2 ▸ hk) hz hw hzw
    · exact hB.noedge w z e1.symm (by rw [← e1, e2]; exact hk) hw hz hzw.symm
    · exact e3 (hz.trans hw.symm)
  have s1 : SameAnswers G σ σ1 := fun z w hzw => by
    rw [hσ, hσ1]; exact hsame 2 3 (by simp) z w (hedge z w hzw)
  have s2 : SameAnswers G σ1 σ2 := fun z w hzw => by
    rw [hσ1, hσ2, ← hsame 2 3 (by simp) z w (hedge z w hzw)]; exact hsame 3 2 (by simp) z w (hedge z w hzw)
  have s3 : SameAnswers (H σ1) σ1 σ2 := by
    rw [← h1 σ σ1 s1]
    intro z w hzw
    rw [hσ1, hσ2]
    by_cases hc : b z = b w ∧ b z = b x ∧ sd z ≠ sd w
    swap
    · rw [← hsame 2 3 (by simp) z w hc]; exact hsame 3 2 (by simp) z w hc
    obtain ⟨e, e2, e3⟩ := hc
    have e4 : ¬ (z = x ∧ w = y) := by rintro ⟨rfl, rfl⟩; exact hadj hzw
    have e5 : ¬ (z = y ∧ w = x) := by rintro ⟨rfl, rfl⟩; exact hadj hzw.symm
    have hwx : b w = b x := e ▸ e2
    rw [key_lt, key_lt]
    simp only [e, lt_irrefl, true_and, false_or]
    rcases hz : sd z with _ | _ <;> rcases hw : sd w with _ | _
    · exact absurd (hz.trans hw.symm) e3
    · have a1 : z ≠ y := fun h => by rw [h, hy] at hz; exact absurd hz (by simp)
      have a2 : w ≠ x := fun h => by rw [h, hx] at hw; exact absurd hw (by simp)
      simp only [ph, e, hwx, ite_true, a1, a2, ite_false, hz, hw, Bool.false_eq_true]
      simp only [Fin.lt_def, Fin.ext_iff] at *
      split_ifs <;> small_case
    · have a1 : z ≠ x := fun h => by rw [h, hx] at hz; exact absurd hz (by simp)
      have a2 : w ≠ y := fun h => by rw [h, hy] at hw; exact absurd hw (by simp)
      simp only [ph, e, hwx, ite_true, a1, a2, ite_false, hz, hw, Bool.false_eq_true]
      simp only [Fin.lt_def, Fin.ext_iff] at *
      split_ifs <;> small_case
    · exact absurd (hz.trans hw.symm) e3
  have h3 := h2 σ1 σ2 s2 s3
  have h4 : σ1 x < σ1 y := by
    rw [hσ1, key_lt]; right; refine ⟨hxy, Or.inl ?_⟩
    simp [ph, hxy, hne.symm]
  have h5 : σ2 y < σ2 x := by
    rw [hσ2, key_lt]; right; refine ⟨hxy.symm, Or.inl ?_⟩
    simp [ph, hxy, hne.symm]
  rw [h3] at h4
  exact lt_asymm h4 h5

end TwoRound
