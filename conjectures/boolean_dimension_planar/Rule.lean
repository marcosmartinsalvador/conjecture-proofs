import conjectures.boolean_dimension_planar.Claims

/-!
PROOF.md, A4: the rule, with finitely many comparisons.
-/

namespace BDP

open Classical

/-- `R u b` is decided by `n` comparisons `f i u < f i b`, by the fixed rule `Φ` -/
def Rep {V : Type*} (n : ℕ) (Φ : (Fin n → Prop) → Prop) (R : V → V → Prop) : Prop :=
  ∃ f : Fin n → V → ℕ, ∀ u b, u ≠ b → (R u b ↔ Φ (fun i => f i u < f i b))

theorem list_lt_aux (P : List ℕ) (a b : ℕ) (l l' : List ℕ) (h : a ≠ b) :
    P ++ a :: l < P ++ b :: l' ↔ a < b := by
  induction P with
  | nil =>
    simp only [List.nil_append, List.cons_lt_cons_iff]
    constructor
    · rintro (h1 | ⟨h1, -⟩)
      · exact h1
      · exact absurd h1 h
    · exact fun h1 => Or.inl h1
  | cons c P ih =>
    simp only [List.cons_append, List.cons_lt_cons_iff, lt_irrefl, true_and, false_or]
    exact ih

/-- keys in any linear order can be replaced by numbers -/
theorem num_key {V α : Type*} [Fintype V] [LinearOrder α] (f : V → α) :
    ∃ g : V → ℕ, ∀ u b, g u < g b ↔ f u < f b := by
  refine ⟨fun v => (Finset.univ.filter fun w => f w < f v).card, fun u b => ?_⟩
  constructor
  · intro h
    by_contra q
    have : (Finset.univ.filter fun w => f w < f b) ⊆ (Finset.univ.filter fun w => f w < f u) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact lt_of_lt_of_le hw (not_lt.1 q)
    exact absurd (Finset.card_le_card this) (by simpa using h)
  · intro h
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans h
    · intro q
      have : u ∈ Finset.univ.filter fun w => f w < f u := q (by simpa using h)
      simp at this

/-- three comparisons tell whether `p u` holds -/
theorem class_key {V : Type*} [Fintype V] (p : V → Prop) :
    ∃ g1 g2 g3 : V → ℕ, ∀ u b, u ≠ b →
      (p u ↔ ((g1 u < g1 b ∧ ¬ g2 u < g2 b) ∨ (¬ g1 u < g1 b ∧ g2 u < g2 b) ∨ g3 u < g3 b)) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  refine ⟨fun v => if p v then (e v : ℕ) + 1 else 0,
    fun v => if p v then Fintype.card V - (e v : ℕ) else 0, fun v => if p v then 0 else 1, ?_⟩
  intro u b hne
  have h1 := (e u).2
  have h2 := (e b).2
  have h3 : (e u : ℕ) ≠ e b := fun h => hne (e.injective (Fin.ext h))
  by_cases hu : p u <;> by_cases hb : p b <;> simp only [hu, hb, ite_true, ite_false] <;> simp <;> omega

section lex
variable {V : Type*}

/-- entries of the key for the parity `t` -/
def lkey (lev : V → ℕ) (up : V → ℕ → V) (α γ : V → ℕ) (t : ℕ) (v : V) : List ℕ :=
  ((List.range (lev v)).filter (fun i => i % 2 = t)).map (fun i => 2 * γ (up v (i + 1))) ++
    (if lev v % 2 = t then [2 * α v + 1] else [])

theorem lkey_lt (lev : V → ℕ) (up : V → ℕ → V) (α γ : V → ℕ) (t : ℕ) (u b : V)
    (ht : lev u % 2 = t) (hl : lev u < lev b) (hup : ∀ j, j < lev u → up u j = up b j) :
    lkey lev up α γ t u < lkey lev up α γ t b ↔ α u < γ (up b (lev u + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, lev b = lev u + (n + 1) := ⟨lev b - lev u - 1, by omega⟩
  unfold lkey
  rw [hn, List.range_add, List.filter_append, List.map_append, ite_eq_left ht]
  have h1 : List.map (fun i => 2 * γ (up u (i + 1))) ((List.range (lev u)).filter (fun i => i % 2 = t))
      = List.map (fun i => 2 * γ (up b (i + 1))) ((List.range (lev u)).filter (fun i => i % 2 = t)) := by
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    rw [hup (i + 1) (by omega)]
  rw [h1, List.range_succ_eq_map, List.map_cons, List.filter_cons]
  simp only [add_zero, ht, decide_true, ite_true, List.map_cons, List.append_assoc, List.cons_append]
  rw [list_lt_aux _ _ _ _ _ (by omega)]
  omega

end lex

end BDP
