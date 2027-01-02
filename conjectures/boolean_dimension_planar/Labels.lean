import conjectures.boolean_dimension_planar.Quot

/-!
From comparisons to labels: every vertex gets its places, the number of its component, and the table of
the Boolean function.
-/

namespace BDP

open Classical

/-- what a label says: numbers below `2 ^ w`, and a table -/
abbrev Lab (n w : ℕ) : Type := (Fin (n + 1) → Fin (2 ^ w)) × ((Fin n → Prop) → Prop)

theorem exists_enc (n w : ℕ) : ∃ e : Lab n w → List Bool, Function.Injective e ∧
    ∀ x, (e x).length = w * (n + 1) + 2 ^ n := by
  have h : Fintype.card (Lab n w) = Fintype.card (Fin (w * (n + 1) + 2 ^ n) → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_prop, Fintype.card_bool]
    rw [pow_add 2 (w * (n + 1)), pow_mul]
  refine ⟨fun x => List.ofFn (Fintype.equivOfCardEq h x), fun x y q => ?_, fun x => List.length_ofFn⟩
  exact (Fintype.equivOfCardEq h).injective (List.ofFn_injective q)

/-- **Labels from comparisons**, with one rule for all relations `R` -/
theorem exists_labels (n : ℕ) : ∃ (C : ℕ) (D : List Bool → List Bool → Bool), ∀ (V : Type) [Fintype V]
    (R : V → V → Prop), (∃ (f : V → V) (g : Fin n → V → ℤ) (Φ : (Fin n → Prop) → Prop), ∀ u v,
      R u v ↔ f u = f v ∨ f u ≠ f v ∧ Φ fun i => g i (f u) < g i (f v)) →
    ∃ l : V → List Bool, (∀ v, (l v).length ≤ C * (Nat.log 2 (Nat.card V) + 1)) ∧
      ∀ u v, R u v ↔ D (l u) (l v) = true := by
  choose e inj len using exists_enc n
  let T : ∀ w, Lab n w → Lab n w → Prop := fun w x y =>
    x.1 0 = y.1 0 ∨ x.1 0 ≠ y.1 0 ∧ x.2 fun i => x.1 i.succ < y.1 i.succ
  refine ⟨(n + 1) + 2 ^ n, fun l l' => decide (∃ (w : ℕ) (x y : Lab n w), e w x = l ∧ e w y = l' ∧ T w x y), ?_⟩
  rintro V _ R ⟨f, g, Φ, h⟩
  have hc : Fintype.card V < 2 ^ (Nat.log 2 (Nat.card V) + 1) := by
    rw [Nat.card_eq_fintype_card]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  generalize Nat.log 2 (Nat.card V) + 1 = w at hc
  have hc0 : ∀ x : V, 0 < 2 ^ w := fun _ => Nat.two_pow_pos w
  let rk : Fin n → V → ℕ := fun i x => (Finset.univ.filter fun z => g i z < g i x).card
  have rk1 : ∀ i x, rk i x < 2 ^ w := fun i x => lt_of_le_of_lt (Finset.card_le_univ _) hc
  have rk2 : ∀ i x y, rk i x < rk i y ↔ g i x < g i y := by
    intro i x y
    constructor
    · intro q
      by_contra k
      refine absurd q (not_lt.2 (Finset.card_le_card fun z hz => ?_))
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 (not_lt.1 k)⟩
    · intro q
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun k => ?_⟩)
      · rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans q⟩
      · have : x ∈ Finset.univ.filter fun z => g i z < g i y := Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩
        rw [← k] at this
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
  let c : V → Fin (2 ^ w) := fun x => ⟨Fintype.equivFin V x, (Fintype.equivFin V x).2.trans hc⟩
  have hcc : ∀ x y, c x = c y ↔ x = y := fun x y =>
    ⟨fun q => (Fintype.equivFin V).injective (Fin.ext (Fin.mk.inj q)), fun q => by rw [q]⟩
  let L : V → Lab n w := fun v => (Fin.cons (c (f v)) fun i => ⟨rk i (f v), rk1 i (f v)⟩, Φ)
  have hT : ∀ u v, T w (L u) (L v) ↔ R u v := by
    intro u v
    rw [h u v, ne_eq, ← hcc]
    have : (fun i => (L u).1 (Fin.succ i) < (L v).1 (Fin.succ i)) = fun i => g i (f u) < g i (f v) := by
      funext i; exact propext (Iff.trans Fin.mk_lt_mk (rk2 i (f u) (f v)))
    show (c (f u) = c (f v) ∨ c (f u) ≠ c (f v) ∧ Φ fun i => (L u).1 (Fin.succ i) < (L v).1 (Fin.succ i)) ↔ _
    rw [this]
  refine ⟨fun v => e w (L v), fun v => ?_, fun u v => ?_⟩
  · rw [len]
    have h1 : 1 ≤ w ∨ w = 0 := by omega
    rcases h1 with h1 | h1
    · have : 2 ^ n ≤ 2 ^ n * w := Nat.le_mul_of_pos_right _ h1
      rw [Nat.add_mul, Nat.mul_comm w]; omega
    · subst h1
      have := (Fintype.card_pos_iff.2 ⟨v⟩); simp at hc; omega
  · rw [← hT, decide_eq_true_iff]
    constructor
    · intro q; exact ⟨w, L u, L v, rfl, rfl, q⟩
    · rintro ⟨w', x, y, h1, h2, h3⟩
      have hw : w' = w := by
        have := congrArg List.length h1
        rw [len, len] at this
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (Nat.add_right_cancel this)
      subst hw
      rw [inj _ h1, inj _ h2] at h3; exact h3

/-- loops do not matter -/
theorem reach_noloop {V : Type*} (G : V → V → Prop) (u v : V) :
    Reach G u v ↔ Reach (fun a b => a ≠ b ∧ G a b) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ h ih =>
      by_cases q : x = y
      · rw [← q]; exact ih
      · exact ih.tail ⟨q, h⟩
  · exact fun h => Relation.ReflTransGen.mono (fun _ _ k => k.2) _ _ h

end BDP
