import conjectures.boolean_dimension_planar.Statement

/-!
Two checks of the definitions. Without a condition on the order no constant is enough, so
`BooleanDimensionLE` asks for something. And chains of every length have a planar cover graph, so
`Planar` can be satisfied. (With `result`, the first also gives orders whose cover graph is
not planar.)
-/

namespace BooleanDimensionPlanar

open Classical

/-- the order of height two given by a relation -/
@[reducible] def ordR {n : ℕ} (R : Fin n → Fin n → Prop) : PartialOrder (Fin n ⊕ Fin n) where
  lt x y := (x = y ∨ ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ R a b) ∧
    ¬ (y = x ∨ ∃ a b, y = Sum.inl a ∧ x = Sum.inr b ∧ R a b)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le x y := x = y ∨ ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ R a b
  le_refl x := Or.inl rfl
  le_trans x y z h h' := by
    rcases h with rfl | ⟨a, b, rfl, rfl, h⟩
    · exact h'
    · rcases h' with rfl | ⟨a', b', h1, -, -⟩
      · exact Or.inr ⟨a, b, rfl, rfl, h⟩
      · exact absurd h1 (by simp)
  le_antisymm x y h h' := by
    rcases h with rfl | ⟨a, b, rfl, rfl, h⟩
    · rfl
    · rcases h' with h1 | ⟨a', b', h1, -, -⟩
      · exact h1.symm
      · exact absurd h1 (by simp)

theorem ordR_lt {n : ℕ} (R : Fin n → Fin n → Prop) (a b : Fin n) :
    (ordR R).lt (Sum.inl a) (Sum.inr b) ↔ R a b := by
  have h : (ordR R).lt (Sum.inl a) (Sum.inr b) ↔
      (ordR R).le (Sum.inl a) (Sum.inr b) ∧ ¬ (ordR R).le (Sum.inr b) (Sum.inl a) :=
    (ordR R).lt_iff_le_not_ge _ _
  rw [h]
  constructor
  · rintro ⟨h1 | ⟨a', b', h1, h2, h3⟩, -⟩
    · exact absurd h1 (by simp)
    · rw [Sum.inl.inj h1, Sum.inr.inj h2]; exact h3
  · intro h
    refine ⟨Or.inr ⟨a, b, rfl, rfl, h⟩, ?_⟩
    rintro (h1 | ⟨a', b', h1, -, -⟩) <;> exact absurd h1 (by simp)

/-- **No constant is enough for all finite orders.** -/
theorem unbounded (d : ℕ) : ∃ (α : Type) (_ : Finite α) (_ : PartialOrder α), ¬ BooleanDimensionLE α d := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ : ∃ k, 2 * (k + 1) * d + 2 ^ d < 2 ^ k := by
    refine ⟨4 * d + 5, ?_⟩
    have h1 : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h3 : 2 ^ (4 * d + 5) = 32 * (2 ^ d) ^ 4 := by rw [pow_add, pow_mul, ← pow_mul, ← pow_mul]; ring
    rw [h3]
    generalize 2 ^ d = t at h1 h2
    have h4 : d * d ≤ t * t := Nat.mul_le_mul h1 h1
    have h5 : t ≤ t * t := Nat.le_mul_of_pos_left _ h2
    have h6 : t * t ≤ t * t * (t * t) := Nat.le_mul_of_pos_left _ (Nat.mul_pos h2 h2)
    have h7 : 2 * (4 * d + 5 + 1) * d = 8 * (d * d) + 12 * d := by ring
    have h8 : 32 * t ^ 4 = 32 * (t * t * (t * t)) := by ring
    rw [h7, h8]; omega
  set n := 2 ^ k with hn
  have h : ∀ R : Fin n → Fin n → Prop, ∃ c : (Fin d → (Fin n ⊕ Fin n) → Fin (n + n)) × ((Fin d → Prop) → Prop),
      ∀ a b, R a b ↔ c.2 fun i => c.1 i (Sum.inl a) < c.1 i (Sum.inr b) := by
    intro R
    obtain ⟨L, Φ, hL⟩ := @hcon (Fin n ⊕ Fin n) inferInstance (ordR R)
    have cd : ∀ i x, (Finset.univ.filter fun z => (L i).lt z x).card < n + n := by
      intro i x
      have h1 : (Finset.univ.filter fun z => (L i).lt z x) ⊂ Finset.univ := by
        refine Finset.ssubset_univ_iff.2 fun q => ?_
        have : x ∈ Finset.univ.filter fun z => (L i).lt z x := by rw [q]; exact Finset.mem_univ _
        exact (@lt_irrefl _ (L i).toPreorder x) (Finset.mem_filter.1 this).2
      have := Finset.card_lt_card h1
      simpa using this
    refine ⟨(fun i x => ⟨_, cd i x⟩, Φ), fun a b => ?_⟩
    rw [← ordR_lt R a b]
    refine (hL _ _ (by simp)).trans ?_
    have : (fun i => (L i).lt (Sum.inl a) (Sum.inr b)) = fun i =>
        (⟨_, cd i (Sum.inl a)⟩ : Fin (n + n)) < ⟨_, cd i (Sum.inr b)⟩ := by
      funext i
      refine propext ⟨fun q => ?_, fun q => ?_⟩
      · refine Fin.mk_lt_mk.2 (Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩)
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, @lt_trans _ (L i).toPreorder _ _ _ hz.2 q⟩
        · have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ (Sum.inl a), q⟩)
          exact (@lt_irrefl _ (L i).toPreorder _) (Finset.mem_filter.1 this).2
      · by_contra hq
        have hq : (L i).le (Sum.inr b) (Sum.inl a) := (@not_lt _ (L i) _ _).1 hq
        have : (Finset.univ.filter fun z => (L i).lt z (Sum.inr b)) ⊆
            Finset.univ.filter fun z => (L i).lt z (Sum.inl a) := by
          intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, @lt_of_lt_of_le _ (L i).toPreorder _ _ _ hz.2 hq⟩
        have := Finset.card_le_card this
        have q : (Finset.univ.filter fun z => (L i).lt z (Sum.inl a)).card <
          (Finset.univ.filter fun z => (L i).lt z (Sum.inr b)).card := q
        omega
    exact iff_of_eq (congrArg Φ this)
  choose c hc using h
  have inj : Function.Injective c := by
    intro R R' e
    funext a b
    exact propext ((hc R a b).trans (by rw [e]; exact (hc R' a b).symm))
  have card := Fintype.card_le_of_injective c inj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_prop] at card
  have e1 : n + n = 2 ^ (k + 1) := by rw [hn]; ring
  rw [e1] at card
  have card : 2 ^ (n * n) ≤ 2 ^ ((k + 1) * (2 ^ (k + 1) * d) + 2 ^ d) := by
    refine le_trans (le_of_eq ?_) (card.trans (le_of_eq ?_))
    · rw [pow_mul]
    · rw [← pow_mul, ← pow_mul, ← pow_add]
  have e2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 card
  have h2 : 1 ≤ n := Nat.one_le_two_pow
  have e3 : (k + 1) * (2 ^ (k + 1) * d) = n * (2 * (k + 1) * d) := by rw [hn]; ring
  have e4 : 2 ^ d ≤ n * 2 ^ d := Nat.le_mul_of_pos_left _ h2
  have e5 := Nat.mul_lt_mul_of_pos_left hk h2
  rw [Nat.mul_add] at e5
  omega

/-- **Chains have a planar cover graph.** -/
theorem chain_planar (n : ℕ) : Planar (fun x y : Fin n => x ⋖ y) := by
  have cov : ∀ a b : Fin n, a ⋖ b → (b : ℕ) = a + 1 := by
    intro a b h
    have h1 : (a : ℕ) < b := h.1
    by_contra q
    have h2 := b.2
    exact h.2 (c := ⟨a + 1, by omega⟩) (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))
  have seg : ∀ (a b : Fin n), (b : ℕ) = a + 1 → ∀ p ∈ segment ℝ (((a : ℕ) : ℝ), (0 : ℝ)) (((b : ℕ) : ℝ), (0 : ℝ)),
      p.2 = 0 ∧ ((a : ℕ) : ℝ) ≤ p.1 ∧ p.1 ≤ ((a : ℕ) : ℝ) + 1 := by
    rintro a b h p ⟨s, t, hs, ht, hst, rfl⟩
    have hb : ((b : ℕ) : ℝ) = ((a : ℕ) : ℝ) + 1 := by rw [h]; push_cast; ring
    have hs' : s = 1 - t := by linarith
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hb, hs']
    refine ⟨by ring, by linarith, by linarith⟩
  have main : ∀ a b c d : Fin n, (b : ℕ) = a + 1 → (d : ℕ) = c + 1 → (a : ℕ) < c → ∀ p : ℝ × ℝ,
      p ∈ segment ℝ (((a : ℕ) : ℝ), (0 : ℝ)) (((b : ℕ) : ℝ), (0 : ℝ)) →
      p ∈ segment ℝ (((c : ℕ) : ℝ), (0 : ℝ)) (((d : ℕ) : ℝ), (0 : ℝ)) →
      p = (((b : ℕ) : ℝ), (0 : ℝ)) ∧ p = (((c : ℕ) : ℝ), (0 : ℝ)) := by
    intro a b c d h1 h2 h p hp hq
    obtain ⟨p1, p2, p3⟩ := seg a b h1 p hp
    obtain ⟨q1, q2, q3⟩ := seg c d h2 p hq
    have hb : ((b : ℕ) : ℝ) = ((a : ℕ) : ℝ) + 1 := by rw [h1]; push_cast; ring
    have hc : ((a : ℕ) : ℝ) + 1 ≤ ((c : ℕ) : ℝ) := by exact_mod_cast h
    exact ⟨Prod.ext (by show p.1 = _; rw [hb]; linarith) p1, Prod.ext (by show p.1 = ((c : ℕ) : ℝ); linarith) p1⟩
  refine ⟨fun i => (((i : ℕ) : ℝ), 0), fun i j h => ?_, ?_⟩
  · have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := (Prod.ext_iff.1 h).1
    exact Fin.ext (by exact_mod_cast this)
  · rintro a b c d h1 h2 hne p ⟨hp, hq⟩
    have h1 := cov _ _ h1
    have h2 := cov _ _ h2
    rcases lt_trichotomy (a : ℕ) c with h | h | h
    · have := main a b c d h1 h2 h p hp hq
      exact ⟨Or.inr this.1, Or.inl this.2⟩
    · have h3 : a = c := Fin.ext h
      have h4 : b = d := Fin.ext (by omega)
      exact absurd (by rw [h3, h4]) hne
    · have := main c d a b h2 h1 h p hq hp
      exact ⟨Or.inl this.2, Or.inr this.1⟩

end BooleanDimensionPlanar
