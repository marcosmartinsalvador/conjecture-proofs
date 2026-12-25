import conjectures.posa_square_cycle.Tops

/-!
**Where the pairs of light points are**: next to each other, or all of one point. Then the Main Lemma
applies with a small set `R`.
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

theorem no_pair (h : Sys G H S N d c k u L) {x : V} (h0 : #(pr S c x) = 0) (t : ℕ) (x1 : x ∈ S t) :
    x ∉ S (t + 1) := fun x2 => by
  have := card_pos.2 ⟨_, h.mem_pr x1 x2⟩
  omega

/-- the pairs of a family of points, any two of them near -/
theorem near_window (h : Sys G H S N d c k u L) {P : ℕ → Prop}
    (hP : ∀ t t', P t → P t' → Near c t t') :
    ∃ z, ∀ t, P t → t % c = z % c ∨ t % c = (z + 1) % c := by
  have h0 := h.hc0
  by_cases ex : ∃ t, P t
  · obtain ⟨t0, p0⟩ := ex
    by_cases ex' : ∃ t1, P t1 ∧ (t0 + 1) % c = t1 % c
    · obtain ⟨t1, p1, e1⟩ := ex'
      refine ⟨t0, fun t ht => ?_⟩
      rcases hP _ _ p0 ht with e | e | e
      · exact Or.inl e.symm
      · exact Or.inr e.symm
      · exfalso
        have key : ∀ i, 0 < i → i < c → (t + i) % c ≠ t % c := by
          intro i i1 i2 i3
          have := Nat.ModEq.add_left_cancel' t (show t + i ≡ t + 0 [MOD c] from i3)
          rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt i2] at this
          omega
        have e2 : (t + 2) % c = t1 % c := by
          rw [← e1, ← Nat.mod_add_mod t0, ← e, Nat.mod_add_mod]
        rcases hP _ _ ht p1 with f | f | f
        · exact key 2 (by omega) (by omega) (e2.trans f.symm)
        · have : t + 1 + 1 ≡ t + 1 + 0 [MOD c] := e2.trans f.symm
          have := Nat.ModEq.add_left_cancel' (t + 1) this
          rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
          omega
        · refine key 3 (by omega) (by omega) ?_
          rw [← f, ← Nat.mod_add_mod t1, ← e2, Nat.mod_add_mod]
    · push Not at ex'
      have e0 : (t0 + c - 1 + 1) % c = t0 % c := by
        rw [show t0 + c - 1 + 1 = t0 + c by omega, Nat.add_mod_right]
      refine ⟨t0 + c - 1, fun t ht => ?_⟩
      rcases hP _ _ p0 ht with e | e | e
      · exact Or.inr (e.symm.trans e0.symm)
      · exact absurd e (ex' t ht)
      · left
        have : t + 1 ≡ t0 + c - 1 + 1 [MOD c] := e.trans e0.symm
        exact Nat.ModEq.add_right_cancel' 1 this
  · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ ex⟩

/-- **The pairs of light points.** -/
theorem light_window (h : Sys G H S N d c k u L) (hu : 3 ≤ u) {T : Finset V}
    (hT : ∀ x ∈ H, x ∉ T → #(nonN G H x) + 2 ≤ u) :
    (∃ w ∈ H, w ∉ T ∧ ∀ x ∈ H, x ∉ T → x ≠ w → #(pr S c x) = 0) ∨
    ∃ z, ∀ x ∈ H, x ∉ T → ∀ t, x ∈ S t → x ∈ S (t + 1) → t % c = z % c ∨ t % c = (z + 1) % c := by
  by_cases ex : ∃ w ∈ H, w ∉ T ∧ ∃ t t', w ∈ S t ∧ w ∈ S (t + 1) ∧ w ∈ S t' ∧ w ∈ S (t' + 1) ∧
      ¬ Near c t t'
  · obtain ⟨w, hw, wT, t, t', w1, w2, w3, w4, hf⟩ := ex
    refine Or.inl ⟨w, hw, wT, fun x hx xT xw => ?_⟩
    by_contra hh
    obtain ⟨s, hs⟩ := card_pos.1 (Nat.pos_of_ne_zero hh)
    rw [pr, mem_filter] at hs
    exact h.light_single hu (Ne.symm xw) (hT w hw wT) (hT x hx xT) w1 w2 w3 w4 hf hs.2.1 hs.2.2
  · right
    obtain ⟨z, hz⟩ := h.near_window (P := fun t => ∃ x ∈ H, x ∉ T ∧ x ∈ S t ∧ x ∈ S (t + 1))
      (by
        rintro t t' ⟨x, hx, xT, x1, x2⟩ ⟨y, hy, yT, y1, y2⟩
        by_cases hxy : x = y
        · subst hxy
          by_contra hf
          exact ex ⟨x, hx, xT, t, t', x1, x2, y1, y2, hf⟩
        · exact h.light_far hu hxy (hT x hx xT) (hT y hy yT) x1 x2 y1 y2)
    exact ⟨z, fun x hx xT t x1 x2 => hz t ⟨x, hx, xT, x1, x2⟩⟩

/-- a point with pairs only at `z` and `z + 1` -/
theorem window_count (h : Sys G H S N d c k u L) {x : V} {z : ℕ}
    (hz : ∀ t, x ∈ S t → x ∈ S (t + 1) → t % c = z % c ∨ t % c = (z + 1) % c) :
    #(pr S c x) ≤ 2 ∧ lm S c x ≤ 1 := by
  constructor
  · have : pr S c x ⊆ {z % c, (z + 1) % c} := by
      intro t ht
      rw [pr, mem_filter, mem_range] at ht
      have := hz t ht.2.1 ht.2.2
      rw [Nat.mod_eq_of_lt ht.1] at this
      simpa using this
    exact (card_le_card this).trans card_le_two
  · rw [lm, card_le_one]
    have key : ∀ a b, x ∉ S a → x ∈ S (a + 1) → x ∈ S (a + 2) → x ∉ S b → x ∈ S (b + 1) →
        x ∈ S (b + 2) → (a + 1) % c = (b + 1) % c := by
      intro a b a1 a2 a3 b1 b2 b3
      have no : ∀ a b, x ∈ S (a + 1) → x ∉ S b → (a + 1) % c = z % c → (b + 1) % c = (z + 1) % c →
          False := by
        intro a b a2 b1 e1 e2
        have e3 : b ≡ z [MOD c] := Nat.ModEq.add_right_cancel' 1 e2
        have := (h.S_eq (e3.trans e1.symm)).1
        exact b1 (this ▸ a2)
      rcases hz _ a2 a3 with e1 | e1 <;> rcases hz _ b2 b3 with e2 | e2
      · exact e1.trans e2.symm
      · exact (no a b a2 b1 e1 e2).elim
      · exact (no b a b2 a1 e2 e1).elim
      · exact e1.trans e2.symm
    intro a ha b hb
    rw [mem_filter, mem_range] at ha hb
    have := key a b ha.2.1 ha.2.2.1 ha.2.2.2 hb.2.1 hb.2.2.1 hb.2.2.2
    have : a ≡ b [MOD c] := Nat.ModEq.add_right_cancel' 1 this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this

theorem quiet_lm {x : V} (h : Sys G H S N d c k u L) (h0 : #(pr S c x) = 0) : lm S c x = 0 := by
  rw [lm, card_eq_zero, filter_eq_empty_iff]
  rintro t - ⟨-, h2, h3⟩
  exact h.no_pair h0 _ h2 h3

/-- the Main Lemma in this setting -/
theorem main (h : Sys G H S N d c k u L) {R : Finset V} {l r : ℕ}
    (hr : 14 ≤ r ∨ 8 ≤ r ∧ ∀ t, l ≤ t → t ≤ l + r → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1)
    (hO : ∀ t, ∃ x ∈ S t, x ∉ R) (hRH : R ⊆ H) {b : ℕ}
    (hb : ∀ z ∈ H, z ∉ R → #(nonN G H z) ≤ b + 1) (hs : 3 * b + 7 + #R ≤ #H ∧
      23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4)
    (hR : ∀ t, l ≤ t → t ≤ l + r → ∀ x, x ∈ S t → x ∈ S (t + 1) → x ∈ R)
    (hB : ∀ t, l ≤ t → t ≤ l + r → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1 ∨
      R.Nonempty ∧ #R + 2 ≤ u ∧ ∀ x ∈ R, x ∈ S t ∧ x ∈ S (t + 1)) : False := by
  have := h.gap; have := h.hk
  exact three_big h.hH (by omega) h.sub h.low h.full h.four hR
    (fun t _ _ => hO t) hB hr
    fun e e' a a' h1 h2 h3 _ h4 h5 h6 h7 => 
      h.hj R hRH b hb hs.1 e e' a a' (by omega) h2 h3 h4 h5 (Or.inr hs.2) h6 h7

/-- two neighbouring places, with all data named -/
theorem places (h : Sys G H S N d c k u L) {R R' : Finset V} {b l j : ℕ} (hR' : R' ⊆ H)
    (hb : ∀ z ∈ H, z ∉ R' → #(nonN G H z) ≤ b + 1) (hsize : 3 * b + 7 + #R' ≤ #H)
    (hX : ∀ x, x ∈ S j → x ∈ S (j + 1) → x ∈ R) (hl : ∀ x ∈ H, x ∉ R → lm S c x ≤ l) (l1 : l ≤ 1)
    (hsub : R' ⊆ R) {x y x' y' : V} (x1 : x ∈ S j) (y1 : y ∈ S j) (x2 : x' ∈ S (j + 1))
    (y2 : y' ∈ S (j + 1)) (xR : x ∉ R) (xR' : x' ∉ R) (g : G.Adj x y) (g' : G.Adj x' y')
    (hy : y ≠ y') (yR : y ∉ R') (yR' : y' ∉ R') :
    k ≤ #(S j) + 1 ∨ k ≤ #(S (j + 1)) + 1 ∨
      u + 2 ≤ #(S j ∩ S (j + 1)) + #R' + 2 * l + (4 * b + 5 + #R' - #H) := by
  have a1 := hl x (h.sub _ x1) xR
  have a2 := hl x' (h.sub _ x2) xR'
  have b1 := card_pos.2 ⟨x, self_non (G := G) (h.sub _ x1)⟩
  have b2 := card_pos.2 ⟨x', self_non (G := G) (h.sub _ x2)⟩
  rcases h.nb R' hR' b hb hsize j x x1 y y1 x' x2 y' y2 (fun q => xR (hX x x1 q))
    (fun q => xR' (hX x' q x2)) g g' hy (fun q => xR (hsub q)) yR (fun q => xR' (hsub q)) yR' with
    e | e | e
  · left; omega
  · right; left; omega
  · right; right; omega

end Sys

end Posa
