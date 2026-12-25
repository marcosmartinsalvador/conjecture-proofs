import conjectures.posa_square_cycle.Case3
import conjectures.posa_square_cycle.One

/-!
**`u = 2` is impossible.**
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

/-- a point of a set outside three given ones -/
theorem out3 {A : Finset V} {a b y : V} (h : #A ≤ 3 → ¬ (a ∈ A ∧ b ∈ A ∧ y ∈ A)) (h3 : 3 ≤ #A) :
    ∃ x ∈ A, x ≠ a ∧ x ≠ b ∧ x ≠ y := by
  by_contra hh
  push Not at hh
  have sub : A ⊆ {a, b, y} := fun x hx => by
    simp only [mem_insert, mem_singleton]
    by_cases h1 : x = a
    · exact Or.inl h1
    · by_cases h2 : x = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hh x hx h1 h2))
  have c1 := card_le_card sub
  have c2 : #({a, b, y} : Finset V) ≤ 3 := card_le_three
  have e := eq_of_subset_of_card_le sub (by omega)
  exact h (by omega) (by rw [e]; simp)

theorem out2 {A : Finset V} {a b : V} (h3 : 3 ≤ #A) : ∃ x ∈ A, x ≠ a ∧ x ≠ b := by
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a, b} : Finset V) < #A from card_le_two.trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact ⟨x, hx, hn⟩

/-- far pairs, in a complete `H` -/
theorem stuck_c (h : Sys G H S N d c k 2 L) (e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1) {t t' : ℕ}
    (hf : ¬ Near c t t') : ∃ A B A' B', Flip S t A B ∧ Flip S t' A' B' ∧ ∀ a b, a ≠ b →
      a ∈ S t → a ∈ S (t + 1) → b ∈ S t' → b ∈ S (t' + 1) →
      ∀ y y', y ≠ a → y ≠ b → y' ≠ a → y' ≠ b →
      (y ∈ A ∨ y ∈ B ∧ #A = 2) → (y' ∈ A' ∨ y' ∈ B' ∧ #A' = 2) → y = y' := by
  have adj : ∀ x ∈ H, ∀ y ∈ H, y ≠ x → G.Adj x y := fun x hx y hy yx => by
    by_contra hh
    exact yx (card_le_one.1 (e0 x hx) y (mem_non.2 ⟨hy, hh⟩) x (self_non hx))
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck_all hf
  refine ⟨A, B, A', B', s1, s2, fun a b hab a1 a2 b1 b2 y y' ya yb ya' yb' k1 k2 => ?_⟩
  obtain ⟨l1, l2, -, -⟩ := s1.low h
  obtain ⟨m1, m2, -, -⟩ := s2.low h
  have hy : y ∈ H := by rcases k1 with k1 | k1; exacts [l1 k1, l2 k1.1]
  have hy' : y' ∈ H := by rcases k2 with k2 | k2; exacts [m1 k2, m2 k2.1]
  have ha := h.sub _ a1
  have hb := h.sub _ b1
  exact hs a b hab ((e0 a ha).trans (by omega)) ((e0 b hb).trans (by omega)) a1 a2 b1 b2 y y'
    (adj a ha y hy ya) (adj b hb y' hy' yb') yb ya' k1 k2

/-- two far pairs at places with a large side -/
theorem cross (h : Sys G H S N d c k 2 L) (e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1) {i j : ℕ}
    (hf : ¬ Near c i j) (ti : 4 ≤ #(S i) ∨ 4 ≤ #(S (i + 1))) (tj : 4 ≤ #(S j) ∨ 4 ≤ #(S (j + 1)))
    {a b : V} (a1 : a ∈ S i) (a2 : a ∈ S (i + 1)) (b1 : b ∈ S j) (b2 : b ∈ S (j + 1)) (hab : a ≠ b)
    (n1 : #(S i) ≤ 3 → b ∉ S i) (n2 : #(S (i + 1)) ≤ 3 → b ∉ S (i + 1)) : False := by
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck_c e0 hf
  obtain ⟨-, -, l3, l4⟩ := s1.low h
  obtain ⟨-, -, m3, m4⟩ := s2.low h
  have tA : 4 ≤ #A ∨ 4 ≤ #B := by
    rcases s1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ti.symm, ti]
  have tA' : 4 ≤ #A' ∨ 4 ≤ #B' := by
    rcases s2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [tj.symm, tj]
  have nA : #A ≤ 3 → b ∉ A := by
    rcases s1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [n2, n1]
  obtain ⟨y', ya', yb', hy'⟩ : ∃ y', y' ≠ a ∧ y' ≠ b ∧ (y' ∈ A' ∨ y' ∈ B' ∧ #A' = 2) := by
    by_cases q : #A' = 2
    · obtain ⟨y, hy, y1, y2⟩ := out2 (A := B') (a := a) (b := b) (by omega)
      exact ⟨y, y1, y2, Or.inr ⟨hy, q⟩⟩
    · obtain ⟨y, hy, y1, y2⟩ := out2 (A := A') (a := a) (b := b) (by omega)
      exact ⟨y, y1, y2, Or.inl hy⟩
  obtain ⟨y, ya, yb, yy, hy⟩ : ∃ y, y ≠ a ∧ y ≠ b ∧ y ≠ y' ∧ (y ∈ A ∨ y ∈ B ∧ #A = 2) := by
    by_cases q : #A = 2
    · obtain ⟨y, hy, y1, y2, y3⟩ := out3 (A := B) (a := a) (b := b) (y := y') (by omega) (by omega)
      exact ⟨y, y1, y2, y3, Or.inr ⟨hy, q⟩⟩
    · obtain ⟨y, hy, y1, y2, y3⟩ := out3 (A := A) (a := a) (b := b) (y := y')
        (fun q hh => nA q hh.2.1) (by omega)
      exact ⟨y, y1, y2, y3, Or.inl hy⟩
  exact yy (hs a b hab a1 a2 b1 b2 y y' ya yb ya' yb' hy hy')

/-- a place with three pairs and two large sides: no far pairs -/
theorem big_near (h : Sys G H S N d c k 2 L) (e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1) {i t : ℕ}
    (hX : 3 ≤ #(S i ∩ S (i + 1))) {z : V} (n1 : 3 ≤ #((S i).erase z))
    (n2 : 3 ≤ #((S (i + 1)).erase z)) (z1 : z ∈ S t) (z2 : z ∈ S (t + 1)) : Near c i t := by
  by_contra hf
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck_c e0 hf
  obtain ⟨-, -, m3, m4⟩ := s2.low h
  have nA : 3 ≤ #(A.erase z) := by
    rcases s1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [n2, n1]
  obtain ⟨y', hy', yz'⟩ := exists_mem_ne (show 1 < #A' by omega) z
  obtain ⟨a, ha, az, ay⟩ := out2 (a := z) (b := y') hX
  obtain ⟨y, hy, ya, yy⟩ := out2 (a := a) (b := y') nA
  rw [mem_erase] at hy
  rw [mem_inter] at ha
  exact yy (hs a z az ha.1 ha.2 z1 z2 y y' ya hy.1 (Ne.symm ay) yz' (Or.inl hy.2) (Or.inl hy'))

theorem has_pair (h : Sys G H S N d c k 2 L) {z : V} (hz : z ∈ H) : ∃ t, z ∈ S t ∧ z ∈ S (t + 1) := by
  have := h.pairs hz
  have := card_pos.2 ⟨z, self_non (G := G) hz⟩
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #(pr S c z) by omega)
  rw [pr, mem_filter] at ht
  exact ⟨t, ht.2⟩

/-- the Main Lemma when all pairs are at three places -/
theorem near_main (h : Sys G H S N d c k 2 L) (e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1) (z : ℕ)
    (hW : ∀ x t, x ∈ S t → x ∈ S (t + 1) → t % c = z % c ∨ t % c = (z + 1) % c ∨
      t % c = (z + 2) % c) : False := by
  have hc := h.hc; have hH := h.hH; have hk := h.hk
  have hl : ∀ x ∈ H, x ∉ (∅ : Finset V) → lm S c x ≤ 1 := by
    intro x _ _
    rw [lm, card_le_one]
    -- the place before a run is not the second place of another
    have no : ∀ a b, x ∉ S a → x ∈ S b → a % c ≠ b % c := fun a b h1 h2 e =>
      h1 ((h.S_eq e).1 ▸ h2)
    have key : ∀ a b, x ∉ S a → x ∈ S (a + 1) → x ∈ S (a + 2) → x ∉ S b → x ∈ S (b + 1) →
        x ∈ S (b + 2) → (a + 1) % c = (b + 1) % c := by
      intro a b a1 a2 a3 b1 b2 b3
      have f1 : ∀ {p q r : ℕ}, p % c = r % c → (q + 1) % c = (r + 1) % c → q % c = p % c :=
        fun e1 e2 => (Nat.ModEq.add_right_cancel' 1 e2).trans e1.symm
      have f2 : ∀ {p r : ℕ}, p % c = r % c → (p + 1) % c = (r + 1) % c := fun e1 =>
        Nat.ModEq.add_right 1 e1
      rcases hW x _ a2 a3 with e1 | e1 | e1 <;> rcases hW x _ b2 b3 with e2 | e2 | e2
      · exact e1.trans e2.symm
      · exact (no b (a + 1) b1 a2 (f1 e1 e2)).elim
      · exact (no b (a + 2) b1 a3 (f1 (f2 e1) e2)).elim
      · exact (no a (b + 1) a1 b2 (f1 e2 e1)).elim
      · exact e1.trans e2.symm
      · exact (no b (a + 1) b1 a2 (f1 e1 e2)).elim
      · exact (no a (b + 2) a1 b3 (f1 (f2 e2) e1)).elim
      · exact (no a (b + 1) a1 b2 (f1 e2 e1)).elim
      · exact e1.trans e2.symm
    intro a ha b hb
    rw [mem_filter, mem_range] at ha hb
    have := key a b ha.2.1 ha.2.2.1 ha.2.2.2 hb.2.1 hb.2.2.1 hb.2.2.2
    have : a ≡ b [MOD c] := Nat.ModEq.add_right_cancel' 1 this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  have key : ∀ t, z + 3 ≤ t → t ≤ z + 3 + (c - 4) → ∀ x, x ∈ S t → x ∈ S (t + 1) →
      x ∈ (∅ : Finset V) := by
    intro t h1 h2 x x1 x2
    exfalso
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have f : ∀ j, 0 < j → j < c → ∀ w, (w + j) % c ≠ w % c := by
      intro j j1 j2 w e
      have := Nat.ModEq.add_left_cancel' w (show w + j ≡ w + 0 [MOD c] from e)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt j2] at this
      omega
    rcases hW x _ x1 x2 with e | e | e
    · exact f (3 + i) (by omega) (by omega) z (by rw [← add_assoc]; exact e)
    · exact f (2 + i) (by omega) (by omega) (z + 1)
        (by rw [show z + 1 + (2 + i) = z + 3 + i by ring]; exact e)
    · exact f (1 + i) (by omega) (by omega) (z + 2)
        (by rw [show z + 2 + (1 + i) = z + 3 + i by ring]; exact e)
  refine h.main (R := ∅) (Or.inl (by omega)) (fun t => ?_) (by simp) (b := 0) (fun z hz _ => e0 z hz)
    (by rw [card_empty]; omega) key fun t h1 h2 => ?_
  · obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #(S t) by have := h.low t; omega)
    exact ⟨x, hx, by simp⟩
  have hX := key t h1 h2
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #(S t) by have := h.low t; omega)
  obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < #(S (t + 1)) by have := h.low (t + 1); omega)
  have q1 := e0 x (h.sub _ hx)
  have q2 := e0 x' (h.sub _ hx')
  obtain ⟨y, hy, g, -⟩ := h.partner (S := S) (j := t) (x := x) (Q := ∅) (by rw [card_empty]; omega)
  obtain ⟨y', hy', g', -⟩ := h.partner (S := S) (j := t + 1) (x := x') (Q := ∅)
    (by rw [card_empty]; omega)
  have cX : #(S t ∩ S (t + 1)) = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha =>
    notMem_empty a (hX a (mem_inter.1 ha).1 (mem_inter.1 ha).2))
  rcases h.places (R := ∅) (R' := ∅) (b := 0) (l := 1) (by simp) (fun a h1 _ => e0 a h1)
    (by rw [card_empty]; omega) hX hl le_rfl (by simp) hx hy hx' hy' (by simp) (by simp) g g'
    (by rintro rfl; exact notMem_empty _ (hX y hy hy')) (by simp) (by simp) with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · rw [card_empty] at e; omega

theorem three_both (h : Sys G H S N d c k 2 L) (e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1) {i : ℕ}
    (hX : 3 ≤ #(S i ∩ S (i + 1))) (n1 : 4 ≤ #(S i)) (n2 : 4 ≤ #(S (i + 1))) : False := by
  have h0 := h.hc0
  refine h.near_main e0 (i + c - 1) fun x t x1 x2 => ?_
  have q1 := pred_card_le_card_erase (s := S i) (a := x)
  have q2 := pred_card_le_card_erase (s := S (i + 1)) (a := x)
  have e1 : (i + c - 1 + 1) % c = i % c := by rw [show i + c - 1 + 1 = i + c by omega]; simp
  have e2 : (i + c - 1 + 2) % c = (i + 1) % c := by
    rw [show i + c - 1 + 2 = i + 1 + c by omega]; simp
  rcases h.big_near e0 hX (z := x) (by omega) (by omega) x1 x2 with e | e | e
  · exact Or.inr (Or.inl (e.symm.trans e1.symm))
  · exact Or.inr (Or.inr (e.symm.trans e2.symm))
  · exact Or.inl (Nat.ModEq.add_right_cancel' 1 (show t + 1 ≡ i + c - 1 + 1 [MOD c] from
      e.trans e1.symm))

/-- a place with a large side has at most two pairs -/
theorem three_one (h : Sys G H S N d c k 2 L) (e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1) {i : ℕ}
    (ti : 4 ≤ #(S i) ∨ 4 ≤ #(S (i + 1))) : #(S i ∩ S (i + 1)) ≤ 2 := by
  have h0 := h.hc0
  have hH := h.hH; have hk := h.hk
  by_contra hh
  have hX : 3 ≤ #(S i ∩ S (i + 1)) := by omega
  have b1 := card_le_card (inter_subset_left (s₁ := S i) (s₂ := S (i + 1)))
  have b2 := card_le_card (inter_subset_right (s₁ := S i) (s₂ := S (i + 1)))
  by_cases c1 : 4 ≤ #(S i)
  · by_cases c2 : 4 ≤ #(S (i + 1))
    · exact h.three_both e0 hX c1 c2
    -- everybody outside `S (i + 1)` has the pair before
    · have sub : H \ S (i + 1) ⊆ S (i + c - 1) ∩ S (i + c - 1 + 1) := by
        intro z hz
        rw [mem_sdiff] at hz
        obtain ⟨t, z1, z2⟩ := h.has_pair hz.1
        have q1 := pred_card_le_card_erase (s := S i) (a := z)
        rcases h.big_near e0 hX (z := z) (by omega) (by rw [erase_eq_of_notMem hz.2]; omega) z1 z2
          with e | e | e
        · exact (hz.2 ((h.S_eq e).2 ▸ z2)).elim
        · exact (hz.2 ((h.S_eq e).1 ▸ z1)).elim
        · have e1 : (i + c - 1 + 1) % c = i % c := by
            rw [show i + c - 1 + 1 = i + c by omega]; simp
          have : t % c = (i + c - 1) % c := Nat.ModEq.add_right_cancel' 1
            (show t + 1 ≡ i + c - 1 + 1 [MOD c] from e.trans e1.symm)
          rw [mem_inter, ← (h.S_eq this).1, ← (h.S_eq this).2]
          exact ⟨z1, z2⟩
      have c3 := card_le_card sub
      have c4 := card_sdiff_add_card_eq_card (h.sub (i + 1))
      have c5 := card_le_card (inter_subset_left (s₁ := S (i + c - 1)) (s₂ := S (i + c - 1 + 1)))
      have c6 := card_le_card (inter_subset_right (s₁ := S (i + c - 1)) (s₂ := S (i + c - 1 + 1)))
      exact h.three_both e0 (i := i + c - 1) (by omega) (by omega) (by omega)
  · have sub : H \ S i ⊆ S (i + 1) ∩ S (i + 1 + 1) := by
      intro z hz
      rw [mem_sdiff] at hz
      obtain ⟨t, z1, z2⟩ := h.has_pair hz.1
      have q1 := pred_card_le_card_erase (s := S (i + 1)) (a := z)
      rcases h.big_near e0 hX (z := z) (by rw [erase_eq_of_notMem hz.2]; omega) (by omega) z1 z2
        with e | e | e
      · exact (hz.2 ((h.S_eq e).1 ▸ z1)).elim
      · rw [mem_inter, (h.S_eq e).1, (h.S_eq e).2]
        exact ⟨z1, z2⟩
      · exact (hz.2 ((h.S_eq e).1 ▸ z2)).elim
    have c3 := card_le_card sub
    have c4 := card_sdiff_add_card_eq_card (h.sub i)
    have c5 := card_le_card (inter_subset_left (s₁ := S (i + 1)) (s₂ := S (i + 1 + 1)))
    have c6 := card_le_card (inter_subset_right (s₁ := S (i + 1)) (s₂ := S (i + 1 + 1)))
    exact h.three_both e0 (i := i + 1) (by omega) (by omega) (by omega)

/-- the pairs at places with a large side belong to at most six points -/
theorem six (h : Sys G H S N d c k 2 L) (e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1) :
    ∃ W : Finset V, #W ≤ 6 ∧ ∀ j, 4 ≤ #(S j) ∨ 4 ≤ #(S (j + 1)) → S j ∩ S (j + 1) ⊆ W := by
  have h0 := h.hc0
  by_cases ex : ∃ i, (4 ≤ #(S i) ∨ 4 ≤ #(S (i + 1))) ∧ (S i ∩ S (i + 1)).Nonempty
  swap
  · push Not at ex
    refine ⟨∅, by simp, fun j hj => ?_⟩
    rw [ex j hj]
  obtain ⟨i, ti, a, ha⟩ := ex
  rw [mem_inter] at ha
  have e1 : (i + c - 1 + 1) % c = i % c := by rw [show i + c - 1 + 1 = i + c by omega]; simp
  have s1 := (h.S_eq e1).1
  -- all places, by position
  have all : ∀ W : Finset V, S i ∩ S (i + 1) ⊆ W → S (i + 1) ∩ S (i + 1 + 1) ⊆ W →
      S (i + c - 1) ∩ S i ⊆ W → (#(S i) ≤ 3 → S i ⊆ W) → (#(S (i + 1)) ≤ 3 → S (i + 1) ⊆ W) →
      ∀ j, 4 ≤ #(S j) ∨ 4 ≤ #(S (j + 1)) → S j ∩ S (j + 1) ⊆ W := by
    intro W w1 w2 w3 w4 w5 j tj
    by_cases hf : Near c i j
    · rcases hf with e | e | e
      · rw [← (h.S_eq e).1, ← (h.S_eq e).2]; exact w1
      · rw [← (h.S_eq e).1, ← (h.S_eq e).2]; exact w2
      · have : j % c = (i + c - 1) % c := Nat.ModEq.add_right_cancel' 1
          (show j + 1 ≡ i + c - 1 + 1 [MOD c] from e.trans e1.symm)
        rw [(h.S_eq this).1, (h.S_eq this).2, s1]; exact w3
    · intro b hb
      rw [mem_inter] at hb
      by_contra hn
      exact h.cross e0 hf ti tj ha.1 ha.2 hb.1 hb.2
        (by rintro rfl; exact hn (w1 (mem_inter.2 ha))) (fun q r => hn (w4 q r))
        (fun q r => hn (w5 q r))
  have x1 := h.three_one e0 ti
  by_cases c1 : 4 ≤ #(S i)
  · have x3 := h.three_one e0 (i := i + c - 1) (Or.inr (s1 ▸ c1))
    rw [s1] at x3
    by_cases c2 : 4 ≤ #(S (i + 1))
    · have x2 := h.three_one e0 (i := i + 1) (Or.inl c2)
      refine ⟨S i ∩ S (i + 1) ∪ S (i + 1) ∩ S (i + 1 + 1) ∪ S (i + c - 1) ∩ S i, ?_, all _ ?_ ?_ ?_
        (fun q => absurd q (by omega)) (fun q => absurd q (by omega))⟩
      · have := card_union_le (S i ∩ S (i + 1) ∪ S (i + 1) ∩ S (i + 1 + 1)) (S (i + c - 1) ∩ S i)
        have := card_union_le (S i ∩ S (i + 1)) (S (i + 1) ∩ S (i + 1 + 1))
        omega
      · exact subset_union_left.trans subset_union_left
      · exact subset_union_right.trans subset_union_left
      · exact subset_union_right
    · refine ⟨S (i + 1) ∪ S (i + c - 1) ∩ S i, ?_, all _ ?_ ?_ ?_
        (fun q => absurd q (by omega)) (fun _ => subset_union_left)⟩
      · have := card_union_le (S (i + 1)) (S (i + c - 1) ∩ S i)
        omega
      · exact inter_subset_right.trans subset_union_left
      · exact inter_subset_left.trans subset_union_left
      · exact subset_union_right
  · have x2 := h.three_one e0 (i := i + 1) (Or.inl (by omega))
    refine ⟨S i ∪ S (i + 1) ∩ S (i + 1 + 1), ?_, all _ ?_ ?_ ?_ (fun _ => subset_union_left)
      (fun q => absurd q (by omega))⟩
    · have := card_union_le (S i) (S (i + 1) ∩ S (i + 1 + 1))
      omega
    · exact inter_subset_left.trans subset_union_left
    · exact subset_union_right
    · exact inter_subset_right.trans subset_union_left

/-- **`u = 2` is impossible.** -/
theorem case_two (h : Sys G H S N d c k 2 L) : False := by
  have hc := h.hc; have hH := h.hH; have hk := h.hk
  by_cases e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1
  swap
  · push Not at e0
    obtain ⟨x, hx, dx⟩ := e0
    obtain ⟨y, hy, yx⟩ := exists_mem_ne dx x
    have hyH := (mem_non.1 hy).1
    have h2 : ({x, y} : Finset V) ⊆ nonN G H y := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨symm_non hx hy, self_non hyH⟩
    have := card_le_card h2
    rw [card_pair yx.symm] at this
    rcases le_total #(nonN G H y) #(nonN G H x) with l | l
    · exact (mem_non.1 hy).2 (h.big_apart le_rfl hx hyH yx.symm (by omega) (by omega) l)
    · exact (mem_non.1 hy).2 (h.big_apart le_rfl hyH hx yx (by omega) (by omega) l).symm
  obtain ⟨W, cW, hW⟩ := h.six e0
  have cN := le_card_sdiff W H
  have e1 : ∑ z ∈ H \ W, #(pr S c z) =
      ∑ t ∈ range c, #{z ∈ H \ W | z ∈ S t ∧ z ∈ S (t + 1)} := by
    simp only [pr, card_filter]; exact sum_comm
  have e2 : ∑ z ∈ H \ W, #(zz S c z) =
      ∑ t ∈ range c, #{z ∈ H \ W | z ∉ S t ∧ z ∉ S (t + 1)} := by
    simp only [zz, card_filter]; exact sum_comm
  have un : ∀ t, (4 ≤ #(S t) ∨ 4 ≤ #(S (t + 1))) → #{z ∈ H \ W | z ∈ S t ∧ z ∈ S (t + 1)} = 0 := by
    intro t hh
    by_contra h0
    obtain ⟨z, hz⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    rw [mem_filter, mem_sdiff] at hz
    exact hz.1.2 (hW t hh (mem_inter.2 hz.2))
  have e3 : ∀ t, #(H \ W) + #{z ∈ H \ W | z ∈ S t ∧ z ∈ S (t + 1)} =
      #{z ∈ H \ W | z ∈ S t} + #{z ∈ H \ W | z ∈ S (t + 1)} +
      #{z ∈ H \ W | z ∉ S t ∧ z ∉ S (t + 1)} := by
    intro t
    rw [card_eq_sum_ones, card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases h1 : z ∈ S t <;> by_cases h2 : z ∈ S (t + 1) <;> simp [h1, h2]
  have e4 : ∀ t, #{z ∈ H \ W | z ∈ S t} ≤ #(S t) := fun t =>
    card_le_card fun z hz => (mem_filter.1 hz).2
  -- outside `W` every point has more pairs than double gaps
  have sum : ∑ z ∈ H \ W, #(zz S c z) + #(H \ W) ≤ ∑ z ∈ H \ W, #(pr S c z) := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hzH := (mem_sdiff.1 hz).1
    have := h.pairs hzH
    have := card_pos.2 ⟨z, self_non (G := G) hzH⟩
    omega
  -- but where there are more pairs than double gaps, few points see the two places
  have loc : ∀ t ∈ range c, #(S t) + #(S (t + 1)) + 7 * #{z ∈ H \ W | z ∈ S t ∧ z ∈ S (t + 1)} ≤
      k + 3 + 7 * #{z ∈ H \ W | z ∉ S t ∧ z ∉ S (t + 1)} := by
    intro t _
    have a1 := e3 t; have a2 := e4 t; have a3 := e4 (t + 1)
    by_cases hh : 4 ≤ #(S t) ∨ 4 ≤ #(S (t + 1))
    · have := un t hh
      have := h.three_one e0 hh
      have := card_union_add_card_inter (S t) (S (t + 1))
      have := card_le_card (union_subset (h.sub t) (h.sub (t + 1)))
      omega
    · omega
  have all := sum_le_sum loc
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← e1, ← e2, sum_const,
    card_range, smul_eq_mul] at all
  have per : ∑ t ∈ range c, #(S (t + 1)) = ∑ t ∈ range c, #(S t) := by
    have h1 := sum_range_succ (fun t => #(S t)) c
    have h2 := sum_range_succ' (fun t => #(S t)) c
    have h3 : S c = S 0 := by have := h.per 0; rwa [zero_add] at this
    rw [h3] at h1
    omega
  have tot : #H * k ≤ ∑ t ∈ range c, #(S t) := by
    have : ∑ t ∈ range c, #(S t) = ∑ z ∈ H, d z := by
      rw [sum_congr rfl fun z hz => h.hd z hz]
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← card_filter]
      congr 1
      ext z
      simp only [mem_filter]
      exact ⟨fun q => ⟨h.sub t q, q⟩, fun q => q.2⟩
    rw [this, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    have := h.deg z hz
    have := card_pos.2 ⟨z, self_non (G := G) hz⟩
    omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 10 := ⟨k - 10, by omega⟩
  obtain rfl : c = 2 * m + 19 := by omega
  rw [show #H = m + 11 by omega] at tot
  rw [per] at all
  have cN' : m + 5 ≤ #(H \ W) := by omega
  nlinarith

/-- **The second half**, but for the case of 17 points outside a cycle of 16. -/
theorem false_of (h : Sys G H S N d c k u L) (hc17 : 17 ≤ c) : False := by
  have h1 := h.one
  rcases Nat.lt_or_ge u 4 with l | l
  · interval_cases u
    exacts [h.case_one, h.case_two, h.case_three]
  · exact h.case_four l hc17

end Sys

end Posa
