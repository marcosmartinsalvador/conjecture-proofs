import conjectures.posa_square_cycle.Three

/-!
The setting for the second half: what is known about the rest `H` of an optimal square cycle with
`c = 2k + 1 - u` points, said only with the sets `S t` of the points of `H` joined to place `t`.
-/

namespace Posa

open Finset Classical

variable {V : Type*}

/-- `x` and the points of `H` not joined to it -/
noncomputable def nonN (G : SimpleGraph V) (H : Finset V) (x : V) : Finset V := {y ∈ H | ¬ G.Adj x y}

/-- in at the pair `t, t+1` of `x`, next point `y` -/
def InE (S : ℕ → Finset V) (N : ℕ → Prop) (x y : V) (t : ℕ) : Prop :=
  x ∈ S t ∧ x ∈ S (t + 1) ∧ (y ∈ S (t + 1) ∨ y ∈ S t ∧ N (t + 1))

/-- out at the pair `t, t+1` of `x`, point before it `y` -/
def OutE (S : ℕ → Finset V) (N : ℕ → Prop) (x y : V) (t : ℕ) : Prop :=
  x ∈ S t ∧ x ∈ S (t + 1) ∧ (y ∈ S t ∨ y ∈ S (t + 1) ∧ N t)

/-- both ends see place `o + 1`, one end sees the place before, one the place after -/
def At (S : ℕ → Finset V) (x y : V) (o : ℕ) : Prop :=
  x ∈ S (o + 1) ∧ y ∈ S (o + 1) ∧ (x ∈ S o ∨ y ∈ S o) ∧ (x ∈ S (o + 2) ∨ y ∈ S (o + 2))

/-- the edges `xy` and `x'y'` have no common end -/
def Apart (x y x' y' : V) : Prop := x ≠ x' ∧ x ≠ y' ∧ y ≠ x' ∧ y ≠ y'

/-- the number of runs of places that `x` sees, of length at least two -/
noncomputable def lm (S : ℕ → Finset V) (c : ℕ) (x : V) : ℕ :=
  #{t ∈ range c | x ∉ S t ∧ x ∈ S (t + 1) ∧ x ∈ S (t + 2)}

structure Sys (G : SimpleGraph V) (H : Finset V) (S : ℕ → Finset V) (N : ℕ → Prop) (d : V → ℕ)
    (c k u L : ℕ) : Prop where
  hc : c + u = 2 * k + 1
  hH : #H + 1 = k + u
  one : 1 ≤ u
  gap : 2 * u ≤ k + 3
  hk : 10 ≤ k
  sub : ∀ t, S t ⊆ H
  per : ∀ t, S (t + c) = S t
  low : ∀ t, u ≤ #(S t)
  full : ∀ t, #(S t) = u → N t
  four : ∀ t x, x ∈ S t → x ∈ S (t + 1) → x ∈ S (t + 2) → x ∉ S (t + 3)
  hd : ∀ x ∈ H, d x = #{t ∈ range c | x ∈ S t}
  deg : ∀ x ∈ H, k + 1 + #(nonN G H x) ≤ d x + u
  nar : ∀ x ∈ H, 3 * d x ≤ 2 * c + 1
  f1 : ∀ x ∈ H, ∀ y ∈ H, ∀ x' ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x' y' → Apart x y x' y' →
    c + 2 ≤ d x + d y → c + 2 ≤ d x' + d y' →
    d x + d y = c + 2 ∧ d x' + d y' = c + 2 ∧ ∃ o, At S x y o ∧ At S x' y' o
  hL : c ≤ 2 * L + 1
  lk : ∀ x ∈ H, ∀ y ∈ H, ∀ x' ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x' y' → Apart x y x' y' →
    #(nonN G H x) ≤ u → #(nonN G H x') ≤ u → ∀ t t', t + 2 ≤ t' → t' ≤ t + 1 + L →
    InE S N x y t → OutE S N x' y' t' → False
  hj : ∀ R ⊆ H, ∀ b, (∀ z ∈ H, z ∉ R → #(nonN G H z) ≤ b + 1) → 3 * b + 7 + #R ≤ #H →
    ∀ e e' a a', 2 ≤ e → e < e' → e' ≤ e + 8 → k ≤ #(S e) + 1 → k ≤ #(S e') + 1 →
    (a ∉ R ∧ a' ∉ R ∧ b + #R + 4 < k ∧ #R + 8 ≤ #H ∨
      23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4) →
    InP S N e a → OutP S N e' a' → a = a'
  nb : ∀ R ⊆ H, ∀ b, (∀ z ∈ H, z ∉ R → #(nonN G H z) ≤ b + 1) → 3 * b + 7 + #R ≤ #H →
    ∀ j, ∀ x ∈ S j, ∀ y ∈ S j, ∀ x' ∈ S (j + 1), ∀ y' ∈ S (j + 1), x ∉ S (j + 1) → x' ∉ S j →
    G.Adj x y → G.Adj x' y' → y ≠ y' → x ∉ R → y ∉ R → x' ∉ R → y' ∉ R →
    k + #(nonN G H x) ≤ #(S j) + lm S c x + 1 ∨ k + #(nonN G H x') ≤ #(S (j + 1)) + lm S c x' + 1 ∨
    u + 2 ≤ #(S j ∩ S (j + 1)) + #R + lm S c x + lm S c x' + (4 * b + 5 + #R - #H)

  nb2 : ∀ R ⊆ H, ∀ b b1 b2, ∀ j, ∀ x ∈ S j, ∀ y ∈ S j, ∀ x' ∈ S (j + 1), ∀ y' ∈ S (j + 1),
    x ∉ S (j + 1) → x' ∉ S j → G.Adj x y → G.Adj x' y' → y ≠ y' → x ∉ R → y ∉ R → x' ∉ R → y' ∉ R →
    (∀ z ∈ H, z ∉ R → z ≠ y → z ≠ y' → #(nonN G H z) ≤ b + 1) → #(nonN G H y) ≤ b1 + 1 →
    #(nonN G H y') ≤ b2 + 1 → 3 * b + 7 + #R ≤ #H → #(nonN G H x) + 2 * b1 + 4 + #R ≤ #H →
    #(nonN G H x') + 2 * b2 + 4 + #R ≤ #H →
    ∀ e, e + 4 + #R ≤ #H →
    e + #(nonN G H x) + #(nonN G H x') + 2 * b1 + 2 * b2 + 7 + 2 * #R ≤ 2 * #H →
    #(nonN G H x) + #(nonN G H x') + 2 * b1 + 2 * b2 + 9 + 2 * #R ≤ 2 * #H →
    k + #(nonN G H x) ≤ #(S j) + lm S c x + 1 ∨ k + #(nonN G H x') ≤ #(S (j + 1)) + lm S c x' + 1 ∨
    e + 4 + u + #(nonN G H x) + #(nonN G H x') ≤ #(S j) + #(S (j + 1)) + lm S c x + lm S c x'

/-- the pairs of `x` -/
noncomputable def pr (S : ℕ → Finset V) (c : ℕ) (x : V) : Finset ℕ :=
  {t ∈ range c | x ∈ S t ∧ x ∈ S (t + 1)}

/-- two places in a row that `x` does not see -/
noncomputable def zz (S : ℕ → Finset V) (c : ℕ) (x : V) : Finset ℕ :=
  {t ∈ range c | x ∉ S t ∧ x ∉ S (t + 1)}

namespace Sys

variable {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop} {d : V → ℕ}
  {c k u L : ℕ}

theorem mem_non {x y : V} : y ∈ nonN G H x ↔ y ∈ H ∧ ¬ G.Adj x y := by simp [nonN]

theorem self_non {x : V} (hx : x ∈ H) : x ∈ nonN G H x := mem_non.2 ⟨hx, G.loopless.irrefl x⟩

theorem per_mul (h : Sys G H S N d c k u L) (t n : ℕ) : S (t + n * c) = S t := by
  induction n with
  | zero => simp
  | succ n ih => rw [show t + (n + 1) * c = t + n * c + c by ring, h.per, ih]

theorem mod (h : Sys G H S N d c k u L) (t : ℕ) : S (t % c) = S t := by
  conv_rhs => rw [← Nat.mod_add_div' t c]
  rw [h.per_mul]

theorem mod1 (h : Sys G H S N d c k u L) (t : ℕ) : S (t % c + 1) = S (t + 1) := by
  rw [← h.mod (t % c + 1), Nat.mod_add_mod, h.mod]

theorem hc0 (h : Sys G H S N d c k u L) : 15 ≤ c := by
  have := h.hc; have := h.gap; have := h.hk; omega

theorem mem_pr (h : Sys G H S N d c k u L) {x : V} {t : ℕ} (h1 : x ∈ S t) (h2 : x ∈ S (t + 1)) :
    t % c ∈ pr S c x := by
  have := h.hc0
  exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), by rwa [h.mod], by rwa [h.mod1]⟩

/-- pairs, and double gaps -/
theorem count (h : Sys G H S N d c k u L) {x : V} (hx : x ∈ H) :
    #(pr S c x) + c = 2 * d x + #(zz S c x) := by
  have h0 := h.hc0
  have e1 : ∑ t ∈ range c, (if x ∈ S (t + 1) then 1 else 0) = ∑ t ∈ range c, if x ∈ S t then 1 else 0 := by
    have h1 := sum_range_succ (fun t => if x ∈ S t then 1 else 0) c
    have h2 := sum_range_succ' (fun t => if x ∈ S t then 1 else 0) c
    have h3 : S c = S 0 := by have := h.per 0; rwa [zero_add] at this
    rw [h3] at h1
    omega
  have e2 : ∑ t ∈ range c, ((if x ∈ S t ∧ x ∈ S (t + 1) then 1 else 0) + 1) =
      ∑ t ∈ range c, ((if x ∈ S t then 1 else 0) + (if x ∈ S (t + 1) then 1 else 0) +
        if x ∉ S t ∧ x ∉ S (t + 1) then 1 else 0) := by
    refine sum_congr rfl fun t _ => ?_
    by_cases h1 : x ∈ S t <;> by_cases h2 : x ∈ S (t + 1) <;> simp [h1, h2]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, e1] at e2
  rw [h.hd x hx, pr, zz, card_filter, card_filter, card_filter]
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at e2
  omega

/-- a lower bound for the number of pairs -/
theorem pairs (h : Sys G H S N d c k u L) {x : V} (hx : x ∈ H) :
    1 + 2 * #(nonN G H x) + #(zz S c x) ≤ #(pr S c x) + u := by
  have := h.count hx; have := h.deg x hx; have := h.hc
  omega

/-- the pairs `t` and `t'` are the same or neighbours -/
def Near (c t t' : ℕ) : Prop :=
  t % c = t' % c ∨ (t + 1) % c = t' % c ∨ (t' + 1) % c = t % c

theorem far_dir (h : Sys G H S N d c k u L) {t t' : ℕ} (hf : ¬ Near c t t') :
    ∃ s s', s % c = t % c ∧ s' % c = t' % c ∧
      (s + 2 ≤ s' ∧ s' ≤ s + 1 + L ∨ s' + 2 ≤ s ∧ s ≤ s' + 1 + L) := by
  have h0 := h.hc0
  have h1 := h.hL
  unfold Near at hf
  push Not at hf
  obtain ⟨n1, n2, n3⟩ := hf
  have a1 := Nat.mod_lt t (show 0 < c by omega)
  have a2 := Nat.mod_lt t' (show 0 < c by omega)
  rw [← Nat.mod_add_mod] at n2 n3
  generalize t % c = a at *
  generalize t' % c = b at *
  have m1 : ∀ x, x < c → (x + 1) % c = if x + 1 = c then 0 else x + 1 := by
    intro x hx
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [m1 _ a1] at n2
  rw [m1 _ a2] at n3
  have m2 : ∀ x, x < c → x % c = x ∧ (x + c) % c = x := fun x hx =>
    ⟨Nat.mod_eq_of_lt hx, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]⟩
  rcases Nat.lt_or_ge a b with h2 | h2
  · have h3 : a + 2 ≤ b ∧ b + 2 ≤ a + c := by split_ifs at n2 n3 <;> omega
    by_cases h4 : b ≤ a + 1 + L
    · exact ⟨a, b, (m2 a a1).1, (m2 b a2).1, Or.inl ⟨h3.1, h4⟩⟩
    · exact ⟨a + c, b, (m2 a a1).2, (m2 b a2).1, Or.inr ⟨h3.2, by omega⟩⟩
  · have h3 : b + 2 ≤ a ∧ a + 2 ≤ b + c := by split_ifs at n2 n3 <;> omega
    by_cases h4 : a ≤ b + 1 + L
    · exact ⟨a, b, (m2 a a1).1, (m2 b a2).1, Or.inr ⟨h3.1, h4⟩⟩
    · exact ⟨a, b + c, (m2 a a1).1, (m2 b a2).2, Or.inl ⟨h3.2, by omega⟩⟩

theorem S_eq (h : Sys G H S N d c k u L) {s t : ℕ} (e : s % c = t % c) :
    S s = S t ∧ S (s + 1) = S (t + 1) := by
  rw [← h.mod s, ← h.mod t, ← h.mod1 s, ← h.mod1 t, e]; exact ⟨rfl, rfl⟩

/-- the two places of a pair, in one of the two orders -/
def Flip (S : ℕ → Finset V) (t : ℕ) (A B : Finset V) : Prop :=
  A = S (t + 1) ∧ B = S t ∨ A = S t ∧ B = S (t + 1)

/-- **Two points with far pairs are stuck**: a partner of one is always the partner of the other. -/
theorem stuck_all (h : Sys G H S N d c k u L) {t t' : ℕ} (hf : ¬ Near c t t') :
    ∃ A B A' B', Flip S t A B ∧ Flip S t' A' B' ∧ ∀ a b, a ≠ b →
      #(nonN G H a) ≤ u → #(nonN G H b) ≤ u → a ∈ S t → a ∈ S (t + 1) → b ∈ S t' → b ∈ S (t' + 1) →
      ∀ y y', G.Adj a y → G.Adj b y' → y ≠ b → y' ≠ a →
      (y ∈ A ∨ y ∈ B ∧ #A = u) → (y' ∈ A' ∨ y' ∈ B' ∧ #A' = u) → y = y' := by
  obtain ⟨s, s', e1, e2, h1⟩ := h.far_dir hf
  obtain ⟨p1, p2⟩ := h.S_eq e1
  obtain ⟨q1, q2⟩ := h.S_eq e2
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
      fun a b hab da db a1 a2 b1 b2 y y' g1 g2 g3 g4 k1 k2 => ?_⟩
    by_contra hne
    have hy : y ∈ H := by rcases k1 with k1 | k1; exacts [h.sub _ k1, h.sub _ k1.1]
    have hy' : y' ∈ H := by rcases k2 with k2 | k2; exacts [h.sub _ k2, h.sub _ k2.1]
    refine h.lk a (h.sub _ a1) y hy b (h.sub _ b1) y' hy' g1 g2 ⟨hab, g4.symm, g3, hne⟩ da db
      s s' h1 h2 ?_ ?_
    · rw [InE, p1, p2]; exact ⟨a1, a2, k1.imp id fun h' => ⟨h'.1, h.full _ (p2 ▸ h'.2)⟩⟩
    · rw [OutE, q1, q2]; exact ⟨b1, b2, k2.imp id fun h' => ⟨h'.1, h.full _ (q1 ▸ h'.2)⟩⟩
  · refine ⟨_, _, _, _, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
      fun a b hab da db a1 a2 b1 b2 y y' g1 g2 g3 g4 k1 k2 => ?_⟩
    by_contra hne
    have hy : y ∈ H := by rcases k1 with k1 | k1; exacts [h.sub _ k1, h.sub _ k1.1]
    have hy' : y' ∈ H := by rcases k2 with k2 | k2; exacts [h.sub _ k2, h.sub _ k2.1]
    refine h.lk b (h.sub _ b1) y' hy' a (h.sub _ a1) y hy g2 g1
      ⟨hab.symm, Ne.symm g3, g4, Ne.symm hne⟩ db da s' s h1 h2 ?_ ?_
    · rw [InE, q1, q2]; exact ⟨b1, b2, k2.imp id fun h' => ⟨h'.1, h.full _ (q2 ▸ h'.2)⟩⟩
    · rw [OutE, p1, p2]; exact ⟨a1, a2, k1.imp id fun h' => ⟨h'.1, h.full _ (p1 ▸ h'.2)⟩⟩

theorem stuck (h : Sys G H S N d c k u L) {a b : V} (hab : a ≠ b)
    (da : #(nonN G H a) ≤ u) (db : #(nonN G H b) ≤ u) {t t' : ℕ} (hf : ¬ Near c t t')
    (a1 : a ∈ S t) (a2 : a ∈ S (t + 1)) (b1 : b ∈ S t') (b2 : b ∈ S (t' + 1)) :
    ∃ A B A' B', Flip S t A B ∧ Flip S t' A' B' ∧ ∀ y y', G.Adj a y → G.Adj b y' → y ≠ b → y' ≠ a →
      (y ∈ A ∨ y ∈ B ∧ #A = u) → (y' ∈ A' ∨ y' ∈ B' ∧ #A' = u) → y = y' := by
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck_all hf
  exact ⟨A, B, A', B', s1, s2, hs a b hab da db a1 a2 b1 b2⟩

theorem Flip.low (h : Sys G H S N d c k u L) {t : ℕ} {A B : Finset V} (hs : Flip S t A B) :
    A ⊆ H ∧ B ⊆ H ∧ u ≤ #A ∧ u ≤ #B := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨h.sub _, h.sub _, h.low _, h.low _⟩

/-- a pair of places inside a set of at most `u` points -/
theorem Flip.eq (h : Sys G H S N d c k u L) {t : ℕ} {A B Q : Finset V} (hs : Flip S t A B)
    (hQ : #Q ≤ u) (h1 : A ⊆ Q) (h2 : #A = u → B ⊆ Q) : S t = Q ∧ S (t + 1) = Q := by
  obtain ⟨-, -, l1, l2⟩ := hs.low h
  have e1 : A = Q := eq_of_subset_of_card_le h1 (by omega)
  have e2 : B = Q := eq_of_subset_of_card_le (h2 (by have := card_le_card h1; omega)) (by omega)
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨e2, e1⟩, ⟨e1, e2⟩]

/-- a point outside a small set -/
theorem exists_partner {A Q : Finset V} {b : V} (hA : A ⊆ H) (h1 : #(nonN G H b ∪ Q) < #A) :
    ∃ y ∈ A, G.Adj b y ∧ y ∉ Q := by
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card h1
  simp only [mem_union, mem_non, not_or, not_and, not_not] at hy'
  exact ⟨y, hy, hy'.1 (hA hy), hy'.2⟩

/-- if `b` always has a partner, then `a` has only that one -/
theorem stuck_one (h : Sys G H S N d c k u L) {a b : V} (hab : a ≠ b)
    (da : #(nonN G H a) ≤ u) (db : #(nonN G H b) ≤ u) {t t' : ℕ} (hf : ¬ Near c t t')
    (a1 : a ∈ S t) (a2 : a ∈ S (t + 1)) (b1 : b ∈ S t') (b2 : b ∈ S (t' + 1))
    (hp : #(nonN G H b ∪ {a}) < u) :
    ∃ w ∈ H, G.Adj b w ∧ w ≠ a ∧ (w ∈ S t' ∨ w ∈ S (t' + 1)) ∧ ∃ A B, Flip S t A B ∧
      A ⊆ nonN G H a ∪ {b, w} ∧ (#A = u → B ⊆ nonN G H a ∪ {b, w}) := by
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck hab da db hf a1 a2 b1 b2
  obtain ⟨l1, l2, l3, l4⟩ := s2.low h
  obtain ⟨m1, m2, m3, m4⟩ := s1.low h
  obtain ⟨w, hw, hw1, hw2⟩ := exists_partner (G := G) (b := b) (Q := {a}) l1 (by omega)
  rw [mem_singleton] at hw2
  have key : ∀ y, (y ∈ A ∨ y ∈ B ∧ #A = u) → y ∈ nonN G H a ∪ {b, w} := by
    intro y hy
    have hyH : y ∈ H := by rcases hy with hy | hy; exacts [m1 hy, m2 hy.1]
    simp only [mem_union, mem_non, mem_insert, mem_singleton]
    by_contra hcon
    push Not at hcon
    exact hcon.2.2 (hs y w (hcon.1 hyH) hw1 hcon.2.1 hw2 hy (Or.inl hw))
  refine ⟨w, l1 hw, hw1, hw2, ?_, A, B, s1, fun y hy => key y (Or.inl hy),
    fun hA y hy => key y (Or.inr ⟨hy, hA⟩)⟩
  rcases s2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [Or.inr hw, Or.inl hw]

/-- if `b` always has two partners, then `a` has none -/
theorem stuck_two (h : Sys G H S N d c k u L) {a b : V} (hab : a ≠ b)
    (da : #(nonN G H a) ≤ u) (db : #(nonN G H b) ≤ u) {t t' : ℕ} (hf : ¬ Near c t t')
    (a1 : a ∈ S t) (a2 : a ∈ S (t + 1)) (b1 : b ∈ S t') (b2 : b ∈ S (t' + 1))
    (hp : ∀ w, #(nonN G H b ∪ {a, w}) < u) :
    ∃ A B, Flip S t A B ∧ A ⊆ nonN G H a ∪ {b} ∧ (#A = u → B ⊆ nonN G H a ∪ {b}) := by
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck hab da db hf a1 a2 b1 b2
  obtain ⟨l1, l2, l3, l4⟩ := s2.low h
  obtain ⟨m1, m2, m3, m4⟩ := s1.low h
  have key : ∀ y, (y ∈ A ∨ y ∈ B ∧ #A = u) → y ∈ nonN G H a ∪ {b} := by
    intro y hy
    have hyH : y ∈ H := by rcases hy with hy | hy; exacts [m1 hy, m2 hy.1]
    simp only [mem_union, mem_non, mem_singleton]
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hw1, hw2⟩ := exists_partner (G := G) (b := b) (Q := {a, y}) l1
      (by have := hp y; omega)
    simp only [mem_insert, mem_singleton, not_or] at hw2
    exact hw2.2 (hs y w (hcon.1 hyH) hw1 hcon.2 hw2.1 hy (Or.inl hw)).symm
  exact ⟨A, B, s1, fun y hy => key y (Or.inl hy), fun hA y hy => key y (Or.inr ⟨hy, hA⟩)⟩

end Sys

end Posa
