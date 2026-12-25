import Mathlib

/-!
**Main Lemma.** The rest `H` of an optimal square cycle, `S t` the points of `H` joined to place `t`.
A place is big if all but at most `u` points of `H` see it. If only the points of a small set `R` see
two neighbouring places, and every second place is big, then three big places in a row give a way in
and a way out at two different points.
-/

namespace Posa

open Finset

variable {V : Type*} [DecidableEq V]

/-- `a` can be the first point after place `e` -/
def InP (S : ℕ → Finset V) (N : ℕ → Prop) (e : ℕ) (a : V) : Prop :=
  a ∈ S e ∧ (a ∈ S (e - 1) ∨ a ∈ S (e - 2) ∧ N (e - 1))

/-- `a` can be the last point before place `e` -/
def OutP (S : ℕ → Finset V) (N : ℕ → Prop) (e : ℕ) (a : V) : Prop :=
  a ∈ S e ∧ (a ∈ S (e + 1) ∨ a ∈ S (e + 2) ∧ N (e + 1))

section
variable {H R : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop} {k u l r : ℕ}

theorem rest_of_big (hH : #H + 1 = k + u) (hS : ∀ t, S t ⊆ H) (hu : ∀ t, u ≤ #(S t))
    (hN : ∀ t, #(S t) = u → N t) {e e' : ℕ} (he : k ≤ #(S e) + 1)
    (h : ∀ x, x ∈ S e → x ∉ S e') : N e' ∧ #(S e') = u ∧ ∀ x ∈ H, x ∉ S e' → x ∈ S e := by
  have h1 : Disjoint (S e) (S e') := disjoint_left.2 fun x h1 h2 => h x h1 h2
  have h2 := card_union_of_disjoint h1
  have h3 : S e ∪ S e' ⊆ H := union_subset (hS _) (hS _)
  have h4 := card_le_card h3
  have h5 := hu e'
  have h6 : #(S e') = u := by omega
  refine ⟨hN _ h6, h6, fun x hx hx' => ?_⟩
  have h7 : S e ∪ S e' = H := eq_of_subset_of_card_le h3 (by omega)
  rw [← h7, mem_union] at hx
  exact hx.resolve_right hx'

theorem exists_out (hH : #H + 1 = k + u) (hS : ∀ t, S t ⊆ H) (hu : ∀ t, u ≤ #(S t))
    (hN : ∀ t, #(S t) = u → N t) {e : ℕ} (he : k ≤ #(S e) + 1)
    (hR : ∀ x, x ∈ S (e + 1) → x ∈ S (e + 2) → x ∈ R) (ho : ∃ x ∈ S (e + 2), x ∉ R) :
    ∃ a, OutP S N e a := by
  by_cases h : ∃ x, x ∈ S e ∧ x ∈ S (e + 1)
  · obtain ⟨x, h1, h2⟩ := h; exact ⟨x, h1, Or.inl h2⟩
  push Not at h
  obtain ⟨h1, -, h3⟩ := rest_of_big hH hS hu hN he h
  obtain ⟨x, h4, h5⟩ := ho
  have h6 : x ∉ S (e + 1) := fun h => h5 (hR x h h4)
  exact ⟨x, h3 x (hS _ h4) h6, Or.inr ⟨h4, h1⟩⟩

theorem exists_in (hH : #H + 1 = k + u) (hS : ∀ t, S t ⊆ H) (hu : ∀ t, u ≤ #(S t))
    (hN : ∀ t, #(S t) = u → N t) {e : ℕ} (he : k ≤ #(S e) + 1)
    (hR : ∀ x, x ∈ S (e - 2) → x ∈ S (e - 1) → x ∈ R) (ho : ∃ x ∈ S (e - 2), x ∉ R) :
    ∃ a, InP S N e a := by
  by_cases h : ∃ x, x ∈ S e ∧ x ∈ S (e - 1)
  · obtain ⟨x, h1, h2⟩ := h; exact ⟨x, h1, Or.inl h2⟩
  push Not at h
  obtain ⟨h1, -, h3⟩ := rest_of_big hH hS hu hN he h
  obtain ⟨x, h4, h5⟩ := ho
  have h6 : x ∉ S (e - 1) := fun h => h5 (hR x h4 h)
  exact ⟨x, h3 x (hS _ h4) h6, Or.inr ⟨h4, h1⟩⟩

omit [DecidableEq V] in
/-- the next big place -/
theorem next_big (h4 : ∀ t x, x ∈ S t → x ∈ S (t + 1) → x ∈ S (t + 2) → x ∉ S (t + 3))
    {n : ℕ} (hB : ∀ t, n ≤ t → t ≤ n + 2 → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1 ∨
      R.Nonempty ∧ #R + 2 ≤ u ∧ ∀ x ∈ R, x ∈ S t ∧ x ∈ S (t + 1)) :
    ∃ e, n ≤ e ∧ e ≤ n + 3 ∧ k ≤ #(S e) + 1 ∧ ∀ t, n ≤ t → t < e → #(S t) + 1 < k := by
  by_cases h0 : k ≤ #(S n) + 1
  · exact ⟨n, le_rfl, by omega, h0, fun t _ _ => by omega⟩
  by_cases h1 : k ≤ #(S (n + 1)) + 1
  · exact ⟨n + 1, by omega, by omega, h1, fun t _ _ => by
      obtain rfl : t = n := by omega
      omega⟩
  by_cases h2 : k ≤ #(S (n + 2)) + 1
  · refine ⟨n + 2, by omega, by omega, h2, fun t _ _ => ?_⟩
    obtain rfl | rfl : t = n ∨ t = n + 1 := by omega
    all_goals omega
  by_cases h3 : k ≤ #(S (n + 3)) + 1
  · refine ⟨n + 3, by omega, by omega, h3, fun t _ _ => ?_⟩
    obtain rfl | rfl | rfl : t = n ∨ t = n + 1 ∨ t = n + 2 := by omega
    all_goals omega
  exfalso
  obtain ⟨⟨x, hx⟩, -, a1⟩ := ((hB n (by omega) (by omega)).resolve_left h0).resolve_left h1
  obtain ⟨-, -, a3⟩ := ((hB (n + 2) (by omega) (by omega)).resolve_left h2).resolve_left h3
  exact h4 n x (a1 x hx).1 (a1 x hx).2 (a3 x hx).1 (a3 x hx).2

/-- **Main Lemma.** -/
theorem three_big (hH : #H + 1 = k + u) (hk : u + 3 ≤ k) (hS : ∀ t, S t ⊆ H)
    (hu : ∀ t, u ≤ #(S t)) (hN : ∀ t, #(S t) = u → N t)
    (h4 : ∀ t x, x ∈ S t → x ∈ S (t + 1) → x ∈ S (t + 2) → x ∉ S (t + 3))
    (hR : ∀ t, l ≤ t → t ≤ l + r → ∀ x, x ∈ S t → x ∈ S (t + 1) → x ∈ R)
    (ho : ∀ t, l ≤ t → t ≤ l + r + 1 → ∃ x ∈ S t, x ∉ R)
    (hB : ∀ t, l ≤ t → t ≤ l + r → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1 ∨
      R.Nonempty ∧ #R + 2 ≤ u ∧ ∀ x ∈ R, x ∈ S t ∧ x ∈ S (t + 1))
    (hr : 14 ≤ r ∨ 8 ≤ r ∧ ∀ t, l ≤ t → t ≤ l + r → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1)
    (hj : ∀ e e' a a', l + 2 ≤ e → e < e' → e' ≤ e + 8 → e' + 1 ≤ l + r → k ≤ #(S e) + 1 →
      k ≤ #(S e') + 1 → InP S N e a → OutP S N e' a' → a = a') : False := by
  obtain ⟨e1, e2, e3, ⟨a1, a3⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, hr⟩ : ∃ e1 e2 e3,
      (l + 2 ≤ e1 ∧ k ≤ #(S e1) + 1) ∧
      (e1 + 1 ≤ e2 ∧ e2 ≤ e1 + 4 ∧ k ≤ #(S e2) + 1 ∧ ∀ t, e1 + 1 ≤ t → t < e2 → #(S t) + 1 < k) ∧
      e2 + 1 ≤ e3 ∧ e3 ≤ e2 + 4 ∧ k ≤ #(S e3) + 1 ∧ e3 + 1 ≤ l + r := by
    rcases hr with hr | ⟨hr, hB'⟩
    · obtain ⟨e1, a1, a2, a3, -⟩ := next_big (n := l + 2) h4
        fun t h1 h2 => hB t (by omega) (by omega)
      obtain ⟨e2, b1, b2, b3, b4⟩ := next_big (n := e1 + 1) h4
        fun t h1 h2 => hB t (by omega) (by omega)
      obtain ⟨e3, c1, c2, c3, -⟩ := next_big (n := e2 + 1) h4
        fun t h1 h2 => hB t (by omega) (by omega)
      exact ⟨e1, e2, e3, ⟨a1, a3⟩, ⟨b1, by omega, b3, b4⟩, c1, by omega, c3, by omega⟩
    · have nx : ∀ n, l ≤ n → n ≤ l + r → ∃ e, n ≤ e ∧ e ≤ n + 1 ∧ k ≤ #(S e) + 1 ∧
          ∀ t, n ≤ t → t < e → #(S t) + 1 < k := by
        intro n n1 n2
        by_cases h0 : k ≤ #(S n) + 1
        · exact ⟨n, le_rfl, by omega, h0, fun t _ _ => by omega⟩
        · refine ⟨n + 1, by omega, le_rfl, (hB' n n1 n2).resolve_left h0, fun t _ _ => ?_⟩
          obtain rfl : t = n := by omega
          omega
      obtain ⟨e1, a1, a2, a3, -⟩ := nx (l + 2) (by omega) (by omega)
      obtain ⟨e2, b1, b2, b3, b4⟩ := nx (e1 + 1) (by omega) (by omega)
      obtain ⟨e3, c1, c2, c3, -⟩ := nx (e2 + 1) (by omega) (by omega)
      exact ⟨e1, e2, e3, ⟨a1, a3⟩, ⟨b1, by omega, b3, b4⟩, c1, by omega, c3, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, e1 = d + 2 := ⟨e1 - 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, e2 = g + 2 := ⟨e2 - 2, by omega⟩
  -- the one point
  obtain ⟨a, ha⟩ := exists_out hH hS hu hN b3 (hR _ (by omega) (by omega))
    (ho _ (by omega) (by omega))
  obtain ⟨a', ha'⟩ := exists_out hH hS hu hN c3 (hR _ (by omega) (by omega))
    (ho _ (by omega) (by omega))
  obtain ⟨b, hb⟩ := exists_in hH hS hu hN a3 (hR d (by omega) (by omega))
    (ho _ (by omega) (by omega))
  have i1 : ∀ x, InP S N (d + 2) x → x = a := fun x hx =>
    hj _ _ x a (by omega) (by omega) (by omega) (by omega) a3 b3 hx ha
  have e13 : a = a' := (i1 b hb).symm.trans
    (hj _ _ b a' (by omega) (by omega) (by omega) (by omega) a3 c3 hb ha')
  have i2 : ∀ x, InP S N (g + 2) x → x = a := fun x hx => e13 ▸
    hj _ _ x a' (by omega) (by omega) (by omega) (by omega) b3 c3 hx ha'
  have o2 : ∀ x, OutP S N (g + 2) x → x = a := fun x hx => (i1 b hb) ▸
    (hj _ _ b x (by omega) (by omega) (by omega) (by omega) a3 b3 hb hx).symm
  have R1 := hR d (by omega) (by omega)
  have R2 := hR g (by omega) (by omega)
  -- a way in by `a` alone
  have key : ∀ e, k ≤ #(S (e + 2)) + 1 → (∀ x, InP S N (e + 2) x → x = a) →
      (∀ x, x ∈ S e → x ∈ S (e + 1) → x ∈ R) → (∃ x ∈ S e, x ∉ R) → a ∈ R → a ∈ S (e + 1) := by
    intro e h1 h2 h3 h5 h6
    by_contra h7
    have h8 : ∀ x, x ∈ S (e + 2) → x ∉ S (e + 1) := fun x hx hx' =>
      h7 (h2 x ⟨hx, Or.inl hx'⟩ ▸ hx')
    obtain ⟨n1, -, n3⟩ := rest_of_big hH hS hu hN h1 h8
    obtain ⟨x, h9, h10⟩ := h5
    by_cases h11 : x ∈ S (e + 1)
    · exact h10 (h3 x h9 h11)
    · exact h10 (h2 x ⟨n3 x (hS _ h9) h11, Or.inr ⟨h9, n1⟩⟩ ▸ h6)
  have hbig : ∀ s t : ℕ, k ≤ #(S s) + 1 → k ≤ #(S t) + 1 → 2 ≤ #(S s ∩ S t) := by
    intro s t h1 h2
    have := card_union_add_card_inter (S s) (S t)
    have := card_le_card (union_subset (hS s) (hS t))
    omega
  by_cases haR : a ∈ R
  · have p1 := key d a3 i1 R1 (ho _ (by omega) (by omega)) haR
    have p2 := key g b3 i2 R2 (ho _ (by omega) (by omega)) haR
    have p3 : a ∈ S (d + 2) := (i1 b hb) ▸ hb.1
    have p4 : a ∈ S (g + 2) := ha.1
    rcases Nat.lt_or_ge g (d + 2) with h1 | h1
    · obtain rfl : g = d + 1 := by omega
      have p5 : a ∈ S (d + 1 + 3) := by
        by_contra h7
        have h8 : ∀ x, x ∈ S (d + 1 + 2) → x ∉ S (d + 1 + 3) := fun x hx hx' =>
          h7 (o2 x ⟨hx, Or.inl hx'⟩ ▸ hx')
        obtain ⟨n1, -, n3⟩ := rest_of_big hH hS hu hN b3 h8
        obtain ⟨x, h9, h10⟩ := ho (d + 1 + 4) (by omega) (by omega)
        by_cases h11 : x ∈ S (d + 1 + 3)
        · exact h10 (hR _ (by omega) (by omega) x h11 h9)
        · exact h10 (o2 x ⟨n3 x (hS _ h9) h11, Or.inr ⟨h9, n1⟩⟩ ▸ haR)
      exact h4 (d + 1) a p1 p3 p4 p5
    rcases Nat.lt_or_ge g (d + 3) with h2 | h2
    · obtain rfl : g = d + 2 := by omega
      exact h4 (d + 1) a p1 p3 p2 p4
    · have n1 := b4 (d + 3) (by omega) (by omega)
      have n2 := b4 (d + 4) (by omega) (by omega)
      have h3 := hB (d + 3) (by omega) (by omega)
      rw [show d + 3 + 1 = d + 4 by omega] at h3
      obtain ⟨-, -, h3⟩ := (h3.resolve_left (by omega)).resolve_left (by omega)
      exact h4 (d + 1) a p1 p3 (h3 a haR).1 (h3 a haR).2
  · have h8 : ∀ x, x ∈ S (g + 2) → x ∉ S (g + 1) := fun x hx hx' =>
      haR (i2 x ⟨hx, Or.inl hx'⟩ ▸ hR (g + 1) (by omega) (by omega) x hx' hx)
    obtain ⟨n1, -, n3⟩ := rest_of_big hH hS hu hN b3 h8
    have h9 : S g ⊆ insert a R := fun x hx => by
      rw [mem_insert]
      by_cases h11 : x ∈ S (g + 1)
      · exact Or.inr (R2 x hx h11)
      · exact Or.inl (i2 x ⟨n3 x (hS _ hx) h11, Or.inr ⟨hx, n1⟩⟩)
    have h10 := card_le_card h9
    have h11 := card_insert_le a R
    have h12 := hu g
    rcases Nat.lt_or_ge g (d + 2) with h1 | h1
    · obtain rfl : g = d + 1 := by omega
      have h2 := hbig (d + 2) (d + 1 + 2) a3 b3
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #(S (d + 2) ∩ S (d + 1 + 2)) by omega)
      rw [mem_inter] at hx
      exact h8 x hx.2 hx.1
    rcases Nat.lt_or_ge g (d + 3) with h2 | h2
    · obtain rfl : g = d + 2 := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (hbig (d + 2) (d + 2 + 2) a3 b3)
      rw [mem_inter] at hx hy
      exact hxy ((i2 x ⟨hx.2, Or.inr ⟨hx.1, n1⟩⟩).trans (i2 y ⟨hy.2, Or.inr ⟨hy.1, n1⟩⟩).symm)
    · have n1 := b4 (d + 3) (by omega) (by omega)
      have n2 := b4 (d + 4) (by omega) (by omega)
      have h3 := hB (d + 3) (by omega) (by omega)
      rw [show d + 3 + 1 = d + 4 by omega] at h3
      obtain ⟨-, h3, -⟩ := (h3.resolve_left (by omega)).resolve_left (by omega)
      omega

end

end Posa
