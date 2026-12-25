import conjectures.posa_square_cycle.Sys

/-!
**Two light points have no far pairs** (`u ≥ 3`, light: at most `u - 3` points are not joined to it).
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

/-- edges inside two places that are far apart have a common end -/
theorem lk_full (h : Sys G H S N d c k u L) {t t' : ℕ} (hf : ¬ Near c t t') {Q Q' : Finset V}
    (q1 : S t = Q) (q2 : S (t + 1) = Q) (q1' : S t' = Q') (q2' : S (t' + 1) = Q')
    {x y x' y' : V} (hx : x ∈ Q) (hy : y ∈ Q) (hx' : x' ∈ Q') (hy' : y' ∈ Q') (g : G.Adj x y)
    (g' : G.Adj x' y') (ha : Apart x y x' y') (dx : #(nonN G H x) ≤ u) (dx' : #(nonN G H x') ≤ u) :
    False := by
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck_all hf
  refine ha.2.2.2 (hs x x' ha.1 dx dx' (q1 ▸ hx) (q2 ▸ hx) (q1' ▸ hx') (q2' ▸ hx') y y' g g'
    ha.2.2.1 ha.2.1.symm (Or.inl ?_) (Or.inl ?_))
  · rcases s1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [q2 ▸ hy, q1 ▸ hy]
  · rcases s2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [q2' ▸ hy', q1' ▸ hy']

/-- first step: the points that see the two places -/
theorem light_one (h : Sys G H S N d c k u L) {a b : V} (hab : a ≠ b)
    (da : #(nonN G H a) + 2 ≤ u) (db : #(nonN G H b) + 2 ≤ u) {t t' : ℕ} (hf : ¬ Near c t t')
    (a1 : a ∈ S t) (a2 : a ∈ S (t + 1)) (b1 : b ∈ S t') (b2 : b ∈ S (t' + 1)) :
    ∃ w, S t = nonN G H a ∪ {b, w} ∧ S (t + 1) = nonN G H a ∪ {b, w} ∧
      S t' = nonN G H b ∪ {a, w} ∧ S (t' + 1) = nonN G H b ∪ {a, w} := by
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck hab (by omega) (by omega) hf a1 a2 b1 b2
  obtain ⟨l1, l2, l3, l4⟩ := s1.low h
  obtain ⟨m1, m2, m3, m4⟩ := s2.low h
  have c1 := card_union_le (nonN G H a) {b}
  have c2 := card_union_le (nonN G H b) {a}
  rw [card_singleton] at c1 c2
  obtain ⟨w, w1, w2, w3⟩ := exists_partner (G := G) (b := a) (Q := {b}) l1 (by omega)
  obtain ⟨w', w1', w2', w3'⟩ := exists_partner (G := G) (b := b) (Q := {a}) m1 (by omega)
  rw [mem_singleton] at w3 w3'
  obtain rfl := hs w w' w2 w2' w3 w3' (Or.inl w1) (Or.inl w1')
  have key : ∀ y, (y ∈ A ∨ y ∈ B ∧ #A = u) → y ∈ nonN G H a ∪ {b, w} := by
    intro y hy
    have hyH : y ∈ H := by rcases hy with hy | hy; exacts [l1 hy, l2 hy.1]
    simp only [mem_union, mem_non, mem_insert, mem_singleton]
    by_contra hcon
    push Not at hcon
    exact hcon.2.2 (hs y w (hcon.1 hyH) w2' hcon.2.1 w3' hy (Or.inl w1'))
  have key' : ∀ y, (y ∈ A' ∨ y ∈ B' ∧ #A' = u) → y ∈ nonN G H b ∪ {a, w} := by
    intro y hy
    have hyH : y ∈ H := by rcases hy with hy | hy; exacts [m1 hy, m2 hy.1]
    simp only [mem_union, mem_non, mem_insert, mem_singleton]
    by_contra hcon
    push Not at hcon
    exact hcon.2.2 (hs w y w2 (hcon.1 hyH) w3 hcon.2.1 (Or.inl w1) hy).symm
  have k1 := card_union_le (nonN G H a) {b, w}
  have k2 := card_union_le (nonN G H b) {a, w}
  have k3 := card_le_two (a := b) (b := w)
  have k4 := card_le_two (a := a) (b := w)
  obtain ⟨r1, r2⟩ := s1.eq h (by omega) (fun y hy => key y (Or.inl hy))
    (fun hA y hy => key y (Or.inr ⟨hy, hA⟩))
  obtain ⟨r3, r4⟩ := s2.eq h (by omega) (fun y hy => key' y (Or.inl hy))
    (fun hA y hy => key' y (Or.inr ⟨hy, hA⟩))
  exact ⟨w, r1, r2, r3, r4⟩

/-- second step: the same `u` points at both pairs -/
theorem light_two (h : Sys G H S N d c k u L) {a b : V} (hab : a ≠ b)
    (da : #(nonN G H a) + 2 ≤ u) (db : #(nonN G H b) + 2 ≤ u) {t t' : ℕ} (hf : ¬ Near c t t')
    (a1 : a ∈ S t) (a2 : a ∈ S (t + 1)) (b1 : b ∈ S t') (b2 : b ∈ S (t' + 1)) :
    ∃ w Q, S t = Q ∧ S (t + 1) = Q ∧ S t' = Q ∧ S (t' + 1) = Q ∧ Q = nonN G H a ∪ {b, w} ∧
      Q = nonN G H b ∪ {a, w} ∧ G.Adj a b ∧ G.Adj a w ∧ G.Adj b w ∧ #Q = u := by
  obtain ⟨w, r1, r2, r3, r4⟩ := h.light_one hab da db hf a1 a2 b1 b2
  have hw : w ∈ H := h.sub t (by rw [r1]; simp)
  have ha := h.sub _ a1
  have hb := h.sub _ b1
  have big : ∀ x y z : V, #(nonN G H x) + 2 ≤ u → u ≤ #(nonN G H x ∪ {y, z}) →
      y ∉ nonN G H x ∧ z ∉ nonN G H x := by
    intro x y z h1 h2
    constructor
    · intro h3
      have : nonN G H x ∪ {y, z} ⊆ nonN G H x ∪ {z} := by
        intro v; simp only [mem_union, mem_insert, mem_singleton]
        rintro (h | rfl | rfl) <;> tauto
      have := (card_le_card this).trans (card_union_le _ _)
      rw [card_singleton] at this; omega
    · intro h3
      have : nonN G H x ∪ {y, z} ⊆ nonN G H x ∪ {y} := by
        intro v; simp only [mem_union, mem_insert, mem_singleton]
        rintro (h | rfl | rfl) <;> tauto
      have := (card_le_card this).trans (card_union_le _ _)
      rw [card_singleton] at this; omega
  obtain ⟨g1, g2⟩ := big a b w da (r1 ▸ h.low t)
  obtain ⟨-, g3⟩ := big b a w db (r3 ▸ h.low t')
  simp only [mem_non, not_and, not_not] at g1 g2 g3
  have g1 := g1 hb
  have g2 := g2 hw
  have g3 := g3 hw
  have e1 : ∀ y ∈ nonN G H a, y ∈ nonN G H b ∪ {a, w} := by
    intro y hy
    by_cases hya : y = a
    · simp [hya]
    by_contra hy'
    simp only [mem_union, mem_non, mem_insert, mem_singleton, not_or, not_and, not_not] at hy'
    have hyH := (mem_non.1 hy).1
    exact h.lk_full hf r1 r2 r3 r4 (x := b) (y := y) (x' := a) (y' := w) (by simp)
      (mem_union_left _ hy) (by simp) (by simp) (hy'.1 hyH) g2
      ⟨hab.symm, G.ne_of_adj g3, hya, hy'.2.2⟩ (by omega) (by omega)
  have e2 : ∀ y ∈ nonN G H b, y ∈ nonN G H a ∪ {b, w} := by
    intro y hy
    by_cases hya : y = b
    · simp [hya]
    by_contra hy'
    simp only [mem_union, mem_non, mem_insert, mem_singleton, not_or, not_and, not_not] at hy'
    have hyH := (mem_non.1 hy).1
    exact h.lk_full hf r1 r2 r3 r4 (x := b) (y := w) (x' := a) (y' := y) (by simp)
      (by simp) (by simp) (mem_union_left _ hy) g3 (hy'.1 hyH)
      ⟨hab.symm, Ne.symm hya, (G.ne_of_adj g2).symm, Ne.symm hy'.2.2⟩ (by omega) (by omega)
  have e3 : nonN G H b ∪ {a, w} = nonN G H a ∪ {b, w} := by
    refine subset_antisymm (union_subset e2 ?_) (union_subset e1 ?_)
    · intro v; simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact mem_union_left _ (self_non ha)
      · simp
    · intro v; simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact mem_union_left _ (self_non hb)
      · simp
  refine ⟨w, _, r1, r2, r3.trans e3, r4.trans e3, rfl, e3.symm, g1, g2, g3, ?_⟩
  have k1 := card_union_le (nonN G H a) {b, w}
  have k3 := card_le_two (a := b) (b := w)
  have := h.low t
  rw [r1] at this
  omega

/-- a point that does not see the two places and has a pair is heavy -/
theorem light_out (h : Sys G H S N d c k u L) {a b w : V} {Q : Finset V} {t s : ℕ} (hab : a ≠ b)
    (da : #(nonN G H a) + 2 ≤ u) (db : #(nonN G H b) + 2 ≤ u) (r1 : S t = Q) (r2 : S (t + 1) = Q)
    (haQ : a ∈ Q) (hbQ : b ∈ Q) (hwQ : w ∈ Q) (g1 : G.Adj a b) (g2 : G.Adj a w) (g3 : G.Adj b w)
    {z : V} (hz : z ∉ Q) (z1 : z ∈ S s) (z2 : z ∈ S (s + 1)) : u ≤ #(nonN G H z) := by
  by_contra hlt
  have hf : ¬ Near c t s := by
    rintro (e | e | e)
    · exact hz (r1 ▸ (h.S_eq e).1 ▸ z1)
    · exact hz (r2 ▸ (h.S_eq e).1 ▸ z1)
    · exact hz (r1 ▸ (h.S_eq e).1 ▸ z2)
  obtain ⟨A, B, A', B', s1, s2, hs⟩ := h.stuck_all hf
  obtain ⟨m1, m2, m3, m4⟩ := s2.low h
  have hA : A = Q := by
    rcases s1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [r2, r1]
  have hzH := h.sub _ z1
  have : A' ⊆ nonN G H z := by
    intro y hy
    rw [mem_non]
    refine ⟨m1 hy, fun hzy => ?_⟩
    have q1 := fun y1 (g : G.Adj a y1) (q : y1 ∈ Q) (hya : y ≠ a) =>
      hs a z (fun e => hz (e ▸ haQ)) (by omega) (by omega) (r1 ▸ haQ) (r2 ▸ haQ) z1 z2 y1 y g hzy
        (fun e => hz (e ▸ q)) hya (Or.inl (hA ▸ q)) (Or.inl hy)
    have q2 := fun y1 (g : G.Adj b y1) (q : y1 ∈ Q) (hyb : y ≠ b) =>
      hs b z (fun e => hz (e ▸ hbQ)) (by omega) (by omega) (r1 ▸ hbQ) (r2 ▸ hbQ) z1 z2 y1 y g hzy
        (fun e => hz (e ▸ q)) hyb (Or.inl (hA ▸ q)) (Or.inl hy)
    by_cases hya : y = a
    · have hyb : y ≠ b := hya ▸ hab
      exact hyb.symm (by
        have := q2 w g3 hwQ hyb
        exact absurd (this.trans hya) (G.ne_of_adj g2).symm)
    · have e1 := q1 b g1 hbQ hya
      have e2 := q1 w g2 hwQ hya
      exact G.ne_of_adj g3 (e1.trans e2.symm)
  have := card_le_card this
  omega

theorem symm_non {x y : V} (hx : x ∈ H) (h : y ∈ nonN G H x) : x ∈ nonN G H y :=
  mem_non.2 ⟨hx, fun g => (mem_non.1 h).2 g.symm⟩

/-- the last case, `u = 5`: from place `r + 2` on, all points outside `Q` take turns -/
theorem light_turns (h : Sys G H S N d c k u L) {Q : Finset V} {r : ℕ} (hQ : #Q = u) (h5 : u ≤ 5)
    (hb : ∀ n ∈ H, n ∉ Q → #(nonN G H n) ≤ 0 + 1)
    (r2 : S (r + 1) = Q) (hQH : Q ⊆ H) (hp : ∀ n ∈ H, n ∉ Q → ∀ s, n ∈ S s → n ∉ S (s + 1))
    (hz : ∀ n ∈ H, n ∉ Q → ∀ i, 1 ≤ i → i ≤ 7 → n ∉ S (r + i) → n ∈ S (r + i + 1)) : False := by
  have h1 : ∀ n ∈ H, n ∉ Q → n ∉ S (r + 1) := fun n _ h' h'' => h' (r2 ▸ h'')
  have h2 := fun n hn hn' => hz n hn hn' 1 (by omega) (by omega) (h1 n hn hn')
  have h3 := fun n hn hn' => hp n hn hn' _ (h2 n hn hn')
  have h4 := fun n hn hn' => hz n hn hn' 3 (by omega) (by omega) (h3 n hn hn')
  have h5 := fun n hn hn' => hp n hn hn' _ (h4 n hn hn')
  have h6 := fun n hn hn' => hz n hn hn' 5 (by omega) (by omega) (h5 n hn hn')
  have h7 := fun n hn hn' => hp n hn hn' _ (h6 n hn hn')
  have h8 := fun n hn hn' => hz n hn hn' 7 (by omega) (by omega) (h7 n hn hn')
  have hN : ∀ s, (∀ n ∈ H, n ∉ Q → n ∉ S s) → N s := fun s hs => h.full s (by
    have : S s ⊆ Q := fun n hn => by
      by_contra hq
      exact hs n (h.sub _ hn) hq hn
    have := card_le_card this
    have := h.low s
    omega)
  have hH := h.hH
  have hk := h.hk
  have e1 := card_sdiff_add_card_eq_card hQH
  have big : ∀ s, (∀ n ∈ H, n ∉ Q → n ∈ S s) → k ≤ #(S s) + 1 := fun s hs => by
    have : H \ Q ⊆ S s := fun n hn => hs n (mem_sdiff.1 hn).1 (mem_sdiff.1 hn).2
    have := card_le_card this
    omega
  obtain ⟨n, hn, m, hm, hnm⟩ := one_lt_card.1 (show 1 < #(H \ Q) by omega)
  rw [mem_sdiff] at hn hm
  exact hnm (h.hj Q hQH 0 hb (by omega) (r + 4) (r + 6) n m (by omega) (by omega) (by omega)
    (big _ h4) (big _ h6) (Or.inl ⟨hn.2, hm.2, by omega, by omega⟩)
    ⟨h4 n hn.1 hn.2, Or.inr ⟨h2 n hn.1 hn.2, hN _ h3⟩⟩
    ⟨h6 m hm.1 hm.2, Or.inr ⟨h8 m hm.1 hm.2, hN _ h7⟩⟩)

/-- **Light points have no far pairs.** -/
theorem light_far (h : Sys G H S N d c k u L) (hu : 3 ≤ u) {a b : V} (hab : a ≠ b)
    (da : #(nonN G H a) + 2 ≤ u) (db : #(nonN G H b) + 2 ≤ u) {t t' : ℕ}
    (a1 : a ∈ S t) (a2 : a ∈ S (t + 1)) (b1 : b ∈ S t') (b2 : b ∈ S (t' + 1)) : Near c t t' := by
  by_contra hf
  obtain ⟨w, Q, r1, r2, r3, r4, qa, qb, g1, g2, g3, hQ⟩ := h.light_two hab da db hf a1 a2 b1 b2
  have hc := h.hc; have hk := h.hk; have hH := h.hH; have hc0 := h.hc0
  have haH := h.sub _ a1
  have hbH := h.sub _ b1
  have haQ : a ∈ Q := r1 ▸ a1
  have hbQ : b ∈ Q := r3 ▸ b1
  have hwQ : w ∈ Q := by rw [qa]; simp
  have hQH : Q ⊆ H := r1 ▸ h.sub t
  have na : #(nonN G H a) + 2 = u := by
    have k1 := card_union_le (nonN G H a) {b, w}
    have k3 := card_le_two (a := b) (b := w)
    rw [← qa] at k1; omega
  have nb : #(nonN G H b) + 2 = u := by
    have k1 := card_union_le (nonN G H b) {a, w}
    have k3 := card_le_two (a := a) (b := w)
    rw [← qb] at k1; omega
  have ea := h.deg a haH
  have eb := h.deg b hbH
  have oa : ∀ z ∈ H, z ∉ Q → G.Adj a z := fun z hz hz' => by
    by_contra hh; exact hz' (qa ▸ mem_union_left _ (mem_non.2 ⟨hz, hh⟩))
  have ob : ∀ z ∈ H, z ∉ Q → G.Adj b z := fun z hz hz' => by
    by_contra hh; exact hz' (qb ▸ mem_union_left _ (mem_non.2 ⟨hz, hh⟩))
  have out := fun z (hz : z ∉ Q) s z1 z2 =>
    h.light_out (s := s) (z := z) hab da db r1 r2 haQ hbQ hwQ g1 g2 g3 hz z1 z2
  have zz1 : ∀ z, z ∉ Q → t % c ∈ zz S c z ∧ t' % c ∈ zz S c z := fun z hz => by
    simp only [zz, mem_filter, mem_range, h.mod, h.mod1, r1, r2, r3, r4]
    exact ⟨⟨Nat.mod_lt _ (by omega), hz, hz⟩, Nat.mod_lt _ (by omega), hz, hz⟩
  have hne : t % c ≠ t' % c := fun e => hf (Or.inl e)
  have zz2 : ∀ z, z ∉ Q → 2 ≤ #(zz S c z) := fun z hz => by
    rw [← card_pair hne]
    refine card_le_card ?_
    simp only [insert_subset_iff, singleton_subset_iff]
    exact zz1 z hz
  have e1 := card_sdiff_add_card_eq_card hQH
  rcases Nat.lt_or_ge u 5 with h5 | h5
  · -- `u = 3, 4`
    have heavy : ∀ z ∈ H, z ∉ Q → u ≤ #(nonN G H z) := fun z hz hz' => by
      have := h.pairs hz
      have := zz2 z hz'
      have := card_pos.2 ⟨z, self_non (G := G) hz⟩
      obtain ⟨s, hs⟩ := card_pos.1 (show 0 < #(pr S c z) by omega)
      rw [pr, mem_filter] at hs
      exact out z hz' s hs.2.1 hs.2.2
    have key : ∀ z ∈ H, z ∉ Q → ∀ z' ∈ H, z' ∉ Q → z ≠ z' → d z + d a = c + 2 := by
      intro z hz hz1 z' hz' hz1' hzz
      have := heavy z hz hz1; have := heavy z' hz' hz1'
      have := h.deg z hz; have := h.deg z' hz'
      exact (h.f1 z hz a haH z' hz' b hbH (oa z hz hz1).symm (ob z' hz' hz1').symm
        ⟨hzz, fun e => hz1 (e ▸ hbQ), fun e => hz1' (e ▸ haQ), hab⟩ (by omega) (by omega)).1
    obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #(H \ Q) by omega)
    rw [mem_sdiff] at hz
    have dz := h.deg z hz.1
    obtain ⟨z', hz', hzz'⟩ := exists_mem_ne (show 1 < #(H \ Q) by omega) z
    rw [mem_sdiff] at hz'
    have k1 := key z hz.1 hz.2 z' hz'.1 hz'.2 hzz'.symm
    have k2 := heavy z hz.1 hz.2
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card
      (show #(nonN G H z) < #(H \ Q) by omega)
    rw [mem_sdiff] at hy
    have gzy : G.Adj z y := by by_contra hh; exact hy' (mem_non.2 ⟨hy.1, hh⟩)
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card
      (show #({z, y} : Finset V) < #(H \ Q) by have := card_le_two (a := z) (b := y); omega)
    rw [mem_sdiff] at hx
    simp only [mem_insert, mem_singleton, not_or] at hx'
    have := heavy y hy.1 hy.2; have := heavy x hx.1 hx.2
    have := h.deg y hy.1; have := h.deg x hx.1
    have := (h.f1 z hz.1 y hy.1 x hx.1 a haH gzy (oa x hx.1 hx.2).symm
      ⟨Ne.symm hx'.1, fun e => hz.2 (e ▸ haQ), Ne.symm hx'.2, fun e => hy.2 (e ▸ haQ)⟩
      (by omega) (by omega)).1
    omega
  · -- `u ≥ 5`
    obtain ⟨e, he, he'⟩ := exists_mem_notMem_of_card_lt_card
      (show #({a, b, w} : Finset V) < #Q by have := card_le_three (a := a) (b := b) (c := w); omega)
    simp only [mem_insert, mem_singleton, not_or] at he'
    have heH := hQH he
    have n1 : e ∈ nonN G H a := by
      have := he
      rw [qa] at this
      simpa [he'.1, he'.2.1, he'.2.2] using this
    have n2 : e ∈ nonN G H b := by
      have := he
      rw [qb] at this
      simpa [he'.1, he'.2.1, he'.2.2] using this
    have qe : Q ⊆ nonN G H e := by
      intro y hy
      rw [mem_non]
      refine ⟨hQH hy, fun gey => ?_⟩
      have ya : y ≠ a := fun q => (mem_non.1 n1).2 (q ▸ gey).symm
      have yb : y ≠ b := fun q => (mem_non.1 n2).2 (q ▸ gey).symm
      by_cases c1 : #(nonN G H e) ≤ u
      · exact h.lk_full hf r1 r2 r3 r4 he hy haQ hbQ gey g1 ⟨he'.1, he'.2.1, ya, yb⟩ c1 (by omega)
      by_cases c2 : #(nonN G H y) ≤ u
      · exact h.lk_full hf r1 r2 r3 r4 hy he haQ hbQ gey.symm g1 ⟨ya, yb, he'.1, he'.2.1⟩ c2
          (by omega)
      have := h.deg e heH; have := h.deg y (hQH hy)
      have := (h.f1 e heH y (hQH hy) a haH b hbH gey g1 ⟨he'.1, he'.2.1, ya, yb⟩ (by omega)
        (by omega)).1
      omega
    have c1 := card_le_card qe
    have de := h.deg e heH
    have re := h.nar e heH
    have all : ∀ n ∈ H, G.Adj e n → d e + d n = c + 2 ∧ d a + d b = c + 2 ∧ k + 2 ≤ d n + u := by
      intro n hn gen
      have hnQ : n ∉ Q := fun q => (mem_non.1 (qe q)).2 gen
      have := h.deg n hn
      have := card_pos.2 ⟨n, self_non (G := G) hn⟩
      have := h.f1 e heH n hn a haH b hbH gen g1 ⟨he'.1, he'.2.1, fun q => hnQ (q ▸ haQ),
        fun q => hnQ (q ▸ hbQ)⟩ (by omega) (by omega)
      exact ⟨this.1, this.2.1, by omega⟩
    obtain ⟨n, hn, hn'⟩ := exists_mem_notMem_of_card_lt_card
      (show #(nonN G H e) < #H by omega)
    obtain ⟨-, k1, -⟩ := all n hn (by by_contra hh; exact hn' (mem_non.2 ⟨hn, hh⟩))
    obtain rfl : u = 5 := by omega
    have qe' : Q = nonN G H e := eq_of_subset_of_card_le qe (by
      obtain ⟨k2, -, k3⟩ := all n hn (by by_contra hh; exact hn' (mem_non.2 ⟨hn, hh⟩))
      omega)
    have row : ∀ n ∈ H, n ∉ Q → #(pr S c n) = 0 ∧ #(zz S c n) = 2 := by
      intro n hn hnQ
      obtain ⟨k2, -, k3⟩ := all n hn (by
        by_contra hh; exact hnQ (qe' ▸ mem_non.2 ⟨hn, hh⟩))
      have k4 := h.count hn
      have k5 := h.deg n hn
      have k6 : #(pr S c n) = 0 := by
        by_contra hh
        obtain ⟨s, hs⟩ := card_pos.1 (Nat.pos_of_ne_zero hh)
        rw [pr, mem_filter] at hs
        have := out n hnQ s hs.2.1 hs.2.2
        omega
      exact ⟨k6, by omega⟩
    have one1 : ∀ n ∈ H, n ∉ Q → #(nonN G H n) ≤ 0 + 1 := fun n hn hnQ => by
      have := h.pairs hn
      have := row n hn hnQ
      omega
    have hp : ∀ n ∈ H, n ∉ Q → ∀ s, n ∈ S s → n ∉ S (s + 1) := fun n hn hnQ s h1 h2 => by
      have := card_pos.2 ⟨_, h.mem_pr h1 h2⟩
      have := (row n hn hnQ).1
      omega
    have hz : ∀ n ∈ H, n ∉ Q → ∀ s, n ∉ S s → s % c ≠ t % c → s % c ≠ t' % c → n ∈ S (s + 1) := by
      intro n hn hnQ s h1 h2 h3
      by_contra h4
      have h5 : ({s % c, t % c, t' % c} : Finset ℕ) ⊆ zz S c n := by
        simp only [insert_subset_iff, singleton_subset_iff]
        refine ⟨?_, zz1 n hnQ⟩
        simp only [zz, mem_filter, mem_range, h.mod, h.mod1]
        exact ⟨Nat.mod_lt _ (by omega), h1, h4⟩
      have h6 := card_le_card h5
      rw [card_eq_three.2 ⟨_, _, _, h2, h3, hne, rfl⟩, (row n hn hnQ).2] at h6
      omega
    have self : ∀ r i, 1 ≤ i → i ≤ 7 → (r + i) % c ≠ r % c := by
      intro r i h1 h2 h3
      have : (r + i) ≡ r + 0 [MOD c] := h3
      have := Nat.ModEq.add_left_cancel' r this
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
      omega
    by_cases h6 : ∀ i, 1 ≤ i → i ≤ 7 → (t + i) % c ≠ t' % c
    · exact h.light_turns hQ le_rfl one1 r2 hQH hp fun n hn hnQ i h1 h2 h3 =>
        hz n hn hnQ _ h3 (self t i h1 h2) (h6 i h1 h2)
    · push Not at h6
      obtain ⟨i, i1, i2, i3⟩ := h6
      refine h.light_turns hQ le_rfl one1 r4 hQH hp fun n hn hnQ j h1 h2 h3 =>
        hz n hn hnQ _ h3 (fun h4 => ?_) (self t' j h1 h2)
      have h7 : t + (i + j) ≡ t + 0 [MOD c] := by
        rw [Nat.ModEq, ← add_assoc, Nat.add_mod, i3, ← Nat.add_mod, h4, add_zero]
      have := Nat.ModEq.add_left_cancel' t h7
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
      omega

end Sys

end Posa
