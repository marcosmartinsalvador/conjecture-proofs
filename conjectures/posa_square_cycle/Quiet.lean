import conjectures.posa_square_cycle.Top3

/-!
**A heavy point silences the light ones** (`u ≥ 5`), and with it the leftover size: 17 points outside
a cycle of 16.
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

/-- next to a heavy point no light point has a pair -/
theorem quiet_of_top (h : Sys G H S N d c k u L) (hu : 5 ≤ u) {p : V} (hp : p ∈ H)
    (dp : #(nonN G H p) + 1 = u)
    (hT : ∀ x ∈ H, ∀ y ∈ H, x ≠ p → y ≠ p → x ≠ y → u ≤ #(nonN G H x) + 1 → u ≤ #(nonN G H y) + 1 →
      False) {z : V} (hz : z ∈ H) (dz : #(nonN G H z) + 2 ≤ u) : #(pr S c z) = 0 := by
  by_contra hh
  obtain ⟨s, hs⟩ := card_pos.1 (Nat.pos_of_ne_zero hh)
  rw [pr, mem_filter] at hs
  obtain ⟨-, z1, z2⟩ := hs
  have hzp : p ≠ z := by rintro rfl; omega
  have := h.pairs hp
  obtain ⟨t, p1, p2, hf⟩ := h.far_exists (x := p) (by omega) s
  have hf' : ¬ Near c t s := fun n => hf n.symm
  -- points not joined to `p` are light
  have light : ∀ e ∈ nonN G H p, e ≠ p → #(nonN G H e) + 2 ≤ u := by
    intro e he ep
    by_contra hcon
    exact (mem_non.1 he).2 (h.tops_apart (by omega) hp (mem_non.1 he).1 ep.symm (by omega) (by omega))
  have fin : ∀ e ∈ nonN G H p, e ≠ p → e ≠ z → e ∈ S t → e ∈ S (t + 1) → False :=
    fun e he ep ez e1 e2 => hf' (h.light_far (by omega) ez (light e he ep) dz e1 e2 z1 z2)
  obtain ⟨A, B, A', B', s1, s2, hst⟩ := h.stuck_all hf'
  obtain ⟨l1, l2, l3, l4⟩ := s1.low h
  obtain ⟨m1, m2, m3, m4⟩ := s2.low h
  have c1 := card_union_le (nonN G H z) {p}
  rw [card_singleton] at c1
  obtain ⟨w, w1, w2, w3⟩ := exists_partner (G := G) (b := z) (Q := {p}) m1 (by omega)
  rw [mem_singleton] at w3
  have key : ∀ y, (y ∈ A ∨ y ∈ B ∧ #A = u) → y ∈ nonN G H p ∪ {z, w} := by
    intro y hy
    have hyH : y ∈ H := by rcases hy with hy | hy; exacts [l1 hy, l2 hy.1]
    simp only [mem_union, mem_non, mem_insert, mem_singleton]
    by_contra hcon
    push Not at hcon
    exact hcon.2.2 (hst p z hzp (by omega) (by omega) p1 p2 z1 z2 y w (hcon.1 hyH) w2 hcon.2.1 w3 hy
      (Or.inl w1))
  have c2 := card_union_le (nonN G H p) {z, w}
  have c3 := card_le_two (a := z) (b := w)
  have sA : A ⊆ nonN G H p ∪ {z, w} := fun y hy => key y (Or.inl hy)
  by_cases hA : #A = u
  · have sB : B ⊆ nonN G H p ∪ {z, w} := fun y hy => key y (Or.inr ⟨hy, hA⟩)
    have q1 := card_le_card (union_subset sA sB)
    have q2 := card_union_add_card_inter A B
    obtain ⟨e, he, ne⟩ := exists_mem_notMem_of_card_lt_card (s := ({p, z, w} : Finset V)) (t := A ∩ B)
      (by have := card_le_three (a := p) (b := z) (c := w); omega)
    simp only [mem_insert, mem_singleton, not_or] at ne
    obtain ⟨e1, e2⟩ := mem_inter.1 he
    have e3 : e ∈ nonN G H p := by
      have := sA e1
      simp only [mem_union, mem_insert, mem_singleton] at this
      tauto
    rcases s1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fin e e3 ne.1 ne.2.1 e2 e1
    · exact fin e e3 ne.1 ne.2.1 e1 e2
  · have eA : A = nonN G H p ∪ {z, w} := eq_of_subset_of_card_le sA (by omega)
    have big : ∀ x y, u + 1 ≤ #(nonN G H p ∪ {x, y}) → x ∉ nonN G H p := by
      intro x y h1 h2
      have : nonN G H p ∪ {x, y} ⊆ nonN G H p ∪ {y} := by
        intro v; simp only [mem_union, mem_insert, mem_singleton]
        rintro (h | rfl | rfl) <;> tauto
      have := (card_le_card this).trans (card_union_le _ _)
      rw [card_singleton] at this; omega
    have cA : u + 1 ≤ #(nonN G H p ∪ {z, w}) := by rw [← eA]; omega
    have nz := big z w cA
    have nw := big w z (by rwa [pair_comm])
    simp only [mem_non, not_and, not_not] at nz nw
    have gz := nz hz
    have gw := nw (m1 w1)
    have hzA : z ∈ A := by rw [eA]; simp
    have hwA : w ∈ A := by rw [eA]; simp
    have wz : w ≠ z := (G.ne_of_adj w2).symm
    have key' : ∀ y, (y ∈ A' ∨ y ∈ B' ∧ #A' = u) → y ∈ nonN G H z ∪ {p, w} := by
      intro y hy
      have hyH : y ∈ H := by rcases hy with hy | hy; exacts [m1 hy, m2 hy.1]
      simp only [mem_union, mem_non, mem_insert, mem_singleton]
      by_contra hcon
      push Not at hcon
      exact hcon.2.2 (hst p z hzp (by omega) (by omega) p1 p2 z1 z2 w y gw (hcon.1 hyH) wz hcon.2.1
        (Or.inl hwA) hy).symm
    have c4 := card_union_le (nonN G H z) {p, w}
    have c5 := card_le_two (a := p) (b := w)
    obtain ⟨r1, r2⟩ := s2.eq h (by omega) (fun y hy => key' y (Or.inl hy))
      (fun hA y hy => key' y (Or.inr ⟨hy, hA⟩))
    have c6 := h.low s
    rw [r1] at c6
    have c7 := card_erase_add_one (self_non (G := G) hz)
    obtain ⟨n1, hn1, n2, hn2, n12⟩ := one_lt_card.1 (show 1 < #((nonN G H z).erase z) by omega)
    have np : ∀ n ∈ (nonN G H z).erase z, n ≠ p := by
      rintro n hn rfl
      exact (mem_non.1 (mem_erase.1 hn).2).2 gz.symm
    have main : ∀ n ∈ (nonN G H z).erase z, #(nonN G H n) + 2 ≤ u → False := by
      intro n hn dn
      obtain ⟨nz, hn'⟩ := mem_erase.1 hn
      have hnH := (mem_non.1 hn').1
      have c8 := card_union_le (nonN G H n) {p}
      rw [card_singleton] at c8
      obtain ⟨v, v1, v2, v3⟩ := exists_partner (G := G) (b := n) (Q := {p}) m1 (by omega)
      rw [mem_singleton] at v3
      have : z = v := hst p n (np n hn).symm (by omega) (by omega) p1 p2
        (r1 ▸ mem_union_left _ hn') (r2 ▸ mem_union_left _ hn') z v gz v2 nz.symm v3 (Or.inl hzA)
        (Or.inl v1)
      exact (mem_non.1 hn').2 (this ▸ v2).symm
    by_cases d1 : #(nonN G H n1) + 2 ≤ u
    · exact main n1 hn1 d1
    by_cases d2 : #(nonN G H n2) + 2 ≤ u
    · exact main n2 hn2 d2
    exact hT n1 (mem_non.1 (mem_erase.1 hn1).2).1 n2 (mem_non.1 (mem_erase.1 hn2).2).1 (np n1 hn1)
      (np n2 hn2) n12 (by omega) (by omega)

/-- the Main Lemma when no point outside a small set has a pair -/
theorem quiet_end (h : Sys G H S N d c k u L) {R : Finset V} (hR : R ⊆ H) {b : ℕ}
    (quiet : ∀ x ∈ H, x ∉ R → #(pr S c x) = 0) (hu : u ≤ 2 * b + 4) (hP : b + 1 + #R < u)
    (hs : 3 * b + 7 + #R ≤ #H ∧ 23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4)
    (hn : 2 * #R + (4 * b + 5 + #R - #H) < u + 2) : False := by
  have hb : ∀ x ∈ H, x ∉ R → #(nonN G H x) ≤ b + 1 := fun x hx hxT => by
    have := h.pairs hx; have := quiet x hx hxT; omega
  have hl : ∀ x ∈ H, x ∉ R → lm S c x ≤ 0 := fun x hx hxT => (h.quiet_lm (quiet x hx hxT)).le
  have hX : ∀ t, ∀ x, x ∈ S t → x ∈ S (t + 1) → x ∈ R := by
    intro t x x1 x2
    by_contra hxT
    exact h.no_pair (quiet x (h.sub _ x1) hxT) t x1 x2
  have hO : ∀ t, ∃ x ∈ S t, x ∉ R := fun t =>
    exists_mem_notMem_of_card_lt_card (by have := h.low t; omega)
  refine h.main (l := 0) (r := 14) (Or.inl le_rfl) hO hR hb hs (fun t _ _ => hX t) fun t _ _ => ?_
  obtain ⟨x, x1, xR⟩ := hO t
  obtain ⟨x', x2, xR'⟩ := hO (t + 1)
  obtain ⟨y, y1, g, yR⟩ := h.partner (j := t) (x := x) (Q := R)
    (by have := hb x (h.sub _ x1) xR; omega)
  obtain ⟨y', y2, g', yR'⟩ := h.partner (j := t + 1) (x := x') (Q := R)
    (by have := hb x' (h.sub _ x2) xR'; omega)
  have cX := card_le_card (show S t ∩ S (t + 1) ⊆ R from
    fun a ha => hX t a (mem_inter.1 ha).1 (mem_inter.1 ha).2)
  rcases h.places hR hb hs.1 (hX t) hl (by omega) subset_rfl x1 y1 x2 y2 xR xR' g g'
    (by rintro rfl; exact yR (hX t y y1 y2)) yR yR' with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · omega

/-- the Main Lemma when all pairs outside a small set are at two neighbouring places -/
theorem window_end (h : Sys G H S N d c k u L) {R : Finset V} (hR : R ⊆ H) {b z : ℕ}
    (hz : ∀ x ∈ H, x ∉ R → ∀ t, x ∈ S t → x ∈ S (t + 1) → t % c = z % c ∨ t % c = (z + 1) % c)
    (hu : u ≤ 2 * b + 2) (hP : b + 1 + #R < u)
    (hs : 3 * b + 7 + #R ≤ #H ∧ 23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4)
    (hn : 2 * #R + 2 + (4 * b + 5 + #R - #H) < u + 2) : False := by
  have h0 := h.hc0
  have hb : ∀ x ∈ H, x ∉ R → #(nonN G H x) ≤ b + 1 := fun x hx hxT => by
    have := h.pairs hx; have := (h.window_count (hz x hx hxT)).1; omega
  have hO : ∀ t, ∃ x ∈ S t, x ∉ R := fun t =>
    exists_mem_notMem_of_card_lt_card (by have := h.low t; omega)
  have key : ∀ t, z + 2 ≤ t → t ≤ z + 2 + (c - 3) → ∀ x, x ∈ S t → x ∈ S (t + 1) → x ∈ R := by
    intro t h1 h2 x x1 x2
    by_contra hx
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    rcases hz x (h.sub _ x1) hx _ x1 x2 with e | e
    · have := Nat.ModEq.add_left_cancel' z (show z + (2 + i) ≡ z + 0 [MOD c] by
        rw [← add_assoc]; exact e)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
      omega
    · have := Nat.ModEq.add_left_cancel' (z + 1) (show z + 1 + (1 + i) ≡ z + 1 + 0 [MOD c] by
        rw [show z + 1 + (1 + i) = z + 2 + i by ring]; exact e)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
      omega
  have big : ∀ t, z + 2 ≤ t → t ≤ z + 2 + (c - 3) → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1 := by
    intro t h1 h2
    have hX := key t h1 h2
    obtain ⟨x, x1, xR⟩ := hO t
    obtain ⟨x', x2, xR'⟩ := hO (t + 1)
    obtain ⟨y, y1, g, yR⟩ := h.partner (j := t) (x := x) (Q := R)
      (by have := hb x (h.sub _ x1) xR; omega)
    obtain ⟨y', y2, g', yR'⟩ := h.partner (j := t + 1) (x := x') (Q := R)
      (by have := hb x' (h.sub _ x2) xR'; omega)
    have cX := card_le_card (show S t ∩ S (t + 1) ⊆ R from
      fun a ha => hX a (mem_inter.1 ha).1 (mem_inter.1 ha).2)
    rcases h.places hR hb hs.1 hX (fun a h1 h2 => (h.window_count (hz a h1 h2)).2) le_rfl subset_rfl
      x1 y1 x2 y2 xR xR' g g' (by rintro rfl; exact yR (hX y y1 y2)) yR yR' with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · omega
  exact h.main (Or.inr ⟨by omega, big⟩) hO hR hb hs key fun t h1 h2 =>
    (big t h1 h2).elim Or.inl fun q => Or.inr (Or.inl q)

/-- next to a heavy point, with at most one more: no light point has a pair, and the Main Lemma
applies -/
theorem top_end (h : Sys G H S N d c k u L) (hu : 5 ≤ u) {p : V} (hp : p ∈ H)
    (dp : #(nonN G H p) + 1 = u)
    (hT : ∀ x ∈ H, ∀ y ∈ H, x ≠ p → y ≠ p → x ≠ y → u ≤ #(nonN G H x) + 1 → u ≤ #(nonN G H y) + 1 →
      False) {b : ℕ} (hub : u ≤ 2 * b + 4) (hP : b + 3 < u)
    (hs : 3 * b + 9 ≤ #H ∧ 35 + 12 * b ≤ 4 * #H ∧ u + 12 < 2 * k)
    (hn : 4 + (4 * b + 7 - #H) < u + 2) : False := by
  set T : Finset V := {x ∈ H | u ≤ #(nonN G H x) + 1} with hTdef
  have TH : T ⊆ H := filter_subset _ _
  have cT : #T ≤ 2 := by
    by_contra hcon
    have hpT : p ∈ T := mem_filter.2 ⟨hp, by omega⟩
    have := card_erase_add_one hpT
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #(T.erase p) by omega)
    obtain ⟨x1, x2⟩ := mem_erase.1 hx
    obtain ⟨y1, y2⟩ := mem_erase.1 hy
    obtain ⟨x3, x4⟩ := mem_filter.1 x2
    obtain ⟨y3, y4⟩ := mem_filter.1 y2
    exact hT x x3 y y3 x1 y1 hxy x4 y4
  refine h.quiet_end TH (b := b) (fun x hx hxT => h.quiet_of_top hu hp dp hT hx ?_) hub (by omega)
    (by omega) (by omega)
  by_contra hcon; exact hxT (mem_filter.2 ⟨hx, by omega⟩)

/-- **17 points outside a cycle of 16** -/
theorem case_x (h : Sys G H S N d c k u L) (hk : k = 11) (hu : u = 7) {p : V} (hp : p ∈ H)
    (dp : #(nonN G H p) + 1 = u)
    (hT : ∀ x ∈ H, ∀ y ∈ H, x ≠ p → y ≠ p → x ≠ y → u ≤ #(nonN G H x) + 1 → u ≤ #(nonN G H y) + 1 →
      False) : False := by
  have hH := h.hH
  exact h.top_end (by omega) hp dp hT (b := 2) (by omega) (by omega) (by omega) (by omega)

/-- **14 points outside a cycle of 16** -/
theorem case_five (h : Sys G H S N d c k u L) (hk : k = 10) (hu : u = 5) : False := by
  have hH := h.hH; have hc := h.hc
  have tri : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → z ≠ x → z ≠ y → u ≤ #(nonN G H x) + 1 →
      u ≤ #(nonN G H y) + 1 → u ≤ #(nonN G H z) + 1 → False := by
    intro x hx y hy z hz n1 n2 n3 d1 d2 d3
    have := (h.tri_quiet (by omega) hx hy hz n1 n2 n3 d1 d2 d3).1
    omega
  by_cases ex : ∃ p ∈ H, #(nonN G H p) + 1 = u
  · obtain ⟨p, hp, dp⟩ := ex
    exact h.top_end (by omega) hp dp (fun x hx y hy xp yp xy dx dy =>
      tri x hx y hy p hp xy xp.symm yp.symm dx dy (by omega)) (b := 1) (by omega) (by omega)
      (by omega) (by omega)
  push Not at ex
  set T : Finset V := {x ∈ H | u ≤ #(nonN G H x) + 1} with hTdef
  have TH : T ⊆ H := filter_subset _ _
  have lT : ∀ x ∈ H, x ∉ T → #(nonN G H x) + 2 ≤ u := fun x hx hn => by
    by_contra hh; exact hn (mem_filter.2 ⟨hx, by omega⟩)
  -- two points with five misses are too heavy together
  have cT : #T ≤ 1 := by
    by_contra hcon
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 (show 1 < #T by omega)
    obtain ⟨hp, tp⟩ := mem_filter.1 hp
    obtain ⟨hq, tq⟩ := mem_filter.1 hq
    have g := h.tops_apart (by omega) hp hq pq tp tq
    have dp := h.deg p hp; have dq := h.deg q hq
    have np := ex p hp; have nq := ex q hq
    have miss : ∀ e ∈ nonN G H p, e ≠ p → e ∈ H ∧ e ≠ q ∧ #(nonN G H e) + 2 ≤ u ∧
        nonN G H e = {e, p, q} := by
      intro e he ep
      have heH := (mem_non.1 he).1
      have eq : e ≠ q := by rintro rfl; exact (mem_non.1 he).2 g
      have le : #(nonN G H e) + 2 ≤ u := by
        by_contra hcon
        exact (mem_non.1 he).2 (h.tops_apart (by omega) hp heH ep.symm tp (by omega))
      have h2 : ({e, p} : Finset V) ⊆ nonN G H e := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨self_non heH, symm_non hp he⟩
      have c2 := card_le_card h2
      rw [card_pair ep] at c2
      have ne : q ∈ nonN G H e := by
        by_contra hh
        have gqe : G.Adj q e := by
          by_contra hh'; exact hh (mem_non.2 ⟨hq, fun k => hh' k.symm⟩)
        obtain ⟨x, hx, xp, nx⟩ := h.nbr hp {q} (by simp)
        rw [mem_singleton] at nx
        have xe : x ≠ e := by rintro rfl; exact (mem_non.1 he).2 xp
        have dx := h.deg x hx
        have px := card_pos.2 ⟨x, self_non (G := G) hx⟩
        have de := h.deg e heH
        have := (h.f1 p hp x hx q hq e heH xp gqe ⟨pq, ep.symm, nx, xe⟩ (by omega) (by omega)).2.1
        omega
      refine ⟨heH, eq, le, (eq_of_subset_of_card_le ?_ ?_).symm⟩
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨self_non heH, symm_non hp he, ne⟩
      · rw [card_eq_three.2 ⟨e, p, q, ep, eq, pq, rfl⟩]; omega
    have ce := card_erase_add_one (self_non (G := G) hp)
    obtain ⟨e, he, e', he', ee⟩ := one_lt_card.1 (show 1 < #((nonN G H p).erase p) by omega)
    obtain ⟨ep, he⟩ := mem_erase.1 he
    obtain ⟨ep', he'⟩ := mem_erase.1 he'
    obtain ⟨m1, m2, m3, m4⟩ := miss e he ep
    obtain ⟨m1', m2', m3', m4'⟩ := miss e' he' ep'
    have gee : G.Adj e e' := by
      by_contra hh
      have : e' ∈ nonN G H e := mem_non.2 ⟨m1', hh⟩
      rw [m4] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with q | q | q
      exacts [ee q.symm, ep' q, m2' q]
    have c1 : #(nonN G H e) = 3 := by rw [m4]; exact card_eq_three.2 ⟨e, p, q, ep, m2, pq, rfl⟩
    have c2 : #(nonN G H e') = 3 := by rw [m4']; exact card_eq_three.2 ⟨e', p, q, ep', m2', pq, rfl⟩
    have de := h.deg e m1; have de' := h.deg e' m1'
    have := (h.f1 p hp q hq e m1 e' m1' g gee ⟨ep.symm, ep'.symm, m2.symm, m2'.symm⟩ (by omega)
      (by omega)).1
    omega
  rcases h.light_window (by omega) lT with ⟨w, hw, wT, qt⟩ | ⟨z, hz⟩
  · have cR : #(insert w T) = #T + 1 := card_insert_of_notMem wT
    refine h.quiet_end (insert_subset hw TH) (b := 1) (fun x hx hn => ?_) (by omega) (by omega)
      (by omega) (by omega)
    rw [mem_insert, not_or] at hn
    exact qt x hx hn.2 hn.1
  · exact h.window_end TH hz (b := 2) (by omega) (by omega) (by omega) (by omega)

/-- **15 points outside a cycle of 15** -/
theorem case_six (h : Sys G H S N d c k u L) (hk : k = 10) (hu : u = 6)
    (hm : ∀ x ∈ H, #(nonN G H x) ≤ 5)
    (tri : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, G.Adj x y → G.Adj x z → G.Adj y z → #(nonN G H x) = 5 →
      #(nonN G H y) = 5 → #(nonN G H z) = 5 → False) : False := by
  have hH := h.hH; have hc := h.hc
  by_cases ex : ∃ p ∈ H, #(nonN G H p) + 1 = u
  · obtain ⟨p, hp, dp⟩ := ex
    refine h.top_end (by omega) hp dp (fun x hx y hy xp yp xy dx dy => ?_) (b := 1) (by omega)
      (by omega) (by omega) (by omega)
    have := hm x hx; have := hm y hy
    exact tri p hp x hx y hy (h.tops_apart (by omega) hp hx xp.symm (by omega) dx)
      (h.tops_apart (by omega) hp hy yp.symm (by omega) dy) (h.tops_apart (by omega) hx hy xy dx dy)
      (by omega) (by omega) (by omega)
  push Not at ex
  have lT : ∀ x ∈ H, x ∉ (∅ : Finset V) → #(nonN G H x) + 2 ≤ u := fun x hx _ => by
    have := hm x hx; have := ex x hx; omega
  rcases h.light_window (by omega) lT with ⟨w, hw, -, qt⟩ | ⟨z, hz⟩
  · exact h.quiet_end (R := {w}) (by simpa using hw) (b := 1)
      (fun x hx hn => qt x hx (by simp) (by simpa using hn)) (by omega)
      (by rw [card_singleton]; omega) (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
  · exact h.window_end (R := ∅) (by simp) hz (b := 2) (by omega) (by rw [card_empty]; omega)
      (by rw [card_empty]; omega) (by rw [card_empty]; omega)

end Sys

end Posa
