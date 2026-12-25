import conjectures.posa_square_cycle.Four

/-!
**`u = 3` is impossible.**
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

/-- four points in a round, opposite edges exact: both places are the same -/
theorem four_same (h : Sys G H S N d c k u L) {x y x' y' : V} (hx : x ∈ H) (hy : y ∈ H)
    (hx' : x' ∈ H) (hy' : y' ∈ H) (xx : x ≠ x') (yy : y ≠ y') (g1 : G.Adj x y) (g2 : G.Adj y x')
    (g3 : G.Adj x' y') (g4 : G.Adj y' x)
    (dd : ∀ z ∈ H, #(nonN G H z) ≤ u) {o o' : ℕ} (a1 : At S x y o) (a2 : At S x' y' o)
    (b1 : At S x y' o') (b2 : At S x' y o') : o % c = o' % c := by
  have h0 := h.hc0
  have hL := h.hL
  have key : ∀ {x y x' y' : V}, x ∈ H → y ∈ H → x' ∈ H → y' ∈ H → x ≠ x' → y ≠ y' → G.Adj x y →
      G.Adj y x' → G.Adj x' y' → G.Adj y' x → ∀ {o o' : ℕ}, At S x y o → At S x' y' o →
      At S x y' o' → At S x' y o' → o + 1 ≤ o' → o' ≤ o + L → False := by
    intro x y x' y' hx hy hx' hy' xx yy g1 g2 g3 g4 o o' a1 a2 b1 b2 l1 l2
    have go : ∀ {p q r s : V}, p ∈ H → q ∈ H → r ∈ H → s ∈ H → G.Adj p q → G.Adj r s →
        Apart p q r s → p ∈ S o → p ∈ S (o + 1) → q ∈ S (o + 1) → r ∈ S (o' + 1) → r ∈ S (o' + 2) →
        s ∈ S (o' + 1) → False := fun hp hq hr hs g g' ha p1 p2 q2 r1 r2 s1 =>
      h.lk _ hp _ hq _ hr _ hs g g' ha (dd _ hp) (dd _ hr) o (o' + 1) (by omega) (by omega)
        ⟨p1, p2, Or.inl q2⟩ ⟨r1, r2, Or.inl s1⟩
    obtain ⟨p1, p2, p3, -⟩ := a1
    obtain ⟨q1, q2, q3, -⟩ := a2
    obtain ⟨r1, r2, -, r4⟩ := b1
    obtain ⟨s1, s2, -, s4⟩ := b2
    have n1 := g1.ne; have n2 := g2.ne; have n3 := g3.ne; have n4 := g4.ne
    rcases p3 with p3 | p3
    · rcases s4 with s4 | s4
      · exact go hx hy hx' hy' g1 g3 ⟨xx, n4.symm, n2, yy⟩ p3 p1 p2 s1 s4 r2
      · exact go hx hy' hy hx' g4.symm g2 ⟨n1, xx, yy.symm, n3.symm⟩ p3 p1 q2 s2 s4 s1
    · rcases r4 with r4 | r4
      · exact go hy hx' hx hy' g2 g4.symm ⟨n1.symm, yy, xx.symm, n3⟩ p3 p2 q1 r1 r4 r2
      · exact go hy hx hy' hx' g1.symm g3.symm ⟨yy, n2, n4.symm, xx⟩ p3 p2 p1 r2 r4 s1
  by_contra hne
  have m1 := Nat.mod_lt o (show 0 < c by omega)
  have m2 := Nat.mod_lt o' (show 0 < c by omega)
  have c1 := fun {x y o} (a : At S x y o) => At.mod h (Nat.mod_mod o c).symm a
  have c2 := fun {x y o} (a : At S x y o) => At.mod h (show o % c = (o % c + c) % c by simp) a
  rcases Nat.lt_or_ge (o % c) (o' % c) with l | l
  · by_cases l2 : o' % c ≤ o % c + L
    · exact key hx hy hx' hy' xx yy g1 g2 g3 g4 (c1 a1) (c1 a2) (c1 b1) (c1 b2) (by omega) l2
    · exact key hx hy' hx' hy xx yy.symm g4.symm g3.symm g2.symm g1.symm (c1 b1) (c1 b2) (c2 a1)
        (c2 a2) (by omega) (by omega)
  · by_cases l2 : o % c ≤ o' % c + L
    · exact key hx hy' hx' hy xx yy.symm g4.symm g3.symm g2.symm g1.symm (c1 b1) (c1 b2) (c1 a1)
        (c1 a2) (by omega) l2
    · exact key hx hy hx' hy' xx yy g1 g2 g3 g4 (c1 a1) (c1 a2) (c2 b1) (c2 b2) (by omega) (by omega)

/-- **`u = 3` is impossible.** -/
theorem case_three (h : Sys G H S N d c k 3 L) : False := by
  have hc := h.hc; have hH := h.hH; have hk := h.hk
  have hc17 : 17 ≤ c := by omega
  have pos : ∀ z ∈ H, 0 < #(nonN G H z) := fun z hz => card_pos.2 ⟨z, self_non hz⟩
  have two : ∀ x ∈ H, ∀ y ∈ nonN G H x, y ≠ x → 2 ≤ #(nonN G H y) := by
    intro x hx y hy yx
    have h2 : ({x, y} : Finset V) ⊆ nonN G H y := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨symm_non hx hy, self_non (mem_non.1 hy).1⟩
    have := card_le_card h2
    rwa [card_pair yx.symm] at this
  have le2 : ∀ x ∈ H, #(nonN G H x) ≤ 2 := by
    intro x hx
    by_contra hh
    obtain ⟨y, hy, yx⟩ := exists_mem_ne (show 1 < #(nonN G H x) by omega) x
    have hyH := (mem_non.1 hy).1
    have := two x hx y hy yx
    rcases le_total #(nonN G H y) #(nonN G H x) with l | l
    · exact (mem_non.1 hy).2 (h.big_apart (by omega) hx hyH yx.symm (by omega) (by omega) l)
    · exact (mem_non.1 hy).2 (h.big_apart (by omega) hyH hx yx (by omega) (by omega) l).symm
  -- a missing edge: both ends see everybody else
  have mat : ∀ x ∈ H, ∀ y ∈ nonN G H x, y ≠ x → ∀ z ∈ H, z ≠ x → z ≠ y → G.Adj x z := by
    intro x hx y hy yx z hz zx zy
    by_contra hh
    have h3 : ({x, y, z} : Finset V) ⊆ nonN G H x := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨self_non hx, hy, mem_non.2 ⟨hz, hh⟩⟩
    have := card_le_card h3
    rw [card_eq_three.2 ⟨x, y, z, yx.symm, zx.symm, zy.symm, rfl⟩] at this
    have := le2 x hx
    omega
  by_cases e0 : ∀ x ∈ H, #(nonN G H x) ≤ 1
  · -- `H` is complete
    rcases h.light_window (T := ∅) le_rfl (fun x hx _ => by have := e0 x hx; omega) with
      ⟨w, hw, -, qt⟩ | ⟨z, hz⟩
    · refine h.close_gen hc17 (R := {w}) (by simpa using hw) (by simp) 0 0 0 (by omega) ?_ ?_
        (by rw [card_singleton]; omega) ?_ (Or.inl (by rw [card_singleton]; omega))
      · intro x hx hn t x1 x2
        exact absurd x2 (h.no_pair (qt x hx (by simp) (by simpa using hn)) t x1)
      · intro x hx hn
        exact ⟨e0 x hx, (h.quiet_lm (qt x hx (by simp) (by simpa using hn))).le⟩
      · intro j x hx hn
        have := e0 x (h.sub _ hx)
        exact h.partner (by rw [card_singleton]; omega)
    · refine h.close_gen hc17 (R := ∅) (by simp) (by simp) z 0 1 le_rfl hz ?_
        (by rw [card_empty]; omega) ?_ (Or.inl (by rw [card_empty]; omega))
      · intro x hx hn
        exact ⟨e0 x hx, (h.window_count (hz x hx hn)).2⟩
      · intro j x hx hn
        have := e0 x (h.sub _ hx)
        exact h.partner (by rw [card_empty]; omega)
  push Not at e0
  obtain ⟨x, hx, dx⟩ := e0
  obtain ⟨x', hx', xx⟩ := exists_mem_ne dx x
  have hx'H := (mem_non.1 hx').1
  have hxx := symm_non hx hx'
  by_cases e1 : ∀ y ∈ H, y ≠ x → y ≠ x' → #(nonN G H y) ≤ 1
  · -- one missing edge
    set T : Finset V := {x, x'} with hT
    have cT : #T = 2 := card_pair xx.symm
    have TH : T ⊆ H := by simp [hT, insert_subset_iff, hx, hx'H]
    have lT : ∀ y ∈ H, y ∉ T → #(nonN G H y) ≤ 1 := fun y hy hn => by
      simp only [hT, mem_insert, mem_singleton, not_or] at hn
      exact e1 y hy hn.1 hn.2
    -- partners of the points outside
    have par : ∀ t, ∀ a ∈ S t, a ∉ T → ∀ b ∈ S (t + 1), b ∉ T → ∃ y ∈ S t, G.Adj a y ∧
        ∃ y' ∈ S (t + 1), G.Adj b y' ∧ y ≠ y' := by
      intro t a ha aT b hb bT
      have := lT a (h.sub _ ha) aT
      have := lT b (h.sub _ hb) bT
      obtain ⟨y, hy, g, -⟩ := h.partner (S := S) (j := t) (x := a) (Q := ∅)
        (by rw [card_empty]; omega)
      obtain ⟨y', hy', g', n⟩ := h.partner (S := S) (j := t + 1) (x := b) (Q := {y})
        (by rw [card_singleton]; omega)
      exact ⟨y, hy, g, y', hy', g', fun e => n (by simp [e])⟩
    rcases h.light_window (T := T) le_rfl (fun x hx hn => by have := lT x hx hn; omega) with
      ⟨w, hw, wT, qt⟩ | ⟨z, hz⟩
    · have qt' : ∀ y ∈ H, y ∉ insert w T → #(pr S c y) = 0 := fun y hy hn => by
        rw [mem_insert, not_or] at hn; exact qt y hy hn.2 hn.1
      have cR : #(insert w T) = 3 := by rw [card_insert_of_notMem wT, cT]
      by_cases hO : ∀ t, ∃ x ∈ S t, x ∉ insert w T
      · refine h.close' hc17 hO (insert_subset hw TH) (b := 0)
          (fun y hy hn => lT y hy fun q => hn (mem_insert_of_mem q)) (by omega) 0 (fun y hy hn t y1 y2 =>
          absurd y2 (h.no_pair (qt' y hy hn) t y1)) fun t hX => ?_
        obtain ⟨a, ha, aR⟩ := hO t
        obtain ⟨b, hb, bR⟩ := hO (t + 1)
        obtain ⟨y, hy, g, y', hy', g', n⟩ := par t a ha (fun q => aR (mem_insert_of_mem q)) b hb
          (fun q => bR (mem_insert_of_mem q))
        have cX := card_le_card (show S t ∩ S (t + 1) ⊆ insert w T from fun a ha =>
          hX a (mem_inter.1 ha).1 (mem_inter.1 ha).2)
        rcases h.places (R := insert w T) (R' := ∅) (b := 1) (l := 0) (by simp)
          (fun a h1 _ => le2 a h1) (by rw [card_empty]; omega) hX
          (fun a h1 h2 => (h.quiet_lm (qt' a h1 h2)).le) (by omega) (by simp) ha hy hb hy' aR bR g
          g' n (by simp) (by simp) with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · rw [card_empty] at e; omega
      · push Not at hO
        obtain ⟨t, ht⟩ := hO
        have e2 : S t = insert w T := eq_of_subset_of_card_le ht (by have := h.low t; omega)
        refine h.light_turns (Q := insert w T) (r := t + c - 1) cR (by omega)
          (fun y hy hn => lT y hy fun q => hn (mem_insert_of_mem q)) ?_ (insert_subset hw TH)
          (fun n hn hq s n1 => h.no_pair (qt' n hn hq) s n1) ?_
        · rw [show t + c - 1 + 1 = t + c by omega, h.per, e2]
        · intro n hn hq i _ _ n1
          by_contra n2
          have p1 := h.pairs hn
          have p2 := qt' n hn hq
          have p3 := pos n hn
          have : (t + c - 1 + i) % c ∈ zz S c n :=
            mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), by rwa [h.mod], by rwa [h.mod1]⟩
          have := card_pos.2 ⟨_, this⟩
          omega
    · refine h.close hc17 (R := T) (by omega) TH (b := 0) lT (by omega) z hz fun t hX => ?_
      obtain ⟨a, ha, aR⟩ := exists_mem_notMem_of_card_lt_card
        (show #T < #(S t) by have := h.low t; omega)
      obtain ⟨b, hb, bR⟩ := exists_mem_notMem_of_card_lt_card
        (show #T < #(S (t + 1)) by have := h.low (t + 1); omega)
      obtain ⟨y, hy, g, y', hy', g', n⟩ := par t a ha aR b hb bR
      have cX := card_le_card (show S t ∩ S (t + 1) ⊆ T from fun a ha =>
        hX a (mem_inter.1 ha).1 (mem_inter.1 ha).2)
      rcases h.places (R := T) (R' := ∅) (b := 1) (l := 1) (by simp)
        (fun a h1 _ => le2 a h1) (by rw [card_empty]; omega) hX
        (fun a h1 h2 => (h.window_count (hz a h1 h2)).2) le_rfl (by simp) ha hy hb hy' aR bR g
        g' n (by simp) (by simp) with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · rw [card_empty] at e; omega
  · -- two missing edges: a round of four exact edges
    push Not at e1
    obtain ⟨y, hy, yx, yx', dy⟩ := e1
    obtain ⟨y', hy', yy⟩ := exists_mem_ne dy y
    have hy'H := (mem_non.1 hy').1
    have hyy := symm_non hy hy'
    have g1 := mat x hx x' hx' xx y hy yx yx'
    have g2 := mat x' hx'H x hxx xx.symm y hy yx' yx
    have y'x : y' ≠ x := by rintro rfl; exact (mem_non.1 hyy).2 g1
    have y'x' : y' ≠ x' := by rintro rfl; exact (mem_non.1 hyy).2 g2
    have g3 := mat x' hx'H x hxx xx.symm y' hy'H y'x' y'x
    have g4 := mat x hx x' hx' xx y' hy'H y'x y'x'
    have t1 := two x' hx'H x hxx xx.symm
    have t2 := two x hx x' hx' xx
    have t3 := two y' hy'H y hyy yy.symm
    have t4 := two y hy y' hy' yy
    have := h.deg x hx; have := h.deg x' hx'H; have := h.deg y hy; have := h.deg y' hy'H
    have dd : ∀ z ∈ H, #(nonN G H z) ≤ 3 := fun z hz => (le2 z hz).trans (by omega)
    obtain ⟨-, -, o, a1, a2⟩ := h.f1 x hx y hy x' hx'H y' hy'H g1 g3
      ⟨xx.symm, y'x.symm, yx', yy.symm⟩ (by omega) (by omega)
    obtain ⟨-, -, o', b1, b2⟩ := h.f1 x hx y' hy'H x' hx'H y hy g4 g2
      ⟨xx.symm, yx.symm, y'x', yy⟩ (by omega) (by omega)
    have oo := h.four_same hx hy hx'H hy'H xx.symm yy.symm g1 g2.symm g3 g4.symm dd a1 a2 b1 b2
    have b1 := At.mod h oo.symm b1
    have b2 := At.mod h oo.symm b2
    have hub : Hub G H S 3 o := by
      intro a ha b hb g
      by_cases ca : a = x ∨ a = x' ∨ a = y ∨ a = y'
      · rcases ca with rfl | rfl | rfl | rfl
        · by_cases q : b = y
          · subst q
            exact ⟨x', hx'H, y', hy'H, g3, dd _ hx'H, dd _ hy'H, a2, xx, yx'.symm, y'x, yy⟩
          · exact ⟨x', hx'H, y, hy, g2, dd _ hx'H, dd _ hy, b2, xx,
              by rintro rfl; exact (mem_non.1 hx').2 g, yx, Ne.symm q⟩
        · by_cases q : b = y
          · subst q
            exact ⟨x, hx, y', hy'H, g4, dd _ hx, dd _ hy'H, b1, xx.symm, yx.symm, y'x', yy⟩
          · exact ⟨x, hx, y, hy, g1, dd _ hx, dd _ hy, a1, xx.symm,
              by rintro rfl; exact (mem_non.1 hx').2 g.symm, yx', Ne.symm q⟩
        · by_cases q : b = x
          · subst q
            exact ⟨x', hx'H, y', hy'H, g3, dd _ hx'H, dd _ hy'H, a2, yx'.symm, xx, yy, y'x⟩
          · exact ⟨x, hx, y', hy'H, g4, dd _ hx, dd _ hy'H, b1, yx.symm, Ne.symm q, yy,
              by rintro rfl; exact (mem_non.1 hy').2 g⟩
        · by_cases q : b = x
          · subst q
            exact ⟨x', hx'H, y, hy, g2, dd _ hx'H, dd _ hy, b2, y'x'.symm, xx, yy.symm, yx⟩
          · exact ⟨x, hx, y, hy, g1, dd _ hx, dd _ hy, a1, y'x.symm, Ne.symm q, yy.symm,
              by rintro rfl; exact (mem_non.1 hy').2 g.symm⟩
      · push Not at ca
        obtain ⟨c1, c2, c3, c4⟩ := ca
        by_cases q : b = x ∨ b = y
        · exact ⟨x', hx'H, y', hy'H, g3, dd _ hx'H, dd _ hy'H, a2, Ne.symm c2,
            by rcases q with rfl | rfl; exacts [xx, yx'.symm], Ne.symm c4,
            by rcases q with rfl | rfl; exacts [y'x, yy]⟩
        · push Not at q
          exact ⟨x, hx, y, hy, g1, dd _ hx, dd _ hy, a1, Ne.symm c1, Ne.symm q.1, Ne.symm c3,
            Ne.symm q.2⟩
    have hz : ∀ a ∈ H, a ∉ (∅ : Finset V) → ∀ t, a ∈ S t → a ∈ S (t + 1) →
        t % c = o % c ∨ t % c = (o + 1) % c := by
      intro a ha _ t p1 p2
      by_contra hh
      push Not at hh
      have h1 := h.low t
      rw [(h.hub_pair hub (dd a ha) p1 p2 hh.1 hh.2).1] at h1
      have := le2 a ha
      omega
    refine h.close_gen hc17 (R := ∅) (by simp) (by simp) o 1 1 le_rfl hz ?_
      (by rw [card_empty]; omega) ?_ (Or.inl (by rw [card_empty]; omega))
    · intro a ha hn
      exact ⟨le2 a ha, (h.window_count (hz a ha hn)).2⟩
    · intro j a ha hn
      have := le2 a (h.sub _ ha)
      exact h.partner (by rw [card_empty]; omega)

end Sys

end Posa
