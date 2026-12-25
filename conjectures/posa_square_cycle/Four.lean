import conjectures.posa_square_cycle.Top3

/-!
**`u ≥ 4` is impossible**, the cases.
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

/-- no partner outside `R`: the place is full of `R` and of nonN-neighbours -/
theorem no_partner (h : Sys G H S N d c k u L) {j : ℕ} {x : V} {R : Finset V}
    (hn : ¬ ∃ y ∈ S j, G.Adj x y ∧ y ∉ R) (hc : #(nonN G H x) + #R ≤ u) :
    #(nonN G H x) + #R = u ∧ R ⊆ S j ∧ ∀ y ∈ R, G.Adj x y := by
  have sub : S j ⊆ nonN G H x ∪ R := by
    intro y hy
    rw [mem_union, mem_non]
    by_contra hh
    push Not at hh
    exact hn ⟨y, hy, hh.1 (h.sub _ hy), hh.2⟩
  have h1 := card_le_card sub
  have h2 := h.low j
  have h3 := card_union_add_card_inter (nonN G H x) R
  have e := eq_of_subset_of_card_le sub (by omega)
  have hR : R ⊆ S j := e ▸ subset_union_right
  refine ⟨by omega, hR, fun y hy => ?_⟩
  by_contra hh
  have := card_pos.2 ⟨y, mem_inter.2 ⟨mem_non.2 ⟨h.sub _ (hR hy), hh⟩, hy⟩⟩
  omega

/-- two joined heavy points that a light point `x` sees, and a nonN-neighbour of `x` -/
theorem two_exact (h : Sys G H S N d c k u L) {p q x y : V} (hp : p ∈ H) (hq : q ∈ H) (hx : x ∈ H)
    (hy : y ∈ nonN G H x) (hyx : y ≠ x) (hpq : p ≠ q) (dp : u ≤ #(nonN G H p) + 1)
    (dq : u ≤ #(nonN G H q) + 1) (gp : G.Adj x p) (gq : G.Adj x q) (dx : 2 ≤ #(nonN G H x))
    (g : G.Adj y q) : #(nonN G H x) + #(nonN G H p) ≤ u + 1 := by
  have hc := h.hc
  have hyH := (mem_non.1 hy).1
  have hyp : y ≠ p := by rintro rfl; exact (mem_non.1 hy).2 gp
  have hyq : y ≠ q := by rintro rfl; exact (mem_non.1 hy).2 gq
  have : ({x, y} : Finset V) ⊆ nonN G H y := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨symm_non hx hy, self_non hyH⟩
  have := card_le_card this
  rw [card_pair hyx.symm] at this
  have := h.deg p hp; have := h.deg q hq; have := h.deg x hx; have := h.deg y hyH
  have := (h.f1 x hx p hp y hyH q hq gp g ⟨hyx.symm, gq.ne, hyp.symm, hpq⟩ (by omega) (by omega)).1
  omega

/-- **`u ≥ 4` is impossible**, if the cycle has more than 16 points. -/
theorem case_four (h : Sys G H S N d c k u L) (hu : 4 ≤ u) (hc17 : 17 ≤ c) : False := by
  have hc := h.hc; have hH := h.hH; have hk := h.hk; have hgap := h.gap
  set T : Finset V := {x ∈ H | u ≤ #(nonN G H x) + 1} with hT
  have TH : T ⊆ H := filter_subset _ _
  have mT : ∀ x, x ∈ T ↔ x ∈ H ∧ u ≤ #(nonN G H x) + 1 := fun x => by rw [hT, mem_filter]
  have lT : ∀ x ∈ H, x ∉ T → #(nonN G H x) + 2 ≤ u := fun x hx hn => by
    by_contra hh; exact hn ((mT x).2 ⟨hx, by omega⟩)
  by_cases h3 : 2 < #T
  · -- three heavy points
    obtain ⟨p, hp, q, hq, v, hv, hpq, hpv, hqv⟩ := two_lt_card.1 h3
    rw [mT] at hp hq hv
    obtain ⟨u6, qt⟩ := h.tri_quiet hu hp.1 hq.1 hv.1 hpq hpv.symm hqv.symm hp.2 hq.2 hv.2
    have cR : #({p, q, v} : Finset V) = 3 := card_eq_three.2 ⟨p, q, v, hpq, hpv, hqv, rfl⟩
    have out : ∀ x ∈ H, x ∉ ({p, q, v} : Finset V) → 2 * #(nonN G H x) + 1 ≤ u ∧
        #(pr S c x) = 0 := by
      intro x hx hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      have := (qt x hx hn.1 hn.2.1 hn.2.2).2
      have := h.pairs hx
      omega
    refine h.close_gen hc17 (R := {p, q, v}) (by simp [insert_subset_iff, hp.1, hq.1, hv.1])
      (by omega) 0 ((u - 3) / 2) 0 (by omega) ?_ ?_ (by omega) ?_ (Or.inl (by omega))
    · intro x hx hn t x1 x2
      exact absurd x2 (h.no_pair (out x hx hn).2 t x1)
    · intro x hx hn
      have := out x hx hn
      exact ⟨by omega, (h.quiet_lm this.2).le⟩
    · intro j x hx hn
      have := out x (h.sub _ hx) hn
      exact h.partner (by omega)
  rcases h.light_window (by omega) lT with ⟨w, hw, wT, qt⟩ | ⟨z, hz⟩
  · -- all light pairs are of one point
    have cR : #(insert w T) = #T + 1 := card_insert_of_notMem wT
    have out : ∀ x ∈ H, x ∉ insert w T → 2 * #(nonN G H x) + 1 ≤ u ∧ #(pr S c x) = 0 := by
      intro x hx hn
      simp only [mem_insert, not_or] at hn
      have := qt x hx hn.2 hn.1
      have := h.pairs hx
      omega
    have hR : insert w T ⊆ H := insert_subset hw TH
    have hW : ∀ x ∈ H, x ∉ insert w T → ∀ t, x ∈ S t → x ∈ S (t + 1) →
        t % c = 0 % c ∨ t % c = (0 + 1) % c := fun x hx hn t x1 x2 =>
      absurd x2 (h.no_pair (out x hx hn).2 t x1)
    by_cases hsp : #T = 2 ∧ u ≤ 5
    · obtain ⟨T2, u5⟩ := hsp
      obtain ⟨p, q, hpq, eT⟩ := card_eq_two.1 T2
      have hp := (mT p).1 (by rw [eT]; simp)
      have hq := (mT q).1 (by rw [eT]; simp)
      have gpq := h.tops_apart hu hp.1 hq.1 hpq hp.2 hq.2
      by_cases u4 : u = 4
      · have : nonN G H p ⊆ {p, w} := by
          intro y hy
          by_contra hn
          simp only [mem_insert, mem_singleton, not_or] at hn
          have hyH := (mem_non.1 hy).1
          have yq : y ≠ q := by rintro rfl; exact (mem_non.1 hy).2 gpq
          have := out y hyH (by rw [eT]; simp [hn.1, hn.2, yq])
          have h2 : ({y, p} : Finset V) ⊆ nonN G H y := by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨self_non hyH, symm_non hp.1 hy⟩
          have := card_le_card h2
          rw [card_pair hn.1] at this
          omega
        have := (card_le_card this).trans card_le_two
        have := hp.2
        omega
      · obtain rfl : u = 5 := by omega
        refine h.close hc17 (R := insert w T) (by omega) hR (b := 1)
          (fun a h1 h2 => by have := out a h1 h2; omega) (by omega) 0 hW fun t hX => ?_
        by_cases both : insert w T ⊆ S t ∧ insert w T ⊆ S (t + 1)
        · exact Or.inr (Or.inr ⟨⟨w, mem_insert_self _ _⟩, by omega, fun a ha =>
            ⟨both.1 ha, both.2 ha⟩⟩)
        obtain ⟨x, x1, xR⟩ := exists_mem_notMem_of_card_lt_card
          (show #(insert w T) < #(S t) by have := h.low t; omega)
        obtain ⟨x', x2, xR'⟩ := exists_mem_notMem_of_card_lt_card
          (show #(insert w T) < #(S (t + 1)) by have := h.low (t + 1); omega)
        have ox := out x (h.sub _ x1) xR
        have ox' := out x' (h.sub _ x2) xR'
        obtain ⟨y, y1, g, yT, y', y2, g', yT', hy⟩ : ∃ y ∈ S t, G.Adj x y ∧ y ∉ T ∧
            ∃ y' ∈ S (t + 1), G.Adj x' y' ∧ y' ∉ T ∧ y ≠ y' := by
          by_cases p1 : ∃ y ∈ S t, G.Adj x y ∧ y ∉ insert w T
          · obtain ⟨y, y1, g, yR⟩ := p1
            obtain ⟨y', y2, g', yR'⟩ := h.partner (S := S) (j := t + 1) (x := x') (Q := T) (by omega)
            exact ⟨y, y1, g, fun a => yR (mem_insert_of_mem a), y', y2, g', yR',
              by rintro rfl; exact yR (hX y y1 y2)⟩
          by_cases p2 : ∃ y ∈ S (t + 1), G.Adj x' y ∧ y ∉ insert w T
          · obtain ⟨y', y2, g', yR'⟩ := p2
            obtain ⟨y, y1, g, yR⟩ := h.partner (S := S) (j := t) (x := x) (Q := T) (by omega)
            exact ⟨y, y1, g, yR, y', y2, g', fun a => yR' (mem_insert_of_mem a),
              by rintro rfl; exact yR' (hX y y1 y2)⟩
          exact absurd ⟨(h.no_partner p1 (by omega)).2.1, (h.no_partner p2 (by omega)).2.1⟩ both
        have sub : S t ∩ S (t + 1) ⊆ insert w T := fun a ha =>
          hX a (mem_inter.1 ha).1 (mem_inter.1 ha).2
        have cX := card_le_card sub
        rcases h.places (R := insert w T) (R' := T) (b := 2) (l := 0) TH
          (fun a h1 h2 => by have := lT a h1 h2; omega) (by omega) hX
          (fun a h1 h2 => (h.quiet_lm (out a h1 h2).2).le) (by omega) (subset_insert _ _)
          x1 y1 x2 y2 xR xR' g g' hy yT yT' with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · omega
    · refine h.close_gen hc17 hR (by omega) 0 ((u - 3) / 2) 0 (by omega) hW ?_ (by omega) ?_
        (Or.inl (by omega))
      · intro x hx hn
        have := out x hx hn
        exact ⟨by omega, (h.quiet_lm this.2).le⟩
      · intro j x hx hn
        have := out x (h.sub _ hx) hn
        exact h.partner (by omega)
  · -- all light pairs are at two places
    have out : ∀ x ∈ H, x ∉ T → 2 * #(nonN G H x) ≤ u + 1 ∧ lm S c x ≤ 1 := by
      intro x hx hn
      have := h.window_count (hz x hx hn)
      have := h.pairs hx
      omega
    by_cases hsp : #T = 2 ∧ u ≤ 5
    · obtain ⟨T2, u5⟩ := hsp
      obtain ⟨p, q, hpq, eT⟩ := card_eq_two.1 T2
      have hp := (mT p).1 (by rw [eT]; simp)
      have hq := (mT q).1 (by rw [eT]; simp)
      have gpq := h.tops_apart hu hp.1 hq.1 hpq hp.2 hq.2
      -- a light point without partner: its nonN-neighbour and one of the two
      have mis : ∀ x ∈ H, x ∉ T → #(nonN G H x) + 2 = u → (∀ y ∈ T, G.Adj x y) →
          #(nonN G H x) + #(nonN G H p) ≤ u + 1 ∧ #(nonN G H x) + #(nonN G H q) ≤ u + 1 := by
        intro x hx hn cx ad
        have gp := ad p (by rw [eT]; simp)
        have gq := ad q (by rw [eT]; simp)
        obtain ⟨y, hy, yx⟩ := exists_mem_ne (show 1 < #(nonN G H x) by omega) x
        have hyH := (mem_non.1 hy).1
        have yp : y ≠ p := by rintro rfl; exact (mem_non.1 hy).2 gp
        have yq : y ≠ q := by rintro rfl; exact (mem_non.1 hy).2 gq
        have oy := out y hyH (by rw [eT]; simp [yp, yq])
        have one : ∀ r ∈ H, r ≠ x → r ≠ y → r ∈ nonN G H y → u = 5 := by
          intro r hr rx ry hh
          have : ({y, x, r} : Finset V) ⊆ nonN G H y := by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨self_non hyH, symm_non hx hy, hh⟩
          have := card_le_card this
          rw [card_eq_three.2 ⟨y, x, r, yx, ry.symm, rx.symm, rfl⟩] at this
          omega
        by_cases a1 : G.Adj y q
        · have e1 := h.two_exact hp.1 hq.1 hx hy yx hpq hp.2 hq.2 gp gq (by omega) a1
          refine ⟨e1, ?_⟩
          by_cases a2 : G.Adj y p
          · exact h.two_exact hq.1 hp.1 hx hy yx hpq.symm hq.2 hp.2 gq gp (by omega) a2
          · have := one p hp.1 gp.ne' yp.symm (mem_non.2 ⟨hp.1, a2⟩)
            omega
        · have u5 := one q hq.1 gq.ne' yq.symm (mem_non.2 ⟨hq.1, a1⟩)
          by_cases a2 : G.Adj y p
          · have := h.two_exact hq.1 hp.1 hx hy yx hpq.symm hq.2 hp.2 gq gp (by omega) a2
            omega
          · exfalso
            have h4 : ({y, x, p, q} : Finset V) ⊆ nonN G H y := by
              simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨self_non hyH, symm_non hx hy, mem_non.2 ⟨hp.1, a2⟩, mem_non.2 ⟨hq.1, a1⟩⟩
            have := card_le_card h4
            rw [card_insert_of_notMem (by simp [yx, yp, yq]),
              card_insert_of_notMem (by simp [gp.ne, gq.ne]), card_pair hpq] at this
            omega
      by_cases u4 : u = 4
      · subst u4
        refine h.close hc17 (R := T) (by omega) TH (b := 1)
          (fun a h1 h2 => by have := out a h1 h2; omega) (by omega) z hz fun t hX => ?_
        have sub : S t ∩ S (t + 1) ⊆ T := fun a ha => hX a (mem_inter.1 ha).1 (mem_inter.1 ha).2
        have cX := card_le_card sub
        obtain ⟨x, x1, xR⟩ := exists_mem_notMem_of_card_lt_card
          (show #T < #(S t) by have := h.low t; omega)
        obtain ⟨x', x2, xR'⟩ := exists_mem_notMem_of_card_lt_card
          (show #T < #(S (t + 1)) by have := h.low (t + 1); omega)
        have ox := out x (h.sub _ x1) xR
        have ox' := out x' (h.sub _ x2) xR'
        have pT : p ∈ T := by rw [eT]; simp
        have pq : p ∉ ({q} : Finset V) := by simpa using hpq
        have sq : ({q} : Finset V) ⊆ T := by rw [eT]; simp
        by_cases p1 : ∃ y ∈ S t, G.Adj x y ∧ y ∉ T
        · obtain ⟨y, y1, g, yR⟩ := p1
          by_cases p2 : ∃ y ∈ S (t + 1), G.Adj x' y ∧ y ∉ T
          · obtain ⟨y', y2, g', yR'⟩ := p2
            rcases h.places (R := T) (R' := T) (b := 1) (l := 1) TH
              (fun a h1 h2 => by have := out a h1 h2; omega) (by omega) hX
              (fun a h1 h2 => (out a h1 h2).2) le_rfl subset_rfl
              x1 y1 x2 y2 xR xR' g g' (by rintro rfl; exact yR (hX y y1 y2)) yR yR' with e | e | e
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
            · have := eq_of_subset_of_card_le sub (by omega)
              exact Or.inr (Or.inr ⟨⟨p, pT⟩, by omega, fun a ha => by
                rwa [← this, mem_inter] at ha⟩)
          · obtain ⟨c1, c2, c3⟩ := h.no_partner p2 (by omega)
            have e1 := (mis x' (h.sub _ x2) xR' (by omega) c3).1
            have oy := out y (h.sub _ y1) yR
            have s1 := card_pos.2 ⟨x, self_non (G := G) (h.sub _ x1)⟩
            have un := card_union_add_card_inter (S t) (S (t + 1))
            have unH := card_le_card (union_subset (h.sub t) (h.sub (t + 1)))
            rcases h.nb2 {q} (sq.trans TH) 1 1 2 t x x1 y y1 x' x2 p (c2 pT) (fun a => xR (hX x x1 a))
              (fun a => xR' (hX x' a x2)) g (c3 p pT) (by rintro rfl; exact yR pT) (fun a => xR (sq a))
              (fun a => yR (sq a)) (fun a => xR' (sq a)) pq
              (fun a h1 h2 _ h4 => by
                have := (out a h1 (by rw [eT]; simpa [h4] using h2)).1; omega)
              (by omega) (by omega) (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
              (by rw [card_singleton]; omega) (#H - 6) (by rw [card_singleton]; omega)
              (by rw [card_singleton]; omega) (by rw [card_singleton]; omega) with e | e | e
            · left; omega
            · right; left; omega
            · omega
        · obtain ⟨c1, c2, c3⟩ := h.no_partner p1 (by omega)
          by_cases p2 : ∃ y ∈ S (t + 1), G.Adj x' y ∧ y ∉ T
          · obtain ⟨y', y2, g', yR'⟩ := p2
            have e1 := (mis x (h.sub _ x1) xR (by omega) c3).1
            have oy := out y' (h.sub _ y2) yR'
            have s1 := card_pos.2 ⟨x', self_non (G := G) (h.sub _ x2)⟩
            have un := card_union_add_card_inter (S t) (S (t + 1))
            have unH := card_le_card (union_subset (h.sub t) (h.sub (t + 1)))
            rcases h.nb2 {q} (sq.trans TH) 1 2 1 t x x1 p (c2 pT) x' x2 y' y2 (fun a => xR (hX x x1 a))
              (fun a => xR' (hX x' a x2)) (c3 p pT) g' (by rintro rfl; exact yR' pT) (fun a => xR (sq a))
              pq (fun a => xR' (sq a)) (fun a => yR' (sq a))
              (fun a h1 h2 h4 _ => by
                have := (out a h1 (by rw [eT]; simpa [h4] using h2)).1; omega)
              (by omega) (by omega) (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
              (by rw [card_singleton]; omega) (#H - 6) (by rw [card_singleton]; omega)
              (by rw [card_singleton]; omega) (by rw [card_singleton]; omega) with e | e | e
            · left; omega
            · right; left; omega
            · omega
          · have := (h.no_partner p2 (by omega)).2.1
            exact Or.inr (Or.inr ⟨⟨p, pT⟩, by omega, fun a ha => ⟨c2 ha, this ha⟩⟩)
      · obtain rfl : u = 5 := by omega
        refine h.close_gen hc17 TH (by omega) z 2 1 le_rfl hz ?_ (by omega) ?_ (Or.inl (by omega))
        · intro x hx hn
          have := out x hx hn
          exact ⟨by omega, this.2⟩
        · intro j x hx hn
          have ox := out x (h.sub _ hx) hn
          by_contra hh
          obtain ⟨c1, c2, c3⟩ := h.no_partner hh (by omega)
          have := mis x (h.sub _ hx) hn (by omega) c3
          have := hp.2
          omega
    · refine h.close_gen hc17 TH (by omega) z ((u - 1) / 2) 1 le_rfl hz ?_ (by omega) ?_
        (Or.inl (by omega))
      · intro x hx hn
        have := out x hx hn
        exact ⟨by omega, this.2⟩
      · intro j x hx hn
        have := out x (h.sub _ hx) hn
        exact h.partner (by omega)

end Sys

end Posa
