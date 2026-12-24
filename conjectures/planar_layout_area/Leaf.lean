import conjectures.planar_layout_area.Piece
import conjectures.planar_layout_area.RingUp

/-! From the graph to the net of pieces (one place) and back (all places). -/

noncomputable section

namespace PlanarLayout

open Reg Classical

variable {N P : Type*} [Fintype N] [Fintype P] {G : SimpleGraph N} {pl : N → P} {Us : Sym2 N → P → P → Prop} {c r s r' s' a b : ℝ}

/-- an edge that leaves a place has a first piece -/
theorem Rts.first (R : Rts G pl Us) {u v : N} (h : G.Adj u v) (h' : pl u ≠ pl v) : ∃ q, Us s(u, v) (pl u) q := by
  rcases Relation.ReflTransGen.cases_head (R.conn u v h h') with h1 | ⟨q, h1, -⟩
  · exact absurd h1 h'
  · exact ⟨q, h1⟩

/-- the pieces that leave the place `p` -/
theorem Rts.cut_one (R : Rts G pl Us) {p : P} {x y : Pc N P} (h : (pcs G pl Us).Adj x y) (hx : x ∈ pcSet pl {p}) (hy : y ∉ pcSet pl {p}) : ∃ e q, x = .inr (e, p) ∧ y = .inr (e, q) ∧ q ≠ p ∧ Us e p q := by
  rcases x with u | ⟨e, p1⟩ <;> rcases y with v | ⟨e', q⟩
  · rw [mem_pcSet_l] at hx hy; exact absurd (h.2 ▸ hx) hy
  · rw [mem_pcSet_l] at hx; rw [mem_pcSet_r] at hy; exact absurd (h.2.2 ▸ hx) hy
  · rw [mem_pcSet_r] at hx; rw [mem_pcSet_l] at hy; exact absurd (h.2.2.symm ▸ hx) hy
  · rw [mem_pcSet_r, Finset.mem_singleton] at hx hy
    obtain ⟨h1, h2, h3⟩ := h
    simp only at hx hy h1 h2 h3
    subst hx; subst h1
    exact ⟨e, q, rfl, rfl, hy, h3.elim id (R.symm _ _ _)⟩

/-- **Leaf.** If the nodes at one place fit, then so do these nodes together with the pieces at this place. -/
theorem leaf (R : Rts G pl Us) (hc : 0 < c) (hc' : c ≤ 1 / 100) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb' : b ≤ c ^ 2 / 2000 * √a) (e1 : r * (1 + c) ≤ r') (e2 : s * (1 + c) ≤ s') (hr' : r' ≤ 100) (hs' : s' ≤ 100)
    {p : P} {S : Finset N} (hS : ∀ u, u ∈ S ↔ pl u = p) (F : Fits (.plain G) c r' s' ∅ S a) (hb : ((cut (pcs G pl Us) (pcSet pl {p})).card : ℝ) + (cut (.plain G) S).card + 1 ≤ b) :
    Fits (pcs G pl Us) c r s ∅ (pcSet pl {p}) (a + cutCost c b a) := by
  intro V hV _ hX π hπ
  obtain ⟨h1, ro, h2, h3⟩ := hπ
  obtain ⟨pos, U, p0, u1, u2, u3, u4, u5⟩ := ring_up hc hc' hr hs ha hb' e1 e2 hr' hs' F hV hX (cut (pcs G pl Us) (pcSet pl {p})) (pcs G pl Us).lab π ro h1 h2 h3 hb
  have lr : ∀ (u : N) (y : Sym2 N × P), u ∈ S → (pcs G pl Us).Adj (.inl u) (.inr y) → Joined (U y.1) (pos u) (p0 y.1) := by
    intro u ⟨e, q⟩ hu h
    obtain ⟨hC, hm, hq⟩ := h
    obtain ⟨v, rfl, h4, h5⟩ := hC.other hm
    exact u4 u hu v (fun hv => h5 (((hS u).1 hu).trans ((hS v).1 hv).symm)) h4
  refine ⟨fun x => match x with | .inl u => pos u | .inr y => p0 y.1, U, u1, u2, ?_, ?_⟩
  · intro x hx y hy h
    rcases x with u | ⟨e, p1⟩ <;> rcases y with v | ⟨e', q⟩
    · rw [mem_pcSet_l, Finset.mem_singleton] at hx hy
      exact u3 u ((hS u).2 hx) v ((hS v).2 hy) h.1
    · rw [mem_pcSet_l, Finset.mem_singleton] at hx
      exact lr u _ ((hS u).2 hx) h
    · rw [mem_pcSet_l, Finset.mem_singleton] at hy
      exact (lr v _ ((hS v).2 hy) h.symm).symm
    · rw [mem_pcSet_r, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) h.2.1
  · intro x hx y hy h
    obtain ⟨e, q, rfl, rfl, h4, h5⟩ := R.cut_one h hx hy
    have := u5 _ (mem_cut.2 ⟨h, Or.inl ⟨hx, hy⟩⟩)
    rw [pcs_lab_rr] at this ⊢
    exact this

/-- **Top.** If the nodes of `S` and all pieces at the places in `T` fit, then so do the nodes of `S`. `o` is the place outside. -/
theorem top (R : Rts G pl Us) (hc : 0 < c) (hc' : c ≤ 1 / 100) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb' : b ≤ c ^ 2 / 2000 * √a) (e1 : r * (1 + c) ≤ r') (e2 : s * (1 + c) ≤ s') (hr' : r' ≤ 100) (hs' : s' ≤ 100)
    {o : P} {S : Finset N} {S' : Finset (Pc N P)} (k1 : ∀ u, .inl u ∈ S' ↔ u ∈ S) (k2 : ∀ y : Sym2 N × P, .inr y ∈ S' ↔ y.2 ≠ o) (k3 : ∀ u ∉ S, pl u = o)
    (F : Fits (pcs G pl Us) c r' s' ∅ S' a) (hb : ((cut (.plain G) S).card : ℝ) + (cut (pcs G pl Us) S').card + 1 ≤ b) :
    Fits (.plain G) c r s ∅ S (a + cutCost c b a) := by
  intro V hV _ hX π hπ
  obtain ⟨h1, ro, h2, h3⟩ := hπ
  obtain ⟨pos, U, p0, u1, u2, u3, u4, u5⟩ := ring_up hc hc' hr hs ha hb' e1 e2 hr' hs' F hV hX (cut (.plain G) S) id π ro h1 h2 h3 hb
  -- what is joined to an end of an edge
  have start : ∀ u v, u ∈ S → G.Adj u v → pl u ≠ pl v → (pl u ≠ o → Joined (U s(u, v)) (pos (.inl u)) (pos (.inr (s(u, v), pl u)))) ∧ (pl u = o → Joined (U s(u, v)) (pos (.inl u)) (p0 s(u, v))) := by
    intro u v hu h h'
    have hA := pcs_lr (Us := Us) h h'
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · exact u3 _ ((k1 u).2 hu) _ ((k2 _).2 hp) hA
    · exact u4 _ ((k1 u).2 hu) _ (fun hh => (k2 _).1 hh hp) hA
  have way : ∀ u v, u ∈ S → G.Adj u v → pl u ≠ pl v → ∀ q, Relation.ReflTransGen (Us s(u, v)) (pl u) q →
      (q ≠ o → Joined (U s(u, v)) (pos (.inl u)) (pos (.inr (s(u, v), q)))) ∧ (q = o → Joined (U s(u, v)) (pos (.inl u)) (p0 s(u, v))) := by
    intro u v hu h h' q hq
    induction hq with
    | refl => exact start u v hu h h'
    | @tail q1 q2 _ h12 ih =>
      have hA := pcs_rr R h12
      have hl := pcs_lab_rr (G := G) (pl := pl) (Us := Us) s(u, v) q1 q2
      have hl' := pcs_lab_rr (G := G) (pl := pl) (Us := Us) s(u, v) q2 q1
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · by_cases h1 : q1 = o
        · have := u4 _ ((k2 (s(u, v), q2)).2 hp) _ (fun hh => (k2 _).1 hh h1) hA.symm
          rw [hl'] at this
          exact (ih.2 h1).trans this.symm
        · have := u3 _ ((k2 (s(u, v), q1)).2 h1) _ ((k2 _).2 hp) hA
          rw [hl] at this
          exact (ih.1 h1).trans this
      · by_cases h1 : q1 = o
        · exact ih.2 h1
        · have := u4 _ ((k2 (s(u, v), q1)).2 h1) _ (fun hh => (k2 _).1 hh hp) hA
          rw [hl] at this
          exact (ih.1 h1).trans this
  refine ⟨fun u => pos (.inl u), U, u1, u2, ?_, ?_⟩
  · intro u hu v hv h
    change Joined (U s(u, v)) _ _
    by_cases h' : pl u = pl v
    · exact u3 _ ((k1 u).2 hu) _ ((k1 v).2 hv) (pcs_ll h h')
    · have w := way u v hu h h' _ (R.conn u v h h')
      have z := start v u hv h.symm (Ne.symm h')
      rw [Sym2.eq_swap (a := v)] at z
      by_cases h1 : pl v = o
      · exact (w.2 h1).trans (z.2 h1).symm
      · exact (w.1 h1).trans (z.1 h1).symm
  · intro u hu v hv h
    change Joined (U s(u, v)) _ (V.pt (π s(u, v)))
    refine Joined.trans ?_ (u5 _ (mem_cut.2 ⟨h, Or.inl ⟨hu, hv⟩⟩))
    change Joined (U s(u, v)) _ (p0 s(u, v))
    by_cases h' : pl u = pl v
    · exact u4 _ ((k1 u).2 hu) _ (fun hh => hv ((k1 v).1 hh)) (pcs_ll h h')
    · exact (way u v hu h h' _ (R.conn u v h h')).2 (k3 v hv)

/-- ranks can be made small -/
theorem rerank {β : Type*} (B : Finset β) (r : β → ℕ) (h : ∀ x ∈ B, ∀ y ∈ B, r x = r y → x = y) : ∃ t : β → ℕ, (∀ x ∈ B, ∀ y ∈ B, t x = t y → x = y) ∧ ∀ x ∈ B, t x < B.card ∧ t x ≤ r x := by
  refine ⟨fun x => (B.filter fun y => r y < r x).card, ?_, ?_⟩
  · have mono : ∀ x ∈ B, ∀ y ∈ B, r x < r y → (B.filter fun z => r z < r x).card < (B.filter fun z => r z < r y).card := by
      intro x hx y hy hxy
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun hh => ?_⟩
      · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
      · have := hh (Finset.mem_filter.2 ⟨hx, hxy⟩)
        simp at this
    intro x hx y hy hxy
    rcases lt_trichotomy (r x) (r y) with h1 | h1 | h1
    · exact absurd hxy (mono x hx y hy h1).ne
    · exact h x hx y hy h1
    · exact absurd hxy (mono y hy x hx h1).ne'
  · intro x hx
    constructor
    · refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hh => ?_⟩
      have := hh hx
      simp at this
    · calc (B.filter fun y => r y < r x).card = ((B.filter fun y => r y < r x).image r).card := by
            refine (Finset.card_image_of_injOn fun y hy z hz hyz => ?_).symm
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hz
            exact h y hy.1 z hz.1 hyz
        _ ≤ (Finset.range (r x)).card := by
            refine Finset.card_le_card fun z hz => ?_
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
            exact Finset.mem_range.2 (Finset.mem_filter.1 hy).2
        _ = r x := Finset.card_range _

/-- nodes that stay outside of all places fit as in the graph -/
theorem outer {o : P} {S : Finset N} (hS : ∀ u ∈ S, pl u = o) (F : Fits (.plain G) c r s ∅ S a) : Fits (pcs G pl Us) c r s ∅ (S.image .inl) a := by
  intro V hV hσ hX π hπ
  have mS : ∀ u, (.inl u : Pc N P) ∈ S.image .inl ↔ u ∈ S := by intro u; simp
  have mR : ∀ y : Sym2 N × P, (.inr y : Pc N P) ∉ S.image .inl := by intro y; simp
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨fun _ => (0, 0), fun _ => ∅, by simp, by simp [Load], ?_, ?_⟩ <;>
    · rintro (u | y) hx
      · exact hN.elim u
      · exact absurd hx (mR y)
  -- the piece that belongs to an edge
  let g : N → N → Sym2 (Pc N P) := fun u v => if pl u = pl v then s(.inl u, .inl v) else s(.inl u, .inr (s(u, v), pl u))
  have gc : ∀ u v, u ∈ S → v ∉ S → G.Adj u v → g u v ∈ cut (pcs G pl Us) (S.image .inl) ∧ (pcs G pl Us).lab (g u v) = s(u, v) := by
    intro u v hu hv h
    by_cases h' : pl u = pl v
    · simp only [g, if_pos h']
      exact ⟨mem_cut.2 ⟨pcs_ll h h', Or.inl ⟨(mS u).2 hu, fun hh => hv ((mS v).1 hh)⟩⟩, rfl⟩
    · simp only [g, if_neg h']
      exact ⟨mem_cut.2 ⟨pcs_lr h h', Or.inl ⟨(mS u).2 hu, mR _⟩⟩, rfl⟩
  have ex : ∀ e, ∃ x, e ∈ cut (.plain G) S → x ∈ cut (pcs G pl Us) (S.image .inl) ∧ (pcs G pl Us).lab x = e ∧ ∃ u v, u ∈ S ∧ v ∉ S ∧ e = s(u, v) ∧ x = g u v := by
    intro e; induction e with
    | _ u v =>
      by_cases he : s(u, v) ∈ cut (.plain G) S
      · rcases mem_cut.1 he with ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨g u v, fun _ => ⟨(gc u v h1 h2 h).1, (gc u v h1 h2 h).2, u, v, h1, h2, rfl, rfl⟩⟩
        · exact ⟨g v u, fun _ => ⟨(gc v u h1 h2 h.symm).1, (gc v u h1 h2 h.symm).2.trans Sym2.eq_swap, v, u, h1, h2, Sym2.eq_swap, rfl⟩⟩
      · exact ⟨s(.inl u, .inl u), fun h => absurd h he⟩
  choose x hx using ex
  obtain ⟨h1, ro, h2, h3⟩ := hπ
  have inj : ∀ e ∈ cut (.plain G) S, ∀ e' ∈ cut (.plain G) S, x e = x e' → e = e' := fun e he e' he' h => by rw [← (hx e he).2.1, ← (hx e' he').2.1, h]
  have gp : GoodPins V (cut (.plain G) S) (fun e => π (x e)) := by
    refine ⟨fun e he e' he' h => inj e he e' he' (h1 _ (hx e he).1 _ (hx e' he').1 h), ?_⟩
    obtain ⟨t, t1, t2⟩ := rerank (cut (.plain G) S) (fun e => ro (x e)) (fun e he e' he' h => inj e he e' he' (h2 _ (hx e he).1 _ (hx e' he').1 h))
    refine ⟨t, t1, fun e he => ⟨(t2 e he).1, (h3 _ (hx e he).1).2.mono ?_⟩⟩
    have : (t e : ℝ) ≤ ro (x e) := by exact_mod_cast (t2 e he).2
    linarith
  obtain ⟨pos, U, a1, a2, a3, a4⟩ := F V hV hσ hX _ gp
  refine ⟨fun y => match y with | .inl u => pos u | .inr y => V.pt (π (x y.1)), U, a1, a2, ?_, ?_⟩
  · rintro (u | y) hu
    · rintro (v | y) hv h
      · exact a3 u ((mS u).1 hu) v ((mS v).1 hv) h.1
      · exact absurd hv (mR y)
    · exact absurd hu (mR y)
  · rintro (u | y) hu
    · have hu' := (mS u).1 hu
      -- the piece of this edge is the one that was chosen
      have key : ∀ v, v ∉ S → G.Adj u v → x s(u, v) = g u v := by
        intro v hv h
        have he : s(u, v) ∈ cut (.plain G) S := mem_cut.2 ⟨h, Or.inl ⟨hu', hv⟩⟩
        obtain ⟨-, -, u', v', h4, h5, h6, h7⟩ := hx _ he
        rcases Sym2.eq_iff.1 h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h7
        · exact absurd hu' h5
      rintro (v | ⟨e, q⟩) hv h
      · have hv' : v ∉ S := fun hh => hv ((mS v).2 hh)
        have : Joined (U s(u, v)) (pos u) (V.pt (π (x s(u, v)))) := a4 u hu' v hv' h.1
        rw [key v hv' h.1] at this
        simp only [g, if_pos h.2] at this
        exact this
      · obtain ⟨hC, hm, hq⟩ := h
        obtain ⟨v, rfl, h4, h5⟩ := hC.other hm
        simp only at hq; subst hq
        have hv' : v ∉ S := fun hh => h5 ((hS u hu').trans (hS v hh).symm)
        have : Joined (U s(u, v)) (pos u) (V.pt (π (x s(u, v)))) := a4 u hu' v hv' h4
        rw [key v hv' h4] at this
        simp only [g, if_neg h5] at this
        exact this
    · exact absurd hu (mR y)

end PlanarLayout
