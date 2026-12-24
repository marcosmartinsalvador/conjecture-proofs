import conjectures.planar_layout_area.Own

/-! The routes of the edges along the tiles, and the number of wires at a contact. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq}

theorem Til.tl'_eq (T : Til l g B) {W : Tl l g B} {p : ℝ × ℝ} (h : W.1.Mem l p) : T.tl' (W.mem T h).1 = W := Subtype.ext (W.mem T h).2

namespace Bxs

variable {Λ : ℝ} {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx) [Fintype (Tl l g B)]
include S H

/-- a tile between the owners of two cells -/
theorem mid {x y : Cell} (h : GridStep x y) {V V' : Tl l g B} (h1 : own bx x = some V) (h2 : own bx y = some V') :
    (∃ q, V.1.Mem l q ∧ pd q (pos R l x) ≤ V.1.sd l / 16) ∧ (∃ q, V'.1.Mem l q ∧ pd q (pos R l x) ≤ V'.1.sd l / 16) ∧
      ∃ U : Tl l g B, Nb' (some V) (some U) ∧ Nb' (some U) (some V') ∧ ∃ q, U.1.Mem l q ∧ pd q (pos R l x) ≤ U.1.sd l / 16 := by
  have v0 := V.1.sd_pos S.l0
  have v0' := V'.1.sd_pos S.l0
  have u := unit_le S.hm v0
  have u' := unit_le S.hm v0'
  obtain ⟨q, q1, q2⟩ := H.close S V (own_spec h1).1
  obtain ⟨q', q1', q2'⟩ := H.close S V' (own_spec h2).1
  have st := S.step V h
  have t1 := pd_tri q (pos R l x) (pos R l y)
  obtain ⟨-, c1, c2⟩ := H.nt_box S q1 (own_spec h2).1 (by linarith)
  have e : V'.1.sd l / 2 ^ m ≤ 2 * (V.1.sd l / 2 ^ m) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right c2 (by positivity)
  have st' := S.step V' h
  have t2 := pd_tri q (pos R l y) q'
  rw [pd_comm (pos R l y) q'] at t2
  have t3 := pd_tri q' (pos R l y) (pos R l x)
  rw [pd_comm (pos R l y) (pos R l x)] at t3
  refine ⟨⟨q, q1, by linarith⟩, ⟨q', q1', by linarith⟩, ?_⟩
  obtain ⟨m1, m2⟩ := V.mem S.T q1
  obtain ⟨m1', m2'⟩ := V'.mem S.T q1'
  obtain ⟨r, hr, r1, r2, r3⟩ := path S.T m1 m1' (by rw [m2]; linarith)
  rw [S.T.tl'_eq q1] at r1
  rw [S.T.tl'_eq q1'] at r2
  have hU : (S.T.tl' hr).1.Mem l r := S.T.tl_mem hr
  have c3 := (S.T.cmp q1 hU (by have := (S.T.tl' hr).1.sd_pos S.l0; linarith)).1
  refine ⟨S.T.tl' hr, r1, r2, r, hU, ?_⟩
  have t4 := pd_tri r q (pos R l x)
  rw [pd_comm r q] at t4
  linarith

/-- the owner of a cell at the border of `R` touches the outside -/
theorem edge {x y : Cell} (h : GridStep x y) (hx : x ∈ R.cells) (hy : y ∉ R.cells) {V : Tl l g B} (h1 : own bx x = some V) :
    Nb (some V) none ∧ ∃ q, V.1.Mem l q ∧ pd q (pos R l x) ≤ V.1.sd l / 16 := by
  have hl := S.l0
  have v0 := V.1.sd_pos hl
  have u := unit_le S.hm v0
  obtain ⟨q, q1, q2⟩ := H.close S V (own_spec h1).1
  refine ⟨?_, q, q1, by linarith⟩
  obtain ⟨m1, m2⟩ := V.mem S.T q1
  have st := S.step V h
  have s1 := (abs_le.1 ((le_max_left _ _).trans st : |(pos R l x).1 - (pos R l y).1| ≤ _))
  have s2 := (abs_le.1 ((le_max_right _ _).trans st : |(pos R l x).2 - (pos R l y).2| ≤ _))
  have r1 := (abs_le.1 ((le_max_left _ _).trans q2 : |q.1 - (pos R l x).1| ≤ _))
  have r2 := (abs_le.1 ((le_max_right _ _).trans q2 : |q.2 - (pos R l x).2| ≤ _))
  have hy' : ¬ In l (pos R l y) := fun h => hy ((pos_in hl S.ok).2 h)
  have := edge_nb S.T m1 (by
    rw [m2]
    by_contra hh
    push Not at hh
    exact hy' ⟨⟨by linarith [hh.1.1], by linarith [hh.1.2]⟩, by linarith [hh.2.1], by linarith [hh.2.2]⟩)
  rwa [S.T.tl'_eq q1] at this

end Bxs

variable [Fintype (Tl l g B)]

/-- the tile between two owners -/
def md (R : Rct) (bx : Tl l g B → Rct) (x y : Cell) : Option (Tl l g B) :=
  if h : ∃ U : Tl l g B, Nb' (own bx x) (some U) ∧ Nb' (some U) (own bx y) ∧ ∃ q, U.1.Mem l q ∧ pd q (pos R l x) ≤ U.1.sd l / 16 then some (Classical.choose h) else none

theorem md_spec {bx : Tl l g B → Rct} {x y : Cell} (h : ∃ U : Tl l g B, Nb' (own bx x) (some U) ∧ Nb' (some U) (own bx y) ∧ ∃ q, U.1.Mem l q ∧ pd q (pos R l x) ≤ U.1.sd l / 16) :
    ∃ U : Tl l g B, md R bx x y = some U ∧ Nb' (own bx x) (some U) ∧ Nb' (some U) (own bx y) ∧ ∃ q, U.1.Mem l q ∧ pd q (pos R l x) ≤ U.1.sd l / 16 := by
  unfold md; rw [dif_pos h]; exact ⟨_, rfl, Classical.choose_spec h⟩

/-- the pieces of the route of one step -/
def U0 (P : Pic G C0) (R : Rct) (bx : Tl l g B → Rct) (e : Sym2 N) (p q : Option (Tl l g B)) : Prop :=
  ∃ x y, (e, x, y) ∈ P.St ∧ x ∈ R.cells ∧ ((y ∈ R.cells ∧ own bx x ≠ own bx y ∧ ((p = own bx x ∧ q = md R bx x y) ∨ (p = md R bx x y ∧ q = own bx y))) ∨ (y ∉ R.cells ∧ p = own bx x ∧ q = none))

/-- the places of the nodes: the nodes in `Z` ride at the place `w` -/
def plc (P : Pic G C0) (bx : Tl l g B → Rct) (Z : Finset N) (w : Option (Tl l g B)) (u : N) : Option (Tl l g B) := if u ∈ Z then w else own bx (P.loc u)

/-- the routes without the wires of the riders -/
def U1 (P : Pic G C0) (R : Rct) (bx : Tl l g B → Rct) (Z : Finset N) (w : Option (Tl l g B)) (e : Sym2 N) (p q : Option (Tl l g B)) : Prop :=
  Crs G (plc P bx Z w) e ∧ p ≠ q ∧ (U0 P R bx e p q ∨ U0 P R bx e q p)

/-- **The routes.** -/
def U2 (P : Pic G C0) (R : Rct) (bx : Tl l g B → Rct) (Z : Finset N) (w : Option (Tl l g B)) (e : Sym2 N) (p q : Option (Tl l g B)) : Prop :=
  U1 P R bx Z w e p q ∨ (Crs G (plc P bx Z w) e ∧ p ≠ q ∧ (∃ u ∈ Z, u ∈ e) ∧ ((p = w ∧ q = none) ∨ (p = none ∧ q = w)))

theorem U1.symm {bx : Tl l g B → Rct} {Z : Finset N} {w : Option (Tl l g B)} : ∀ e p q, U1 P R bx Z w e p q → U1 P R bx Z w e q p := fun _ _ _ h => ⟨h.1, h.2.1.symm, h.2.2.symm⟩

theorem U2.symm {bx : Tl l g B → Rct} {Z : Finset N} {w : Option (Tl l g B)} : ∀ e p q, U2 P R bx Z w e p q → U2 P R bx Z w e q p := by
  rintro e p q (h | ⟨h1, h2, h3, h4⟩)
  · exact Or.inl (U1.symm _ _ _ h)
  · exact Or.inr ⟨h1, h2.symm, h3, h4.symm.imp And.symm And.symm⟩

namespace Bxs

variable {Λ : ℝ} {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx) {Z : Finset N} {w : Option (Tl l g B)}
include S H

/-- the data of one step -/
theorem U0_data {e : Sym2 N} {p q : Option (Tl l g B)} (h : U0 P R bx e p q) (hne : p ≠ q) :
    Nb p q ∧ ∃ x y, (e, x, y) ∈ P.St ∧ x ∈ R.cells ∧ (y ∉ R.cells ∨ own bx x ≠ own bx y) ∧ (∀ W, p = some W → ∃ r, W.1.Mem l r ∧ pd r (pos R l x) ≤ W.1.sd l / 16) ∧ ∀ W, q = some W → ∃ r, W.1.Mem l r ∧ pd r (pos R l x) ≤ W.1.sd l / 16 := by
  obtain ⟨x, y, h1, h2, h3⟩ := h
  have hst : GridStep x y := P.step _ _ _ h1
  obtain ⟨V, hV⟩ := H.own_some S h2
  rcases h3 with ⟨h3, h4, h5⟩ | ⟨h3, rfl, rfl⟩
  · obtain ⟨V', hV'⟩ := H.own_some S h3
    obtain ⟨a1, a2, a3⟩ := H.mid S hst hV hV'
    rw [← hV, ← hV'] at a3
    obtain ⟨U, b1, b2, b3, b4⟩ := md_spec (R := R) a3
    have k1 : ∀ W, own bx x = some W → ∃ r, W.1.Mem l r ∧ pd r (pos R l x) ≤ W.1.sd l / 16 := fun W hW => by rw [hV] at hW; cases hW; exact a1
    have k2 : ∀ W, own bx y = some W → ∃ r, W.1.Mem l r ∧ pd r (pos R l x) ≤ W.1.sd l / 16 := fun W hW => by rw [hV'] at hW; cases hW; exact a2
    have k3 : ∀ W, md R bx x y = some W → ∃ r, W.1.Mem l r ∧ pd r (pos R l x) ≤ W.1.sd l / 16 := fun W hW => by rw [b1] at hW; cases hW; exact b4
    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← b1] at b2
      exact ⟨b2.resolve_left hne, x, y, h1, h2, Or.inr h4, k1, k3⟩
    · rw [← b1] at b3
      exact ⟨b3.resolve_left hne, x, y, h1, h2, Or.inr h4, k3, k2⟩
  · obtain ⟨a1, a2⟩ := H.edge S hst h2 h3 hV
    rw [← hV] at a1
    exact ⟨a1, x, y, h1, h2, Or.inl h3, fun W hW => (by rw [hV] at hW; cases hW; exact a2), fun W hW => by cases hW⟩

/-- the data of a wire at a tile -/
theorem U1_data {e : Sym2 N} {W : Tl l g B} {q : Option (Tl l g B)} (h : U1 P R bx Z w e (some W) q) : Nb (some W) q ∧ (∃ x y, (e, x, y) ∈ Sw P R bx W) ∧ W.1.sd l ≤ 2 * mq l q := by
  obtain ⟨-, hne, h⟩ := h
  have key : Nb (some W) q ∧ ∃ x y, (e, x, y) ∈ P.St ∧ x ∈ R.cells ∧ (y ∉ R.cells ∨ own bx x ≠ own bx y) ∧ (∃ r, W.1.Mem l r ∧ pd r (pos R l x) ≤ W.1.sd l / 16) ∧ ∀ V, q = some V → ∃ r, V.1.Mem l r ∧ pd r (pos R l x) ≤ V.1.sd l / 16 := by
    rcases h with h | h
    · obtain ⟨a, x, y, b, c, d, f, k⟩ := H.U0_data S h hne
      exact ⟨a, x, y, b, c, d, f _ rfl, k⟩
    · obtain ⟨a, x, y, b, c, d, f, k⟩ := H.U0_data S h hne.symm
      exact ⟨a.symm, x, y, b, c, d, k _ rfl, f⟩
  obtain ⟨a, x, y, b, c, d, ⟨r, r1, r2⟩, k⟩ := key
  have w0 := W.1.sd_pos S.l0
  refine ⟨a, ⟨x, y, Finset.mem_filter.2 ⟨b, ⟨c, ?_⟩, d⟩⟩, ?_⟩
  · have d1 := abs_le.1 ((le_max_left _ _).trans r2 : |r.1 - (pos R l x).1| ≤ _)
    have d2 := abs_le.1 ((le_max_right _ _).trans r2 : |r.2 - (pos R l x).2| ≤ _)
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := r1
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rcases q with _ | V
    · have := W.1.sd_le S.l0
      unfold mq; linarith
    · obtain ⟨r', r3, r4⟩ := k V rfl
      have v0 := V.1.sd_pos S.l0
      have := pd_tri r (pos R l x) r'
      rw [pd_comm (pos R l x) r'] at this
      exact (S.T.cmp r1 r3 (by linarith)).1

variable [Fintype N]

/-- **Few wires at every contact.** -/
theorem few1 (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κc) (W : Tl l g B) : Few (U1 P R bx Z w) cmk (4 * (1024 * Λ + 9 * κc)) W := by
  have w0 := W.1.sd_pos S.l0
  refine ⟨fun q e h => (H.U1_data S h).1.cmk.1, fun q e h => ?_⟩
  obtain ⟨h1, -, h2⟩ := H.U1_data S h
  have h3 := h1.cmk.2
  have h4 : W.1.sd l / 2 ≤ min (mq l (some W)) (mq l q) := le_min (by unfold mq; linarith) (by linarith)
  have h5 : (us (U1 P R bx Z w) (some W) q).card ≤ (Sw P R bx W).card := by
    refine (Finset.card_le_card (t := (Sw P R bx W).image Prod.fst) fun e' he' => ?_).trans Finset.card_image_le
    obtain ⟨x, y, hxy⟩ := (H.U1_data S (Finset.mem_filter.1 he').2).2.1
    exact Finset.mem_image.2 ⟨_, hxy, rfl⟩
  have h6 := H.Sw_le S hΛ hκ W
  have h7 : ((us (U1 P R bx Z w) (some W) q).card : ℝ) ≤ (Sw P R bx W).card := by exact_mod_cast h5
  have h8 : (0 : ℝ) ≤ 1024 * Λ + 9 * κc := by positivity
  have h9 := mul_le_mul_of_nonneg_left (h4.trans h3) h8
  linarith

/-- the full routes are the same at tiles without a rider -/
theorem few2 (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κc) (W : Tl l g B) (hW : some W ≠ w) : Few (U2 P R bx Z w) cmk (4 * (1024 * Λ + 9 * κc)) W := by
  have key : ∀ e q, U2 P R bx Z w e (some W) q ↔ U1 P R bx Z w e (some W) q := by
    intro e q
    refine ⟨fun h => ?_, Or.inl⟩
    rcases h with h | ⟨-, -, -, h | h⟩
    · exact h
    · exact absurd h.1 hW
    · exact absurd h.1 (by simp)
  have h := H.few1 S (Z := Z) (w := w) hΛ hκ W
  refine ⟨fun q e he => h.con q e ((key e q).1 he), fun q e he => ?_⟩
  have : us (U2 P R bx Z w) (some W) q = us (U1 P R bx Z w) (some W) q := Finset.filter_congr fun e _ => key e q
  rw [this]; exact h.lod q e ((key e q).1 he)

omit [Fintype N] in
/-- **The routes join the places of the ends.** -/
theorem rts (hZ : ∀ u ∈ Z, P.loc u ∉ R.cells) : Rts G (plc P bx Z w) (U2 P R bx Z w) := by
  refine ⟨U2.symm, ?_, ?_, ?_⟩
  · rintro e p q (h | h)
    · exact h.2.1
    · exact h.2.1
  · rintro e p q (h | h)
    · exact h.1
    · exact h.1
  · intro u v huv hne
    have hc : Crs G (plc P bx Z w) s(u, v) := ⟨u, v, rfl, huv, hne⟩
    -- one step
    have h1 : ∀ x y, (s(u, v), x, y) ∈ P.St → Relation.ReflTransGen (U2 P R bx Z w s(u, v)) (own bx x) (own bx y) := by
      have side : ∀ x y, (s(u, v), x, y) ∈ P.St → x ∈ R.cells → y ∉ R.cells → U2 P R bx Z w s(u, v) (own bx x) none := by
        intro x y h hx hy
        obtain ⟨V, hV⟩ := H.own_some S hx
        exact Or.inl ⟨hc, by rw [hV]; simp, Or.inl ⟨x, y, h, hx, Or.inr ⟨hy, rfl, rfl⟩⟩⟩
      intro x y h
      by_cases hx : x ∈ R.cells <;> by_cases hy : y ∈ R.cells
      · by_cases e : own bx x = own bx y
        · rw [e]
        · have s1 : Relation.ReflTransGen (U2 P R bx Z w s(u, v)) (own bx x) (md R bx x y) := by
            by_cases e1 : own bx x = md R bx x y
            · rw [← e1]
            · exact .single (Or.inl ⟨hc, e1, Or.inl ⟨x, y, h, hx, Or.inl ⟨hy, e, Or.inl ⟨rfl, rfl⟩⟩⟩⟩)
          have s2 : Relation.ReflTransGen (U2 P R bx Z w s(u, v)) (md R bx x y) (own bx y) := by
            by_cases e1 : md R bx x y = own bx y
            · rw [e1]
            · exact .single (Or.inl ⟨hc, e1, Or.inl ⟨x, y, h, hx, Or.inl ⟨hy, e, Or.inr ⟨rfl, rfl⟩⟩⟩⟩)
          exact s1.trans s2
      · rw [H.own_none S hy]; exact .single (side x y h hx hy)
      · rw [H.own_none S hx]; exact .single (U2.symm _ _ _ (side y x (P.symm _ _ _ h) hy hx))
      · rw [H.own_none S hx, H.own_none S hy]
    have h2 : Relation.ReflTransGen (U2 P R bx Z w s(u, v)) (own bx (P.loc u)) (own bx (P.loc v)) := by
      have gen : ∀ z, Relation.ReflTransGen (fun x y => (s(u, v), x, y) ∈ P.St) (P.loc u) z → Relation.ReflTransGen (U2 P R bx Z w s(u, v)) (own bx (P.loc u)) (own bx z) := by
        intro z h
        induction h with
        | refl => exact .refl
        | tail _ h ih => exact ih.trans (h1 _ _ h)
      exact gen _ (P.conn u v huv)
    have h3 : ∀ a ∈ s(u, v), Relation.ReflTransGen (U2 P R bx Z w s(u, v)) (plc P bx Z w a) (own bx (P.loc a)) ∧ Relation.ReflTransGen (U2 P R bx Z w s(u, v)) (own bx (P.loc a)) (plc P bx Z w a) := by
      intro a ha
      unfold plc
      split_ifs with haZ
      · rw [H.own_none S (hZ a haZ)]
        by_cases hw : w = none
        · rw [hw]; exact ⟨.refl, .refl⟩
        · exact ⟨.single (Or.inr ⟨hc, hw, ⟨a, haZ, ha⟩, Or.inl ⟨rfl, rfl⟩⟩), .single (Or.inr ⟨hc, Ne.symm hw, ⟨a, haZ, ha⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨.refl, .refl⟩
    exact ((h3 u (Sym2.mem_mk_left _ _)).1.trans h2).trans (h3 v (Sym2.mem_mk_right _ _)).2

end Bxs

end PlanarLayout
