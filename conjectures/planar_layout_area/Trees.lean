import conjectures.planar_layout_area.Loads

/-! From the tiles to the whole square: with riders beside it, and with riders in the corner tile. -/

noncomputable section

namespace PlanarLayout

open Classical Dq QT

variable {l g : ℝ} {B : Finset Dq}

theorem tile_vis (T : Til l g B) (W : Tl l g B) : Vis l g B W.1 := by
  refine ⟨W.ins T, fun p hp j hj => ?_⟩
  obtain ⟨h1, h2⟩ := W.mem T hp
  exact T.tl_sp h1 (by rw [h2]; exact hj)

theorem tile_ns (T : Til l g B) (W : Tl l g B) : ¬ Spl l g B W.1 := by
  obtain ⟨h1, h2⟩ := W.mem T (corner_mem T.hl W.1)
  rw [← h2]; exact T.tl_ns h1

variable [Fintype (Tl l g B)]

theorem tile_und (T : Til l g B) (W : Tl l g B) : (und W.1 : Finset (Option (Tl l g B))) = {some W} := by
  obtain ⟨W', h1, h2⟩ := und_tile T (tile_vis T W) (tile_ns T W)
  rw [h2, Subtype.ext h1]

theorem und_root (T : Til l g B) (p : Option (Tl l g B)) : p ∈ und (⟨0, 0, 0⟩ : Dq) ↔ p ≠ none := by
  rcases p with _ | W
  · simp [none_und]
  · rw [mem_und]
    have h := corner_mem T.hl W.1
    obtain ⟨h1, h2⟩ := W.mem T h
    have h3 := at_mem T.hl h1 0
    have h4 := at_ins T.hl h1 0
    have : at' l 0 (W.1.X l, W.1.Y l) = ⟨0, 0, 0⟩ := by
      obtain ⟨a, b⟩ := h4
      exact Dq.ext rfl (by unfold at' at a ⊢; simpa using a) (by unfold at' at b ⊢; simpa using b)
    rw [this] at h3
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    exact ⟨_, h1, h3, h2⟩

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {pl : N → Option (Tl l g B)} {Us U' : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop} {κ : ℝ}
  {y : Option (Tl l g B) → ℝ} {c A k δ : ℝ}

/-- the border of a visited square -/
theorem vis_bor (T : Til l g B) (R : ∀ e p q, Us e p q → Us e q p) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (hk : 4 * A * κ ≤ 1) (hk' : 8 * κ ≤ k) {Q : Dq} (hQ : Vis l g B Q) (H : ∀ W, Und l g B Q W → Few Us cmk κ W ∧ 1 ≤ κ * W.1.sd l) :
    Bor (pcs G pl Us) (pmk Us cmk) A k (Q.sq l) (pcSet pl (und Q)) := by
  refine bor T R cmk_comm hQ (fun W hW => (H W hW).1) hκ hA hk hk' ?_
  have hm := corner_mem T.hl Q
  have hi := hm.ins T.hl hQ.1
  have hU : Und l g B Q ⟨_, _, hi, rfl⟩ := ⟨_, hi, hm, rfl⟩
  have := (H _ hU).2
  obtain ⟨b1, b2, -, -⟩ := hU.box T hQ
  exact this.trans (mul_le_mul_of_nonneg_left (by linarith) hκ)

/-- a second relation with a few more wires -/
theorem cut_more (R : ∀ e p q, Us e p q → Us e q p) {w : Option (Tl l g B)} {X : Finset (Sym2 N)} (h : ∀ e p q, Us e p q → U' e p q ∨ (e ∈ X ∧ ((p = w ∧ q = none) ∨ (p = none ∧ q = w)))) (hne : ∀ e p q, Us e p q → p ≠ q) (S : Finset (Option (Tl l g B))) :
    (cut (pcs G pl Us) (pcSet pl S)).card ≤ (cut (pcs G pl U') (pcSet pl S)).card + X.card := by
  have h1 : cut (pcs G pl Us) (pcSet pl S) ⊆ cut (pcs G pl U') (pcSet pl S) ∪ X.image fun e => s(.inr (e, w), .inr (e, none)) := by
    intro ε hε
    obtain ⟨e, p, q, rfl, hp, hq, hU⟩ := cut_set R hε
    rcases h e p q hU with h2 | ⟨h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine Finset.mem_union_left _ (mem_cut.2 ⟨⟨rfl, hne _ _ _ hU, Or.inl h2⟩, Or.inl ⟨mem_pcSet_r.2 hp, fun h => hq (mem_pcSet_r.1 h)⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, h2, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, h2, Sym2.eq_swap⟩)
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

/-- **A corner tile with riders.** -/
theorem tr_rid (T : Til l g B) (R : ∀ e p q, Us e p q → Us e q p) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (hk : 4 * A * κ ≤ 1) (hk' : 8 * κ ≤ k) {J : ℕ} (hJ : ∀ Q, Vis l g B Q → Q.j ≤ J) {W0 : Tl l g B} (h0 : W0.1.i = 0 ∧ W0.1.k = 0)
    {X : ℝ} (hX : X ≤ c ^ 2 / 10 ^ 6 * W0.1.sd l) (HG : ∀ W, W ≠ W0 → Gd G pl Us cmk y κ c δ W) (one : 1 ≤ κ * W0.1.sd l)
    (hcut : ∀ Q, Vis l g B Q → ((cut (pcs G pl Us) (pcSet pl (und Q))).card : ℝ) ≤ k * Q.sd l + X)
    (fits : Fits (pcs G pl Us) c 10 10 ∅ (pcSet pl {some W0}) (y (some W0))) (sz : W0.1.sd l ^ 2 / 2 ≤ y (some W0) ∧ y (some W0) ≤ 25 / 10 * W0.1.sd l ^ 2) (n : ℕ) :
    ∀ Q : Dq, Vis l g B Q → J < n + Q.j → Und l g B Q W0 → (tr g B (pcSet pl) y n Q).RidA (pcs G pl Us) (pmk Us cmk) c A k δ X (Q.sq l) := by
  have hc0 : 0 ≤ c ^ 2 / 10 ^ 6 := by positivity
  induction n with
  | zero => intro Q hQ hn _; have := hJ Q hQ; omega
  | succ n ih =>
    intro Q hQ hn hU
    have hbx := hU.box T hQ
    have w0 := W0.1.sd_pos T.hl
    have x0 := X_nonneg T.hl Q
    have y0 := Y_nonneg T.hl Q
    have hX0 : W0.1.X l = 0 ∧ W0.1.Y l = 0 := by unfold Dq.X Dq.Y; rw [h0.1, h0.2]; simp
    have hq0 := Q.sd_pos T.hl
    unfold tr
    split_ifs with h
    · have hff : Und l g B (Q.kid false false) W0 := by
        obtain ⟨r, u, h1⟩ := und_of hU
        have h2 := h1.box T (hQ.kid T h r u)
        rw [kid_X, kid_Y, hX0.1, hX0.2] at h2
        cases r <;> cases u
        · exact h1
        · simp only [if_true] at h2; linarith
        · simp only [if_true] at h2; linarith
        · simp only [if_true] at h2; linarith
      have hsd : W0.1.sd l ≤ Q.sd l / 2 := by
        have h2 := hff.box T (hQ.kid T h false false)
        rw [kid_X, kid_sd] at h2
        simp only [Bool.false_eq_true, if_false] at h2; linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← kid_sq]
        exact ih _ (hQ.kid T h false false) (by unfold Dq.kid; simp only; omega) hff
      · intro r u hru
        rw [← kid_sq]
        refine tr_ok T R cmk_comm hκ hA hk hk' hJ n _ (hQ.kid T h r u) (by unfold Dq.kid; simp only; omega) fun W hW => HG W ?_
        rintro rfl
        exact Finset.disjoint_left.1 (und_dis T hQ h (fun hh => hru ⟨hh.1.symm, hh.2.symm⟩)) (mem_und.2 hff) (mem_und.2 hW)
      · intro i j hij
        simp only
        rw [tr_set T pcSet_union, tr_set T pcSet_union]
        exact pcSet_dis (und_dis T hQ h (fun hh => hij (Prod.ext hh.1 hh.2)))
      · have := tr_set (g := g) (B := B) (S := pcSet pl) (y := y) T pcSet_union (n + 1) Q
        unfold tr at this
        rw [if_pos h] at this
        rw [this]; exact hcut Q hQ
      · exact hX.trans (mul_le_mul_of_nonneg_left hsd hc0)
      · have : κ * W0.1.sd l ≤ κ * (Q.sd l / 2) := mul_le_mul_of_nonneg_left hsd hκ
        have h3 : 8 * κ * Q.sd l ≤ k * Q.sd l := mul_le_mul_of_nonneg_right hk' hq0.le
        change 2 ≤ k * Q.sd l
        linarith
    · obtain ⟨W, rfl, hu⟩ := und_tile T hQ h
      have hW : W0 = W := by
        have := mem_und.2 hU
        rw [hu, Finset.mem_singleton, Option.some.injEq] at this; exact this
      subst hW
      refine ⟨?_, ?_, ?_⟩
      · rw [hu, Finset.sum_singleton]; exact fits
      · rw [hu, Finset.sum_singleton]; exact sz
      · exact hcut _ hQ

/-- the wires of nodes that stay outside -/
theorem cut_out {Z : Finset N} (hZ : ∀ u ∈ Z, pl u = none) : (cut (pcs G pl Us) (Z.image Sum.inl)).card ≤ (cut (.plain G) Z).card := by
  have key : ∀ ε ∈ cut (pcs G pl Us) (Z.image Sum.inl), ∃ e u, e ∈ cut (.plain G) Z ∧ u ∈ Z ∧ u ∈ e ∧ ((∃ v, e = s(u, v) ∧ pl u = pl v ∧ ε = s(.inl u, .inl v)) ∨ (Crs G pl e ∧ ε = s(.inl u, .inr (e, none)))) := by
    have k0 : ∀ x y : Pc N (Option (Tl l g B)), (pcs G pl Us).Adj x y → x ∈ (Z.image Sum.inl : Finset (Pc N (Option (Tl l g B)))) → y ∉ (Z.image Sum.inl : Finset (Pc N (Option (Tl l g B)))) →
        ∃ e u, e ∈ cut (.plain G) Z ∧ u ∈ Z ∧ u ∈ e ∧ ((∃ v, e = s(u, v) ∧ pl u = pl v ∧ s(x, y) = s(.inl u, .inl v)) ∨ (Crs G pl e ∧ s(x, y) = s(.inl u, .inr (e, none)))) := by
      intro x y h hx hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      rcases y with v | ⟨e, p⟩
      · have hv : v ∉ Z := fun h => hy (Finset.mem_image_of_mem _ h)
        exact ⟨s(u, v), u, mem_cut.2 ⟨h.1, Or.inl ⟨hu, hv⟩⟩, hu, Sym2.mem_mk_left _ _, Or.inl ⟨v, rfl, h.2, rfl⟩⟩
      · obtain ⟨h1, h2, h3⟩ := h
        obtain ⟨v, rfl, hv, hne⟩ := h1.other h2
        have hv' : v ∉ Z := fun h => hne ((hZ u hu).trans (hZ v h).symm)
        rw [hZ u hu] at h3
        simp only at h3
        subst h3
        exact ⟨s(u, v), u, mem_cut.2 ⟨hv, Or.inl ⟨hu, hv'⟩⟩, hu, h2, Or.inr ⟨h1, rfl⟩⟩
    intro ε
    induction ε with
    | _ x y =>
      intro h
      obtain ⟨h1, h2⟩ := mem_cut.1 h
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact k0 x y h1 a b
      · rw [Sym2.eq_swap]; exact k0 y x h1.symm a b
  by_cases hN : Nonempty N
  · haveI : Nonempty (Sym2 N) := hN.map fun x => s(x, x)
    choose! f u h1 h2 h3 h4 using key
    refine Finset.card_le_card_of_injOn f h1 fun ε hε ε' hε' he => ?_
    have uq : u ε = u ε' := by
      have a1 := h1 ε hε
      have a2 := h3 ε hε
      have a3 := h3 ε' hε'
      rw [← he] at a3
      have a4 := h2 ε hε
      have a5 := h2 ε' hε'
      generalize f ε = e at a1 a2 a3
      induction e with
      | _ x y =>
        obtain ⟨-, b⟩ := mem_cut.1 a1
        rw [Sym2.mem_iff] at a2 a3
        rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> rw [a2] at a4 ⊢ <;> rw [a3] at a5 ⊢ <;> first | rfl | exact absurd a4 b2 | exact absurd a5 b2
    rcases h4 ε hε with ⟨v, b1, b2, b3⟩ | ⟨b1, b2⟩ <;> rcases h4 ε' hε' with ⟨v', c1, c2, c3⟩ | ⟨c1, c2⟩
    · rw [he, c1, uq] at b1
      have : v' = v := Sym2.congr_right.1 b1
      rw [b3, c3, uq, this]
    · exfalso
      rw [← he, b1] at c1
      obtain ⟨a, b, h5, h6, h7⟩ := c1
      rcases Sym2.eq_iff.1 h5 with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · exact h7 (by rw [← r1, ← r2]; exact b2)
      · exact h7 (by rw [← r1, ← r2]; exact b2.symm)
    · exfalso
      rw [he, c1] at b1
      obtain ⟨a, b, h5, h6, h7⟩ := b1
      rcases Sym2.eq_iff.1 h5 with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · exact h7 (by rw [← r1, ← r2]; exact c2)
      · exact h7 (by rw [← r1, ← r2]; exact c2.symm)
    · rw [b2, c2, uq, he]
  · have : cut (pcs G pl Us) (Z.image Sum.inl) = ∅ := Finset.eq_empty_of_forall_notMem fun ε hε => by
      obtain ⟨-, u, -⟩ := key ε hε
      exact hN ⟨u⟩
    rw [this]; simp

end PlanarLayout
