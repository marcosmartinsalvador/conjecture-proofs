import conjectures.planar_layout_area.Bord

/-! The quadtree of a graded tiling. -/

noncomputable section

namespace PlanarLayout

open Classical Dq QT

variable {l g : ℝ} {B : Finset Dq}

namespace Dq

/-- the quarters -/
def kid (Q : Dq) (r u : Bool) : Dq := ⟨Q.j + 1, 2 * Q.i + (if r then 1 else 0), 2 * Q.k + (if u then 1 else 0)⟩

theorem kid_sd (Q : Dq) (r u : Bool) : (Q.kid r u).sd l = Q.sd l / 2 := by unfold sd kid; simp only; rw [pow_succ]; ring

theorem kid_X (Q : Dq) (r u : Bool) : (Q.kid r u).X l = Q.X l + (if r then Q.sd l / 2 else 0) := by
  unfold X; rw [kid_sd]; unfold kid; cases r <;> simp <;> ring

theorem kid_Y (Q : Dq) (r u : Bool) : (Q.kid r u).Y l = Q.Y l + (if u then Q.sd l / 2 else 0) := by
  unfold Y; rw [kid_sd]; unfold kid; cases u <;> simp <;> ring

theorem kid_sq (Q : Dq) (r u : Bool) : (Q.kid r u).sq l = (Q.sq l).kid r u := by
  unfold Dq.sq Sq.kid; rw [kid_X, kid_Y, kid_sd]

theorem kid_sub (hl : 0 < l) {Q : Dq} {r u : Bool} {p : ℝ × ℝ} (h : (Q.kid r u).Mem l p) : Q.Mem l p := by
  have h0 := Q.sd_pos hl
  unfold Mem at h ⊢
  rw [kid_X, kid_Y, kid_sd] at h
  cases r <;> cases u <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

theorem kid_of {Q : Dq} {p : ℝ × ℝ} (h : Q.Mem l p) : ∃ r u, (Q.kid r u).Mem l p := by
  unfold Mem at h ⊢
  simp only [kid_X, kid_Y, kid_sd]
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  have key : ∀ x0 x : ℝ, x0 ≤ x → x < x0 + Q.sd l → ∃ r : Bool, x0 + (if r then Q.sd l / 2 else 0) ≤ x ∧ x < x0 + (if r then Q.sd l / 2 else 0) + Q.sd l / 2 := by
    intro x0 x h1 h2
    rcases le_or_gt (x0 + Q.sd l / 2) x with h3 | h3
    · exact ⟨true, by simpa using h3, by simp only [if_true]; linarith⟩
    · exact ⟨false, by simpa using h1, by simpa using h3⟩
  obtain ⟨r, hr⟩ := key _ _ a b
  obtain ⟨u, hu⟩ := key _ _ c d
  exact ⟨r, u, hr, hu⟩

theorem kid_uniq {Q : Dq} {r u r' u' : Bool} {p : ℝ × ℝ} (h : (Q.kid r u).Mem l p) (h' : (Q.kid r' u').Mem l p) : r = r' ∧ u = u' := by
  unfold Mem at h h'
  rw [kid_X, kid_Y, kid_sd] at h h'
  constructor
  · cases r <;> cases r' <;> simp only [if_true, Bool.false_eq_true, if_false] at h h' <;> first | rfl | (exfalso; linarith [h.1.1, h.1.2, h'.1.1, h'.1.2])
  · cases u <;> cases u' <;> simp only [if_true, Bool.false_eq_true, if_false] at h h' <;> first | rfl | (exfalso; linarith [h.2.1, h.2.2, h'.2.1, h'.2.2])

theorem Ins.kid {Q : Dq} (h : Q.Ins) (r u : Bool) : (Q.kid r u).Ins := by
  obtain ⟨h1, h2⟩ := h
  unfold Ins Dq.kid; simp only [pow_succ]
  constructor
  · cases r <;> simp <;> omega
  · cases u <;> simp <;> omega

end Dq

theorem Vis.root : Vis l g B ⟨0, 0, 0⟩ := ⟨⟨by simp, by simp⟩, fun _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩

theorem Vis.kid (T : Til l g B) {Q : Dq} (h : Vis l g B Q) (hs : Spl l g B Q) (r u : Bool) : Vis l g B (Q.kid r u) := by
  refine ⟨h.1.kid r u, fun p hp j hj => ?_⟩
  have hp' := kid_sub T.hl hp
  rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < Q.j + 1 from hj) with h1 | h1
  · exact h.2 p hp' j h1
  · rw [h1, hp'.at T.hl]; exact hs

variable [Fintype (Tl l g B)]

theorem und_sub (T : Til l g B) {Q : Dq} {r u : Bool} {W : Tl l g B} (h : Und l g B (Q.kid r u) W) : Und l g B Q W := by
  obtain ⟨p, h1, h2, h3⟩ := h; exact ⟨p, h1, kid_sub T.hl h2, h3⟩

theorem und_of {Q : Dq} {W : Tl l g B} (h : Und l g B Q W) : ∃ r u, Und l g B (Q.kid r u) W := by
  obtain ⟨p, h1, h2, h3⟩ := h
  obtain ⟨r, u, h4⟩ := kid_of h2
  exact ⟨r, u, p, h1, h4, h3⟩

theorem und_kid (T : Til l g B) (Q : Dq) : (und Q : Finset (Option (Tl l g B))) = (und (Q.kid false false) ∪ und (Q.kid false true)) ∪ (und (Q.kid true false) ∪ und (Q.kid true true)) := by
  ext p
  rcases p with _ | W
  · simp only [Finset.mem_union, none_und, or_self]
  · simp only [Finset.mem_union, mem_und]
    constructor
    · intro h; obtain ⟨r, u, h⟩ := und_of h; cases r <;> cases u <;> tauto
    · rintro ((h | h) | (h | h)) <;> exact und_sub T h

theorem und_dis (T : Til l g B) {Q : Dq} (h : Vis l g B Q) (hs : Spl l g B Q) {r u r' u' : Bool} (hne : ¬ (r = r' ∧ u = u')) : Disjoint (und (Q.kid r u) : Finset (Option (Tl l g B))) (und (Q.kid r' u')) := by
  rw [Finset.disjoint_left]
  rintro (_ | W) h1 h2
  · exact none_und h1
  · rw [mem_und] at h1 h2
    have s0 := W.1.sd_pos T.hl
    have hm : W.1.Mem l (W.1.X l, W.1.Y l) := ⟨⟨le_rfl, by simpa using s0⟩, le_rfl, by simpa using s0⟩
    exact hne (kid_uniq (h1.sub T (h.kid T hs r u) hm) (h2.sub T (h.kid T hs r' u') hm))

/-- a visited square that is not split is a tile -/
theorem und_tile (T : Til l g B) {Q : Dq} (h : Vis l g B Q) (hs : ¬ Spl l g B Q) : ∃ W : Tl l g B, W.1 = Q ∧ (und Q : Finset (Option (Tl l g B))) = {some W} := by
  have key : ∀ p, Q.Mem l p → tl l g B p = Q := fun p hp => T.tl_eq (hp.ins T.hl h.1) hp hs (h.2 p hp)
  have s0 := Q.sd_pos T.hl
  have hm : Q.Mem l (Q.X l, Q.Y l) := ⟨⟨le_rfl, by simpa using s0⟩, le_rfl, by simpa using s0⟩
  refine ⟨⟨Q, _, hm.ins T.hl h.1, key _ hm⟩, rfl, ?_⟩
  ext p
  rw [Finset.mem_singleton]
  rcases p with _ | V
  · simp only [none_und, reduceCtorEq]
  · rw [mem_und, Option.some.injEq]
    constructor
    · rintro ⟨p, h1, h2, h3⟩; exact Subtype.ext (h3.symm.trans (key p h2))
    · rintro rfl; exact ⟨_, hm.ins T.hl h.1, hm, key _ hm⟩

variable {M : Type*}

/-- the quadtree; `S` gives the nodes and `y` the need of a tile -/
def tr (g : ℝ) (B : Finset Dq) [Fintype (Tl l g B)] (S : Finset (Option (Tl l g B)) → Finset M) (y : Option (Tl l g B) → ℝ) : ℕ → Dq → QT M
  | 0, Q => tile (S (und Q)) (∑ p ∈ und Q, y p)
  | n + 1, Q => if Spl l g B Q then node (fun r u => tr g B S y n (Q.kid r u)) else tile (S (und Q)) (∑ p ∈ und Q, y p)

variable {S : Finset (Option (Tl l g B)) → Finset M} {y : Option (Tl l g B) → ℝ}

theorem tr_set (T : Til l g B) (hS : ∀ a b x, x ∈ S (a ∪ b) ↔ x ∈ S a ∨ x ∈ S b) (n : ℕ) : ∀ Q : Dq, (tr g B S y n Q).set = S (und Q) := by
  induction n with
  | zero => intro Q; rfl
  | succ n ih =>
    intro Q
    unfold tr
    split_ifs with h
    · ext x; simp only [QT.set, ih]; rw [und_kid T Q, hS, hS, hS]; simp only [Finset.mem_union]
    · rfl

theorem tr_sum (T : Til l g B) (n : ℕ) : ∀ Q : Dq, Vis l g B Q → (tr g B S y n Q).sum = ∑ p ∈ und Q, y p := by
  induction n with
  | zero => intro Q _; rfl
  | succ n ih =>
    intro Q hQ
    unfold tr
    split_ifs with h
    · simp only [QT.sum, su]
      rw [ih _ (hQ.kid T h _ _), ih _ (hQ.kid T h _ _), ih _ (hQ.kid T h _ _), ih _ (hQ.kid T h _ _), und_kid T Q, Finset.sum_union, Finset.sum_union, Finset.sum_union]
      · ring
      · exact und_dis T hQ h (by simp)
      · exact und_dis T hQ h (by simp)
      · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨und_dis T hQ h (by simp), und_dis T hQ h (by simp)⟩, und_dis T hQ h (by simp), und_dis T hQ h (by simp)⟩
    · rfl

theorem Vis.lvl (T : Til l g B) : ∃ J, ∀ Q, Vis l g B Q → Q.j ≤ J := by
  obtain ⟨J, hJ⟩ := T.fin
  refine ⟨J, fun Q hQ => ?_⟩
  by_contra hh
  have s0 := Q.sd_pos T.hl
  have hm : Q.Mem l (Q.X l, Q.Y l) := ⟨⟨le_rfl, by simpa using s0⟩, le_rfl, by simpa using s0⟩
  have := hQ.2 _ hm J (by omega) _ (hJ _ (hm.ins T.hl hQ.1))
  rw [dc_self] at this
  have := (at' l J (Q.X l, Q.Y l)).sd_pos T.hl
  nlinarith [T.hg]

section

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {pl : N → Option (Tl l g B)} {Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop} {cm : Option (Tl l g B) → Option (Tl l g B) → Mark} {κ : ℝ}
  {y : Option (Tl l g B) → ℝ} {c A k δ : ℝ}

theorem pcSet_union (a b : Finset (Option (Tl l g B))) (x : Pc N (Option (Tl l g B))) : x ∈ pcSet pl (a ∪ b) ↔ x ∈ pcSet pl a ∨ x ∈ pcSet pl b := by
  rcases x with u | x
  · simp only [Finset.mem_union, mem_pcSet_l]
  · simp only [Finset.mem_union, mem_pcSet_r]

theorem pcSet_dis {a b : Finset (Option (Tl l g B))} (h : Disjoint a b) : Disjoint (pcSet pl a : Finset (Pc N (Option (Tl l g B)))) (pcSet pl b) := by
  rw [Finset.disjoint_left] at h ⊢
  rintro (u | x) h1 h2
  · rw [mem_pcSet_l] at h1 h2; exact h h1 h2
  · rw [mem_pcSet_r] at h1 h2; exact h h1 h2

/-- a good tile: few wires, and its nodes and pieces fit -/
structure Gd (G : SimpleGraph N) (pl : N → Option (Tl l g B)) (Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop) (cm : Option (Tl l g B) → Option (Tl l g B) → Mark) (y : Option (Tl l g B) → ℝ) (κ c δ : ℝ) (W : Tl l g B) : Prop where
  few : Few Us cm κ W
  fits : Fits (pcs G pl Us) c 10 10 ∅ (pcSet pl {some W}) (y (some W))
  near : |y (some W) - W.1.sd l ^ 2| ≤ δ * W.1.sd l ^ 2
  one : 1 ≤ κ * W.1.sd l

theorem tr_ok (T : Til l g B) (R : ∀ e p q, Us e p q → Us e q p) (hc : ∀ p q, cm p q = cm q p) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (hk : 4 * A * κ ≤ 1) (hk' : 8 * κ ≤ k) {J : ℕ} (hJ : ∀ Q, Vis l g B Q → Q.j ≤ J) (n : ℕ) :
    ∀ Q : Dq, Vis l g B Q → J < n + Q.j → (∀ W, Und l g B Q W → Gd G pl Us cm y κ c δ W) → (tr g B (pcSet pl) y n Q).Ok (pcs G pl Us) (pmk Us cm) c A k δ (Q.sq l) := by
  have hb : ∀ Q : Dq, Vis l g B Q → (∀ W, Und l g B Q W → Gd G pl Us cm y κ c δ W) → Bor (pcs G pl Us) (pmk Us cm) A k (Q.sq l) (pcSet pl (und Q)) := by
    intro Q hQ H
    refine bor T R hc hQ (fun W hW => (H W hW).few) hκ hA hk hk' ?_
    have s0 := Q.sd_pos T.hl
    have hm : Q.Mem l (Q.X l, Q.Y l) := ⟨⟨le_rfl, by simpa using s0⟩, le_rfl, by simpa using s0⟩
    have hi := hm.ins T.hl hQ.1
    have hU : Und l g B Q ⟨_, _, hi, rfl⟩ := ⟨_, hi, hm, rfl⟩
    have := (H _ hU).one
    obtain ⟨b1, b2, -, -⟩ := hU.box T hQ
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) hκ)
  induction n with
  | zero => intro Q hQ hn _; have := hJ Q hQ; omega
  | succ n ih =>
    intro Q hQ hn H
    have B0 := hb Q hQ H
    unfold tr
    split_ifs with h
    · refine ⟨?_, ?_, ?_⟩
      · have := tr_set (g := g) (B := B) (S := pcSet pl) (y := y) T pcSet_union (n + 1) Q
        unfold tr at this
        rw [if_pos h] at this
        rw [this]; exact B0
      · intro i j hij
        simp only
        rw [tr_set T pcSet_union, tr_set T pcSet_union]
        exact pcSet_dis (und_dis T hQ h (fun hh => hij (Prod.ext hh.1 hh.2)))
      · intro r u
        rw [← kid_sq]
        exact ih _ (hQ.kid T h r u) (by unfold Dq.kid; simp only; omega) fun W hW => H W (und_sub T hW)
    · obtain ⟨W, rfl, hu⟩ := und_tile T hQ h
      have hW : Und l g B W.1 W := by rw [← mem_und, hu]; exact Finset.mem_singleton_self _
      refine ⟨B0, ?_, ?_⟩
      · rw [hu, Finset.sum_singleton]; exact (H W hW).fits
      · rw [hu, Finset.sum_singleton]; exact (H W hW).near

end

end PlanarLayout
