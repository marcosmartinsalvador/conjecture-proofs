import conjectures.planar_layout_area.Trees

/-! One stage: if the nodes of all tiles fit, then so do the nodes of `R` together with the rest `Z`. -/

noncomputable section

namespace PlanarLayout

open Classical Dq QT

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq} [Fintype (Tl l g B)]
  {Λ : ℝ} {bx : Tl l g B → Rct} {c A eps Kf k δw C : ℝ}

/-- the constants of a stage -/
structure Sta (P : Pic G C0) (R : Rct) (l g δ lam κc ρ : ℝ) (m : ℕ) (B : Finset Dq) (Λ : ℝ) (bx : Tl l g B → Rct) (c A eps Kf k δw C : ℝ) : Prop where
  S : Stg P R l g δ lam κc ρ m B
  H : Bxs P R l g m B Λ bx
  W : Wld c A eps Kf k δw C
  hK : Kf * eps ^ 2 = 16 * (C * k)
  hΛ : 0 ≤ Λ
  hκ : 0 ≤ κc
  hk : 8 * (4 * (1024 * Λ + 9 * κc)) ≤ k
  one : ∀ V : Tl l g B, 1 ≤ 4 * (1024 * Λ + 9 * κc) * V.1.sd l

/-- the nodes of a tile -/
def sn (P : Pic G C0) (bx : Tl l g B → Rct) (W : Tl l g B) : Finset N := Finset.univ.filter fun u => own bx (P.loc u) = some W

/-- the nodes in a rectangle -/
def Pic.nd (P : Pic G C0) (Z : Finset Cell) : Finset N := Finset.univ.filter fun u => P.loc u ∈ Z

/-- the need of a tile with its pieces -/
def yy (c k : ℝ) (a gw : Tl l g B → ℝ) (W : Tl l g B) : ℝ := a W + cutCost c (k * W.1.sd l + gw W + 1) (a W)

namespace Sta

variable (D : Sta P R l g δ lam κc ρ m B Λ bx c A eps Kf k δw C) {Z : Finset N} {w : Option (Tl l g B)}
include D

theorem c0 : 0 < c := D.W.c0
theorem c1 : c ≤ 1 / 100 := D.W.c2
theorem k0 : 0 ≤ k := D.W.k0
theorem κ0 : 0 ≤ 4 * (1024 * Λ + 9 * κc) := by have := D.hΛ; have := D.hκ; positivity
theorem hA1 : 1 ≤ A := D.W.A1

theorem hAk : 4 * A * (4 * (1024 * Λ + 9 * κc)) ≤ 1 := by
  have h1 := D.W.A3
  have h2 := D.κ0
  have h3 := D.W.k4
  have h4 := D.c1
  have h5 := D.c0
  have h6 := D.hk
  have h7 : c ^ 2 ≤ 1 := by nlinarith
  have h8 : 4 * A * (4 * (1024 * Λ + 9 * κc)) ≤ 16 * (4 * (1024 * Λ + 9 * κc)) := mul_le_mul_of_nonneg_right (by linarith) h2
  linarith

theorem bor2 {Q : Dq} (hQ : Vis l g B Q) (H : ∀ V, Und l g B Q V → some V ≠ w) : Bor (pcs G (plc P bx Z w) (U2 P R bx Z w)) (pmk (U2 P R bx Z w) cmk) A k (Q.sq l) (pcSet (plc P bx Z w) (und Q)) :=
  vis_bor D.S.T U2.symm D.κ0 D.hA1 D.hAk D.hk hQ fun V hV => ⟨D.H.few2 D.S D.hΛ D.hκ V (H V hV), D.one V⟩

theorem cut_tile {V : Tl l g B} (h : some V ≠ w) : ((cut (pcs G (plc P bx Z w) (U2 P R bx Z w)) (pcSet (plc P bx Z w) {some V})).card : ℝ) + 2 ≤ k * V.1.sd l := by
  have := (D.bor2 (Z := Z) (w := w) (tile_vis D.S.T V) (fun V' hV' => by
    have h1 := mem_und.2 hV'
    rw [tile_und D.S.T V, Finset.mem_singleton] at h1
    rw [h1]; exact h)).crd
  rw [tile_und D.S.T V] at this
  exact this

/-- the riders add their own wires -/
theorem cut_all (W0 : Tl l g B) {Q : Dq} (hQ : Vis l g B Q) : ((cut (pcs G (plc P bx Z (some W0)) (U2 P R bx Z (some W0))) (pcSet (plc P bx Z (some W0)) (und Q))).card : ℝ) ≤ k * Q.sd l + (cut (.plain G) Z).card := by
  have h1 := cut_more (G := G) (pl := plc P bx Z (some W0)) (Us := U2 P R bx Z (some W0)) (U' := U1 P R bx Z (some W0)) (w := some W0) (X := cut (.plain G) Z) U2.symm (by
    rintro e p q (h | ⟨h1, h2, ⟨u, h3, h4⟩, h5⟩)
    · exact Or.inl h
    · refine Or.inr ⟨?_, h5⟩
      obtain ⟨v, rfl, hv, hne⟩ := h1.other h4
      refine mem_cut.2 ⟨hv, Or.inl ⟨h3, fun h => hne ?_⟩⟩
      unfold plc; rw [if_pos h3, if_pos h]) (by
    rintro e p q (h | h)
    · exact h.2.1
    · exact h.2.1) (und Q)
  have h2 := (vis_bor (G := G) (pl := plc P bx Z (some W0)) (Us := U1 P R bx Z (some W0)) D.S.T U1.symm D.κ0 D.hA1 D.hAk D.hk hQ fun V _ => ⟨D.H.few1 D.S D.hΛ D.hκ V, D.one V⟩).crd
  have h3 : ((cut (pcs G (plc P bx Z (some W0)) (U2 P R bx Z (some W0))) (pcSet (plc P bx Z (some W0)) (und Q))).card : ℝ) ≤ (cut (pcs G (plc P bx Z (some W0)) (U1 P R bx Z (some W0))) (pcSet (plc P bx Z (some W0)) (und Q))).card + (cut (.plain G) Z).card := by exact_mod_cast h1
  change _ ≤ k * Q.sd l at h2
  linarith

/-- the tile with its pieces -/
theorem leafy (hZ : ∀ u ∈ Z, P.loc u ∉ R.cells) {V : Tl l g B} {Sn : Finset N} (hS : ∀ u, u ∈ Sn ↔ plc P bx Z w u = some V) {a b : ℝ} (ha : 0 < a) (F : Fits (.plain G) c 11 11 ∅ Sn a)
    (h1 : ((cut (pcs G (plc P bx Z w) (U2 P R bx Z w)) (pcSet (plc P bx Z w) {some V})).card : ℝ) + (cut (.plain G) Sn).card + 1 ≤ b) (hb : b ≤ c ^ 2 / 2000 * √a) :
    Fits (pcs G (plc P bx Z w) (U2 P R bx Z w)) c 10 10 ∅ (pcSet (plc P bx Z w) {some V}) (a + cutCost c b a) := by
  have := D.c1
  exact leaf (D.H.rts D.S hZ) D.c0 D.c1 (by norm_num) (by norm_num) ha hb (by linarith) (by linarith) (by norm_num) (by norm_num) hS F h1

/-- all tiles without a rider -/
theorem good (hZ : ∀ u ∈ Z, P.loc u ∉ R.cells) {V : Tl l g B} (hV : some V ≠ w) {a gw : Tl l g B → ℝ} (ha : 0 < a V) (F : Fits (.plain G) c 11 11 ∅ (sn P bx V) (a V)) (h1 : ((cut (.plain G) (sn P bx V)).card : ℝ) ≤ gw V)
    (hb : k * V.1.sd l + gw V + 1 ≤ c ^ 2 / 2000 * √(a V)) (hn : |yy c k a gw V - V.1.sd l ^ 2| ≤ δw * V.1.sd l ^ 2) {y : Option (Tl l g B) → ℝ} (hy : y (some V) = yy c k a gw V) :
    Gd G (plc P bx Z w) (U2 P R bx Z w) cmk y (4 * (1024 * Λ + 9 * κc)) c δw V := by
  refine ⟨D.H.few2 D.S D.hΛ D.hκ V hV, ?_, by rw [hy]; exact hn, D.one V⟩
  rw [hy]
  refine D.leafy hZ (fun u => ?_) ha F (by have := D.cut_tile (Z := Z) hV; linarith) hb
  unfold sn plc
  rw [Finset.mem_filter]
  split_ifs with hu
  · rw [D.H.own_none D.S (hZ u hu)]; simp [hV.symm]
  · simp

/-- back to the graph -/
theorem back (hZ : ∀ u ∈ Z, P.loc u ∉ R.cells) {S' : Finset (Pc N (Option (Tl l g B)))} (h1 : ∀ x, x ∈ S' ↔ x ∈ (pcSet (plc P bx Z w) (und ⟨0, 0, 0⟩) : Finset (Pc N (Option (Tl l g B)))) ∨ ∃ u ∈ Z, x = .inl u) {a b gg : ℝ} (ha : 0 < a) (F : Fits (pcs G (plc P bx Z w) (U2 P R bx Z w)) c 12 12 ∅ S' a)
    (hg : ((cut (.plain G) (P.nd R.cells ∪ Z)).card : ℝ) ≤ gg) (h2 : ((cut (pcs G (plc P bx Z w) (U2 P R bx Z w)) S').card : ℝ) + gg + 1 ≤ b) (hb : b ≤ c ^ 2 / 2000 * √a) :
    Fits (.plain G) c 11 11 ∅ (P.nd R.cells ∪ Z) (a + cutCost c b a) := by
  have := D.c1
  have own_iff : ∀ u, own bx (P.loc u) ≠ none ↔ P.loc u ∈ R.cells := by
    intro u
    constructor
    · intro h; by_contra hh; exact h (D.H.own_none D.S hh)
    · intro h; obtain ⟨V, hV⟩ := D.H.own_some D.S h; rw [hV]; simp
  refine top (D.H.rts D.S hZ) D.c0 D.c1 (by norm_num) (by norm_num) ha hb (by linarith) (by linarith) (by norm_num) (by norm_num) (o := none) (fun u => ?_) (fun y => ?_) (fun u hu => ?_) F (by linarith)
  · rw [h1, mem_pcSet_l, und_root D.S.T, Finset.mem_union]
    unfold Pic.nd plc
    rw [Finset.mem_filter]
    by_cases hu : u ∈ Z
    · simp [hu]
    · rw [if_neg hu, own_iff]; simp [hu]
  · rw [h1, mem_pcSet_r, und_root D.S.T]
    simp
  · rw [Finset.mem_union, not_or] at hu
    unfold plc; rw [if_neg hu.2]
    by_contra hh
    exact hu.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (own_iff u).1 hh⟩)

omit D in
theorem sum_root (T : Til l g B) (f : Option (Tl l g B) → ℝ) : ∑ p ∈ und (⟨0, 0, 0⟩ : Dq), f p = ∑ V : Tl l g B, f (some V) := by
  have : (und (⟨0, 0, 0⟩ : Dq) : Finset (Option (Tl l g B))) = Finset.univ.image some := by
    ext p
    rw [und_root T]
    rcases p with _ | V <;> simp
  rw [this, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]

/-- the corner tile -/
theorem corner : ∃ W0 : Tl l g B, W0.1.i = 0 ∧ W0.1.k = 0 := by
  have hi : In l ((0 : ℝ), (0 : ℝ)) := ⟨⟨le_rfl, D.S.l0⟩, le_rfl, D.S.l0⟩
  refine ⟨D.S.T.tl' hi, ?_⟩
  have h := D.S.T.tl_mem hi
  have s0 := (tl l g B (0, 0)).sd_pos D.S.l0
  obtain ⟨⟨h1, -⟩, h2, -⟩ := h
  unfold X at h1
  unfold Y at h2
  simp only at h1 h2
  constructor
  · by_contra hh
    have : (1 : ℝ) ≤ (tl l g B (0, 0)).i := by exact_mod_cast Nat.pos_of_ne_zero hh
    nlinarith
  · by_contra hh
    have : (1 : ℝ) ≤ (tl l g B (0, 0)).k := by exact_mod_cast Nat.pos_of_ne_zero hh
    nlinarith

omit D [Fintype N] in
/-- the side of the corner tile -/
theorem cl_eq {M : Type*} {Sx : Finset (Option (Tl l g B)) → Finset M} {y : Option (Tl l g B) → ℝ} (T : Til l g B) {J : ℕ} (hJ : ∀ Q, Vis l g B Q → Q.j ≤ J) {W0 : Tl l g B} (h0 : W0.1.i = 0 ∧ W0.1.k = 0) (n : ℕ) :
    ∀ Q : Dq, Vis l g B Q → J < n + Q.j → Und l g B Q W0 → (tr g B Sx y n Q).cl (Q.sd l) = W0.1.sd l := by
  induction n with
  | zero => intro Q hQ hn _; have := hJ Q hQ; omega
  | succ n ih =>
    intro Q hQ hn hU
    unfold tr
    split_ifs with h
    · have w0 := W0.1.sd_pos T.hl
      have x0 := X_nonneg T.hl Q
      have y0 := Y_nonneg T.hl Q
      have hq0 := Q.sd_pos T.hl
      have hX0 : W0.1.X l = 0 ∧ W0.1.Y l = 0 := by unfold Dq.X Dq.Y; rw [h0.1, h0.2]; simp
      have hff : Und l g B (Q.kid false false) W0 := by
        obtain ⟨r, u, h1⟩ := und_of hU
        have h2 := h1.box T (hQ.kid T h r u)
        rw [kid_X, kid_Y, hX0.1, hX0.2] at h2
        cases r <;> cases u
        · exact h1
        · simp only [if_true] at h2; linarith
        · simp only [if_true] at h2; linarith
        · simp only [if_true] at h2; linarith
      have := ih _ (hQ.kid T h false false) (by unfold Dq.kid; simp only; omega) hff
      rw [kid_sd] at this
      exact this
    · obtain ⟨W, rfl, hu⟩ := und_tile T hQ h
      have hW : W0 = W := by
        have := mem_und.2 hU
        rw [hu, Finset.mem_singleton, Option.some.injEq] at this; exact this
      rw [hW]; rfl

/-- **The rest beside the square.** -/
theorem beside (hZ : ∀ u ∈ Z, P.loc u ∉ R.cells) {a gw : Tl l g B → ℝ} (ha : ∀ V, 0 < a V) (F : ∀ V, Fits (.plain G) c 11 11 ∅ (sn P bx V) (a V)) (h1 : ∀ V, ((cut (.plain G) (sn P bx V)).card : ℝ) ≤ gw V)
    (hb : ∀ V : Tl l g B, k * V.1.sd l + gw V + 1 ≤ c ^ 2 / 2000 * √(a V)) (hn : ∀ V : Tl l g B, |yy c k a gw V - V.1.sd l ^ 2| ≤ δw * V.1.sd l ^ 2)
    {z X gg : ℝ} (FZ : Fits (.plain G) c 11 11 ∅ Z z) (hX : ((cut (.plain G) Z).card : ℝ) ≤ X) (hXz : 2 * X ^ 2 ≤ (c ^ 2 / 10 ^ 6) ^ 2 * z) (z1 : z ≤ 12 / 10 * l ^ 2) {W0 : Tl l g B} (h0 : W0.1.i = 0 ∧ W0.1.k = 0) (z2 : 3 / 10 * W0.1.sd l ^ 2 ≤ z)
    (hg : ((cut (.plain G) (P.nd R.cells ∪ Z)).card : ℝ) ≤ gg) (hb2 : k * l + X + gg + 1 ≤ c ^ 2 / 2000 * √(∑ V, yy c k a gw V + z + rloss C k X l)) (hs : 0 < ∑ V, yy c k a gw V + z + rloss C k X l) :
    Fits (.plain G) c 11 11 ∅ (P.nd R.cells ∪ Z) (∑ V, yy c k a gw V + z + rloss C k X l + cutCost c (k * l + X + gg + 1) (∑ V, yy c k a gw V + z + rloss C k X l)) := by
  have X0 : 0 ≤ X := (Nat.cast_nonneg _).trans hX
  have hl := D.S.l0
  have sd0 : (⟨0, 0, 0⟩ : Dq).sd l = l := by unfold sd; simp
  obtain ⟨J, hJ⟩ := Vis.lvl D.S.T
  obtain ⟨y, hy⟩ : ∃ y : Option (Tl l g B) → ℝ, y = fun p => match p with | some V => yy c k a gw V | none => 0 := ⟨_, rfl⟩
  have hy' : ∀ V, y (some V) = yy c k a gw V := fun V => by rw [hy]
  have hpl : ∀ u ∈ Z, plc P bx Z none u = none := fun u hu => by unfold plc; rw [if_pos hu]
  obtain ⟨T, hT⟩ : ∃ T, T = tr g B (pcSet (plc P bx Z none)) y (J + 1) (⟨0, 0, 0⟩ : Dq) := ⟨_, rfl⟩
  have hok : T.Ok (pcs G (plc P bx Z none) (U2 P R bx Z none)) (pmk (U2 P R bx Z none) cmk) c A k δw ((⟨0, 0, 0⟩ : Dq).sq l) := by
    rw [hT]
    exact tr_ok D.S.T U2.symm cmk_comm D.κ0 D.hA1 D.hAk D.hk hJ (J + 1) _ Vis.root (by simp only; omega) fun V _ => D.good hZ (by simp) (ha V) (F V) (h1 V) (hb V) (hn V) (hy' V)
  have hset : T.set = pcSet (plc P bx Z none) (und ⟨0, 0, 0⟩) := by rw [hT]; exact tr_set D.S.T pcSet_union _ _
  have hsum : T.sum = ∑ V, yy c k a gw V := by
    rw [hT, tr_sum D.S.T _ _ Vis.root, sum_root D.S.T]
    exact Finset.sum_congr rfl fun V _ => hy' V
  have hcl : T.cl l = W0.1.sd l := by
    have := cl_eq (Sx := pcSet (plc P bx Z none)) (y := y) D.S.T hJ h0 (J + 1) _ Vis.root (by simp only; omega) (mem_und.1 ((und_root D.S.T (some W0)).2 (by simp)))
    rw [sd0] at this; rw [hT]; exact this
  obtain ⟨Zi, h3, h4, h5⟩ : ∃ Zi : Finset (Pc N (Option (Tl l g B))), (∀ x, x ∈ Zi ↔ ∃ u ∈ Z, x = .inl u) ∧ ((cut (pcs G (plc P bx Z none) (U2 P R bx Z none)) Zi).card : ℝ) ≤ X ∧ Fits (pcs G (plc P bx Z none) (U2 P R bx Z none)) c 10 10 ∅ Zi z := by
    refine ⟨Z.image Sum.inl, fun x => ?_, (Nat.cast_le.2 (cut_out (G := G) (Us := U2 P R bx Z none) hpl)).trans hX, ?_⟩
    · rw [Finset.mem_image]; exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩
    · have := outer (Us := U2 P R bx Z none) hpl (FZ.mono (r' := 10) (s' := 10) (by norm_num) (by norm_num) le_rfl le_rfl)
      convert this
  have hdis : Disjoint T.set Zi := by
    rw [hset, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := (h3 x).1 hx'
    rw [mem_pcSet_l, hpl u hu] at hx
    exact none_und hx
  have hQL : ((⟨0, 0, 0⟩ : Dq).sq l).L = l := sd0
  have hR := D.W.rideB D.hK X0 h5 h4 hXz T _ (by rw [hQL]; exact hl) hok hdis (by rw [hQL]; exact z1) (by rw [hQL, hcl]; exact z2)
  rw [hQL, hsum] at hR
  have h6 := hok.bor.crd
  rw [hQL] at h6
  have h7 := card2 (G := pcs G (plc P bx Z none) (U2 P R bx Z none)) (S1 := T.set) (S2 := Zi) (x := k * l) (y := X) (by linarith) h4
  obtain ⟨Sx, h8, h9, h10⟩ : ∃ Sx : Finset (Pc N (Option (Tl l g B))), (∀ x, x ∈ Sx ↔ x ∈ T.set ∨ x ∈ Zi) ∧ Fits (pcs G (plc P bx Z none) (U2 P R bx Z none)) c 12 12 ∅ Sx (∑ V, yy c k a gw V + z + rloss C k X l) ∧ ((cut (pcs G (plc P bx Z none) (U2 P R bx Z none)) Sx).card : ℝ) ≤ k * l + X := by
    refine ⟨_, fun x => ?_, hR, by convert h7⟩
    exact @Finset.mem_union _ (_) _ _ _
  refine D.back hZ (fun x => ?_) hs h9 hg (by linarith) hb2
  rw [h8, hset]
  exact or_congr Iff.rfl (h3 x)

/-- **The rest in the corner tile.** -/
theorem inside (hZ : ∀ u ∈ Z, P.loc u ∉ R.cells) {a gw : Tl l g B → ℝ} (ha : ∀ V, 0 < a V) {W0 : Tl l g B} (h0 : W0.1.i = 0 ∧ W0.1.k = 0) (F : ∀ V, V ≠ W0 → Fits (.plain G) c 11 11 ∅ (sn P bx V) (a V)) (F0 : Fits (.plain G) c 11 11 ∅ (sn P bx W0 ∪ Z) (a W0))
    (h1 : ∀ V, V ≠ W0 → ((cut (.plain G) (sn P bx V)).card : ℝ) ≤ gw V) {X gg : ℝ} (hX : ((cut (.plain G) Z).card : ℝ) ≤ X) (h1' : ((cut (.plain G) (sn P bx W0 ∪ Z)).card : ℝ) + X ≤ gw W0)
    (hb : ∀ V : Tl l g B, k * V.1.sd l + gw V + 1 ≤ c ^ 2 / 2000 * √(a V)) (hn : ∀ V : Tl l g B, V ≠ W0 → |yy c k a gw V - V.1.sd l ^ 2| ≤ δw * V.1.sd l ^ 2)
    (hn0 : W0.1.sd l ^ 2 / 2 ≤ yy c k a gw W0 ∧ yy c k a gw W0 ≤ 25 / 10 * W0.1.sd l ^ 2) (hX0 : X ≤ c ^ 2 / 10 ^ 6 * W0.1.sd l)
    (hg : ((cut (.plain G) (P.nd R.cells ∪ Z)).card : ℝ) ≤ gg) (hb2 : k * l + X + gg + 1 ≤ c ^ 2 / 2000 * √(∑ V, yy c k a gw V + rloss C k X l)) (hs : 0 < ∑ V, yy c k a gw V + rloss C k X l) :
    Fits (.plain G) c 11 11 ∅ (P.nd R.cells ∪ Z) (∑ V, yy c k a gw V + rloss C k X l + cutCost c (k * l + X + gg + 1) (∑ V, yy c k a gw V + rloss C k X l)) := by
  have X0 : 0 ≤ X := (Nat.cast_nonneg _).trans hX
  have hl := D.S.l0
  have sd0 : (⟨0, 0, 0⟩ : Dq).sd l = l := by unfold sd; simp
  obtain ⟨J, hJ⟩ := Vis.lvl D.S.T
  obtain ⟨y, hy⟩ : ∃ y : Option (Tl l g B) → ℝ, y = fun p => match p with | some V => yy c k a gw V | none => 0 := ⟨_, rfl⟩
  have hy' : ∀ V, y (some V) = yy c k a gw V := fun V => by rw [hy]
  obtain ⟨T, hT⟩ : ∃ T, T = tr g B (pcSet (plc P bx Z (some W0))) y (J + 1) (⟨0, 0, 0⟩ : Dq) := ⟨_, rfl⟩
  have hcut : ∀ Q, Vis l g B Q → ((cut (pcs G (plc P bx Z (some W0)) (U2 P R bx Z (some W0))) (pcSet (plc P bx Z (some W0)) (und Q))).card : ℝ) ≤ k * Q.sd l + X := fun Q hQ => (D.cut_all W0 hQ).trans (by linarith)
  have hok : T.RidA (pcs G (plc P bx Z (some W0)) (U2 P R bx Z (some W0))) (pmk (U2 P R bx Z (some W0)) cmk) c A k δw X ((⟨0, 0, 0⟩ : Dq).sq l) := by
    rw [hT]
    refine tr_rid D.S.T U2.symm D.κ0 D.hA1 D.hAk D.hk hJ h0 hX0 (fun V hV => D.good hZ (by simpa using hV) (ha V) (F V hV) (h1 V hV) (hb V) (hn V hV) (hy' V)) (D.one W0) hcut ?_ (by rw [hy']; exact hn0) (J + 1) _ Vis.root (by simp only; omega) (mem_und.1 ((und_root D.S.T (some W0)).2 (by simp)))
    rw [hy']
    refine D.leafy hZ (fun u => ?_) (ha W0) F0 ?_ (hb W0)
    · unfold sn plc
      rw [Finset.mem_union, Finset.mem_filter]
      split_ifs with hu
      · simp [hu]
      · simp [hu]
    · have h3 := hcut _ (tile_vis D.S.T W0)
      rw [tile_und D.S.T W0] at h3
      linarith
  have hset : T.set = pcSet (plc P bx Z (some W0)) (und ⟨0, 0, 0⟩) := by rw [hT]; exact tr_set D.S.T pcSet_union _ _
  have hsum : T.sum = ∑ V, yy c k a gw V := by
    rw [hT, tr_sum D.S.T _ _ Vis.root, sum_root D.S.T]
    exact Finset.sum_congr rfl fun V _ => hy' V
  have hQL : ((⟨0, 0, 0⟩ : Dq).sq l).L = l := sd0
  have hnode : ∃ f, T = node f := by
    rw [hT]; unfold tr; rw [if_pos D.S.spl]; exact ⟨_, rfl⟩
  have hR := (D.W.rideA D.hK X0 T _ (by rw [hQL]; exact hl) hok).2 hnode
  rw [hQL, hsum] at hR
  refine D.back hZ (fun x => ?_) hs hR hg ?_ hb2
  · rw [hset]
    refine ⟨Or.inl, fun h => h.elim id ?_⟩
    rintro ⟨u, hu, rfl⟩
    rw [mem_pcSet_l, und_root D.S.T]
    unfold plc; rw [if_pos hu]; simp
  · have h3 := hok.crd
    rw [hQL] at h3
    linarith

end Sta

end PlanarLayout
