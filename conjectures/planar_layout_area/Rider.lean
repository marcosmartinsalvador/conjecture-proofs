import conjectures.planar_layout_area.World4

/-! A square of the coarse world together with an extra set of nodes. -/

noncomputable section

namespace PlanarLayout

open Reg Classical QT

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E} {mk : Sym2 N → Mark} {c A eps Kf k δ C : ℝ}

theorem QT.Near.sum {T : QT N} : ∀ {L : ℝ}, T.Near δ L → |T.sum - L ^ 2| ≤ δ * L ^ 2 := by
  induction T with
  | tile S y => intro L h; exact h
  | node f ih =>
    intro L h
    have h1 := fun r u => abs_le.1 (ih r u (h r u))
    have a := h1 false false; have b := h1 false true; have c := h1 true false; have d := h1 true true
    simp only [QT.sum, su]
    rw [abs_le]
    constructor <;> nlinarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

/-- the coarse world with the sum of the needs -/
theorem Wld.plain (W : Wld c A eps Kf k δ C) (hK : Kf * eps ^ 2 = 16 * (C * k)) {T : QT N} {Q : Sq} (h : T.Ok G mk c A k δ Q) (hL : 0 < Q.L) :
    Fits G c 10 10 ∅ T.set (T.sum + 2 * C * k * Q.L ^ 2) ∧ 99 / 100 * Q.L ^ 2 ≤ T.sum ∧ T.sum ≤ 101 / 100 * Q.L ^ 2 := by
  have h1 := (W.world T Q hL h).top.2
  have h2 := (W.need h hL).2
  have L2 : 0 < Q.L ^ 2 := by positivity
  have d0 := W.δ0
  have d1 : δ ≤ 1 / 1000 := W.δ1.trans (by have := W.eps_le; have := W.e0; linarith)
  have d2 : δ ^ 2 ≤ eps ^ 2 / (4 * 10 ^ 10) := by
    calc δ ^ 2 ≤ (eps / (2 * 10 ^ 5)) ^ 2 := by gcongr; exact W.δ1
      _ = _ := by ring
  have h3 : Kf * (4 * 10 ^ 8 * δ ^ 2 * Q.L ^ 2) ≤ C * k * Q.L ^ 2 := by
    have : Kf * δ ^ 2 ≤ Kf * (eps ^ 2 / (4 * 10 ^ 10)) := mul_le_mul_of_nonneg_left d2 W.K0
    have e : Kf * (eps ^ 2 / (4 * 10 ^ 10)) = 4 / 10 ^ 10 * (C * k) := by rw [mul_div_assoc', hK]; ring
    have hCk : 0 ≤ C * k := mul_nonneg (by linarith [W.C_pos.1]) W.k0
    calc Kf * (4 * 10 ^ 8 * δ ^ 2 * Q.L ^ 2) = 4 * 10 ^ 8 * (Kf * δ ^ 2) * Q.L ^ 2 := by ring
      _ ≤ 4 * 10 ^ 8 * (4 / 10 ^ 10 * (C * k)) * Q.L ^ 2 := by rw [← e]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hCk L2.le]
  have h4 := abs_le.1 h.near.sum
  have h5 : δ * Q.L ^ 2 ≤ 1 / 1000 * Q.L ^ 2 := mul_le_mul_of_nonneg_right d1 L2.le
  exact ⟨Fits.up h1 (by linarith), by linarith [h4.1], by linarith [h4.2]⟩

/-- the loss of three cuts in a square with side `L` and `X` extra wires -/
def rl (c k X L : ℝ) : ℝ := 3 * (200 / c * (4 * (k * L + X)) * L)

/-- four pieces, one of them with a rider -/
theorem quadR {L X : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100) (hL : 0 < L) (hk : 0 ≤ k) (hk1 : k ≤ c ^ 2 / 10 ^ 6) (hk2 : 2 ≤ k * L) (hX : 0 ≤ X) (hX1 : X ≤ c ^ 2 / 10 ^ 6 * L)
    {S1 S2 S3 S4 : Finset N} {n1 n2 n3 n4 : ℝ} (d1 : Disjoint S1 S2) (d2 : Disjoint S3 S4) (d3 : Disjoint (S1 ∪ S2) (S3 ∪ S4))
    (F1 : Fits G c 10 10 ∅ S1 n1) (F2 : Fits G c 10 10 ∅ S2 n2) (F3 : Fits G c 10 10 ∅ S3 n3) (F4 : Fits G c 10 10 ∅ S4 n4)
    (b1 : 48 / 100 * (L ^ 2 / 4) ≤ n1 ∧ n1 ≤ 26 / 10 * (L ^ 2 / 4)) (b2 : 98 / 100 * (L ^ 2 / 4) ≤ n2 ∧ n2 ≤ 102 / 100 * (L ^ 2 / 4))
    (b3 : 98 / 100 * (L ^ 2 / 4) ≤ n3 ∧ n3 ≤ 102 / 100 * (L ^ 2 / 4)) (b4 : 98 / 100 * (L ^ 2 / 4) ≤ n4 ∧ n4 ≤ 102 / 100 * (L ^ 2 / 4))
    (k1 : ((cut G S1).card : ℝ) ≤ k * L / 2 + X) (k2 : ((cut G S2).card : ℝ) ≤ k * L / 2) (k3 : ((cut G S3).card : ℝ) ≤ k * L / 2) (k4 : ((cut G S4).card : ℝ) ≤ k * L / 2) :
    Fits G c 12 12 ∅ ((S1 ∪ S2) ∪ (S3 ∪ S4)) (n1 + n2 + n3 + n4 + rl c k X L) := by
  have L2 : 0 < L ^ 2 := by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 200 / c * (4 * (k * L + X)) * L := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have c2 : 0 < c ^ 2 := by positivity
  have hkL : k * L ≤ c ^ 2 / 10 ^ 6 * L := mul_le_mul_of_nonneg_right hk1 hL.le
  have cL : 0 < c ^ 2 * L := by positivity
  have hb : 4 * (k * L + X) ≤ c ^ 2 / 20000 * L := by linarith
  have D1 : D ≤ L ^ 2 / 10 ^ 4 := by
    have h1 : 4 * (k * L + X) ≤ 8 * (c ^ 2 / 10 ^ 6 * L) := by linarith
    calc D ≤ 200 / c * (8 * (c ^ 2 / 10 ^ 6 * L)) * L := by rw [hD]; gcongr
      _ = 16 / 10 ^ 4 * c * L ^ 2 := by field_simp; ring
      _ ≤ 16 / 10 ^ 4 * (1 / 100) * L ^ 2 := by gcongr
      _ ≤ _ := by linarith
  have wir : ∀ {S T : Finset N} {A1 A2 : ℝ}, Disjoint S T → ((cut G S).card : ℝ) + (cut G T).card ≤ 2 * (k * L) + X → L ^ 2 / 100 ≤ A1 + A2 → A1 + A2 ≤ (2 * L) ^ 2 → Wir G c S T A1 A2 (4 * (k * L + X)) L D :=
    fun h1 h2 h3 h4 => ⟨h1, by linarith, hL, h3, h4, hb, by rw [hD]⟩
  have sw : ∀ s ∈ (∅ : Set Side), s.swap ∈ (∅ : Set Side) := by simp
  have H1 := halve (t := 10) (t' := 10) (m := 1 / 5) hc hc' sw F1 F2 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (wir d1 (by linarith) (by linarith) (by linarith))
  have H2 := halve (t := 10) (t' := 10) (m := 1 / 5) hc hc' sw F3 F4 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (wir d2 (by linarith) (by linarith) (by linarith))
  refine (halve (t := 12) (t' := 10) (m := 1 / 5) hc hc' sw H1 H2 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (wir d3 (by linarith [card2 k1 k2, card2 k3 k4]) (by linarith) (by linarith))).up ?_
  unfold rl; rw [← hD]; linarith

/-- the loss with a rider -/
def rloss (C k X L : ℝ) : ℝ := 3 * C * k * L ^ 2 + C * X * L

theorem Wld.rl_le (W : Wld c A eps Kf k δ C) {X L : ℝ} (hX : 0 ≤ X) (hL : 0 < L) : rloss C k X (L / 2) + 3 * (2 * C * k * (L / 2) ^ 2) + rl c k X L ≤ rloss C k X L ∧ rl c k X L ≤ C * k * L ^ 2 + C * X * L := by
  obtain ⟨C0, C1⟩ := W.C_pos
  have k0 := W.k0
  have h1 : rl c k X L = 24 / 10 ^ 4 * (C * k * L ^ 2) + 24 / 10 ^ 4 * (C * X * L) := by
    unfold rl
    calc 3 * (200 / c * (4 * (k * L + X)) * L) = 2400 / c * (k * L ^ 2 + X * L) := by ring
      _ = _ := by rw [C1]; ring
  have p1 : 0 ≤ C * k * L ^ 2 := by positivity
  have p2 : 0 ≤ C * X * L := by positivity
  rw [h1]; unfold rloss
  constructor
  · have e1 : 3 * C * k * (L / 2) ^ 2 = 3 / 4 * (C * k * L ^ 2) := by ring
    have e2 : 3 * (2 * C * k * (L / 2) ^ 2) = 3 / 2 * (C * k * L ^ 2) := by ring
    have e3 : C * X * (L / 2) = 1 / 2 * (C * X * L) := by ring
    rw [e1, e2, e3]; linarith
  · linarith

theorem Wld.loss_small (W : Wld c A eps Kf k δ C) {X L : ℝ} (hX : 0 ≤ X) (hL : 0 < L) (hX1 : X ≤ c ^ 2 / 10 ^ 6 * L) : 0 ≤ rloss C k X L ∧ rloss C k X L ≤ 2 / 100 * L ^ 2 := by
  obtain ⟨C0, C1⟩ := W.C_pos
  have k0 := W.k0
  have c0 := W.c0
  have L2 : 0 < L ^ 2 := by positivity
  refine ⟨by unfold rloss; positivity, ?_⟩
  have h1 : C * k * L ^ 2 ≤ 1 / 1000 * L ^ 2 := mul_le_mul_of_nonneg_right W.k3 L2.le
  have h2 : C * X * L ≤ 1 / 100 * L ^ 2 := by
    calc C * X * L ≤ C * (c ^ 2 / 10 ^ 6 * L) * L := by gcongr
      _ = c * L ^ 2 := by rw [W.hC]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right W.c2 L2.le
  unfold rloss
  linarith

/-- one step up along the corner -/
theorem Wld.climb (W : Wld c A eps Kf k δ C) (hK : Kf * eps ^ 2 = 16 * (C * k)) {f : Bool → Bool → QT N} {Q : Sq} (hL : 0 < Q.L) {X : ℝ} (hX : 0 ≤ X) (hX1 : X ≤ c ^ 2 / 10 ^ 6 * (Q.L / 2)) (hk2 : 2 ≤ k * Q.L)
    {S0 : Finset N} {a0 : ℝ} (F0 : Fits G c 10 10 ∅ S0 (a0 + rloss C k X (Q.L / 2))) (b0 : (Q.L / 2) ^ 2 / 2 ≤ a0 ∧ a0 ≤ 25 / 10 * (Q.L / 2) ^ 2) (c0 : ((cut G S0).card : ℝ) ≤ k * (Q.L / 2) + X)
    (sib : ∀ r u, ¬ (r = false ∧ u = false) → (f r u).Ok G mk c A k δ (Q.kid r u)) (dS : ∀ r u, ¬ (r = false ∧ u = false) → Disjoint S0 (f r u).set)
    (dd : ∀ i j : Bool × Bool, i ≠ j → ¬ (i.1 = false ∧ i.2 = false) → ¬ (j.1 = false ∧ j.2 = false) → Disjoint (f i.1 i.2).set (f j.1 j.2).set) :
    Fits G c 12 12 ∅ ((S0 ∪ (f false true).set) ∪ ((f true false).set ∪ (f true true).set)) (a0 + (f false true).sum + (f true false).sum + (f true true).sum + rloss C k X Q.L) := by
  have L' : 0 < Q.L / 2 := by linarith
  have L2 : 0 < Q.L ^ 2 := by positivity
  have k0 := W.k0
  obtain ⟨C0, C1⟩ := W.C_pos
  have p := fun r u (h : ¬ (r = false ∧ u = false)) => W.plain hK (sib r u h) (show 0 < (Q.kid r u).L from L')
  have cr := fun r u (h : ¬ (r = false ∧ u = false)) => (sib r u h).bor.crd'
  have eL : ∀ r u, (Q.kid r u).L = Q.L / 2 := fun _ _ => rfl
  simp only [eL] at p cr
  have sm : 0 ≤ 2 * C * k * (Q.L / 2) ^ 2 ∧ 2 * C * k * (Q.L / 2) ^ 2 ≤ 1 / 1000 * (Q.L ^ 2 / 2) := by
    refine ⟨by positivity, ?_⟩
    calc 2 * C * k * (Q.L / 2) ^ 2 = (C * k) * (Q.L ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right W.k3 (by positivity)
  obtain ⟨l1, l2⟩ := W.loss_small hX L' hX1
  have e4 : (Q.L / 2) ^ 2 = Q.L ^ 2 / 4 := by ring
  have b1 := fun r u h => (p r u h).2.1
  have b2 := fun r u h => (p r u h).2.2
  rw [e4] at b0 sm l2
  simp only [e4] at b1 b2
  have hX2 : X ≤ c ^ 2 / 10 ^ 6 * Q.L := hX1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have n1 : ¬ (false = false ∧ true = false) := by simp
  have n2 : ¬ (true = false ∧ false = false) := by simp
  have n3 : ¬ (true = false ∧ true = false) := by simp
  have cr' : ∀ r u, ¬ (r = false ∧ u = false) → ((cut G (f r u).set).card : ℝ) ≤ k * Q.L / 2 := fun r u h => (cr r u h).trans (by linarith)
  have key := quadR (G := G) W.c0 W.c2 hL k0 W.k4 hk2 hX hX2 (dS false true n1) (dd (true, false) (true, true) (by simp) n2 n3)
    (by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨dS _ _ n2, dS _ _ n3⟩, dd (false, true) (true, false) (by simp) n1 n2, dd (false, true) (true, true) (by simp) n1 n3⟩)
    F0 (p _ _ n1).1 (p _ _ n2).1 (p _ _ n3).1 ⟨by linarith [b0.1], by linarith [b0.2]⟩
    ⟨by rw [e4]; linarith [b1 _ _ n1], by rw [e4]; linarith [b2 _ _ n1]⟩ ⟨by rw [e4]; linarith [b1 _ _ n2], by rw [e4]; linarith [b2 _ _ n2]⟩ ⟨by rw [e4]; linarith [b1 _ _ n3], by rw [e4]; linarith [b2 _ _ n3]⟩
    (by linarith) (cr' _ _ n1) (cr' _ _ n2) (cr' _ _ n3)
  refine key.up ?_
  have := (W.rl_le (k := k) hX hL).1
  linarith

/-- a tree whose first corner tile carries a rider -/
def QT.RidA (G : Net N E) (mk : Sym2 N → Mark) (c A k δ X : ℝ) : QT N → Sq → Prop
  | tile S y, Q => Fits G c 10 10 ∅ S y ∧ (Q.L ^ 2 / 2 ≤ y ∧ y ≤ 25 / 10 * Q.L ^ 2) ∧ ((cut G S).card : ℝ) ≤ k * Q.L + X
  | node f, Q => (f false false).RidA G mk c A k δ X (Q.kid false false) ∧ (∀ r u, ¬ (r = false ∧ u = false) → (f r u).Ok G mk c A k δ (Q.kid r u)) ∧
      (∀ i j : Bool × Bool, i ≠ j → Disjoint (f i.1 i.2).set (f j.1 j.2).set) ∧ ((cut G (node f).set).card : ℝ) ≤ k * Q.L + X ∧ X ≤ c ^ 2 / 10 ^ 6 * (Q.L / 2) ∧ 2 ≤ k * Q.L

theorem QT.RidA.crd {X : ℝ} {T : QT N} {Q : Sq} (h : T.RidA G mk c A k δ X Q) : ((cut G T.set).card : ℝ) ≤ k * Q.L + X := by
  cases T
  · exact h.2.2
  · exact h.2.2.2.1

theorem Wld.rideA_size (W : Wld c A eps Kf k δ C) (hK : Kf * eps ^ 2 = 16 * (C * k)) {X : ℝ} {T : QT N} : ∀ {Q : Sq}, 0 < Q.L → T.RidA G mk c A k δ X Q → Q.L ^ 2 / 2 ≤ T.sum ∧ T.sum ≤ 25 / 10 * Q.L ^ 2 := by
  induction T with
  | tile S y => intro Q hL h; exact h.2.1
  | node f ih =>
    intro Q hL h
    have L' : 0 < Q.L / 2 := by linarith
    have a := ih false false (Q := Q.kid false false) L' h.1
    have p := fun r u (hh : ¬ (r = false ∧ u = false)) => (W.plain hK (h.2.1 r u hh) (show 0 < (Q.kid r u).L from L')).2
    have p1 := p false true (by simp); have p2 := p true false (by simp); have p3 := p true true (by simp)
    have eL : ∀ r u, (Q.kid r u).L ^ 2 = Q.L ^ 2 / 4 := fun _ _ => by change (Q.L / 2) ^ 2 = _; ring
    rw [eL] at a p1 p2 p3
    have L2 : 0 < Q.L ^ 2 := by positivity
    simp only [QT.sum, su]
    constructor <;> linarith [a.1, a.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2]

/-- the rider sits in the corner tile -/
theorem Wld.rideA (W : Wld c A eps Kf k δ C) (hK : Kf * eps ^ 2 = 16 * (C * k)) {X : ℝ} (hX : 0 ≤ X) (T : QT N) : ∀ Q : Sq, 0 < Q.L → T.RidA G mk c A k δ X Q →
    Fits G c 10 10 ∅ T.set (T.sum + rloss C k X Q.L) ∧ ((∃ f, T = node f) → Fits G c 12 12 ∅ T.set (T.sum + rloss C k X Q.L)) := by
  have C0 := W.C_pos.1
  have k0 := W.k0
  induction T with
  | tile S y =>
    intro Q hL h
    exact ⟨Fits.up h.1 (by have : 0 ≤ rloss C k X Q.L := by unfold rloss; positivity
                           simp only [QT.sum]; linarith), by rintro ⟨f, hf⟩; cases hf⟩
  | node f ih =>
    intro Q hL h
    have L' : 0 < Q.L / 2 := by linarith
    have key : Fits G c 12 12 ∅ (node f).set ((node f).sum + rloss C k X Q.L) := by
      refine (W.climb hK hL hX h.2.2.2.2.1 h.2.2.2.2.2 (ih false false (Q.kid false false) L' h.1).1 (W.rideA_size hK (Q := Q.kid false false) L' h.1) h.1.crd h.2.1 (fun r u hh => h.2.2.1 (false, false) (r, u) ?_)
        (fun i j hij _ _ => h.2.2.1 i j hij)).up ?_
      · intro hh'; cases hh'; exact hh ⟨rfl, rfl⟩
      · simp only [QT.sum, su]; linarith
    exact ⟨key.mono (by norm_num) (by norm_num) le_rfl le_rfl, fun _ => key⟩

/-- the side of the first corner tile -/
def QT.cl : QT N → ℝ → ℝ
  | tile _ _, L => L
  | node f, L => (f false false).cl (L / 2)

/-- the rider sits beside a square of its own size -/
theorem Wld.rideB (W : Wld c A eps Kf k δ C) (hK : Kf * eps ^ 2 = 16 * (C * k)) {X z : ℝ} (hX : 0 ≤ X) {Z : Finset N} (FZ : Fits G c 10 10 ∅ Z z) (hZ : ((cut G Z).card : ℝ) ≤ X) (hXz : 2 * X ^ 2 ≤ (c ^ 2 / 10 ^ 6) ^ 2 * z) (T : QT N) :
    ∀ Q : Sq, 0 < Q.L → T.Ok G mk c A k δ Q → Disjoint T.set Z → z ≤ 12 / 10 * Q.L ^ 2 → 3 / 10 * T.cl Q.L ^ 2 ≤ z → Fits G c 12 12 ∅ (T.set ∪ Z) (T.sum + z + rloss C k X Q.L) := by
  have C0 := W.C_pos.1
  have k0 := W.k0
  have c0 := W.c0
  have hX1 : ∀ {L : ℝ}, 0 < L → z ≤ 12 / 10 * L ^ 2 → X ≤ c ^ 2 / 10 ^ 6 * L := by
    intro L hL hz
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (c ^ 2 / 10 ^ 6) ^ 2 * z ≤ (c ^ 2 / 10 ^ 6) ^ 2 * (12 / 10 * L ^ 2) := mul_le_mul_of_nonneg_left hz (by positivity)
    rw [mul_pow]
    have p : 0 ≤ (c ^ 2 / 10 ^ 6) ^ 2 * L ^ 2 := by positivity
    linarith
  -- the rider beside the whole square
  have beside : ∀ (T : QT N) (Q : Sq), 0 < Q.L → T.Ok G mk c A k δ Q → Disjoint T.set Z → z ≤ 12 / 10 * Q.L ^ 2 → 3 / 10 * Q.L ^ 2 ≤ z → Fits G c 12 12 ∅ (T.set ∪ Z) (T.sum + z + rloss C k X Q.L) := by
    intro T Q hL h hd h1 h2
    obtain ⟨p1, p2, p3⟩ := W.plain hK h hL
    have L2 : 0 < Q.L ^ 2 := by positivity
    have hX2 := hX1 hL h1
    have sm : 0 ≤ 2 * C * k * Q.L ^ 2 ∧ 2 * C * k * Q.L ^ 2 ≤ 1 / 1000 * (2 * Q.L ^ 2) := by
      refine ⟨by positivity, ?_⟩
      calc 2 * C * k * Q.L ^ 2 = (C * k) * (2 * Q.L ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right W.k3 (by positivity)
    have k2 : 2 ≤ k * Q.L := by have := h.bor.crd; have : (0 : ℝ) ≤ (cut G T.set).card := Nat.cast_nonneg _; linarith
    have hkL : k * Q.L ≤ c ^ 2 / 10 ^ 6 * Q.L := mul_le_mul_of_nonneg_right W.k4 hL.le
    have cL : 0 < c ^ 2 * Q.L := by positivity
    have sw : ∀ s ∈ (∅ : Set Side), s.swap ∈ (∅ : Set Side) := by simp
    have := halve (t := 12) (t' := 10) (m := 1 / 5) (L := Q.L) (b := 4 * (k * Q.L + X)) (D := 200 / c * (4 * (k * Q.L + X)) * Q.L) c0 W.c2 sw p1 FZ (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨hd, by linarith [h.bor.crd'], hL, by linarith, by linarith, by linarith, le_rfl⟩
    refine this.up ?_
    have e := (W.rl_le (k := k) hX hL).2
    unfold rl at e
    have p0 : 0 ≤ 200 / c * (4 * (k * Q.L + X)) * Q.L := by positivity
    unfold rloss
    linarith
  induction T with
  | tile S y => intro Q hL h hd h1 h2; exact beside _ Q hL h hd h1 h2
  | node f ih =>
    intro Q hL h hd h1 h2
    rcases le_or_gt (3 / 10 * Q.L ^ 2) z with h3 | h3
    · exact beside _ Q hL h hd h1 h3
    · have L' : 0 < Q.L / 2 := by linarith
      have hd' : ∀ r u, Disjoint (f r u).set Z := fun r u => Finset.disjoint_of_subset_left (sub_node f r u) hd
      have e4 : (Q.kid false false).L ^ 2 = Q.L ^ 2 / 4 := by change (Q.L / 2) ^ 2 = _; ring
      have h4 : z ≤ 12 / 10 * (Q.kid false false).L ^ 2 := by rw [e4]; linarith
      have F0 := ih false false (Q.kid false false) L' (h.2.2 _ _) (hd' _ _) h4 h2
      have p := (W.plain hK (h.2.2 false false) (show 0 < (Q.kid false false).L from L')).2
      have z0 : 0 ≤ z := le_trans (by positivity) h2
      have k2 : 2 ≤ k * Q.L := by have := h.1.crd; have : (0 : ℝ) ≤ (cut G (node f).set).card := Nat.cast_nonneg _; linarith
      have := W.climb (mk := mk) (A := A) (δ := δ) hK (f := f) (Q := Q) hL hX (hX1 L' h4) k2 (S0 := (f false false).set ∪ Z) (a0 := (f false false).sum + z) (F0.mono (by norm_num) (by norm_num) le_rfl le_rfl)
        ⟨by rw [e4] at p; have : (Q.L / 2) ^ 2 = Q.L ^ 2 / 4 := by ring
            rw [this]; have L2 : 0 < Q.L ^ 2 := by positivity
            linarith [p.1], by rw [e4] at p; have : (Q.L / 2) ^ 2 = Q.L ^ 2 / 4 := by ring
                               rw [this]; linarith [p.2]⟩
        ((card2 (h.2.2 false false).bor.crd' hZ)) (fun r u _ => h.2.2 r u)
        (fun r u hh => Finset.disjoint_union_left.2 ⟨h.2.1 (false, false) (r, u) (by intro hh'; cases hh'; exact hh ⟨rfl, rfl⟩), (hd' r u).symm⟩) (fun i j hij _ _ => h.2.1 i j hij)
      have eS : (((f false false).set ∪ Z) ∪ (f false true).set) ∪ ((f true false).set ∪ (f true true).set) = (node f).set ∪ Z := by
        simp only [QT.set]; ext x; simp only [Finset.mem_union]; tauto
      rw [eS] at this
      refine this.up ?_
      simp only [QT.sum, su]; linarith

end PlanarLayout
