import conjectures.planar_layout_area.Fall

/-! The items of a bag: rectangles, and trains of rectangles that lie around a dense spot. -/

noncomputable section

namespace PlanarLayout

open Classical

/-- **A train**: the rectangles `S t` with `i ≤ t < j`; each has a reserve `e t` that pays for breaking the train there. -/
structure Trn where
  S : ℕ → Rct
  e : ℕ → ℝ
  e0 : ∀ t, 0 ≤ e t
  i : ℕ
  j : ℕ

/-- the cells of the rectangles `S t` with `a ≤ t < b` -/
def Trn.cl (T : Trn) (a b : ℕ) : Finset Cell := (Finset.Ico a b).biUnion fun t => (T.S t).cells

inductive Itm where
  | r (S : Rct)
  | t (T : Trn)

theorem Itm.r_inj : Function.Injective Itm.r := fun _ _ h => by injection h

/-- rectangles as items -/
def rs (F : Finset Rct) : Finset Itm := F.map ⟨Itm.r, Itm.r_inj⟩

theorem mem_rs {F : Finset Rct} {I : Itm} : I ∈ rs F ↔ ∃ S ∈ F, Itm.r S = I := by simp [rs]
theorem r_mem {F : Finset Rct} {S : Rct} : Itm.r S ∈ rs F ↔ S ∈ F := by simp [rs]
theorem rs_sum {F : Finset Rct} (f : Itm → ℝ) : ∑ I ∈ rs F, f I = ∑ S ∈ F, f (.r S) := by simp [rs]
theorem rs_card (F : Finset Rct) : (rs F).card = F.card := by simp [rs]

def Itm.cells : Itm → Finset Cell
  | .r S => S.cells
  | .t T => T.cl T.i T.j

theorem rs_cells (F : Finset Rct) : (rs F).biUnion Itm.cells = F.biUnion Rct.cells := by
  ext x; simp [rs, Itm.cells]

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0}

/-- the size of a train, with its reserves -/
def Trn.sz (P : Pic G C0) (T : Trn) : ℝ := ∑ t ∈ Finset.Ico T.i T.j, (P.n (T.S t).cells + T.e t)

theorem Trn.sz_nonneg (T : Trn) : 0 ≤ T.sz P := Finset.sum_nonneg fun t _ => add_nonneg (P.n_nonneg _) (T.e0 t)

def Itm.sz (P : Pic G C0) : Itm → ℝ
  | .r S => P.n S.cells
  | .t T => T.sz P

theorem Itm.sz_nonneg (I : Itm) : 0 ≤ I.sz P := by
  cases I with
  | r S => exact P.n_nonneg _
  | t T => exact T.sz_nonneg

/-- the potential of a train -/
def Trn.pot (P : Pic G C0) (L : ℝ) (T : Trn) : ℝ :=
  ∑ t ∈ Finset.Ico T.i T.j, pf2 L (T.S t).ar (P.s (T.S t).cells) (P.n (T.S t).cells) + 8 * T.sz P * (Real.logb 2 (1 + T.sz P) + 1 / 5) / √L

def Itm.pot (P : Pic G C0) (c5 L : ℝ) : Itm → ℝ
  | .r S => PlanarLayout.pot P c5 L S
  | .t T => T.pot P L

/-- **A good train**: breaking it at `t` adds at most `z` wires, and the reserve `e t` pays for them. -/
structure Trn.Ok (P : Pic G C0) (L ζ : ℝ) (T : Trn) : Prop where
  ij : T.i < T.j
  ok : ∀ t, T.i ≤ t → t < T.j → (T.S t).Ok
  dj : ∀ t t', T.i ≤ t → t < T.j → T.i ≤ t' → t' < T.j → t ≠ t' → Disjoint (T.S t).cells (T.S t').cells
  br : ∀ t, T.i ≤ t → t < T.j → ∃ z : ℝ, 0 ≤ z ∧ (∀ a b, T.i ≤ a → a ≤ t → t < b → b ≤ T.j → (P.X (T.cl a t) : ℝ) + P.X (T.S t).cells + P.X (T.cl (t + 1) b) ≤ P.X (T.cl a b) + z) ∧
    ∀ x, L ≤ x → x ≤ max (T.sz P) L → (z + 3) * √x ≤ ζ * (√L * T.e t + x / √L)

/-- a good item; `U` bounds all sizes -/
def Itm.Ok (P : Pic G C0) (L ζ U : ℝ) (I : Itm) : Prop := (match I with | .r S => S.Ok | .t T => T.Ok P L ζ) ∧ I.sz P ≤ U

theorem Rct.pot_nn {c5 L : ℝ} (hL : 1 ≤ L) {S : Rct} (h : S.x0 < S.x1 ∧ S.y0 < S.y1) : 0 ≤ PlanarLayout.pot P c5 L S :=
  pt_nonneg hL (Rct.ar_pos' h) (P.s_nonneg _) (by rw [← Rct.card_cells' h]; exact P.sq_le _) (P.n_nonneg _)

theorem Rct.pf2_num {L : ℝ} (hL : 1 ≤ L) {S : Rct} (h : S.x0 < S.x1 ∧ S.y0 < S.y1) : P.n S.cells ≤ pf2 L S.ar (P.s S.cells) (P.n S.cells) ∧ pf2 L S.ar (P.s S.cells) (P.n S.cells) ≤ 2 * √L * P.n S.cells := by
  have hs : P.s S.cells ^ 2 ≤ S.ar * P.n S.cells := by rw [← Rct.card_cells' h]; exact P.sq_le _
  exact ⟨(pf2_ge hL (Rct.ar_pos' h) (P.s_nonneg _) hs).2, pf2_le hL (Rct.ar_pos' h) (P.s_nonneg _) hs⟩

theorem Itm.pot_nonneg {c5 L ζ U : ℝ} (hL : 1 ≤ L) {I : Itm} (h : I.Ok P L ζ U) : 0 ≤ I.pot P c5 L := by
  cases I with
  | r S => exact Rct.pot_nn hL ⟨h.1.hx, h.1.hy⟩
  | t T =>
    have h1 := T.sz_nonneg (P := P)
    have h2 := Real.logb_nonneg (b := 2) (by norm_num) (by linarith : 1 ≤ 1 + T.sz P)
    refine add_nonneg (Finset.sum_nonneg fun t ht => ?_) (by positivity)
    obtain ⟨a, b⟩ := Finset.mem_Ico.1 ht
    have := h.1.ok t a b
    exact (P.n_nonneg _).trans (Rct.pf2_num hL ⟨this.hx, this.hy⟩).1

/-- the potential is small -/
theorem Itm.pot_small {c5 L ζ U CL : ℝ} (hL : 1 ≤ L) (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) (hCL : 0 ≤ CL) {I : Itm} (h : I.Ok P L ζ U) : I.pot P c5 L ≤ (2 + 2 * CL) * √L * I.sz P := by
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have r2 : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have key : ∀ m b, 0 ≤ m → m ≤ U → b ≤ 1 → 8 * m * (Real.logb 2 (1 + m) + b) / √L ≤ 2 * CL * √L * m := by
    intro m b m0 mU hb
    have l1 : Real.logb 2 (1 + m) ≤ Real.logb 2 (1 + U) := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [div_le_iff₀ (by linarith)]
    calc 8 * m * (Real.logb 2 (1 + m) + b) = m * (8 * (Real.logb 2 (1 + m) + b)) := by ring
      _ ≤ m * (2 * CL * L) := mul_le_mul_of_nonneg_left (by linarith) m0
      _ = 2 * CL * (√L * √L) * m := by rw [r2]; ring
      _ = _ := by ring
  have m0 := I.sz_nonneg (P := P)
  cases I with
  | r S =>
    have ne : S.x0 < S.x1 ∧ S.y0 < S.y1 := ⟨h.1.hx, h.1.hy⟩
    have k1 := (Rct.pf2_num (P := P) hL ne).2
    have k2 := key (P.n S.cells) 0 m0 h.2 (by norm_num)
    rw [add_zero] at k2
    change PlanarLayout.pot P c5 L S ≤ _ * P.n S.cells
    have n0 := P.n_nonneg S.cells
    unfold PlanarLayout.pot pt
    split_ifs
    · positivity
    · unfold pf; linarith
  | t T =>
    have k2 := key (T.sz P) (1 / 5) m0 h.2 (by norm_num)
    change T.pot P L ≤ _ * T.sz P
    have k3 : ∑ t ∈ Finset.Ico T.i T.j, pf2 L (T.S t).ar (P.s (T.S t).cells) (P.n (T.S t).cells) ≤ 2 * √L * T.sz P := by
      unfold Trn.sz
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨a, b⟩ := Finset.mem_Ico.1 ht
      have := h.1.ok t a b
      refine (Rct.pf2_num hL ⟨this.hx, this.hy⟩).2.trans ?_
      have := T.e0 t
      gcongr; linarith
    unfold Trn.pot; linarith

theorem Trn.cells_n (T : Trn) {L ζ : ℝ} (h : T.Ok P L ζ) (f : Cell → ℝ) : ∑ x ∈ T.cl T.i T.j, f x = ∑ t ∈ Finset.Ico T.i T.j, ∑ x ∈ (T.S t).cells, f x :=
  Finset.sum_biUnion fun t ht t' ht' hne => by
    obtain ⟨a, b⟩ := Finset.mem_Ico.1 (Finset.mem_coe.1 ht)
    obtain ⟨a', b'⟩ := Finset.mem_Ico.1 (Finset.mem_coe.1 ht')
    exact h.dj t t' a b a' b' hne

/-- the size counts the cells -/
theorem Itm.n_le {L ζ U : ℝ} {I : Itm} (h : I.Ok P L ζ U) : P.n I.cells ≤ I.sz P := by
  cases I with
  | r S => exact le_rfl
  | t T =>
    refine (T.cells_n h.1 P.m).le.trans (Finset.sum_le_sum fun t _ => ?_)
    exact le_add_of_nonneg_right (T.e0 t)

theorem Itm.ne {L ζ U : ℝ} {I : Itm} (h : I.Ok P L ζ U) : I.cells.Nonempty := by
  cases I with
  | r S => exact ⟨_, Rct.ne_cells ⟨h.1.hx, h.1.hy⟩⟩
  | t T =>
    have := h.1.ok T.i le_rfl h.1.ij
    exact ⟨_, Finset.mem_biUnion.2 ⟨T.i, Finset.mem_Ico.2 ⟨le_rfl, h.1.ij⟩, Rct.ne_cells ⟨this.hx, this.hy⟩⟩⟩

/-- the measure for the induction -/
def Itm.ms (I : Itm) : ℕ := 2 * I.cells.card ^ 2 + (match I with | .r _ => 0 | .t _ => 1)

end PlanarLayout
