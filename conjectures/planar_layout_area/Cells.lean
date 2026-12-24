import Mathlib
import conjectures.planar_layout_area.Basic

/-! Pictures of graphs on the integer grid, rectangles of cells, good lines. -/

noncomputable section

namespace PlanarLayout

open Classical

abbrev Cell := ℤ × ℤ

/-- A picture of a graph: every node has its own cell, every edge is a walk of cells (`St`: its steps, in both directions), and a segment of a grid line is crossed by at most `C0 (sum of the weights along it + 1)` steps. -/
structure Pic {N : Type*} (G : SimpleGraph N) (C0 : ℝ) where
  w : Cell → ℝ
  w0 : ∀ x, 0 ≤ w x
  w1 : ∀ x, w x ≤ 1
  loc : N → Cell
  inj : Function.Injective loc
  St : Finset (Sym2 N × Cell × Cell)
  symm : ∀ e x y, (e, x, y) ∈ St → (e, y, x) ∈ St
  step : ∀ e x y, (e, x, y) ∈ St → GridStep x y
  conn : ∀ u v, G.Adj u v → Relation.ReflTransGen (fun x y => (s(u, v), x, y) ∈ St) (loc u) (loc v)
  ver : ∀ i a b : ℤ, a ≤ b → ((St.filter fun t => t.2.1.1 = i ∧ t.2.2.1 = i + 1 ∧ a ≤ t.2.1.2 ∧ t.2.1.2 < b).card : ℝ) ≤ C0 * (∑ y ∈ Finset.Ico a b, w (i, y) + 1)
  hor : ∀ i a b : ℤ, a ≤ b → ((St.filter fun t => t.2.1.2 = i ∧ t.2.2.2 = i + 1 ∧ a ≤ t.2.1.1 ∧ t.2.1.1 < b).card : ℝ) ≤ C0 * (∑ x ∈ Finset.Ico a b, w (x, i) + 1)

/-- a rectangle of cells: `x0 ≤ x < x1`, `y0 ≤ y < y1` -/
@[ext] structure Rct where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ

namespace Rct

def cells (R : Rct) : Finset Cell := Finset.Ico R.x0 R.x1 ×ˢ Finset.Ico R.y0 R.y1

theorem mem_cells {R : Rct} {x : Cell} : x ∈ R.cells ↔ (R.x0 ≤ x.1 ∧ x.1 < R.x1) ∧ R.y0 ≤ x.2 ∧ x.2 < R.y1 := by simp [cells]

def swap (R : Rct) : Rct := ⟨R.y0, R.y1, R.x0, R.x1⟩

/-- width, height, area -/
def wd (R : Rct) : ℝ := R.x1 - R.x0
def ht (R : Rct) : ℝ := R.y1 - R.y0
def ar (R : Rct) : ℝ := R.wd * R.ht

/-- a rectangle with ratio at most 3 -/
structure Ok (R : Rct) : Prop where
  hx : R.x0 < R.x1
  hy : R.y0 < R.y1
  rx : R.x1 - R.x0 ≤ 3 * (R.y1 - R.y0)
  ry : R.y1 - R.y0 ≤ 3 * (R.x1 - R.x0)

variable {R : Rct}

theorem Ok.swap (h : R.Ok) : R.swap.Ok := ⟨h.hy, h.hx, h.ry, h.rx⟩

theorem Ok.wd_pos (h : R.Ok) : 1 ≤ R.wd := by
  have : (R.x0 : ℝ) + 1 ≤ R.x1 := by exact_mod_cast h.hx
  unfold wd; linarith

theorem Ok.ht_pos (h : R.Ok) : 1 ≤ R.ht := by
  have : (R.y0 : ℝ) + 1 ≤ R.y1 := by exact_mod_cast h.hy
  unfold ht; linarith

theorem Ok.wd_le (h : R.Ok) : R.wd ≤ 3 * R.ht := by
  have : ((R.x1 - R.x0 : ℤ) : ℝ) ≤ ((3 * (R.y1 - R.y0) : ℤ) : ℝ) := by exact_mod_cast h.rx
  push_cast at this; exact this

theorem Ok.ht_le (h : R.Ok) : R.ht ≤ 3 * R.wd := by
  have : ((R.y1 - R.y0 : ℤ) : ℝ) ≤ ((3 * (R.x1 - R.x0) : ℤ) : ℝ) := by exact_mod_cast h.ry
  push_cast at this; exact this

theorem Ok.ar_pos (h : R.Ok) : 1 ≤ R.ar := by
  have := h.wd_pos; have := h.ht_pos
  unfold ar; nlinarith

theorem card_cells (h : R.Ok) : (R.cells.card : ℝ) = R.ar := by
  have h1 : ((R.x1 - R.x0).toNat : ℝ) = R.x1 - R.x0 := by
    have : ((R.x1 - R.x0).toNat : ℤ) = R.x1 - R.x0 := Int.toNat_of_nonneg (by linarith [h.hx])
    exact_mod_cast this
  have h2 : ((R.y1 - R.y0).toNat : ℝ) = R.y1 - R.y0 := by
    have : ((R.y1 - R.y0).toNat : ℤ) = R.y1 - R.y0 := Int.toNat_of_nonneg (by linarith [h.hy])
    exact_mod_cast this
  rw [cells, Finset.card_product, Int.card_Ico, Int.card_Ico]; push_cast; rw [h1, h2]; rfl

theorem swap_cells : R.swap.cells = R.cells.image Prod.swap := by
  ext ⟨x, y⟩
  simp only [mem_cells, swap, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · intro h; exact ⟨y, x, ⟨h.2, h.1⟩, rfl, rfl⟩
  · rintro ⟨a, b, h, rfl, rfl⟩; exact ⟨h.2, h.1⟩

end Rct

namespace Pic

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} (P : Pic G C0)

/-- the picture with exchanged axes -/
def swap : Pic G C0 where
  w x := P.w x.swap
  w0 x := P.w0 _
  w1 x := P.w1 _
  loc u := (P.loc u).swap
  inj := Prod.swap_injective.comp P.inj
  St := P.St.image fun t => (t.1, t.2.1.swap, t.2.2.swap)
  symm := by
    intro e x y h
    obtain ⟨⟨e', a, b⟩, h1, h2⟩ := Finset.mem_image.1 h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    exact Finset.mem_image.2 ⟨(e', b, a), P.symm _ _ _ h1, rfl⟩
  step := by
    intro e x y h
    obtain ⟨⟨e', a, b⟩, h1, h2⟩ := Finset.mem_image.1 h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    have := P.step _ _ _ h1
    unfold GridStep at *; simp only [Prod.fst_swap, Prod.snd_swap]; omega
  conn := by
    intro u v h
    refine Relation.ReflTransGen.lift Prod.swap (fun a b hab => ?_) _ _ (P.conn u v h)
    exact Finset.mem_image.2 ⟨(s(u, v), a, b), hab, rfl⟩
  ver := by
    intro i a b hab
    refine le_trans ?_ (P.hor i a b hab)
    rw [Finset.filter_image]
    exact_mod_cast Finset.card_image_le
  hor := by
    intro i a b hab
    refine le_trans ?_ (P.ver i a b hab)
    rw [Finset.filter_image]
    exact_mod_cast Finset.card_image_le

/-- the weight of a cell: the square of `w`, and one for a node -/
def m (x : Cell) : ℝ := P.w x ^ 2 + if ∃ u, P.loc u = x then 1 else 0

/-- the sums of `w` and `m` over a set of cells -/
def s (Z : Finset Cell) : ℝ := ∑ x ∈ Z, P.w x
def n (Z : Finset Cell) : ℝ := ∑ x ∈ Z, P.m x

/-- the steps that leave a set of cells -/
def X (Z : Finset Cell) : ℕ := (P.St.filter fun t => t.2.1 ∈ Z ∧ t.2.2 ∉ Z).card

theorem m_nonneg (x : Cell) : 0 ≤ P.m x := by unfold m; split_ifs <;> positivity
theorem m_le (x : Cell) : P.m x ≤ 2 := by
  have h0 := P.w0 x; have h1 := P.w1 x
  unfold m; split_ifs <;> nlinarith
theorem s_nonneg (Z : Finset Cell) : 0 ≤ P.s Z := Finset.sum_nonneg fun x _ => P.w0 x
theorem n_nonneg (Z : Finset Cell) : 0 ≤ P.n Z := Finset.sum_nonneg fun x _ => P.m_nonneg x
theorem s_mono {Z Z' : Finset Cell} (h : Z ⊆ Z') : P.s Z ≤ P.s Z' := Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => P.w0 x
theorem n_mono {Z Z' : Finset Cell} (h : Z ⊆ Z') : P.n Z ≤ P.n Z' := Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => P.m_nonneg x

theorem sq_le (Z : Finset Cell) : P.s Z ^ 2 ≤ Z.card * P.n Z := by
  refine (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _))
  unfold m; split_ifs <;> linarith

theorem swap_swap : P.swap.swap = P := by
  cases P
  simp only [swap, Prod.swap_swap, Finset.image_image, Pic.mk.injEq, true_and]
  ext t; simp

theorem swap_m (x : Cell) : P.swap.m x = P.m x.swap := by
  have : (∃ u, P.swap.loc u = x) ↔ ∃ u, P.loc u = x.swap := by
    refine exists_congr fun u => ?_
    change (P.loc u).swap = x ↔ _
    rw [← Prod.swap_inj, Prod.swap_swap]
  unfold m; rw [if_congr this rfl rfl]; rfl

theorem swap_s (Z : Finset Cell) : P.swap.s (Z.image Prod.swap) = P.s Z := by
  unfold s
  rw [Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
  exact Finset.sum_congr rfl fun x _ => by change P.w x.swap.swap = _; rw [Prod.swap_swap]

theorem swap_n (Z : Finset Cell) : P.swap.n (Z.image Prod.swap) = P.n Z := by
  unfold n
  rw [Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
  exact Finset.sum_congr rfl fun x _ => by rw [swap_m, Prod.swap_swap]

theorem swap_X (Z : Finset Cell) : P.swap.X (Z.image Prod.swap) = P.X Z := by
  unfold X
  have mz : ∀ x : Cell, x.swap ∈ Z.image Prod.swap ↔ x ∈ Z := fun x => ⟨fun h => by
    obtain ⟨y, hy, h⟩ := Finset.mem_image.1 h
    rwa [← Prod.swap_injective h], fun h => Finset.mem_image_of_mem _ h⟩
  change ((P.St.image fun t => (t.1, t.2.1.swap, t.2.2.swap)).filter _).card = _
  rw [Finset.filter_image, Finset.card_image_of_injective]
  · simp only [mz]
  · rintro ⟨e, a, b⟩ ⟨e', a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (Prod.swap_injective h.2.1) (Prod.swap_injective h.2.2))

end Pic

end PlanarLayout
