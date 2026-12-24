import conjectures.planar_layout_area.Rou
import conjectures.planar_layout_area.Fine

/-! A rectangle with a graded tiling: sizes of sets of cells near a tile. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- the place of a column (or row) in the chip -/
def ps (l : ℝ) (x0 x1 a : ℤ) : ℝ := (a - x0) * (l / (x1 - x0))

/-- the place of a cell in the chip -/
def pos (R : Rct) (l : ℝ) (x : Cell) : ℝ × ℝ := (ps l R.x0 R.x1 x.1, ps l R.y0 R.y1 x.2)

theorem ps_in {l : ℝ} (hl : 0 < l) {x0 x1 a : ℤ} (h : x0 < x1) : (x0 ≤ a ∧ a < x1) ↔ 0 ≤ ps l x0 x1 a ∧ ps l x0 x1 a < l := by
  have h0 : (0 : ℝ) < x1 - x0 := by have : (x0 : ℝ) < x1 := by exact_mod_cast h
                                    linarith
  have e : ps l x0 x1 a = (a - x0) * l / (x1 - x0) := by unfold ps; ring
  rw [e, le_div_iff₀ h0, div_lt_iff₀ h0, zero_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (x0 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) < x1 := by exact_mod_cast h2
    exact ⟨mul_nonneg (by linarith) hl.le, by rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith) hl⟩
  · rintro ⟨h1, h2⟩
    constructor
    · have : (0 : ℝ) ≤ a - x0 := by by_contra hh; nlinarith [not_le.1 hh]
      have : (x0 : ℝ) ≤ a := by linarith
      exact_mod_cast this
    · have : (a : ℝ) - x0 < x1 - x0 := by rw [mul_comm] at h2; exact lt_of_mul_lt_mul_left h2 hl.le
      have : (a : ℝ) < x1 := by linarith
      exact_mod_cast this

theorem ps_lt {l : ℝ} (hl : 0 < l) {x0 x1 a b : ℤ} (h : x0 < x1) : ps l x0 x1 a < ps l x0 x1 b ↔ a < b := by
  have h0 : (0 : ℝ) < l / (x1 - x0) := by have : (x0 : ℝ) < x1 := by exact_mod_cast h
                                          exact div_pos hl (by linarith)
  unfold ps
  rw [mul_lt_mul_iff_left₀ h0]
  constructor
  · intro h; have : (a : ℝ) < b := by linarith
    exact_mod_cast this
  · intro h; have : (a : ℝ) < b := by exact_mod_cast h
    linarith

theorem ps_le {l : ℝ} (hl : 0 < l) {x0 x1 a b : ℤ} (h : x0 < x1) : ps l x0 x1 a ≤ ps l x0 x1 b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, ps_lt hl h]

theorem pos_in {R : Rct} {l : ℝ} (hl : 0 < l) (hR : R.Ok) {x : Cell} : x ∈ R.cells ↔ In l (pos R l x) := by
  rw [Rct.mem_cells, ps_in hl hR.hx, ps_in hl hR.hy]; rfl

/-- the cells of a square -/
def nc (R : Rct) (l : ℝ) (U : Dq) : Finset Cell := R.cells.filter fun x => U.Mem l (pos R l x)

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ}

/-- the steps at `x` that leave `R` -/
def xb (P : Pic G C0) (R : Rct) (x : Cell) : ℕ := (P.St.filter fun t => t.2.1 = x ∧ t.2.2 ∉ R.cells).card

/-- **A stage**: the rectangle `R` with the tiling given by the bad squares `B`; all other squares that are not too small are even. -/
structure Stg (P : Pic G C0) (R : Rct) (l g δ lam κc ρ : ℝ) (m : ℕ) (B : Finset Dq) : Prop where
  ok : R.Ok
  T : Til l g B
  hm : 14 ≤ m
  hg : g = 3 * 2 ^ m
  hlam : 0 < lam
  ll : l ^ 2 = lam ^ 2 * P.n R.cells
  spl : Spl l g B ⟨0, 0, 0⟩
  evn : ∀ U : Dq, U.Ins → (U ∉ B ∧ ∃ W : Tl l g B, U.j ≤ W.1.j + m) → |lam ^ 2 * P.n (nc R l U) - U.sd l ^ 2| ≤ δ * U.sd l ^ 2
  evs : ∀ U : Dq, U.Ins → (U ∉ B ∧ ∃ W : Tl l g B, U.j ≤ W.1.j + m) → P.s (nc R l U) ≤ 2 * P.s R.cells * (U.sd l / l) ^ 2
  evc : ∀ U : Dq, U.Ins → (U ∉ B ∧ ∃ W : Tl l g B, U.j ≤ W.1.j + m) → ((∑ x ∈ nc R l U, xb P R x : ℕ) : ℝ) ≤ κc * U.sd l
  hρ : 8 * 2 ^ m ≤ ρ
  res : ∀ W : Tl l g B, ρ * l ≤ W.1.sd l * R.wd ∧ ρ * l ≤ W.1.sd l * R.ht

/-- squares of level `W.j + e` in a window around `W` -/
def wins (W : Dq) (e r : ℕ) : Finset Dq := (((Finset.Ico (W.i * 2 ^ e - r) (W.i * 2 ^ e + 2 ^ e + r)) ×ˢ (Finset.Ico (W.k * 2 ^ e - r) (W.k * 2 ^ e + 2 ^ e + r))).image fun a => (⟨W.j + e, a.1, a.2⟩ : Dq)).filter Dq.Ins

theorem wins_card (W : Dq) (e r : ℕ) : (wins W e r).card ≤ (2 ^ e + 2 * r) ^ 2 := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico, pow_two]
  generalize 2 ^ e = t
  exact Nat.mul_le_mul (by omega) (by omega)

theorem sd_add {l : ℝ} (W : Dq) (e a b : ℕ) : (⟨W.j + e, a, b⟩ : Dq).sd l = W.sd l / 2 ^ e := by unfold sd; rw [pow_add]; field_simp

theorem wins_mem {l : ℝ} (hl : 0 < l) {W : Dq} {e r : ℕ} {p : ℝ × ℝ} (h : In l p) (h1 : W.X l - r * (W.sd l / 2 ^ e) ≤ p.1 ∧ p.1 < W.X l + W.sd l + r * (W.sd l / 2 ^ e))
    (h2 : W.Y l - r * (W.sd l / 2 ^ e) ≤ p.2 ∧ p.2 < W.Y l + W.sd l + r * (W.sd l / 2 ^ e)) : at' l (W.j + e) p ∈ wins W e r := by
  have w0 := W.sd_pos hl
  obtain ⟨s, hs⟩ : ∃ s, s = W.sd l / 2 ^ e := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have es : W.sd l = 2 ^ e * s := by rw [hs]; field_simp
  have ej : l / 2 ^ (W.j + e) = s := by rw [hs]; unfold sd; rw [pow_add]; field_simp
  have key : ∀ (i : ℕ) (x : ℝ), 0 ≤ x → i * W.sd l - r * s ≤ x → x < i * W.sd l + W.sd l + r * s → ⌊x * 2 ^ (W.j + e) / l⌋₊ ∈ Finset.Ico (i * 2 ^ e - r) (i * 2 ^ e + 2 ^ e + r) := by
    intro i x x0 a1 a2
    obtain ⟨b1, b2⟩ := (floor_iff hl x0 (j := W.j + e) (i := ⌊x * 2 ^ (W.j + e) / l⌋₊)).1 rfl
    rw [ej] at b1 b2
    rw [es] at a1 a2
    set f := ⌊x * 2 ^ (W.j + e) / l⌋₊
    rw [Finset.mem_Ico]
    constructor
    · have : ((i * 2 ^ e : ℕ) : ℝ) < ((f + 1 + r : ℕ) : ℝ) := by
        push_cast
        have : ((i : ℝ) * 2 ^ e - r) * s < (f + 1) * s := by linarith
        have := lt_of_mul_lt_mul_right this s0.le
        linarith
      have : i * 2 ^ e < f + 1 + r := by exact_mod_cast this
      omega
    · have : (f : ℝ) * s < (i * 2 ^ e + 2 ^ e + r) * s := by linarith
      have := lt_of_mul_lt_mul_right this s0.le
      exact_mod_cast this
  unfold wins
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨key W.i p.1 h.1.1 ?_ ?_, key W.k p.2 h.2.1 ?_ ?_⟩, rfl⟩, at_ins hl h _⟩ <;> rw [hs]
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2

theorem corner_mem {l : ℝ} (hl : 0 < l) (Q : Dq) : Q.Mem l (Q.X l, Q.Y l) := by
  have s0 := Q.sd_pos hl
  exact ⟨⟨le_rfl, by simpa using s0⟩, le_rfl, by simpa using s0⟩

namespace Stg

variable {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq} (S : Stg P R l g δ lam κc ρ m B)
include S

theorem l0 : 0 < l := S.T.hl

/-- the root is not a tile -/
theorem tj (W : Tl l g B) : 0 < W.1.j := by
  obtain ⟨W, p, hp, rfl⟩ := W
  by_contra hh
  have h0 : (tl l g B p).j = 0 := by simp only at hh; omega
  have h1 := S.T.tl_ins hp
  have h2 := S.T.tl_ns hp
  unfold Ins at h1; rw [h0] at h1
  have : tl l g B p = ⟨0, 0, 0⟩ := Dq.ext h0 (by show (tl l g B p).i = 0; omega) (by show (tl l g B p).k = 0; omega)
  rw [this] at h2; exact h2 S.spl

/-- squares near a tile are even -/
theorem wins_nb (W : Tl l g B) {e r : ℕ} (he : e ≤ m) (hr : r ≤ 5 * 2 ^ e) {U : Dq} (hU : U ∈ wins W.1 e r) : U.Ins ∧ (U ∉ B ∧ ∃ W : Tl l g B, U.j ≤ W.1.j + m) ∧ U.sd l = W.1.sd l / 2 ^ e := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hU
  obtain ⟨⟨a, b⟩, h3, rfl⟩ := Finset.mem_image.1 h1
  have hs := sd_add (l := l) W.1 e a b
  refine ⟨h2, ⟨fun hB => ?_, W, Nat.add_le_add_left he _⟩, hs⟩
  have hl := S.l0
  have w0 := W.1.sd_pos hl
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  obtain ⟨hw1, hw2⟩ := W.mem S.T (corner_mem hl W.1)
  obtain ⟨s, hs'⟩ : ∃ s, s = W.1.sd l / 2 ^ e := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs']; positivity
  have es : W.1.sd l = 2 ^ e * s := by rw [hs']; field_simp
  have hr' : (r : ℝ) ≤ 5 * 2 ^ e := by exact_mod_cast hr
  have key : ∀ i a : ℕ, a ∈ Finset.Ico (i * 2 ^ e - r) (i * 2 ^ e + 2 ^ e + r) → |(i : ℝ) * W.1.sd l - a * s| ≤ 8 * W.1.sd l := by
    intro i a ha
    rw [Finset.mem_Ico] at ha
    have a1 : (i : ℝ) * 2 ^ e ≤ a + r := by have : i * 2 ^ e ≤ a + r := by omega
                                            exact_mod_cast this
    have a2 : (a : ℝ) ≤ i * 2 ^ e + 2 ^ e + r := by have : a ≤ i * 2 ^ e + 2 ^ e + r := by omega
                                                    exact_mod_cast this
    rw [es, abs_le]
    constructor <;> nlinarith
  have hfb := S.T.few_bad (p := (W.1.X l, W.1.Y l)) hw1 (by rw [hw2]; exact S.tj W) hB (corner_mem hl _) (by
    rw [hw2]
    obtain ⟨k1, k2⟩ := Finset.mem_product.1 h3
    refine max_le ?_ ?_ <;> unfold X Y <;> simp only <;> rw [hs, ← hs']
    · exact key _ _ k1
    · exact key _ _ k2) (by rw [hw2, hs]; exact div_le_self w0.le (one_le_pow₀ (by norm_num)))
  have hG := S.hg
  rw [hw2, hs] at hfb
  replace hfb : 3 * 2 ^ m * (W.1.sd l / 2 ^ e) < 3 * W.1.sd l := by rw [← hG]; exact hfb
  have : (2 : ℝ) ^ e ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) he
  have h5 : W.1.sd l ≤ 2 ^ m * (W.1.sd l / 2 ^ e) := by rw [mul_div_assoc', le_div_iff₀ e0]; nlinarith
  linarith

omit S in
/-- sums over a set of cells that is covered by squares of one level -/
theorem sum_cover {f : Cell → ℝ} (hf : ∀ x, 0 ≤ f x) {Z : Finset Cell} {n : ℕ} {F : Finset Dq} (hZ : ∀ x ∈ Z, x ∈ R.cells ∧ at' l n (pos R l x) ∈ F) (hl : 0 < l) (hR : R.Ok) {b : ℝ} (hb : ∀ U ∈ F, ∑ x ∈ nc R l U, f x ≤ b) (hb0 : 0 ≤ b) {k : ℝ} (hk : (F.card : ℝ) ≤ k) :
    ∑ x ∈ Z, f x ≤ k * b := by
  have h1 : ∑ x ∈ Z, f x ≤ ∑ U ∈ F, ∑ x ∈ nc R l U, f x := by
    calc ∑ x ∈ Z, f x = ∑ U ∈ F, ∑ x ∈ Z.filter (fun x => at' l n (pos R l x) = U), f x := (Finset.sum_fiberwise_of_maps_to (fun x hx => (hZ x hx).2) f).symm
      _ ≤ _ := by
        refine Finset.sum_le_sum fun U _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hf x
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨(hZ x h1).1, ?_⟩
        rw [← h2]; exact at_mem hl ((pos_in hl hR).1 (hZ x h1).1) n
  refine h1.trans ((Finset.sum_le_card_nsmul F _ b hb).trans ?_)
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hk hb0

/-- a cell in a window -/
def _root_.PlanarLayout.InW (R : Rct) (l : ℝ) (W : Dq) (d : ℝ) (x : Cell) : Prop :=
  x ∈ R.cells ∧ (W.X l - d ≤ (pos R l x).1 ∧ (pos R l x).1 < W.X l + W.sd l + d) ∧ W.Y l - d ≤ (pos R l x).2 ∧ (pos R l x).2 < W.Y l + W.sd l + d

theorem win_card (W : Dq) (e r : ℕ) : ((wins W e r).card : ℝ) ≤ (2 ^ e + 2 * r) ^ 2 := by exact_mod_cast wins_card W e r

/-- the sum of the weights near a tile -/
theorem s_win (W : Tl l g B) {Z : Finset Cell} (hZ : ∀ x ∈ Z, InW R l W.1 (5 * W.1.sd l) x) : P.s Z ≤ 242 * P.s R.cells * (W.1.sd l / l) ^ 2 := by
  have h0 := P.s_nonneg R.cells
  have := sum_cover (R := R) (l := l) (f := P.w) P.w0 (n := W.1.j + 0) (F := wins W.1 0 5) (b := 2 * P.s R.cells * (W.1.sd l / l) ^ 2) (Z := Z) (fun x hx => ?_) S.l0 S.ok (fun U hU => ?_) (by positivity) (S.win_card _ _ _)
  · refine this.trans (le_of_eq ?_); push_cast; ring
  · obtain ⟨a, b, c⟩ := hZ x hx
    refine ⟨a, wins_mem S.l0 ((pos_in S.l0 S.ok).1 a) ?_ ?_⟩ <;> push_cast <;> rw [pow_zero, div_one]
    · exact b
    · exact c
  · obtain ⟨a, b, c⟩ := S.wins_nb W (Nat.zero_le _) (by norm_num) hU
    rw [pow_zero, div_one] at c
    have := S.evs U a b
    rwa [c] at this

/-- the steps that leave `R` near a tile -/
theorem c_win (W : Tl l g B) (hκ : 0 ≤ κc) {Z : Finset Cell} (hZ : ∀ x ∈ Z, InW R l W.1 (W.1.sd l) x) : ((∑ x ∈ Z, xb P R x : ℕ) : ℝ) ≤ 9 * κc * W.1.sd l := by
  have w0 := W.1.sd_pos S.l0
  push_cast
  have := sum_cover (R := R) (l := l) (f := fun x => (xb P R x : ℝ)) (fun x => Nat.cast_nonneg _) (n := W.1.j + 0) (F := wins W.1 0 1) (b := κc * W.1.sd l) (Z := Z) (fun x hx => ?_) S.l0 S.ok (fun U hU => ?_) (by positivity) (S.win_card _ _ _)
  · refine this.trans (le_of_eq ?_); push_cast; ring
  · obtain ⟨a, b, c⟩ := hZ x hx
    refine ⟨a, wins_mem S.l0 ((pos_in S.l0 S.ok).1 a) ?_ ?_⟩ <;> push_cast <;> rw [pow_zero, div_one, one_mul]
    · exact b
    · exact c
  · obtain ⟨a, b, c⟩ := S.wins_nb W (Nat.zero_le _) (by norm_num) hU
    rw [pow_zero, div_one] at c
    have := S.evc U a b
    rw [c] at this; push_cast at this; exact this

/-- the size of a set around a tile -/
theorem n_up (W : Tl l g B) (hδ : 0 ≤ δ) {r : ℕ} (hr : r ≤ 2 ^ m) {Z : Finset Cell} (hZ : ∀ x ∈ Z, InW R l W.1 (r * (W.1.sd l / 2 ^ m)) x) : lam ^ 2 * P.n Z ≤ (1 + 2 * r / 2 ^ m) ^ 2 * (1 + δ) * W.1.sd l ^ 2 := by
  have h2 : (0 : ℝ) < lam ^ 2 := by have := S.hlam; positivity
  have w0 := W.1.sd_pos S.l0
  have := sum_cover (R := R) (l := l) (f := P.m) P.m_nonneg (n := W.1.j + m) (F := wins W.1 m r) (b := (1 + δ) * (W.1.sd l / 2 ^ m) ^ 2 / lam ^ 2) (Z := Z) (fun x hx => ?_) S.l0 S.ok (fun U hU => ?_) (by positivity) (S.win_card _ _ _)
  · have h3 : lam ^ 2 * P.n Z ≤ lam ^ 2 * ((2 ^ m + 2 * r) ^ 2 * ((1 + δ) * (W.1.sd l / 2 ^ m) ^ 2 / lam ^ 2)) := mul_le_mul_of_nonneg_left this h2.le
    refine h3.trans (le_of_eq ?_)
    have := S.hlam.ne'
    field_simp
  · obtain ⟨a, b, c⟩ := hZ x hx
    exact ⟨a, wins_mem S.l0 ((pos_in S.l0 S.ok).1 a) b c⟩
  · obtain ⟨a, b, c⟩ := S.wins_nb W le_rfl (by omega) hU
    have := (abs_le.1 (S.evn U a b)).2
    rw [c] at this
    rw [le_div_iff₀ h2]
    unfold Pic.n at this
    linarith

/-- the squares in the middle of a tile -/
def _root_.PlanarLayout.core (W : Dq) (e r : ℕ) : Finset Dq := ((Finset.Ico (W.i * 2 ^ e + r) (W.i * 2 ^ e + 2 ^ e - r)) ×ˢ (Finset.Ico (W.k * 2 ^ e + r) (W.k * 2 ^ e + 2 ^ e - r))).image fun a => (⟨W.j + e, a.1, a.2⟩ : Dq)

theorem n_lo (W : Tl l g B) (hδ1 : δ ≤ 1) {r : ℕ} (hr : 2 * r ≤ 2 ^ m) {Z : Finset Cell} (hZ : ∀ x, InW R l W.1 (-(r * (W.1.sd l / 2 ^ m))) x → x ∈ Z) : (1 - 2 * r / 2 ^ m) ^ 2 * (1 - δ) * W.1.sd l ^ 2 ≤ lam ^ 2 * P.n Z := by
  have h2 : (0 : ℝ) < lam ^ 2 := by have := S.hlam; positivity
  have hl := S.l0
  have w0 := W.1.sd_pos hl
  have e0 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = W.1.sd l / 2 ^ m := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have es : W.1.sd l = 2 ^ m * s := by rw [hs]; field_simp
  have hcard : (core W.1 m r).card = (2 ^ m - 2 * r) ^ 2 := by
    unfold core
    rw [Finset.card_image_of_injective _ (fun a b h => by simp only [Dq.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2), Finset.card_product, Nat.card_Ico, Nat.card_Ico, pow_two]
    congr 1 <;> omega
  have hcore : ∀ U ∈ core W.1 m r, U ∈ wins W.1 m 0 ∧ ∀ x ∈ nc R l U, InW R l W.1 (-(r * s)) x := by
    intro U hU
    obtain ⟨⟨a, b⟩, h3, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨k1, k2⟩ := Finset.mem_product.1 h3
    rw [Finset.mem_Ico] at k1 k2
    simp only at k1 k2
    have hin := W.ins S.T
    have hsd := sd_add (l := l) W.1 m a b
    rw [← hs] at hsd
    have ins : ∀ i a : ℕ, i < 2 ^ W.1.j → a < i * 2 ^ m + 2 ^ m → a < 2 ^ (W.1.j + m) := by
      intro i a h1 h2
      refine lt_of_lt_of_le h2 ?_
      rw [pow_add]
      calc i * 2 ^ m + 2 ^ m = (i + 1) * 2 ^ m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_Ico.2 ?_, Finset.mem_Ico.2 ?_⟩, rfl⟩, ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · exact ⟨ins W.1.i a hin.1 (by omega), ins W.1.k b hin.2 (by omega)⟩
    · intro x hx
      obtain ⟨h4, ⟨h5, h6⟩, h7, h8⟩ := Finset.mem_filter.1 hx
      unfold X at h5 h6
      unfold Y at h7 h8
      simp only at h5 h6 h7 h8
      rw [hsd] at h5 h6 h7 h8
      have key : ∀ (i a : ℕ) (y : ℝ), i * 2 ^ m + r ≤ a → a < i * 2 ^ m + 2 ^ m - r → a * s ≤ y → y < a * s + s → i * W.1.sd l - -(r * s) ≤ y ∧ y < i * W.1.sd l + W.1.sd l + -(r * s) := by
        intro i a y a1 a2 a3 a4
        have b1 : (i : ℝ) * 2 ^ m + r ≤ a := by exact_mod_cast a1
        have b2 : (a : ℝ) + 1 + r ≤ i * 2 ^ m + 2 ^ m := by
          have : a + 1 + r ≤ i * 2 ^ m + 2 ^ m := by omega
          exact_mod_cast this
        rw [es]; constructor <;> nlinarith
      exact ⟨h4, key _ _ _ k1.1 k1.2 h5 h6, key _ _ _ k2.1 k2.2 h7 h8⟩
  have hsum : ∑ U ∈ core W.1 m r, P.n (nc R l U) ≤ P.n Z := by
    unfold Pic.n
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => P.m_nonneg x
      intro x hx
      obtain ⟨U, hU, hx⟩ := Finset.mem_biUnion.1 hx
      exact hZ x (by rw [← hs]; exact (hcore U hU).2 x hx)
    · intro U hU U' hU' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      apply hne
      have a1 := (Finset.mem_filter.1 hx).2.at hl
      have a2 := (Finset.mem_filter.1 hx').2.at hl
      obtain ⟨_, _, e1⟩ := Finset.mem_image.1 hU
      obtain ⟨_, _, e2⟩ := Finset.mem_image.1 hU'
      rw [← a1, ← a2, ← e1, ← e2]
  have hlow : (core W.1 m r).card • ((1 - δ) * s ^ 2 / lam ^ 2) ≤ ∑ U ∈ core W.1 m r, P.n (nc R l U) := by
    refine Finset.card_nsmul_le_sum _ _ _ fun U hU => ?_
    obtain ⟨a, b, c⟩ := S.wins_nb W le_rfl (by omega) (hcore U hU).1
    have := (abs_le.1 (S.evn U a b)).1
    rw [c, ← hs] at this
    rw [div_le_iff₀ h2]
    linarith
  rw [hcard, nsmul_eq_mul] at hlow
  have c1 : (((2 ^ m - 2 * r) ^ 2 : ℕ) : ℝ) = (2 ^ m - 2 * r) ^ 2 := by push_cast [Nat.cast_sub hr]; ring
  rw [c1] at hlow
  have h3 : lam ^ 2 * ((2 ^ m - 2 * r) ^ 2 * ((1 - δ) * s ^ 2 / lam ^ 2)) ≤ lam ^ 2 * P.n Z := mul_le_mul_of_nonneg_left (hlow.trans hsum) h2.le
  refine le_trans (le_of_eq ?_) h3
  rw [es]
  have := S.hlam.ne'
  field_simp

end Stg

end PlanarLayout
