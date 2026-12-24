import Mathlib

/-! Dyadic squares, and a graded tiling that stops at bad squares. -/

noncomputable section

namespace PlanarLayout

open Classical

/-- the square with number `(i, k)` in the grid with `2 ^ j` rows and columns -/
@[ext] structure Dq where
  j : ℕ
  i : ℕ
  k : ℕ

namespace Dq

variable {l : ℝ}

/-- the side, and the lower left corner -/
def sd (l : ℝ) (Q : Dq) : ℝ := l / 2 ^ Q.j
def X (l : ℝ) (Q : Dq) : ℝ := Q.i * Q.sd l
def Y (l : ℝ) (Q : Dq) : ℝ := Q.k * Q.sd l

/-- the point `p` lies in the square -/
def Mem (l : ℝ) (Q : Dq) (p : ℝ × ℝ) : Prop := (Q.X l ≤ p.1 ∧ p.1 < Q.X l + Q.sd l) ∧ Q.Y l ≤ p.2 ∧ p.2 < Q.Y l + Q.sd l

/-- points of the root -/
def In (l : ℝ) (p : ℝ × ℝ) : Prop := (0 ≤ p.1 ∧ p.1 < l) ∧ 0 ≤ p.2 ∧ p.2 < l

/-- the square of level `j` that contains `p` -/
def at' (l : ℝ) (j : ℕ) (p : ℝ × ℝ) : Dq := ⟨j, ⌊p.1 * 2 ^ j / l⌋₊, ⌊p.2 * 2 ^ j / l⌋₊⟩

theorem sd_pos (hl : 0 < l) (Q : Dq) : 0 < Q.sd l := by unfold sd; positivity

theorem sd_le (hl : 0 < l) (Q : Dq) : Q.sd l ≤ l := by unfold sd; exact div_le_self hl.le (one_le_pow₀ (by norm_num))

theorem floor_iff (hl : 0 < l) {x : ℝ} (hx : 0 ≤ x) {j i : ℕ} : ⌊x * 2 ^ j / l⌋₊ = i ↔ (i : ℝ) * (l / 2 ^ j) ≤ x ∧ x < i * (l / 2 ^ j) + l / 2 ^ j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hl, div_lt_iff₀ hl]
  have e1 : (i : ℝ) * (l / 2 ^ j) = i * l / 2 ^ j := by ring
  have e2 : (i : ℝ) * (l / 2 ^ j) + l / 2 ^ j = (i + 1) * l / 2 ^ j := by ring
  rw [e2, e1, div_le_iff₀ h2, lt_div_iff₀ h2]

theorem mem_iff (hl : 0 < l) {Q : Dq} {p : ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) : Q.Mem l p ↔ at' l Q.j p = Q := by
  unfold Mem at' X Y sd
  rw [← floor_iff hl h1, ← floor_iff hl h2, Dq.ext_iff]
  simp

theorem Mem.nn (hl : 0 < l) {Q : Dq} {p : ℝ × ℝ} (h : Q.Mem l p) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have := Q.sd_pos hl
  constructor
  · exact le_trans (by unfold X; positivity) h.1.1
  · exact le_trans (by unfold Y; positivity) h.2.1

theorem at_mem (hl : 0 < l) {p : ℝ × ℝ} (h : In l p) (j : ℕ) : (at' l j p).Mem l p := (mem_iff hl h.1.1 h.2.1).2 rfl

theorem Mem.at (hl : 0 < l) {Q : Dq} {p : ℝ × ℝ} (h : Q.Mem l p) : at' l Q.j p = Q := (mem_iff hl (h.nn hl).1 (h.nn hl).2).1 h

theorem at_coarse (hl : 0 < l) {j j' : ℕ} (h : j' ≤ j) (p : ℝ × ℝ) : at' l j' p = ⟨j', (at' l j p).i / 2 ^ (j - j'), (at' l j p).k / 2 ^ (j - j')⟩ := by
  have key : ∀ x : ℝ, ⌊x * 2 ^ j' / l⌋₊ = ⌊x * 2 ^ j / l⌋₊ / 2 ^ (j - j') := by
    intro x
    have : ((2 ^ (j - j') : ℕ) : ℝ) = 2 ^ (j - j') := by push_cast; rfl
    rw [← Nat.floor_div_natCast, this]
    congr 1
    have e : (2 : ℝ) ^ j = 2 ^ j' * 2 ^ (j - j') := by rw [← pow_add]; congr 1; omega
    rw [e]; field_simp
  unfold at'; rw [key, key]

/-- points of the same square have the same coarser squares -/
theorem at_anc (hl : 0 < l) {j j' : ℕ} (h : j' ≤ j) {p q : ℝ × ℝ} (hq : at' l j q = at' l j p) : at' l j' q = at' l j' p := by
  rw [at_coarse hl h, at_coarse hl h, hq]

/-- squares inside the root -/
def Ins (Q : Dq) : Prop := Q.i < 2 ^ Q.j ∧ Q.k < 2 ^ Q.j

theorem Mem.ins (hl : 0 < l) {Q : Dq} (hQ : Q.Ins) {p : ℝ × ℝ} (h : Q.Mem l p) : In l p := by
  have := Q.sd_pos hl
  have h2 : (0 : ℝ) < 2 ^ Q.j := by positivity
  have key : ∀ i : ℕ, i < 2 ^ Q.j → i * Q.sd l + Q.sd l ≤ l := by
    intro i hi
    have : (i : ℝ) + 1 ≤ 2 ^ Q.j := by exact_mod_cast hi
    unfold sd
    calc (i : ℝ) * (l / 2 ^ Q.j) + l / 2 ^ Q.j = (i + 1) * (l / 2 ^ Q.j) := by ring
      _ ≤ 2 ^ Q.j * (l / 2 ^ Q.j) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = l := by field_simp
  exact ⟨⟨(h.nn hl).1, lt_of_lt_of_le h.1.2 (key _ hQ.1)⟩, (h.nn hl).2, lt_of_lt_of_le h.2.2 (key _ hQ.2)⟩

theorem at_ins (hl : 0 < l) {p : ℝ × ℝ} (h : In l p) (j : ℕ) : (at' l j p).Ins := by
  have key : ∀ x : ℝ, 0 ≤ x → x < l → ⌊x * 2 ^ j / l⌋₊ < 2 ^ j := by
    intro x h0 h1
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ hl]; push_cast
    rw [mul_comm]; exact mul_lt_mul_of_pos_left h1 (by positivity)
  exact ⟨key _ h.1.1 h.1.2, key _ h.2.1 h.2.2⟩

/-- the centre, and the distance of centres -/
def cx (l : ℝ) (Q : Dq) : ℝ := Q.X l + Q.sd l / 2
def cy (l : ℝ) (Q : Dq) : ℝ := Q.Y l + Q.sd l / 2
def dc (l : ℝ) (Q U : Dq) : ℝ := max |Q.cx l - U.cx l| |Q.cy l - U.cy l|

theorem dc_nonneg (Q U : Dq) : 0 ≤ dc l Q U := (abs_nonneg _).trans (le_max_left _ _)
theorem dc_self (Q : Dq) : dc l Q Q = 0 := by simp [dc]
theorem dc_comm (Q U : Dq) : dc l Q U = dc l U Q := by unfold dc; rw [abs_sub_comm, abs_sub_comm (Q.cy l)]
theorem dc_tri (Q U V : Dq) : dc l Q V ≤ dc l Q U + dc l U V := by
  unfold dc
  refine max_le ?_ ?_
  · exact (abs_sub_le _ (U.cx l) _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le _ (U.cy l) _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- the distance of two points -/
def pd (p q : ℝ × ℝ) : ℝ := max |p.1 - q.1| |p.2 - q.2|

theorem dc_le {Q U : Dq} {p q : ℝ × ℝ} (hp : Q.Mem l p) (hq : U.Mem l q) : dc l Q U ≤ pd p q + Q.sd l / 2 + U.sd l / 2 := by
  have h1 := abs_le.1 (le_max_left |p.1 - q.1| |p.2 - q.2|)
  have h2 := abs_le.1 (le_max_right |p.1 - q.1| |p.2 - q.2|)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hq
  unfold dc cx cy pd
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Dq

open Dq

/-- the data of a tiling: bad squares and the grading -/
structure Til (l g : ℝ) (B : Finset Dq) : Prop where
  hl : 0 < l
  hg : 1 ≤ g
  fin : ∃ J, ∀ p, In l p → at' l J p ∈ B

variable {l g : ℝ} {B : Finset Dq}

/-- a square is split if it is large compared with all bad squares near it -/
def Spl (l g : ℝ) (B : Finset Dq) (Q : Dq) : Prop := ∀ U ∈ B, g * U.sd l < Q.sd l + dc l Q U / 16

theorem Til.stop (T : Til l g B) {p : ℝ × ℝ} (h : In l p) : ∃ j, ¬ Spl l g B (at' l j p) := by
  obtain ⟨J, hJ⟩ := T.fin
  refine ⟨J, fun h' => ?_⟩
  have := h' _ (hJ p h)
  rw [dc_self] at this
  have := (at' l J p).sd_pos T.hl
  nlinarith [T.hg]

/-- the tile that contains `p` -/
def tl (l g : ℝ) (B : Finset Dq) (p : ℝ × ℝ) : Dq := if h : ∃ j, ¬ Spl l g B (at' l j p) then at' l (Nat.find h) p else at' l 0 p

namespace Til

variable (T : Til l g B) {p q : ℝ × ℝ}
include T

theorem tl_mem (h : In l p) : (tl l g B p).Mem l p := by
  unfold tl; rw [dif_pos (T.stop h)]; exact at_mem T.hl h _

theorem tl_ns (h : In l p) : ¬ Spl l g B (tl l g B p) := by
  unfold tl; rw [dif_pos (T.stop h)]; exact Nat.find_spec (T.stop h)

theorem tl_ins (h : In l p) : (tl l g B p).Ins := by
  unfold tl; rw [dif_pos (T.stop h)]; exact at_ins T.hl h _

theorem tl_sp (h : In l p) {j : ℕ} (hj : j < (tl l g B p).j) : Spl l g B (at' l j p) := by
  unfold tl at hj; rw [dif_pos (T.stop h)] at hj
  by_contra hh; exact Nat.find_min (T.stop h) hj hh

theorem tl_at (h : In l p) : at' l (tl l g B p).j p = tl l g B p := (T.tl_mem h).at T.hl

/-- the tile is the first square that is not split -/
theorem tl_eq (h : In l p) {Q : Dq} (h1 : Q.Mem l p) (h2 : ¬ Spl l g B Q) (h3 : ∀ j < Q.j, Spl l g B (at' l j p)) : tl l g B p = Q := by
  have e := h1.at T.hl
  have h4 : (tl l g B p).j = Q.j := by
    rcases lt_trichotomy (tl l g B p).j Q.j with hh | hh | hh
    · have := h3 _ hh; rw [T.tl_at h] at this; exact absurd this (T.tl_ns h)
    · exact hh
    · have := T.tl_sp h hh; rw [e] at this; exact absurd this h2
  rw [← T.tl_at h, h4, e]

/-- all points of a tile have this tile -/
theorem tl_same (h : In l p) (hq : (tl l g B p).Mem l q) : tl l g B q = tl l g B p := by
  have hq' : In l q := hq.ins T.hl (T.tl_ins h)
  refine T.tl_eq hq' hq (T.tl_ns h) fun j hj => ?_
  rw [at_anc T.hl hj.le ((hq.at T.hl).trans (T.tl_at h).symm)]
  exact T.tl_sp h hj

/-- the parent of a tile -/
theorem par (h : In l p) (hj : 0 < (tl l g B p).j) : ∃ Q, Q.Mem l p ∧ Spl l g B Q ∧ Q.sd l = 2 * (tl l g B p).sd l := by
  refine ⟨at' l ((tl l g B p).j - 1) p, at_mem T.hl h _, T.tl_sp h (by omega), ?_⟩
  change l / 2 ^ ((tl l g B p).j - 1) = 2 * (l / 2 ^ (tl l g B p).j)
  have : (2 : ℝ) ^ (tl l g B p).j = 2 * 2 ^ ((tl l g B p).j - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this]; field_simp

/-- a bad square is the reason why a tile is not split -/
theorem why (h : In l p) : ∃ U ∈ B, (tl l g B p).sd l + dc l (tl l g B p) U / 16 ≤ g * U.sd l := by
  have := T.tl_ns h; unfold Spl at this; push_neg at this; exact this

/-- near a tile there are no large bad squares -/
theorem few_bad (h : In l p) (hj : 0 < (tl l g B p).j) {U : Dq} (hU : U ∈ B) (hq : U.Mem l q) (hd : pd p q ≤ 8 * (tl l g B p).sd l) (hs : U.sd l ≤ (tl l g B p).sd l) : g * U.sd l < 3 * (tl l g B p).sd l := by
  obtain ⟨Q, h1, h2, h3⟩ := T.par h hj
  have a := h2 U hU
  have b := dc_le h1 hq
  have := (tl l g B p).sd_pos T.hl
  linarith

/-- tiles near each other have comparable sides -/
theorem comp (h : In l p) (hq : In l q) (hd : pd p q ≤ 4 * (tl l g B p).sd l) : (tl l g B p).sd l ≤ 2 * (tl l g B q).sd l := by
  rcases Nat.eq_zero_or_pos (tl l g B q).j with hj | hj
  · have e : (tl l g B q).sd l = l := by unfold sd; rw [hj]; simp
    rw [e]; linarith [(tl l g B p).sd_le T.hl, T.hl]
  · obtain ⟨Q, h1, h2, h3⟩ := T.par hq hj
    obtain ⟨U, hU, h4⟩ := T.why h
    have a := h2 U hU
    have b := dc_le h1 (T.tl_mem h)
    have b' := dc_tri (l := l) Q (tl l g B p) U
    have p1 := (tl l g B p).sd_pos T.hl
    have p2 := (tl l g B q).sd_pos T.hl
    have hd' : pd q p ≤ 4 * (tl l g B p).sd l := by unfold pd at hd ⊢; rwa [abs_sub_comm, abs_sub_comm q.2]
    -- the ratio is a power of two
    have key : (tl l g B p).sd l < 3 * (tl l g B q).sd l := by linarith
    by_contra hh
    have hh := not_le.1 hh
    unfold sd at key hh
    have e1 : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
    have l0 := T.hl
    rw [mul_div_assoc', div_lt_div_iff₀ (e1 _) (e1 _)] at key hh
    have k1 : (2 : ℝ) ^ (tl l g B q).j < 3 * 2 ^ (tl l g B p).j := by
      by_contra h'; nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') l0.le]
    have k2 : 2 * (2 : ℝ) ^ (tl l g B p).j < 2 ^ (tl l g B q).j := by
      by_contra h'; nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') l0.le]
    rw [← pow_succ'] at k2
    have k3 : (tl l g B p).j + 1 < (tl l g B q).j := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 k2
    have k4 : (2 : ℝ) ^ ((tl l g B p).j + 2) ≤ 2 ^ (tl l g B q).j := pow_le_pow_right₀ (by norm_num) k3
    rw [pow_add] at k4
    linarith [e1 (tl l g B p).j]

/-- the best bad square for a tile; tiles near it are not much larger -/
theorem best (h : In l p) : ∃ U ∈ B, (tl l g B p).sd l + dc l (tl l g B p) U / 16 ≤ g * U.sd l ∧ ∀ q q', In l q → U.Mem l q' → pd q q' ≤ (tl l g B q).sd l → (tl l g B q).sd l ≤ 2 * g * U.sd l := by
  obtain ⟨U0, hU0, -⟩ := T.why h
  obtain ⟨U, hU, hm⟩ := Finset.exists_max_image B (fun U => g * U.sd l - dc l (tl l g B p) U / 16) ⟨U0, hU0⟩
  obtain ⟨U1, hU1, h1⟩ := T.why h
  refine ⟨U, hU, by linarith [hm U1 hU1], fun q q' hq hq' hd => ?_⟩
  obtain ⟨V, hV, h2⟩ := T.why hq
  have a := hm V hV
  have b1 := dc_tri (l := l) (tl l g B p) (tl l g B q) V
  have b2 := dc_tri (l := l) (tl l g B q) U (tl l g B p)
  have b3 := dc_le (T.tl_mem hq) hq'
  rw [dc_comm U, dc_comm (tl l g B q) (tl l g B p)] at b2
  have p1 := (tl l g B q).sd_pos T.hl
  have p2 := U.sd_pos T.hl
  have := T.hg
  nlinarith

end Til

end PlanarLayout
