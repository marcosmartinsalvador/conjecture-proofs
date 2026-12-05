import conjectures.schwartz_eisenstein_isoperimetric.Affine

/-!
# The hexagonal band about a point, by coordinates

About a point `p` and for a radius `r`, the faces between the hex circles of radii `r` and
`r + 1` about `p` (`hnorm (z - p) = r, r + 1`) form a cycle of `6 (2r + 1)` faces. The
first third of it (sectors `0°–60°` and `60°–120°` about `p`) is listed as
`ringFace p r j`, `j = 0, …, 4r + 1`, counterclockwise. `ringEdge p r j` (`1 ≤ j ≤ 4r + 1`) is
the radial edge between `ringFace p r (j - 1)` and `ringFace p r j`; `ringEdge p r 0` is the
radial edge on the ray from `p` in direction `1` (it separates `ringFace p r 0` from the last
face of the previous third). The *ray edges* of the window are `j = 0` (direction `1`, the
edge `(p.1 + r, p.2, 0)`) and `j = 2r + 1` (direction `α`, the edge `(p.1, p.2 + r, 1)`).

Sector 0 (`j ≤ 2r`, `k = j / 2`): faces `(p.1 + r - k, p.2 + k, up)` (`j` even),
`(p.1 + r - k - 1, p.2 + k, down)` (`j` odd); edges `(p.1 + r - k, p.2 + k, 0)` (`j` even),
`(p.1 + r - k, p.2 + k, 1)` (`j` odd).
Sector 1 (`j = 2r + 1 + j'`, `k = j' / 2`): faces `(p.1 - k - 1, p.2 + r, down)` (`j'` even),
`(p.1 - k - 1, p.2 + r, up)` (`j'` odd); edges `(p.1 - k, p.2 + r, 1)` (`j'` even),
`(p.1 - k - 1, p.2 + r, 2)` (`j'` odd).

All statements below were tested by program (`r ≤ 6`, two points `p`).
-/

namespace Schwartz

/-- The rotation by `ω^k` about `p`, as an element `(k, p - ω^k p)`. -/
def rotK (p : Pt) (k : Fin 3) : GE := (k, p - rotPow k p)

/-- The faces of the first third of the band between radii `r` and `r + 1` about `p`. -/
def ringFace (p : Pt) (r j : ℕ) : FIdx :=
  if j ≤ 2 * r then
    (if j % 2 = 0 then (p.1 + r - ((j / 2 : ℕ) : ℤ), p.2 + ((j / 2 : ℕ) : ℤ), false)
     else (p.1 + r - ((j / 2 : ℕ) : ℤ) - 1, p.2 + ((j / 2 : ℕ) : ℤ), true))
  else
    (if (j - (2 * r + 1)) % 2 = 0 then
      (p.1 - (((j - (2 * r + 1)) / 2 : ℕ) : ℤ) - 1, p.2 + r, true)
     else (p.1 - (((j - (2 * r + 1)) / 2 : ℕ) : ℤ) - 1, p.2 + r, false))

/-- The radial edges of the first third of the band between radii `r` and `r + 1` about
`p`. -/
def ringEdge (p : Pt) (r j : ℕ) : EIdx :=
  if j ≤ 2 * r then
    (if j % 2 = 0 then (p.1 + r - ((j / 2 : ℕ) : ℤ), p.2 + ((j / 2 : ℕ) : ℤ), 0)
     else (p.1 + r - ((j / 2 : ℕ) : ℤ), p.2 + ((j / 2 : ℕ) : ℤ), 1))
  else
    (if (j - (2 * r + 1)) % 2 = 0 then
      (p.1 - (((j - (2 * r + 1)) / 2 : ℕ) : ℤ), p.2 + r, 1)
     else (p.1 - (((j - (2 * r + 1)) / 2 : ℕ) : ℤ) - 1, p.2 + r, 2))

theorem rotK_one (p : Pt) : rotK p 1 = rotAt p := rfl

theorem gact_rotK_self (p : Pt) (k : Fin 3) : gact (rotK p k) p = p := by
  simp [gact, rotK]

/-! ### Explicit coordinates of the window -/

theorem ringDef_e0 (p : Pt) (r k : ℕ) (hk : k ≤ r) :
    ringEdge p r (2 * k) = (p.1 + r - k, p.2 + k, 0) ∧
    ringFace p r (2 * k) = (p.1 + r - k, p.2 + k, false) := by
  have h1 : 2 * k ≤ 2 * r := by omega
  have h2 : 2 * k % 2 = 0 := by omega
  have h3 : 2 * k / 2 = k := by omega
  simp only [ringEdge, ringFace, h1, h2, h3, ite_true, ite_false]
  exact ⟨trivial, trivial⟩

theorem ringDef_o0 (p : Pt) (r k : ℕ) (hk : 2 * k + 1 ≤ 2 * r) :
    ringEdge p r (2 * k + 1) = (p.1 + r - k, p.2 + k, 1) ∧
    ringFace p r (2 * k + 1) = (p.1 + r - k - 1, p.2 + k, true) := by
  have h2 : ¬ ((2 * k + 1) % 2 = 0) := by omega
  have h3 : (2 * k + 1) / 2 = k := by omega
  simp only [ringEdge, ringFace, hk, h2, h3, ite_true, ite_false]
  exact ⟨trivial, trivial⟩

theorem ringDef_e1 (p : Pt) (r k : ℕ) (hk : k ≤ r) :
    ringEdge p r (2 * r + 1 + 2 * k) = (p.1 - k, p.2 + r, 1) ∧
    ringFace p r (2 * r + 1 + 2 * k) = (p.1 - k - 1, p.2 + r, true) := by
  have h1 : ¬ (2 * r + 1 + 2 * k ≤ 2 * r) := by omega
  have h2 : (2 * r + 1 + 2 * k - (2 * r + 1)) % 2 = 0 := by omega
  have h3 : (2 * r + 1 + 2 * k - (2 * r + 1)) / 2 = k := by omega
  simp only [ringEdge, ringFace, h1, h2, h3, ite_true, ite_false]
  exact ⟨trivial, trivial⟩

theorem ringDef_o1 (p : Pt) (r k : ℕ) (hk : k < r) :
    ringEdge p r (2 * r + 2 + 2 * k) = (p.1 - k - 1, p.2 + r, 2) ∧
    ringFace p r (2 * r + 2 + 2 * k) = (p.1 - k - 1, p.2 + r, false) := by
  have h1 : ¬ (2 * r + 2 + 2 * k ≤ 2 * r) := by omega
  have h2 : ¬ ((2 * r + 2 + 2 * k - (2 * r + 1)) % 2 = 0) := by omega
  have h3 : (2 * r + 2 + 2 * k - (2 * r + 1)) / 2 = k := by omega
  simp only [ringEdge, ringFace, h1, h2, h3, ite_true, ite_false]
  exact ⟨trivial, trivial⟩

theorem ringDef_cases (r j : ℕ) (hj : j ≤ 4 * r + 1) :
    ∃ k : ℕ, (j = 2 * k ∧ k ≤ r) ∨ (j = 2 * k + 1 ∧ 2 * k + 1 ≤ 2 * r) ∨
      (j = 2 * r + 1 + 2 * k ∧ k ≤ r) ∨ (j = 2 * r + 2 + 2 * k ∧ k < r) := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · by_cases hm : m ≤ r
    · exact ⟨m, Or.inl ⟨rfl, hm⟩⟩
    · exact ⟨m - r - 1, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
  · by_cases hm : 2 * m + 1 ≤ 2 * r
    · exact ⟨m, Or.inr (Or.inl ⟨rfl, hm⟩)⟩
    · exact ⟨m - r, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩

theorem ringDef_edge (p : Pt) (r j : ℕ) (hj : j ≤ 4 * r + 1) :
    ∃ k : ℕ, (j = 2 * k ∧ k ≤ r ∧ ringEdge p r j = (p.1 + r - k, p.2 + k, 0)) ∨
      (j = 2 * k + 1 ∧ 2 * k + 1 ≤ 2 * r ∧ ringEdge p r j = (p.1 + r - k, p.2 + k, 1)) ∨
      (j = 2 * r + 1 + 2 * k ∧ k ≤ r ∧ ringEdge p r j = (p.1 - k, p.2 + r, 1)) ∨
      (j = 2 * r + 2 + 2 * k ∧ k < r ∧ ringEdge p r j = (p.1 - k - 1, p.2 + r, 2)) := by
  obtain ⟨k, ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩ := ringDef_cases r j hj
  · exact ⟨k, Or.inl ⟨rfl, hk, (ringDef_e0 p r k hk).1⟩⟩
  · exact ⟨k, Or.inr (Or.inl ⟨rfl, hk, (ringDef_o0 p r k hk).1⟩)⟩
  · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨rfl, hk, (ringDef_e1 p r k hk).1⟩))⟩
  · exact ⟨k, Or.inr (Or.inr (Or.inr ⟨rfl, hk, (ringDef_o1 p r k hk).1⟩))⟩

/-- The rotations about `p` on edge coordinates. -/
theorem ringDef_gE0 (p : Pt) (x y : ℤ) (d : Fin 3) : gE (rotK p 0) (x, y, d) = (x, y, d) := by
  simp [gE, rotK, rotPow]

theorem ringDef_gE1_0 (p : Pt) (x y : ℤ) :
    gE (rotK p 1) (x, y, 0) = (2 * p.1 + p.2 - x - y - 1, p.2 - p.1 + x, 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotE1] <;> decide

theorem ringDef_gE1_1 (p : Pt) (x y : ℤ) :
    gE (rotK p 1) (x, y, 1) = (2 * p.1 + p.2 - x - y - 1, p.2 - p.1 + x, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotE1] <;> decide

theorem ringDef_gE1_2 (p : Pt) (x y : ℤ) :
    gE (rotK p 1) (x, y, 2) = (2 * p.1 + p.2 - x - y - 1, p.2 - p.1 + x, 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotE1] <;> decide

theorem ringDef_gE2_0 (p : Pt) (x y : ℤ) :
    gE (rotK p 2) (x, y, 0) = (p.1 - p.2 + y, p.1 + 2 * p.2 - x - y - 1, 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotE1] <;> decide

theorem ringDef_gE2_1 (p : Pt) (x y : ℤ) :
    gE (rotK p 2) (x, y, 1) = (p.1 - p.2 + y, p.1 + 2 * p.2 - x - y - 1, 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotE1] <;> decide

theorem ringDef_gE2_2 (p : Pt) (x y : ℤ) :
    gE (rotK p 2) (x, y, 2) = (p.1 - p.2 + y, p.1 + 2 * p.2 - x - y - 1, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotPow, rotE1]; ring
  · simp [gE, rotK, rotE1] <;> decide

theorem ringDef_gF1 (p : Pt) (x y : ℤ) :
    gF (rotAt p) (x, y, false) = (2 * p.1 + p.2 - x - y - 1, p.2 - p.1 + x, false) := by
  ext <;> simp [gF, rotAt, rotPow, rotF1] <;> ring

theorem ringEdge_zero (p : Pt) (r : ℕ) : ringEdge p r 0 = (p.1 + r, p.2, 0) := by
  simp [ringEdge]

theorem ringEdge_ray (p : Pt) (r : ℕ) : ringEdge p r (2 * r + 1) = (p.1, p.2 + r, 1) := by
  have := (ringDef_e1 p r 0 (Nat.zero_le r)).1
  simpa using this

/-- Consecutive faces of the window share the edge `ringEdge p r j`. -/
theorem ring_adj (p : Pt) (r j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 4 * r + 1) :
    (upOf (ringEdge p r j) = ringFace p r (j - 1) ∧ downOf (ringEdge p r j) = ringFace p r j) ∨
    (upOf (ringEdge p r j) = ringFace p r j ∧ downOf (ringEdge p r j) = ringFace p r (j - 1)) := by
  obtain ⟨k, ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩ := ringDef_cases r j h2
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [e1, (ringDef_e0 p r (m + 1) hk).1, (ringDef_e0 p r (m + 1) hk).2,
      (ringDef_o0 p r m (by omega)).2]
    right
    simp [upOf, downOf]
    try omega
  · rw [Nat.add_sub_cancel, (ringDef_o0 p r k hk).1, (ringDef_o0 p r k hk).2,
      (ringDef_e0 p r k (by omega)).2]
    left
    simp [upOf, downOf]
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have e1 : 2 * r + 1 + 2 * 0 - 1 = 2 * r := by omega
      rw [e1, (ringDef_e1 p r 0 hk).1, (ringDef_e1 p r 0 hk).2, (ringDef_e0 p r r le_rfl).2]
      left
      simp [upOf, downOf]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have e1 : 2 * r + 1 + 2 * (m + 1) - 1 = 2 * r + 2 + 2 * m := by omega
      rw [e1, (ringDef_e1 p r (m + 1) hk).1, (ringDef_e1 p r (m + 1) hk).2,
        (ringDef_o1 p r m (by omega)).2]
      left
      simp [upOf, downOf]
      try omega
  · have e1 : 2 * r + 2 + 2 * k - 1 = 2 * r + 1 + 2 * k := by omega
    rw [e1, (ringDef_o1 p r k hk).1, (ringDef_o1 p r k hk).2, (ringDef_e1 p r k (by omega)).2]
    right
    simp [upOf, downOf]

/-- The rotated edge `ρ (ringEdge p r 0)` (`ρ` the rotation by `ω` about `p`, the ray edge
in direction `ω`) separates the last face of the window from `ρ (ringFace p r 0)`. -/
theorem ring_close (p : Pt) (r : ℕ) :
    (upOf (gE (rotAt p) (ringEdge p r 0)) = ringFace p r (4 * r + 1) ∧
      downOf (gE (rotAt p) (ringEdge p r 0)) = gF (rotAt p) (ringFace p r 0)) ∨
    (upOf (gE (rotAt p) (ringEdge p r 0)) = gF (rotAt p) (ringFace p r 0) ∧
      downOf (gE (rotAt p) (ringEdge p r 0)) = ringFace p r (4 * r + 1)) := by
  right
  have e4 : 4 * r + 1 = 2 * r + 1 + 2 * r := by omega
  have f0 : ringFace p r 0 = (p.1 + r, p.2, false) := by simp [ringFace]
  rw [e4, (ringDef_e1 p r r le_rfl).2, f0, ringEdge_zero, ringDef_gF1, ← rotK_one,
    ringDef_gE1_0]
  simp [upOf, downOf]
  try omega

/-- The window edges are radial: one end at hex distance `r`, the other at `r + 1`. -/
theorem ring_hnorm (p : Pt) (r j : ℕ) (hj : j ≤ 4 * r + 1) :
    (hnorm (edgeA (ringEdge p r j) - p) = r ∧ hnorm (edgeB (ringEdge p r j) - p) = r + 1) ∨
    (hnorm (edgeA (ringEdge p r j) - p) = r + 1 ∧ hnorm (edgeB (ringEdge p r j) - p) = r) := by
  left
  obtain ⟨p1, p2⟩ := p
  obtain ⟨k, ⟨-, hk, he⟩ | ⟨-, hk, he⟩ | ⟨-, hk, he⟩ | ⟨-, hk, he⟩⟩ :=
    ringDef_edge (p1, p2) r j hj <;>
  · rw [he]
    simp [edgeA, edgeB, hnorm]
    omega

/-- Among the window edges, exactly the two ray edges lie on lines through `p`. -/
theorem ring_line_iff (p : Pt) (r j : ℕ) (hj : j ≤ 4 * r + 1) :
    reflE (ringEdge p r j) p = p ↔ (j = 0 ∨ j = 2 * r + 1) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨k, ⟨hj', hk, he⟩ | ⟨hj', hk, he⟩ | ⟨hj', hk, he⟩ | ⟨hj', hk, he⟩⟩ :=
    ringDef_edge (p1, p2) r j hj <;>
  · rw [he, hj']
    simp [reflE, rperm_apply, gact, rotPow, conjL, edgeA]
    omega

theorem ringEdge_injective (p : Pt) (r i j : ℕ) (hi : i ≤ 4 * r + 1) (hj : j ≤ 4 * r + 1)
    (h : ringEdge p r i = ringEdge p r j) : i = j := by
  obtain ⟨a, ⟨hi', ha, he⟩ | ⟨hi', ha, he⟩ | ⟨hi', ha, he⟩ | ⟨hi', ha, he⟩⟩ :=
    ringDef_edge p r i hi <;>
  obtain ⟨b, ⟨hj', hb, he'⟩ | ⟨hj', hb, he'⟩ | ⟨hj', hb, he'⟩ | ⟨hj', hb, he'⟩⟩ :=
    ringDef_edge p r j hj <;>
  · rw [he, he'] at h
    simp only [Prod.mk.injEq] at h
    revert h
    simp
    try omega

/-- A non-trivial rotation about `p` moves every window edge out of the window. -/
theorem ring_rot_out (p : Pt) (r i j : ℕ) (hi : i ≤ 4 * r + 1) (hj : j ≤ 4 * r + 1)
    (k : Fin 3) (hk : k ≠ 0) : gE (rotK p k) (ringEdge p r i) ≠ ringEdge p r j := by
  intro h
  rcases group_fin3_cases k with rfl | rfl | rfl
  · exact hk rfl
  all_goals
    obtain ⟨a, ⟨-, ha, he⟩ | ⟨-, ha, he⟩ | ⟨-, ha, he⟩ | ⟨-, ha, he⟩⟩ :=
      ringDef_edge p r i hi <;>
    obtain ⟨b, ⟨-, hb, he'⟩ | ⟨-, hb, he'⟩ | ⟨-, hb, he'⟩ | ⟨-, hb, he'⟩⟩ :=
      ringDef_edge p r j hj <;>
    · rw [he, he'] at h
      simp only [ringDef_gE1_0, ringDef_gE1_1, ringDef_gE1_2, ringDef_gE2_0, ringDef_gE2_1,
        ringDef_gE2_2] at h
      revert h
      simp
      try omega
/-- Every radial edge of the band between radii `s` and `s + 1` about `p` is a window edge
rotated about `p`. -/
theorem ring_radial_mem (p : Pt) (s : ℕ) (e : EIdx)
    (h : (hnorm (edgeA e - p) = s ∧ hnorm (edgeB e - p) = s + 1) ∨
      (hnorm (edgeA e - p) = s + 1 ∧ hnorm (edgeB e - p) = s)) :
    ∃ k : Fin 3, ∃ j, j ≤ 4 * s + 1 ∧ e = gE (rotK p k) (ringEdge p s j) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x, y, d⟩ := e
  rcases group_fin3_cases d with rfl | rfl | rfl
  · -- class 0
    simp [edgeA, edgeB, hnorm] at h
    have key : (0 ≤ (y - p2) ∧ (y - p2) ≤ s ∧ (x - p1) + (y - p2) = s) ∨
        ((x - p1) = -s - 1 ∧ 1 ≤ (y - p2) ∧ (y - p2) ≤ s) ∨
        (-s ≤ (y - p2) ∧ (y - p2) ≤ 0 ∧ (x - p1) = -s - 1 - (y - p2)) ∨
        ((x - p1) = s ∧ -s ≤ (y - p2) ∧ (y - p2) ≤ -1) := by
      rcases le_or_gt 0 (x - p1) with ha | ha <;> rcases le_or_gt 0 (y - p2) with hb | hb
      · left; omega
      · right; right; right; omega
      · rcases le_or_gt 1 (y - p2) with hb1 | hb1
        · right; left; omega
        · right; right; left; omega
      · right; right; left; omega
    rcases key with hc | hc | hc | hc
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (y - p2) := ⟨((y - p2)).toNat, by omega⟩
      refine ⟨0, 2 * m, by omega, ?_⟩
      rw [(ringDef_e0 (p1, p2) s m (by omega)).1, ringDef_gE0]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = s - (y - p2) := ⟨(s - (y - p2)).toNat, by omega⟩
      refine ⟨1, 2 * m + 1, by omega, ?_⟩
      rw [(ringDef_o0 (p1, p2) s m (by omega)).1, ringDef_gE1_1]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -(y - p2) := ⟨(-(y - p2)).toNat, by omega⟩
      refine ⟨1, 2 * s + 1 + 2 * m, by omega, ?_⟩
      rw [(ringDef_e1 (p1, p2) s m (by omega)).1, ringDef_gE1_1]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (y - p2) + s := ⟨((y - p2) + s).toNat, by omega⟩
      refine ⟨2, 2 * s + 2 + 2 * m, by omega, ?_⟩
      rw [(ringDef_o1 (p1, p2) s m (by omega)).1, ringDef_gE2_2]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
  · -- class 1
    simp [edgeA, edgeB, hnorm] at h
    have key : ((x - p1) + (y - p2) = s ∧ 0 ≤ (y - p2) ∧ (y - p2) + 1 ≤ s) ∨
        ((y - p2) = s ∧ -s ≤ (x - p1) ∧ (x - p1) ≤ 0) ∨
        ((x - p1) + (y - p2) = -s - 1 ∧ -s ≤ (x - p1) ∧ (x - p1) ≤ -1) ∨
        ((y - p2) = -s - 1 ∧ 0 ≤ (x - p1) ∧ (x - p1) ≤ s) := by
      rcases le_or_gt 0 (y - p2) with hb | hb
      · rcases le_or_gt 1 (x - p1) with ha | ha
        · left; omega
        · right; left; omega
      · rcases le_or_gt 0 (x - p1) with ha | ha
        · right; right; right; omega
        · right; right; left; omega
    rcases key with hc | hc | hc | hc
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (y - p2) := ⟨((y - p2)).toNat, by omega⟩
      refine ⟨0, 2 * m + 1, by omega, ?_⟩
      rw [(ringDef_o0 (p1, p2) s m (by omega)).1, ringDef_gE0]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -(x - p1) := ⟨(-(x - p1)).toNat, by omega⟩
      refine ⟨0, 2 * s + 1 + 2 * m, by omega, ?_⟩
      rw [(ringDef_e1 (p1, p2) s m (by omega)).1, ringDef_gE0]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (x - p1) + s := ⟨((x - p1) + s).toNat, by omega⟩
      refine ⟨1, 2 * s + 2 + 2 * m, by omega, ?_⟩
      rw [(ringDef_o1 (p1, p2) s m (by omega)).1, ringDef_gE1_2]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (x - p1) := ⟨((x - p1)).toNat, by omega⟩
      refine ⟨2, 2 * m, by omega, ?_⟩
      rw [(ringDef_e0 (p1, p2) s m (by omega)).1, ringDef_gE2_0]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
  · -- class 2
    simp [edgeA, edgeB, hnorm] at h
    have key : ((y - p2) = s ∧ -s ≤ (x - p1) ∧ (x - p1) ≤ -1) ∨
        ((x - p1) = -s - 1 ∧ 0 ≤ (y - p2) ∧ (y - p2) ≤ s) ∨
        ((y - p2) = -s - 1 ∧ 0 ≤ (x - p1) ∧ (x - p1) + 1 ≤ s) ∨
        ((x - p1) = s ∧ -s - 1 ≤ (y - p2) ∧ (y - p2) ≤ -1) := by
      rcases le_or_gt 0 (y - p2) with hb | hb
      · rcases le_or_gt 0 ((x - p1) + (y - p2)) with ha | ha
        · left; omega
        · right; left; omega
      · rcases le_or_gt (-1) ((x - p1) + (y - p2)) with ha | ha
        · right; right; right; omega
        · right; right; left; omega
    rcases key with hc | hc | hc | hc
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -(x - p1) - 1 := ⟨(-(x - p1) - 1).toNat, by omega⟩
      refine ⟨0, 2 * s + 2 + 2 * m, by omega, ?_⟩
      rw [(ringDef_o1 (p1, p2) s m (by omega)).1, ringDef_gE0]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = s - (y - p2) := ⟨(s - (y - p2)).toNat, by omega⟩
      refine ⟨1, 2 * m, by omega, ?_⟩
      rw [(ringDef_e0 (p1, p2) s m (by omega)).1, ringDef_gE1_0]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (x - p1) := ⟨((x - p1)).toNat, by omega⟩
      refine ⟨2, 2 * m + 1, by omega, ?_⟩
      rw [(ringDef_o0 (p1, p2) s m (by omega)).1, ringDef_gE2_1]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (y - p2) + s + 1 := ⟨((y - p2) + s + 1).toNat, by omega⟩
      refine ⟨2, 2 * s + 1 + 2 * m, by omega, ?_⟩
      rw [(ringDef_e1 (p1, p2) s m (by omega)).1, ringDef_gE2_1]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> omega

end Schwartz
