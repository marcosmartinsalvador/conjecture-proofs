import conjectures.outerthickness_complete_graphs.Core

/-!
# Positions in the base graphs

For `m ≥ 1`, the vertex `i + r (mod 4m)` (`0 ≤ r < 4m`) of the graph `G_i` sits at position
`pr m r` of its circular order; `rr m i x` is `(x - i) mod 4m`.
-/

namespace OT

def tt (m j : ℕ) : ℕ := if 2 * j < m then 2 * j else 2 * m - 2 * j - 1

def pr (m r : ℕ) : ℕ :=
  if r < m then (if r = 0 then 0 else 4 * m - tt m r)
  else if r < 2 * m then m - tt m (r - m)
  else if r < 3 * m then 2 * m - tt m (r - 2 * m)
  else 3 * m - tt m (r - 3 * m)

def rr (m i x : ℕ) : ℕ := if i ≤ x then x - i else x + 4 * m - i

theorem pr_lt {m r : ℕ} (hm : 1 ≤ m) (hr : r < 4 * m) : pr m r < 4 * m := by
  unfold pr tt; split_ifs <;> omega

theorem pr_inj {m r s : ℕ} (hm : 1 ≤ m) (hr : r < 4 * m) (hs : s < 4 * m)
    (h : pr m r = pr m s) : r = s := by
  unfold pr tt at h; split_ifs at h <;> omega

theorem rr_lt {m i x : ℕ} (hi : i < m) (hx : x < 4 * m) : rr m i x < 4 * m := by
  unfold rr; split_ifs <;> omega

theorem rr_inj {m i x y : ℕ} (hi : i < m) (hx : x < 4 * m) (hy : y < 4 * m)
    (h : rr m i x = rr m i y) : x = y := by
  unfold rr at h; split_ifs at h <;> omega

/-- Edges of the base graphs (both diagonals allowed), on positions. -/
def BaseAll (m a b : ℕ) : Prop :=
  a < b ∧ b < 4 * m ∧ (ND m a b ∨ (a = 0 ∧ b = 2 * m) ∨ (a = m ∧ b = 3 * m))

/-- Edges of `G_0` (both diagonals), in the coordinates `r` (vertex `r` of `Z_{4m}`). -/
def FanR (m r s : ℕ) : Prop :=
  (r = 0 ∨ r = m ∨ r = 2 * m ∨ r = 3 * m) ∧
    ((r + m ≤ s ∧ s < r + 2 * m) ∨ (r + m ≤ s + 4 * m ∧ s + 4 * m < r + 2 * m))

def ZigR (m r s : ℕ) : Prop :=
  r < s ∧ ((s < m ∧ (r + s + 1 = m ∨ r + s = m)) ∨
    (m ≤ r ∧ s < 2 * m ∧ (r + s + 1 = 3 * m ∨ r + s = 3 * m)) ∨
    (2 * m ≤ r ∧ s < 3 * m ∧ (r + s + 1 = 5 * m ∨ r + s = 5 * m)) ∨
    (3 * m ≤ r ∧ s < 4 * m ∧ (r + s + 1 = 7 * m ∨ r + s = 7 * m)))

def DiaR (m r s : ℕ) : Prop := (r = 0 ∨ r = m) ∧ s = r + 2 * m

theorem pr0 {m j : ℕ} (hj : j < m) : pr m j = if j = 0 then 0 else 4 * m - tt m j := by
  unfold pr; rw [if_pos hj]

theorem pr1 {m j : ℕ} (hj : j < m) : pr m (m + j) = m - tt m j := by
  unfold pr; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega

theorem pr2 {m j : ℕ} (hj : j < m) : pr m (2 * m + j) = 2 * m - tt m j := by
  unfold pr; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 2; omega

theorem pr3 {m j : ℕ} (hj : j < m) : pr m (3 * m + j) = 3 * m - tt m j := by
  unfold pr; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 2; omega

theorem tt_lo {m j : ℕ} (h : 2 * j < m) : tt m j = 2 * j := by unfold tt; rw [if_pos h]

theorem tt_hi {m j : ℕ} (h : m ≤ 2 * j) : tt m j = 2 * m - 2 * j - 1 := by
  unfold tt; rw [if_neg (by omega)]

theorem tt_bd {m j : ℕ} (hj : j < m) : tt m j < m ∧ (j = 0 → tt m j = 0) ∧ (1 ≤ j → 1 ≤ tt m j) := by
  unfold tt; split_ifs <;> omega

theorem fanR_pos {m r s : ℕ} (hm : 1 ≤ m) (hr : r < 4 * m) (hs : s < 4 * m)
    (h : FanR m r s) : BaseAll m (pr m r) (pr m s) ∨ BaseAll m (pr m s) (pr m r) := by
  obtain ⟨h1, h2⟩ := h
  rcases h1 with h1 | h1 | h1 | h1 <;> subst r
  · obtain ⟨j, rfl, hj⟩ : ∃ j, s = m + j ∧ j < m := ⟨s - m, by omega, by omega⟩
    have := tt_bd hj
    rw [pr1 hj, pr0 (by omega : 0 < m), if_pos rfl]
    left; unfold BaseAll ND; omega
  · obtain ⟨j, rfl, hj⟩ : ∃ j, s = 2 * m + j ∧ j < m := ⟨s - 2 * m, by omega, by omega⟩
    have := tt_bd hj
    have e : pr m m = m := by have := pr1 (m := m) (j := 0) hm; simpa [(tt_bd hm).2.1 rfl] using this
    rw [pr2 hj, e]
    left; unfold BaseAll ND; omega
  · obtain ⟨j, rfl, hj⟩ : ∃ j, s = 3 * m + j ∧ j < m := ⟨s - 3 * m, by omega, by omega⟩
    have := tt_bd hj
    have e : pr m (2 * m) = 2 * m := by
      have := pr2 (m := m) (j := 0) hm; simpa [(tt_bd hm).2.1 rfl] using this
    rw [pr3 hj, e]
    left; unfold BaseAll ND; omega
  · have hj : s < m := by omega
    have := tt_bd hj
    have e : pr m (3 * m) = 3 * m := by
      have := pr3 (m := m) (j := 0) hm; simpa [(tt_bd hm).2.1 rfl] using this
    rw [pr0 hj, e]
    split_ifs with h0
    · right; unfold BaseAll ND; omega
    · left; unfold BaseAll ND; omega

theorem zigR_pos {m r s : ℕ} (hm : 1 ≤ m) (h : ZigR m r s) :
    BaseAll m (pr m r) (pr m s) ∨ BaseAll m (pr m s) (pr m r) := by
  obtain ⟨h0, h⟩ := h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have ep := tt_lo (m := m) (j := r) (by omega)
    have eq := tt_hi (m := m) (j := s) (by omega)
    rw [pr0 (by omega : r < m), pr0 h1, ep, if_neg (by omega : s ≠ 0), eq]
    split_ifs with hr
    · left; unfold BaseAll ND; omega
    · rcases h2 with e | e
      · right; unfold BaseAll ND; omega
      · left; unfold BaseAll ND; omega
  · obtain ⟨p, rfl, hp⟩ : ∃ p, r = m + p ∧ p < m := ⟨r - m, by omega, by omega⟩
    obtain ⟨q, rfl, hq⟩ : ∃ q, s = m + q ∧ q < m := ⟨s - m, by omega, by omega⟩
    rw [pr1 hp, pr1 hq, tt_lo (by omega : 2 * p < m), tt_hi (by omega : m ≤ 2 * q)]
    rcases h3 with e | e
    · right; unfold BaseAll ND; omega
    · left; unfold BaseAll ND; omega
  · obtain ⟨p, rfl, hp⟩ : ∃ p, r = 2 * m + p ∧ p < m := ⟨r - 2 * m, by omega, by omega⟩
    obtain ⟨q, rfl, hq⟩ : ∃ q, s = 2 * m + q ∧ q < m := ⟨s - 2 * m, by omega, by omega⟩
    rw [pr2 hp, pr2 hq, tt_lo (by omega : 2 * p < m), tt_hi (by omega : m ≤ 2 * q)]
    rcases h3 with e | e
    · right; unfold BaseAll ND; omega
    · left; unfold BaseAll ND; omega
  · obtain ⟨p, rfl, hp⟩ : ∃ p, r = 3 * m + p ∧ p < m := ⟨r - 3 * m, by omega, by omega⟩
    obtain ⟨q, rfl, hq⟩ : ∃ q, s = 3 * m + q ∧ q < m := ⟨s - 3 * m, by omega, by omega⟩
    rw [pr3 hp, pr3 hq, tt_lo (by omega : 2 * p < m), tt_hi (by omega : m ≤ 2 * q)]
    rcases h3 with e | e
    · right; unfold BaseAll ND; omega
    · left; unfold BaseAll ND; omega

theorem diaR_pos {m r s : ℕ} (hm : 1 ≤ m) (h : DiaR m r s) : BaseAll m (pr m r) (pr m s) := by
  obtain ⟨h1 | h1, h2⟩ := h <;> subst s <;> subst r
  · have := pr2 (m := m) (j := 0) hm
    rw [(tt_bd hm).2.1 rfl] at this
    simp only [Nat.add_zero, Nat.sub_zero] at this
    rw [Nat.zero_add, this, pr0 hm, if_pos rfl]
    unfold BaseAll; omega
  · have h3 := pr3 (m := m) (j := 0) hm
    have h1 := pr1 (m := m) (j := 0) hm
    rw [(tt_bd hm).2.1 rfl] at h3 h1
    simp only [Nat.add_zero, Nat.sub_zero] at h3 h1
    have e : m + 2 * m = 3 * m := by omega
    rw [e, h3, h1]
    unfold BaseAll; omega

theorem quot_bound {m u Q i k : ℕ} (hu : u = m * Q + i) (hk : u < m * k) : Q < k := by
  by_contra hc
  have : m * k ≤ m * Q := Nat.mul_le_mul_left _ (by omega)
  omega

theorem zig_exists {m s0 t0 d : ℕ} (hm : 1 ≤ m) (hs0 : s0 < 4 * m) (ht0 : t0 < 4 * m)
    (hd1 : 1 ≤ d) (hd2 : d < m) (h : t0 = s0 + d ∨ t0 + 4 * m = s0 + d) :
    ∃ i < m, ZigR m (rr m i s0) (rr m i t0) := by
  obtain ⟨p, hp⟩ : ∃ p, p = (m - d) / 2 := ⟨_, rfl⟩
  have hp1 : 2 * p + d ≤ m ∧ m ≤ 2 * p + d + 1 := by omega
  obtain ⟨Q, i, hu, hi⟩ : ∃ Q i, s0 + 4 * m - p = m * Q + i ∧ i < m :=
    ⟨_, _, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
  have hQ : Q < 8 := quot_bound hu (by omega)
  refine ⟨i, hi, ?_⟩
  interval_cases Q
  · omega
  · omega
  · omega
  · have e1 : rr m i s0 = 3 * m + p := by unfold rr; split_ifs <;> omega
    have e2 : rr m i t0 = 3 * m + p + d := by unfold rr; split_ifs <;> omega
    rw [e1, e2]; refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
  · have e1 : rr m i s0 = p := by unfold rr; split_ifs <;> omega
    have e2 : rr m i t0 = p + d := by unfold rr; split_ifs <;> omega
    rw [e1, e2]; refine ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  · have e1 : rr m i s0 = m + p := by unfold rr; split_ifs <;> omega
    have e2 : rr m i t0 = m + p + d := by unfold rr; split_ifs <;> omega
    rw [e1, e2]; refine ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  · have e1 : rr m i s0 = 2 * m + p := by unfold rr; split_ifs <;> omega
    have e2 : rr m i t0 = 2 * m + p + d := by unfold rr; split_ifs <;> omega
    rw [e1, e2]; refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
  · have e1 : rr m i s0 = 3 * m + p := by unfold rr; split_ifs <;> omega
    have e2 : rr m i t0 = 3 * m + p + d := by unfold rr; split_ifs <;> omega
    rw [e1, e2]; refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

/-- Lemma 1(d) on positions: two distinct vertices are the ends of an edge of some base
graph (with one of the two diagonals). -/
theorem lemma1d_lt {m x y : ℕ} (hm : 1 ≤ m) (hy : y < 4 * m) (hxy : x < y) :
    ∃ i < m, BaseAll m (pr m (rr m i x)) (pr m (rr m i y)) ∨
      BaseAll m (pr m (rr m i y)) (pr m (rr m i x)) := by
  have hx : x < 4 * m := by omega
  by_cases c1 : y < x + m
  · obtain ⟨i, hi, h⟩ := zig_exists (s0 := x) (t0 := y) (d := y - x) hm hx hy (by omega) (by omega)
      (by omega)
    exact ⟨i, hi, zigR_pos hm h⟩
  by_cases c2 : 3 * m < y - x
  · obtain ⟨i, hi, h⟩ := zig_exists (s0 := y) (t0 := x) (d := 4 * m - (y - x)) hm hy hx
      (by omega) (by omega) (by omega)
    rcases zigR_pos hm h with h | h
    · exact ⟨i, hi, Or.inr h⟩
    · exact ⟨i, hi, Or.inl h⟩
  by_cases c3 : y - x = 2 * m
  · obtain ⟨Q, i, hu, hi⟩ : ∃ Q i, x = m * Q + i ∧ i < m :=
      ⟨_, _, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
    have hQ : Q < 2 := quot_bound hu (by omega)
    refine ⟨i, hi, Or.inl (diaR_pos hm ?_)⟩
    unfold DiaR rr
    rw [if_pos (by omega), if_pos (by omega)]
    interval_cases Q <;> omega
  by_cases c4 : y - x < 2 * m
  · obtain ⟨Q, i, hu, hi⟩ : ∃ Q i, x = m * Q + i ∧ i < m :=
      ⟨_, _, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
    have hQ : Q < 4 := quot_bound hu (by omega)
    refine ⟨i, hi, fanR_pos hm (rr_lt hi hx) (rr_lt hi hy) ?_⟩
    unfold FanR rr
    rw [if_pos (by omega), if_pos (by omega)]
    interval_cases Q <;> omega
  · obtain ⟨Q, i, hu, hi⟩ : ∃ Q i, y = m * Q + i ∧ i < m :=
      ⟨_, _, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
    have hQ : Q < 4 := quot_bound hu (by omega)
    have hF : FanR m (rr m i y) (rr m i x) := by
      unfold FanR rr
      rw [if_pos (by omega)]
      interval_cases Q <;> split_ifs <;> omega
    rcases fanR_pos hm (rr_lt hi hy) (rr_lt hi hx) hF with h | h
    · exact ⟨i, hi, Or.inr h⟩
    · exact ⟨i, hi, Or.inl h⟩

theorem lemma1d {m x y : ℕ} (hm : 1 ≤ m) (hx : x < 4 * m) (hy : y < 4 * m) (hxy : x ≠ y) :
    ∃ i < m, BaseAll m (pr m (rr m i x)) (pr m (rr m i y)) ∨
      BaseAll m (pr m (rr m i y)) (pr m (rr m i x)) := by
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact lemma1d_lt hm hy h
  · obtain ⟨i, hi, h⟩ := lemma1d_lt hm hx h
    exact ⟨i, hi, h.symm⟩

end OT