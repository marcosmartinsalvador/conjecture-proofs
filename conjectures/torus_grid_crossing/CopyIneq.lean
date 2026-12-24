import conjectures.torus_grid_crossing.Copy

/-!
# Every copy has a crossing pair on paths without a common end
-/

namespace TorusGridCrossing

open Finset

variable {m n : ℕ} (S : Sys m n) (v : ZMod m × ZMod n)

lemma jR (a b : ℤ) : JoinedIn (S.R (v + pt a b)) (S.P (v + pt a b)) (S.P (v + pt (a + 1) b)) := by
  have := S.hR (v + pt a b); rwa [pt_right] at this

lemma jB (a b : ℤ) : JoinedIn (S.B (v + pt a b)) (S.P (v + pt a b)) (S.P (v + pt a (b + 1))) := by
  have := S.hB (v + pt a b); rwa [pt_up] at this

/-- A horizontal run of red edges, read from right to left. -/
lemma row (lo hi : ℕ) (c p q : ℤ) (h : lo ≤ hi) (hp : p = 1 - lo) (hq : q = -hi) :
    JoinedIn {z | ∃ i : ℕ, lo ≤ i ∧ i ≤ hi ∧ z ∈ S.R (v + pt (-i) c)}
      (S.P (v + pt p c)) (S.P (v + pt q c)) := by
  have := chain (fun i => S.P (v + pt (1 - i) c)) (fun i => S.R (v + pt (-i) c)) lo hi h
    (fun i _ _ => by
      have := (jR S v (-i) c).symm
      convert this using 4 <;> push_cast <;> ring)
  convert this using 4
  rw [hq]; push_cast; ring

/-- A vertical run of blue edges. -/
lemma col (lo hi : ℕ) (a p q : ℤ) (h : lo ≤ hi) (hp : p = lo) (hq : q = hi + 1) :
    JoinedIn {z | ∃ k : ℕ, lo ≤ k ∧ k ≤ hi ∧ z ∈ S.B (v + pt a k)}
      (S.P (v + pt a p)) (S.P (v + pt a q)) := by
  have := chain (fun k => S.P (v + pt a k)) (fun k => S.B (v + pt a k)) lo hi h
    (fun k _ _ => by
      have := jB S v a k
      convert this using 4; push_cast; ring)
  convert this using 4
  rw [hq]; push_cast; ring

lemma pt_wrap_left (a b c : ℤ) (h : a = c + m) : (pt a b : ZMod m × ZMod n) = pt c b := by
  subst h; ext <;> simp [pt]

lemma pt_wrap_right (a b c : ℤ) (h : b = c + n) : (pt a b : ZMod m × ZMod n) = pt a c := by
  subst h; ext <;> simp [pt]

theorem copy_ineq (x y : ℕ) (hx : 1 ≤ x) (hx' : x + 2 ≤ m) (hy : 1 ≤ y) (hy' : y + 2 ≤ n) :
    1 ≤ copyRB S v x y + copyBB S v x y + copyRR S v x y := by
  -- the nine paths
  have h00 : JoinedIn (S.B (v + pt 0 0)) (S.P (v + pt 0 0)) (S.P (v + pt 0 1)) := by
    simpa using jB S v 0 0
  have h01 : JoinedIn (S.R (v + pt 0 0)) (S.P (v + pt 0 0)) (S.P (v + pt 1 0)) := by
    simpa using jR S v 0 0
  have h02 := ((row S v 1 x 0 0 (-x) hx (by simp) rfl).mono Set.subset_union_left).trans
    ((by simpa using jB S v (-x) 0 :
      JoinedIn (S.B (v + pt (-x) 0)) (S.P (v + pt (-x) 0)) (S.P (v + pt (-x) 1))).mono
      Set.subset_union_right)
  have h10 : JoinedIn (S.R (v + pt 0 1)) (S.P (v + pt 1 1)) (S.P (v + pt 0 1)) := by
    simpa using (jR S v 0 1).symm
  have h11 : JoinedIn (S.B (v + pt 1 0)) (S.P (v + pt 1 1)) (S.P (v + pt 1 0)) := by
    simpa using (jB S v 1 0).symm
  have h12 := (row S v (x + 1) (m - 1) 1 (-x) (1 - m) (by omega) (by push_cast; ring)
    (by omega)).symm
  rw [← pt_wrap_left 1 1 (1 - m) (by ring)] at h12
  have h20 := (col S v 1 y 0 1 (1 + y) hy (by simp) (by ring)).symm
  have h21a : JoinedIn (S.R (v + pt 0 (1 + y))) (S.P (v + pt 0 (1 + y)))
      (S.P (v + pt 1 (1 + y))) := by simpa using jR S v 0 (1 + y)
  have h21b := col S v (y + 1) (n - 1) 1 (1 + y) n (by omega) (by push_cast; ring) (by omega)
  rw [pt_wrap_right 1 n 0 (by ring)] at h21b
  have h21 := (h21a.mono Set.subset_union_left).trans (h21b.mono Set.subset_union_right)
  have h22 := ((row S v 1 x (1 + y) 0 (-x) hx (by simp) rfl).mono Set.subset_union_left).trans
    ((col S v 1 y (-x) 1 (1 + y) hy (by simp) (by ring)).symm.mono Set.subset_union_right)
  -- all terms are nonnegative
  have t0 : 0 ≤ ∑ i ∈ Icc (x + 1) (m - 1), S.rb (v + pt (-i) 1) (v + pt 0 0) := sum_nonneg fun i _ => S.rb0 _ _
  have t1 : 0 ≤ S.rb (v + pt 0 (1 + y)) (v + pt 0 0) := S.rb0 _ _
  have t2 : 0 ≤ ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 0 0) := sum_nonneg fun i _ => S.rb0 _ _
  have t3 : 0 ≤ ∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt 0 k) := sum_nonneg fun k _ => S.rb0 _ _
  have t4 : 0 ≤ ∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt (-x) k) := sum_nonneg fun k _ => S.rb0 _ _
  have t5 : 0 ≤ S.rb (v + pt 0 1) (v + pt (-x) 0) := S.rb0 _ _
  have t6 : 0 ≤ ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) 0) (v + pt 1 0) := sum_nonneg fun i _ => S.rb0 _ _
  have t7 : 0 ≤ ∑ i ∈ Icc 1 x, ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 0) (v + pt 0 k) := sum_nonneg fun k _ => sum_nonneg fun i _ => S.rb0 _ _
  have t8 : 0 ≤ ∑ i ∈ Icc 1 x, ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 0) (v + pt 1 k) := sum_nonneg fun k _ => sum_nonneg fun i _ => S.rb0 _ _
  have t9 : 0 ≤ S.rb (v + pt 0 (1 + y)) (v + pt (-x) 0) := S.rb0 _ _
  have t10 : 0 ≤ ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt 0 1) (v + pt 1 k) := sum_nonneg fun k _ => S.rb0 _ _
  have t11 : 0 ≤ ∑ k ∈ Icc 1 y, S.rb (v + pt 0 1) (v + pt (-x) k) := sum_nonneg fun k _ => S.rb0 _ _
  have t12 : 0 ≤ ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 1 0) := sum_nonneg fun i _ => S.rb0 _ _
  have t13 : 0 ≤ ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 1) (v + pt 0 k) := sum_nonneg fun k _ => sum_nonneg fun i _ => S.rb0 _ _
  have t14 : 0 ≤ ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 1) (v + pt 1 k) := sum_nonneg fun k _ => sum_nonneg fun i _ => S.rb0 _ _
  have t15 : 0 ≤ S.bb (v + pt 0 0) (v + pt 1 0) := S.bb0 _ _
  have t16 : 0 ≤ ∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt 0 0) (v + pt 1 k) := sum_nonneg fun k _ => S.bb0 _ _
  have t17 : 0 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt 0 0) (v + pt (-x) k) := sum_nonneg fun k _ => S.bb0 _ _
  have t18 : 0 ≤ S.bb (v + pt (-x) 0) (v + pt 1 0) := S.bb0 _ _
  have t19 : 0 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt (-x) 0) (v + pt 0 k) := sum_nonneg fun k _ => S.bb0 _ _
  have t20 : 0 ≤ ∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt (-x) 0) (v + pt 1 k) := sum_nonneg fun k _ => S.bb0 _ _
  have t21 : 0 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt 0 k) := sum_nonneg fun k _ => S.bb0 _ _
  have t22 : 0 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt (-x) k) := sum_nonneg fun k _ => S.bb0 _ _
  have t23 : 0 ≤ S.rr (v + pt 0 0) (v + pt 0 1) := S.rr0 _ _
  have t24 : 0 ≤ ∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt 0 0) (v + pt (-i) 1) := sum_nonneg fun i _ => S.rr0 _ _
  have t25 : 0 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt 0 0) (v + pt (-i) (1 + y)) := sum_nonneg fun i _ => S.rr0 _ _
  have t26 : 0 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 1) := sum_nonneg fun i _ => S.rr0 _ _
  have t27 : 0 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 (1 + y)) := sum_nonneg fun i _ => S.rr0 _ _
  have t28 : 0 ≤ S.rr (v + pt 0 1) (v + pt 0 (1 + y)) := S.rr0 _ _
  have t29 : 0 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt 0 1) (v + pt (-i) (1 + y)) := sum_nonneg fun i _ => S.rr0 _ _
  have t30 : 0 ≤ ∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt (-i) 1) (v + pt 0 (1 + y)) := sum_nonneg fun i _ => S.rr0 _ _
  unfold copyRB copyBB copyRR
  obtain ⟨z, hz⟩ := nine_named h00 h01 h02 h10 h11 h12 h20 h21 h22
  rcases hz with ⟨h1, h2 | ⟨i, i1, i2, h2⟩ | (h2 | ⟨k, k1, k2, h2⟩) | (⟨i, i1, i2, h2⟩ | ⟨k, k1, k2, h2⟩)⟩ |
      ⟨h1, h2 | ⟨i, i1, i2, h2⟩ | ⟨k, k1, k2, h2⟩ | (⟨i, i1, i2, h2⟩ | ⟨k, k1, k2, h2⟩)⟩ |
      ⟨(⟨i, i1, i2, h1⟩ | h1), h2 | h2 | ⟨k, k1, k2, h2⟩ | (h2 | ⟨k, k1, k2, h2⟩)⟩ |
      ⟨h1, (h2 | ⟨k, k1, k2, h2⟩) | (⟨i, i1, i2, h2⟩ | ⟨k, k1, k2, h2⟩)⟩ |
      ⟨h1, ⟨k, k1, k2, h2⟩ | (⟨i, i1, i2, h2⟩ | ⟨k, k1, k2, h2⟩)⟩ |
      ⟨⟨i, i1, i2, h1⟩, ⟨k, k1, k2, h2⟩ | (h2 | ⟨k, k1, k2, h2⟩)⟩
  · have h : 1 ≤ S.bb (v + pt 0 0) (v + pt 1 0) :=
      bb_meet S v h1 h2 (by omega)
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc (x + 1) (m - 1), S.rb (v + pt (-i) 1) (v + pt 0 0) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rb_meet S v h2 h1 (by omega))
    linarith
  · have h : 1 ≤ S.rb (v + pt 0 (1 + y)) (v + pt 0 0) :=
      rb_meet S v h2 h1 (by omega)
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt 0 0) (v + pt 1 k) :=
      le_sum₁ (fun _ => S.bb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (bb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 0 0) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rb_meet S v h2 h1 (by omega))
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt 0 0) (v + pt (-x) k) :=
      le_sum₁ (fun _ => S.bb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (bb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ S.rr (v + pt 0 0) (v + pt 0 1) :=
      rr_meet S v h1 h2 (by omega)
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt 0 0) (v + pt (-i) 1) :=
      le_sum₁ (fun _ => S.rr0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rr_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt 0 k) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt 0 0) (v + pt (-i) (1 + y)) :=
      le_sum₁ (fun _ => S.rr0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rr_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt (-x) k) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 1) :=
      le_sum₁ (fun _ => S.rr0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rr_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) 0) (v + pt 1 0) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 0) (v + pt 0 k) :=
      le_sum₂ (fun _ _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 (1 + y)) :=
      le_sum₁ (fun _ => S.rr0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rr_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 0) (v + pt 1 k) :=
      le_sum₂ (fun _ _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ S.rb (v + pt 0 1) (v + pt (-x) 0) :=
      rb_meet S v h2 h1 (by omega)
    linarith
  · have h : 1 ≤ S.bb (v + pt (-x) 0) (v + pt 1 0) :=
      bb_meet S v h1 h2 (by omega)
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt (-x) 0) (v + pt 0 k) :=
      le_sum₁ (fun _ => S.bb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (bb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ S.rb (v + pt 0 (1 + y)) (v + pt (-x) 0) :=
      rb_meet S v h2 h1 (by omega)
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt (-x) 0) (v + pt 1 k) :=
      le_sum₁ (fun _ => S.bb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (bb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ S.rr (v + pt 0 1) (v + pt 0 (1 + y)) :=
      rr_meet S v h1 h2 (by omega)
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt 0 1) (v + pt 1 k) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, S.rr (v + pt 0 1) (v + pt (-i) (1 + y)) :=
      le_sum₁ (fun _ => S.rr0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rr_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc 1 y, S.rb (v + pt 0 1) (v + pt (-x) k) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt 0 k) :=
      le_sum₁ (fun _ => S.bb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (bb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 1 0) :=
      le_sum₁ (fun _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rb_meet S v h2 h1 (by omega))
    linarith
  · have h : 1 ≤ ∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt (-x) k) :=
      le_sum₁ (fun _ => S.bb0 _ _) (mem_Icc.2 ⟨k1, k2⟩)
        (bb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 1) (v + pt 0 k) :=
      le_sum₂ (fun _ _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt (-i) 1) (v + pt 0 (1 + y)) :=
      le_sum₁ (fun _ => S.rr0 _ _) (mem_Icc.2 ⟨i1, i2⟩)
        (rr_meet S v h1 h2 (by omega))
    linarith
  · have h : 1 ≤ ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 1) (v + pt 1 k) :=
      le_sum₂ (fun _ _ => S.rb0 _ _) (mem_Icc.2 ⟨i1, i2⟩) (mem_Icc.2 ⟨k1, k2⟩)
        (rb_meet S v h1 h2 (by omega))
    linarith

end TorusGridCrossing
