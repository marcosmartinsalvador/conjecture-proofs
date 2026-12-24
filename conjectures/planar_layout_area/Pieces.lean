import conjectures.planar_layout_area.Halve

/-! Four quarters side by side, and a cut in ten pieces of which one is an exact rectangle. -/

noncomputable section

namespace PlanarLayout

open Reg Classical

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E} {c L k D : ℝ}

/-- the constants for the cuts in a square of side `L` -/
structure Siz (c L k D : ℝ) : Prop where
  c0 : 0 < c
  c1 : c ≤ 1 / 100
  hL : 0 < L
  k2 : 2 ≤ k * L
  k1 : k ≤ c ^ 2 / 10 ^ 6
  hD : D = 800 / c * k * L ^ 2
  D1 : D ≤ L ^ 2 / 10 ^ 4

theorem Siz.D0 (Z : Siz c L k D) : 0 ≤ D := by
  have := Z.c0
  have hk : 0 ≤ k := by by_contra h; nlinarith [Z.k2, Z.hL, not_le.1 h]
  rw [Z.hD]; positivity

theorem Siz.wir (Z : Siz c L k D) {S1 S2 : Finset N} {A1 A2 : ℝ} (hS : Disjoint S1 S2) (h : ((cut G S1).card : ℝ) + (cut G S2).card ≤ 3 * (k * L)) (l1 : L ^ 2 / 100 ≤ A1 + A2) (l2 : A1 + A2 ≤ 4 * L ^ 2) :
    Wir G c S1 S2 A1 A2 (4 * (k * L)) L D := by
  have := Z.c0
  refine ⟨hS, by linarith [Z.k2], Z.hL, l1, by linarith [show (2 * L) ^ 2 = 4 * L ^ 2 by ring], ?_, ?_⟩
  · calc 4 * (k * L) = 4 * k * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Z.k1, sq_nonneg c]) Z.hL.le
  · rw [Z.hD]; apply le_of_eq; ring

theorem card2 {S1 S2 : Finset N} {x y : ℝ} (h1 : ((cut G S1).card : ℝ) ≤ x) (h2 : ((cut G S2).card : ℝ) ≤ y) : ((cut G (S1 ∪ S2)).card : ℝ) ≤ x + y := by
  have : ((cut G (S1 ∪ S2)).card : ℝ) ≤ (cut G S1).card + (cut G S2).card := by exact_mod_cast cut_union S1 S2
  linarith

/-- **Four pieces** of nearly the same need. -/
theorem quad4 (Z : Siz c L k D) {S1 S2 S3 S4 : Finset N} {n1 n2 n3 n4 : ℝ} (d1 : Disjoint S1 S2) (d2 : Disjoint S3 S4) (d3 : Disjoint (S1 ∪ S2) (S3 ∪ S4))
    (F1 : Fits G c 10 10 ∅ S1 n1) (F2 : Fits G c 10 10 ∅ S2 n2) (F3 : Fits G c 10 10 ∅ S3 n3) (F4 : Fits G c 10 10 ∅ S4 n4)
    (b1 : 9 / 10 * (L ^ 2 / 4) ≤ n1 ∧ n1 ≤ 11 / 10 * (L ^ 2 / 4)) (b2 : 9 / 10 * (L ^ 2 / 4) ≤ n2 ∧ n2 ≤ 11 / 10 * (L ^ 2 / 4))
    (b3 : 9 / 10 * (L ^ 2 / 4) ≤ n3 ∧ n3 ≤ 11 / 10 * (L ^ 2 / 4)) (b4 : 9 / 10 * (L ^ 2 / 4) ≤ n4 ∧ n4 ≤ 11 / 10 * (L ^ 2 / 4))
    (k1 : ((cut G S1).card : ℝ) ≤ k * L / 2) (k2 : ((cut G S2).card : ℝ) ≤ k * L / 2) (k3 : ((cut G S3).card : ℝ) ≤ k * L / 2) (k4 : ((cut G S4).card : ℝ) ≤ k * L / 2) :
    Fits G c 10 10 ∅ ((S1 ∪ S2) ∪ (S3 ∪ S4)) (n1 + n2 + n3 + n4 + 3 * D) := by
  have D0 := Z.D0
  have D1 := Z.D1
  have kL : 0 ≤ k * L := by linarith [Z.k2]
  have L2 : 0 < L ^ 2 := by have := Z.hL; positivity
  have a := halve (σ := ∅) (t := 10) (m := 2 / 5) Z.c0 Z.c1 (by simp) F1 F2 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Z.wir d1 (by linarith) (by linarith) (by linarith))
  have b := halve (σ := ∅) (t := 10) (m := 2 / 5) Z.c0 Z.c1 (by simp) F3 F4 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Z.wir d2 (by linarith) (by linarith) (by linarith))
  exact (halve (σ := ∅) (t := 10) (m := 2 / 5) Z.c0 Z.c1 (by simp) a b (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Z.wir d3 (by linarith [card2 k1 k2, card2 k3 k4]) (by linarith) (by linarith))).up (by linarith)

set_option maxHeartbeats 800000 in
/-- One quarter, cut in seven pieces: `J1` gets an exact rectangle. The unit `u` is the need of the small pieces. -/
theorem extract1 (Z : Siz c L k D) {J1 J2 J3 J4 P2 P3 P4 : Finset N} {j1 j2 j3 j4 p2 p3 p4 u : ℝ} (hu : L ^ 2 = 64 * u)
    (e1 : Disjoint J2 J3) (e2 : Disjoint J1 J4) (e3 : Disjoint (J1 ∪ J4) (J2 ∪ J3)) (e4 : Disjoint P4 ((J1 ∪ J4) ∪ (J2 ∪ J3))) (e5 : Disjoint (P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) P3)
    (e6 : Disjoint P2 ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3))
    (FJ1 : Fits G c 7 7 Set.univ J1 j1) (FJ2 : Fits G c 10 10 ∅ J2 j2) (FJ3 : Fits G c 10 10 ∅ J3 j3) (FJ4 : Fits G c 10 10 ∅ J4 j4)
    (FP2 : Fits G c 10 10 ∅ P2 p2) (FP3 : Fits G c 10 10 ∅ P3 p3) (FP4 : Fits G c 10 10 ∅ P4 p4)
    (hj1 : 98 / 100 * u ≤ j1 ∧ j1 ≤ 102 / 100 * u) (hj2 : 98 / 100 * u ≤ j2 ∧ j2 ≤ 102 / 100 * u) (hj3 : 98 / 100 * u ≤ j3 ∧ j3 ≤ 102 / 100 * u) (hj4 : 98 / 100 * u ≤ j4 ∧ j4 ≤ 102 / 100 * u)
    (hp2 : 98 / 100 * (4 * u) ≤ p2 ∧ p2 ≤ 102 / 100 * (4 * u)) (hp3 : 98 / 100 * (4 * u) ≤ p3 ∧ p3 ≤ 102 / 100 * (4 * u)) (hp4 : 98 / 100 * (4 * u) ≤ p4 ∧ p4 ≤ 102 / 100 * (4 * u))
    (cj1 : ((cut G J1).card : ℝ) ≤ k * L / 8) (cj2 : ((cut G J2).card : ℝ) ≤ k * L / 8) (cj3 : ((cut G J3).card : ℝ) ≤ k * L / 8) (cj4 : ((cut G J4).card : ℝ) ≤ k * L / 8)
    (cp2 : ((cut G P2).card : ℝ) ≤ k * L / 4) (cp3 : ((cut G P3).card : ℝ) ≤ k * L / 4) (cp4 : ((cut G P4).card : ℝ) ≤ k * L / 4) :
    Fits G c (35 / 10) (35 / 10) ∅ (P2 ∪ ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3)) (j1 + j2 + j3 + j4 + p2 + p3 + p4 + 6 * D) ∧ ((cut G (P2 ∪ ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3))).card : ℝ) ≤ 5 / 4 * (k * L) := by
  have D0 := Z.D0
  have D1 : D ≤ 64 / 10 ^ 4 * u := by have := Z.D1; rw [hu] at this; linarith
  have kL : 0 ≤ k * L := by linarith [Z.k2]
  have L2 : 0 < L ^ 2 := by have := Z.hL; positivity
  have u0 : 0 < u := by linarith
  have c0 := Z.c0
  have c1 := Z.c1
  -- the pair at the top, for wide regions
  have t := halve (σ := ∅) (t := 12) (m := 48 / 100) c0 c1 (by simp) FJ2 FJ3 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Z.wir e1 (by linarith) (by linarith) (by linarith))
  -- the middle, all sides straight
  have m := cutv (σ := Set.univ) (r := 116 / 10) (s := 1) (m1 := 48 / 100) (m2 := 48 / 100) c0 c1 FJ1 (FJ4.mono (r' := 10) (s' := 10) le_rfl le_rfl (Set.empty_subset Set.univ) le_rfl) (by simp) (by simp)
    ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (Z.wir e2 (by linarith) (by linarith) (by linarith))
  have k1 := card2 cj1 cj4
  have k2 := card2 cj2 cj3
  have m3 := cuth (σ := {.L, .R, .B}) (r := 155 / 100) (s := 495 / 100) (m1 := 48 / 100) (m2 := 48 / 100) c0 c1 m (t.mono (r' := 12) (s' := 1) le_rfl (by norm_num) le_rfl le_rfl)
    (by intro s _; cases s <;> simp) (by simp)
    ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (Z.wir e3 (by linarith) (by linarith) (by linarith))
  have k3 := card2 k1 k2
  have m4 := cuth (σ := {.L, .R}) (r := 27 / 10) (s := 21 / 10) (m1 := 48 / 100) (m2 := 48 / 100) c0 c1 (FP4.mono (r' := 495 / 100) (s' := 155 / 100) (by norm_num) (by norm_num) le_rfl le_rfl) m3
    (by simp) (by intro s hs; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hs ⊢; tauto)
    ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (Z.wir e4 (by linarith) (by linarith) (by linarith))
  have k4 := card2 cp4 k3
  have m5 := cutv (σ := {.L}) (r := 285 / 100) (s := 155 / 100) (m1 := 65 / 100) (m2 := 31 / 100) c0 c1 m4 FP3
    (by intro s hs; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hs ⊢; tauto) (by simp)
    ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (Z.wir e5 (by linarith) (by linarith) (by linarith))
  have k5 := card2 k4 cp3
  have m6 := cutv (σ := ∅) (r := 35 / 10) (s := 1) (m1 := 23 / 100) (m2 := 73 / 100) c0 c1 FP2 m5 (by simp) (by simp)
    ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (Z.wir e6 (by linarith) (by linarith) (by linarith))
  exact ⟨(m6.wide c0).up (by linarith), (card2 cp2 k5).trans (by linarith)⟩

/-- **Ten pieces**: `J1` gets an exact rectangle. The unit `u` is the need of the small pieces. -/
theorem extract (Z : Siz c L k D) {J1 J2 J3 J4 P2 P3 P4 Q2 Q3 Q4 : Finset N} {j1 j2 j3 j4 p2 p3 p4 q2 q3 q4 u : ℝ} (hu : L ^ 2 = 64 * u)
    (e1 : Disjoint J2 J3) (e2 : Disjoint J1 J4) (e3 : Disjoint (J1 ∪ J4) (J2 ∪ J3)) (e4 : Disjoint P4 ((J1 ∪ J4) ∪ (J2 ∪ J3))) (e5 : Disjoint (P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) P3)
    (e6 : Disjoint P2 ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3)) (e7 : Disjoint (P2 ∪ ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3)) Q2) (e8 : Disjoint Q3 Q4)
    (e9 : Disjoint ((P2 ∪ ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3)) ∪ Q2) (Q3 ∪ Q4))
    (FJ1 : Fits G c 7 7 Set.univ J1 j1) (FJ2 : Fits G c 10 10 ∅ J2 j2) (FJ3 : Fits G c 10 10 ∅ J3 j3) (FJ4 : Fits G c 10 10 ∅ J4 j4)
    (FP2 : Fits G c 10 10 ∅ P2 p2) (FP3 : Fits G c 10 10 ∅ P3 p3) (FP4 : Fits G c 10 10 ∅ P4 p4) (FQ2 : Fits G c 10 10 ∅ Q2 q2) (FQ3 : Fits G c 10 10 ∅ Q3 q3) (FQ4 : Fits G c 10 10 ∅ Q4 q4)
    (hj1 : 98 / 100 * u ≤ j1 ∧ j1 ≤ 102 / 100 * u) (hj2 : 98 / 100 * u ≤ j2 ∧ j2 ≤ 102 / 100 * u) (hj3 : 98 / 100 * u ≤ j3 ∧ j3 ≤ 102 / 100 * u) (hj4 : 98 / 100 * u ≤ j4 ∧ j4 ≤ 102 / 100 * u)
    (hp2 : 98 / 100 * (4 * u) ≤ p2 ∧ p2 ≤ 102 / 100 * (4 * u)) (hp3 : 98 / 100 * (4 * u) ≤ p3 ∧ p3 ≤ 102 / 100 * (4 * u)) (hp4 : 98 / 100 * (4 * u) ≤ p4 ∧ p4 ≤ 102 / 100 * (4 * u))
    (hq2 : 98 / 100 * (16 * u) ≤ q2 ∧ q2 ≤ 102 / 100 * (16 * u)) (hq3 : 98 / 100 * (16 * u) ≤ q3 ∧ q3 ≤ 102 / 100 * (16 * u)) (hq4 : 98 / 100 * (16 * u) ≤ q4 ∧ q4 ≤ 102 / 100 * (16 * u))
    (cj1 : ((cut G J1).card : ℝ) ≤ k * L / 8) (cj2 : ((cut G J2).card : ℝ) ≤ k * L / 8) (cj3 : ((cut G J3).card : ℝ) ≤ k * L / 8) (cj4 : ((cut G J4).card : ℝ) ≤ k * L / 8)
    (cp2 : ((cut G P2).card : ℝ) ≤ k * L / 4) (cp3 : ((cut G P3).card : ℝ) ≤ k * L / 4) (cp4 : ((cut G P4).card : ℝ) ≤ k * L / 4)
    (cq2 : ((cut G Q2).card : ℝ) ≤ k * L / 2) (cq3 : ((cut G Q3).card : ℝ) ≤ k * L / 2) (cq4 : ((cut G Q4).card : ℝ) ≤ k * L / 2) :
    Fits G c 10 10 ∅ (((P2 ∪ ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3)) ∪ Q2) ∪ (Q3 ∪ Q4)) (j1 + j2 + j3 + j4 + p2 + p3 + p4 + q2 + q3 + q4 + 9 * D) := by
  have D0 := Z.D0
  have D1 : D ≤ 64 / 10 ^ 4 * u := by have := Z.D1; rw [hu] at this; linarith
  have kL : 0 ≤ k * L := by linarith [Z.k2]
  have u0 : 0 < u := by have := Z.hL; have : 0 < L ^ 2 := by positivity
                        linarith
  have c0 := Z.c0
  have c1 := Z.c1
  obtain ⟨m6, k6⟩ := extract1 Z hu e1 e2 e3 e4 e5 e6 FJ1 FJ2 FJ3 FJ4 FP2 FP3 FP4 hj1 hj2 hj3 hj4 hp2 hp3 hp4 cj1 cj2 cj3 cj4 cp2 cp3 cp4
  clear FJ1 FJ2 FJ3 FJ4 FP2 FP3 FP4 cj1 cj2 cj3 cj4 cp2 cp3 cp4 e1 e2 e3 e4 e5 e6
  obtain ⟨X, hX⟩ : ∃ X, X = P2 ∪ ((P4 ∪ ((J1 ∪ J4) ∪ (J2 ∪ J3))) ∪ P3) := ⟨_, rfl⟩
  rw [← hX] at m6 k6 e7 e9 ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = j1 + j2 + j3 + j4 + p2 + p3 + p4 + 6 * D := ⟨_, rfl⟩
  rw [← hx] at m6
  have x1 : 98 / 100 * (16 * u) ≤ x := by linarith [hj1.1, hj2.1, hj3.1, hj4.1, hp2.1, hp3.1, hp4.1]
  have x2 : x ≤ 103 / 100 * (16 * u) := by linarith [hj1.2, hj2.2, hj3.2, hj4.2, hp2.2, hp3.2, hp4.2]
  rw [show j1 + j2 + j3 + j4 + p2 + p3 + p4 + q2 + q3 + q4 + 9 * D = x + q2 + q3 + q4 + 3 * D by rw [hx]; ring]
  clear hx hj1 hj2 hj3 hj4 hp2 hp3 hp4
  obtain ⟨a2, b2⟩ := hq2; obtain ⟨a3, b3⟩ := hq3; obtain ⟨a4, b4⟩ := hq4
  have m7 := halve (σ := ∅) (t := 6) (m := 48 / 100) c0 c1 (by simp) m6 (FQ2.mono (by norm_num) (by norm_num) le_rfl le_rfl) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Z.wir e7 (by linarith) (by linarith) (by linarith))
  have k7 := card2 k6 cq2
  have m8 := halve (σ := ∅) (t := 10) (m := 48 / 100) c0 c1 (by simp) FQ3 FQ4 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Z.wir e8 (by linarith) (by linarith) (by linarith))
  exact (halve (σ := ∅) (t := 10) (m := 48 / 100) c0 c1 (by simp) m7 (m8.mono (r' := 6) (s' := 6) (by norm_num) (by norm_num) le_rfl le_rfl) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Z.wir e9 (by linarith [card2 cq3 cq4]) (by linarith) (by linarith))).up (by linarith)

end PlanarLayout
