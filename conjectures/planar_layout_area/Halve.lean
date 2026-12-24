import conjectures.planar_layout_area.Fits

/-! Rule 2 with simple conditions. -/

noncomputable section

namespace PlanarLayout

open Reg Classical

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E}

theorem Fits.up {c r s : ℝ} {σ : Set Side} {S : Finset N} {A A' : ℝ} (h : Fits G c r s σ S A) (hA : A ≤ A') : Fits G c r s σ S A' :=
  h.mono le_rfl le_rfl le_rfl hA

/-- the shares and ratios for one cut -/
structure Shr (r s r1 s1 r2 s2 m1 m2 A1 A2 : ℝ) : Prop where
  h1 : m1 * (A1 + A2) ≤ A1
  h2 : m2 * (A1 + A2) ≤ A2
  l1 : 1 / 9 ≤ m1
  l2 : 1 / 9 ≤ m2
  hr : 0 < r
  hs : 0 < s
  hs' : s ≤ 13
  n1 : (1 - 9 / 10 * m2) * (101 / 100) * r ≤ r1
  n2 : 101 / 100 * s ≤ 9 / 10 * m1 * s1
  n3 : (1 - 9 / 10 * m1) * (101 / 100) * r ≤ r2
  n4 : 101 / 100 * s ≤ 9 / 10 * m2 * s2
  p1 : 0 ≤ s1
  p2 : 0 ≤ s2

theorem Shr.ok {c r s r1 s1 r2 s2 m1 m2 A1 A2 : ℝ} (H : Shr r s r1 s1 r2 s2 m1 m2 A1 A2) (hc : 0 < c) (hc' : c ≤ 1 / 100) (hA : 0 < A1 + A2) {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (k1 : w ≤ r * (1 + c / 4) * h) (k2 : h ≤ s * (1 + c / 4) * w) : CutOK c A1 A2 r1 s1 r2 s2 w h := by
  obtain ⟨h1, h2, l1, l2, hr, hs, hs', n1, n2, n3, n4, p1, p2⟩ := H
  obtain ⟨a, ha⟩ : ∃ a, a = A1 + A2 := ⟨_, rfl⟩
  unfold CutOK
  rw [← ha] at h1 h2 hA ⊢
  have q1 : 1 / 9 * a ≤ A1 := (mul_le_mul_of_nonneg_right l1 hA.le).trans h1
  have q2 : 1 / 9 * a ≤ A2 := (mul_le_mul_of_nonneg_right l2 hA.le).trans h2
  have e1 : h ≤ 101 / 100 * s * w := k2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hw.le)
  have e2 : w ≤ r * (1 + 1 / 400) * h := k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hr.le) hh.le)
  have e3 : h ≤ 14 * w := e1.trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
  have big : ∀ {B : ℝ}, 1 / 9 * a ≤ B → c * h * a ≤ 3 / 2 * B * w := by
    intro B hB
    calc c * h * a ≤ 1 / 100 * (14 * w) * a := by gcongr
      _ ≤ 3 / 2 * (1 / 9 * a) * w := by nlinarith [mul_pos hw hA]
      _ ≤ _ := by gcongr
  have width : ∀ {B m r' : ℝ}, m * a ≤ B → m ≤ 1 → (1 - 9 / 10 * m) * (101 / 100) * r ≤ r' → (a - 9 / 10 * B) * w ≤ r' * (1 - c / 50) * h * a := by
    intro B m r' hB hm hr'
    have r0 : 0 ≤ r' := le_trans (by have : 0 ≤ 1 - 9 / 10 * m := by linarith
                                     positivity) hr'
    calc (a - 9 / 10 * B) * w ≤ ((1 - 9 / 10 * m) * a) * w := mul_le_mul_of_nonneg_right (by linarith) hw.le
      _ ≤ ((1 - 9 / 10 * m) * a) * (r * (1 + 1 / 400) * h) := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith) hA.le)
      _ = ((1 - 9 / 10 * m) * (101 / 100) * r) * (401 / 404) * (h * a) := by ring
      _ ≤ r' * (401 / 404) * (h * a) := by gcongr
      _ ≤ r' * (1 - c / 50) * (h * a) := by gcongr; linarith
      _ = _ := by ring
  have height : ∀ {B m s' : ℝ}, m * a ≤ B → 0 ≤ s' → 101 / 100 * s ≤ 9 / 10 * m * s' → h * a ≤ s' * (9 / 10 * B * w) := by
    intro B m s' hB hs' h'
    calc h * a ≤ (101 / 100 * s * w) * a := mul_le_mul_of_nonneg_right e1 hA.le
      _ ≤ (9 / 10 * m * s' * w) * a := by gcongr
      _ = s' * (9 / 10 * (m * a) * w) := by ring
      _ ≤ _ := by gcongr
  have m1' : m1 ≤ 1 := by
    by_contra hh; nlinarith [not_le.1 hh]
  have m2' : m2 ≤ 1 := by
    by_contra hh; nlinarith [not_le.1 hh]
  exact ⟨big q1, big q2, width h2 m2' n1, height h1 p1 n2, width h1 m1' n3, height h2 p2 n4⟩

/-- wires and sizes for one cut -/
structure Wir (G : Net N E) (c : ℝ) (S1 S2 : Finset N) (A1 A2 b L D : ℝ) : Prop where
  hS : Disjoint S1 S2
  crd : ((cut G S1).card : ℝ) + (cut G S2).card + 1 ≤ b
  hL : 0 < L
  l1 : L ^ 2 / 100 ≤ A1 + A2
  l2 : A1 + A2 ≤ (2 * L) ^ 2
  hb : b ≤ c ^ 2 / 20000 * L
  hD : 200 / c * b * L ≤ D

theorem Wir.ok {c : ℝ} (hc : 0 < c) {S1 S2 : Finset N} {A1 A2 b L D : ℝ} (H : Wir G c S1 S2 A1 A2 b L D) :
    0 < A1 + A2 ∧ ((cut G S1 ∪ cut G S2).card : ℝ) + 1 ≤ b ∧ b ≤ c ^ 2 / 2000 * √(A1 + A2) ∧ cutCost c b (A1 + A2) ≤ D := by
  obtain ⟨-, crd, hL, l1, l2, hb, hD⟩ := H
  have hA : 0 < A1 + A2 := lt_of_lt_of_le (by positivity) l1
  have b0 : 0 ≤ b := le_trans (by positivity) crd
  have h1 : L / 10 ≤ √(A1 + A2) := Real.le_sqrt_of_sq_le (by rw [div_pow]; linarith)
  have h2 : √(A1 + A2) ≤ 2 * L := Real.sqrt_le_iff.2 ⟨by positivity, l2⟩
  refine ⟨hA, le_trans ?_ crd, hb.trans ?_, le_trans ?_ hD⟩
  · have : ((cut G S1 ∪ cut G S2).card : ℝ) ≤ (cut G S1).card + (cut G S2).card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  · calc c ^ 2 / 20000 * L = c ^ 2 / 2000 * (L / 10) := by ring
      _ ≤ _ := by gcongr
  · unfold cutCost
    calc 100 / c * b * √(A1 + A2) ≤ 100 / c * b * (2 * L) := by gcongr
      _ = _ := by ring

variable {c r s r1 s1 r2 s2 m1 m2 A1 A2 b L D : ℝ} {S1 S2 : Finset N} {σ σ1 σ2 : Set Side}

/-- vertical cut -/
theorem cutv (hc : 0 < c) (hc' : c ≤ 1 / 100) (H1 : Fits G c r1 s1 σ1 S1 A1) (H2 : Fits G c r2 s2 σ2 S2 A2) (hσ1 : σ1 ⊆ σ ∪ {.R}) (hσ2 : σ2 ⊆ σ ∪ {.L})
    (H : Shr r s r1 s1 r2 s2 m1 m2 A1 A2) (W : Wir G c S1 S2 A1 A2 b L D) : Fits G c r s σ (S1 ∪ S2) (A1 + A2 + D) := by
  obtain ⟨hA, w1, w2, w3⟩ := W.ok hc
  have hA' := hA.le
  have q1 : c * (A1 + A2) ≤ A1 := (mul_le_mul_of_nonneg_right (by linarith [H.l1]) hA').trans H.h1
  have q2 : c * (A1 + A2) ≤ A2 := (mul_le_mul_of_nonneg_right (by linarith [H.l2]) hA').trans H.h2
  have sh : ∀ {m m' : ℝ}, m * (A1 + A2) ≤ A1 + A2 → 0 ≤ 1 - 9 / 10 * m := by
    intro m m' h; by_contra hh; nlinarith [not_le.1 hh]
  have a1 : 0 ≤ A1 := le_trans (by positivity) q1
  have a2 : 0 ≤ A2 := le_trans (by positivity) q2
  have hr := H.hr
  refine (rule2v hc (by linarith) H.hr H.hs W.hS H1 H2 hσ1 hσ2 hA q1 q2 w1 w2 (le_trans ?_ H.n1) H.p1 (le_trans ?_ H.n3) H.p2 (fun w h hw hh k1 k2 => H.ok hc hc' hA hw hh k1 k2)).up (by linarith)
  · have := sh (m' := 0) (H.h2.trans (by linarith)); positivity
  · have := sh (m' := 0) (H.h1.trans (by linarith)); positivity

/-- horizontal cut: the ratios are written with height and width exchanged -/
theorem cuth (hc : 0 < c) (hc' : c ≤ 1 / 100) (H1 : Fits G c s1 r1 σ1 S1 A1) (H2 : Fits G c s2 r2 σ2 S2 A2) (hσ1 : σ1 ⊆ σ ∪ {.T}) (hσ2 : σ2 ⊆ σ ∪ {.B})
    (H : Shr r s r1 s1 r2 s2 m1 m2 A1 A2) (W : Wir G c S1 S2 A1 A2 b L D) : Fits G c s r σ (S1 ∪ S2) (A1 + A2 + D) := by
  obtain ⟨hA, w1, w2, w3⟩ := W.ok hc
  have hA' := hA.le
  have q1 : c * (A1 + A2) ≤ A1 := (mul_le_mul_of_nonneg_right (by linarith [H.l1]) hA').trans H.h1
  have q2 : c * (A1 + A2) ≤ A2 := (mul_le_mul_of_nonneg_right (by linarith [H.l2]) hA').trans H.h2
  have sh : ∀ {m m' : ℝ}, m * (A1 + A2) ≤ A1 + A2 → 0 ≤ 1 - 9 / 10 * m := by
    intro m m' h; by_contra hh; nlinarith [not_le.1 hh]
  have a1 : 0 ≤ A1 := le_trans (by positivity) q1
  have a2 : 0 ≤ A2 := le_trans (by positivity) q2
  have hr := H.hr
  refine (rule2h hc (by linarith) H.hs H.hr W.hS H1 H2 hσ1 hσ2 hA q1 q2 w1 w2 (le_trans ?_ H.n1) H.p1 (le_trans ?_ H.n3) H.p2 (fun w h hw hh k1 k2 => H.ok hc hc' hA hw hh k1 k2)).up (by linarith)
  · have := sh (m' := 0) (H.h2.trans (by linarith)); positivity
  · have := sh (m' := 0) (H.h1.trans (by linarith)); positivity

/-- cut across the longer side; `m` is a lower bound for both shares -/
theorem halve (hc : 0 < c) (hc' : c ≤ 1 / 100) {t t' m : ℝ} (hσ : ∀ s ∈ σ, s.swap ∈ σ) (H1 : Fits G c t' t' σ S1 A1) (H2 : Fits G c t' t' σ S2 A2)
    (h1 : m * (A1 + A2) ≤ A1) (h2 : m * (A1 + A2) ≤ A2) (hm : 1 / 9 ≤ m) (ht : 0 < t) (n1 : (1 - 9 / 10 * m) * (101 / 100) * t ≤ t') (n2 : 101 / 100 ≤ 9 / 10 * m * t') (ht' : 0 ≤ t')
    (W : Wir G c S1 S2 A1 A2 b L D) : Fits G c t t σ (S1 ∪ S2) (A1 + A2 + D) := by
  obtain ⟨hA, w1, w2, w3⟩ := W.ok hc
  have hA' := hA.le
  have q1 : c * (A1 + A2) ≤ A1 := (mul_le_mul_of_nonneg_right (by linarith) hA').trans h1
  have q2 : c * (A1 + A2) ≤ A2 := (mul_le_mul_of_nonneg_right (by linarith) hA').trans h2
  have H : Shr t 1 t' t' t' t' m m A1 A2 := ⟨h1, h2, hm, hm, ht, one_pos, by norm_num, n1, by linarith, n1, by linarith, ht', ht'⟩
  refine (rule2 hc (by linarith) ht W.hS hσ H1 H2 hA q1 q2 w1 w2 ht' (fun w h hw hh k1 k2 => H.ok hc hc' hA hw hh k1 ?_)).up (by linarith)
  calc h ≤ 1 * w := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw.le

/-- it is enough to look at wide regions -/
theorem Fits.wide (hc : 0 < c) {t : ℝ} {S : Finset N} {A : ℝ} (h : Fits G c t 1 ∅ S A) : Fits G c t t ∅ S A := by
  intro V hV hs hA π hπ
  obtain ⟨x0, x1, y0, y1, η, hB, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hV
  rcases le_total (y1 - y0) (x1 - x0) with h' | h'
  · exact h V ⟨x0, x1, y0, y1, η, hB, a1, a2, a3, a4, a5, a6, a7, by linarith⟩ (by simp) hA π hπ
  · exact (h.swap hc) V ⟨x0, x1, y0, y1, η, hB, a1, a2, a3, a4, a5, a6, by linarith, a8⟩ (by simp) hA π hπ

theorem cut_union (S1 S2 : Finset N) : (cut G (S1 ∪ S2)).card ≤ (cut G S1).card + (cut G S2).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro e; induction e with
  | _ u v => rw [Finset.mem_union, mem_cut, mem_cut, mem_cut, Finset.mem_union, Finset.mem_union]; tauto

end PlanarLayout
