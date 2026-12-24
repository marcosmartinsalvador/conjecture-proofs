import conjectures.planar_layout_area.Scale

/-! Squares laid out in frames: from a square to its quarters, and from `Fits` to frames. -/

noncomputable section

namespace PlanarLayout

open Reg

/-- marks on the same line are in different places -/
def Mark.Sep (m m' : Mark) : Prop :=
  m.ver = m'.ver → (if m.ver then (m.x = m'.x → (m.y = m'.y ∧ m.n ≠ m'.n) ∨ m.q + m'.q ≤ |m.y - m'.y|) else (m.y = m'.y → (m.x = m'.x ∧ m.n ≠ m'.n) ∨ m.q + m'.q ≤ |m.x - m'.x|))

theorem row_inj {a b p L t t' q q' l : ℝ} {n n' : ℕ} (hL : 0 < L) (hl : 0 < l) (hq : 0 < q) (hq' : 0 < q') (hab : l * (9 / 10) ≤ b - a) (h1 : (n : ℝ) + 1 ≤ q * l / (2 * L)) (h2 : (n' : ℝ) + 1 ≤ q' * l / (2 * L))
    (h : (t = t' ∧ n ≠ n') ∨ q + q' ≤ |t - t'|) : ⌊a + (b - a) * ((t - p) / L)⌋ + (n : ℤ) ≠ ⌊a + (b - a) * ((t' - p) / L)⌋ + n' := by
  rcases h with ⟨rfl, h⟩ | h
  · intro h'; apply h; omega
  · have key : ∀ {t t' q q' : ℝ} {n n' : ℕ}, 0 < q → 0 < q' → (n : ℝ) + 1 ≤ q * l / (2 * L) → q + q' ≤ t' - t → ⌊a + (b - a) * ((t - p) / L)⌋ + (n : ℤ) ≠ ⌊a + (b - a) * ((t' - p) / L)⌋ + n' := by
      intro t t' q q' n n' hq hq' h1 h heq
      have i1 := Int.floor_le (a + (b - a) * ((t - p) / L))
      have i2 := Int.lt_floor_add_one (a + (b - a) * ((t' - p) / L))
      have e : ((⌊a + (b - a) * ((t - p) / L)⌋ : ℤ) : ℝ) + n = ((⌊a + (b - a) * ((t' - p) / L)⌋ : ℤ) : ℝ) + n' := by exact_mod_cast heq
      have n0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
      have k : l * (9 / 10) * (q / L) ≤ (b - a) * ((t' - p) / L) - (b - a) * ((t - p) / L) := by
        rw [← mul_sub, ← sub_div]
        exact mul_le_mul hab (div_le_div_of_nonneg_right (by linarith) hL.le) (by positivity) (by nlinarith)
      have k2 : q * l / (2 * L) ≤ l * (9 / 10) * (q / L) := by
        rw [show q * l / (2 * L) = 1 / 2 * (l * (q / L)) by field_simp, show l * (9 / 10) * (q / L) = 9 / 10 * (l * (q / L)) by ring]
        have : 0 ≤ l * (q / L) := by positivity
        linarith
      linarith
    rcases le_total t t' with ht | ht
    · rw [abs_of_nonpos (by linarith)] at h
      exact key hq hq' h1 (by linarith)
    · rw [abs_of_nonneg (by linarith)] at h
      exact (key hq' hq h2 (by linarith)).symm

section
variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E} {mk : Sym2 N → Mark}

/-- The marks on the border of a square with set `T`. -/
structure Bor (G : Net N E) (mk : Sym2 N → Mark) (A k : ℝ) (Q : Sq) (T : Finset N) : Prop where
  on : ∀ e ∈ cut G T, ∃ σ, On Q (mk e) σ
  q0 : ∀ e ∈ cut G T, 0 < (mk e).q
  nq : ∀ e ∈ cut G T, ((mk e).n : ℝ) + 1 ≤ (mk e).q / (4 * A)
  sep : ∀ e ∈ cut G T, ∀ e' ∈ cut G T, e ≠ e' → (mk e).Sep (mk e')
  dens : Dens G mk k Q T
  crd : ((cut G T).card : ℝ) + 2 ≤ k * Q.L

variable {Q : Sq} {T : Finset N} {z : Fr} {lam X Y w h A k : ℝ}

/-- Canonical pins are good pins. -/
theorem Bor.good (B : Bor G mk A k Q T) (hL : 0 < Q.L) (hA : 1 ≤ A) (hk : 100 * A * k ≤ 1) (hz : z.Fl lam) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 4) (H : z.Nr X Y w h)
    (hw : Q.L ≤ 2 * A * w) (hh : Q.L ≤ 2 * A * h) : GoodPins z.reg (cut G T) (fun e => cpin Q z (mk e)) := by
  classical
  have Z := hz.quad
  have a0 := abs_le.1 H.x0; have a1 := abs_le.1 H.x2; have a2 := abs_le.1 H.x4; have a3 := abs_le.1 H.x6
  have b0 := abs_le.1 H.y0; have b1 := abs_le.1 H.y2; have b2 := abs_le.1 H.y4; have b3 := abs_le.1 H.y6
  have w0 := H.w0
  have h0' := H.h0
  have A0 : 0 < A := by linarith
  have nn : ∀ {l : ℝ} {m : Mark}, 0 < m.q → (m.n : ℝ) + 1 ≤ m.q / (4 * A) → Q.L ≤ 2 * A * l → (m.n : ℝ) + 1 ≤ m.q * l / (2 * Q.L) := by
    intro l m hq hn hl
    refine hn.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc m.q * (2 * Q.L) ≤ m.q * (2 * (2 * A * l)) := by gcongr
      _ = _ := by ring
  refine ⟨fun e he e' he' hee => ?_, ?_⟩
  · by_contra hne
    obtain ⟨σ, o⟩ := B.on e he
    obtain ⟨σ', o'⟩ := B.on e' he'
    simp only at hee
    rw [o.cpin hL, o'.cpin hL] at hee
    obtain ⟨rfl, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hee
    have q1 := B.q0 e he
    have q2 := B.q0 e' he'
    have n1 := B.nq e he
    have n2 := B.nq e' he'
    have sp := B.sep e he e' he' hne
    revert h2
    cases σ <;> obtain ⟨c1, c2, -, -⟩ := o <;> obtain ⟨d1, d2, -, -⟩ := o' <;> have sp := sp (c1.trans d1.symm) <;> rw [c1] at sp <;> simp only [if_true, if_false, Bool.false_eq_true] at sp <;> have sp := sp (c2.trans d2.symm)
    · exact row_inj hL h0' q1 q2 (by linarith) (nn q1 n1 hh) (nn q2 n2 hh) sp
    · exact row_inj hL h0' q1 q2 (by linarith) (nn q1 n1 hh) (nn q2 n2 hh) sp
    · exact row_inj hL w0 q1 q2 (by linarith) (nn q1 n1 hw) (nn q2 n2 hw) sp
    · exact row_inj hL w0 q1 q2 (by linarith) (nn q1 n1 hw) (nn q2 n2 hw) sp
  · obtain ⟨r, r1, r2⟩ := exists_rank (cut G T) (fun e => cdist Q (mk e))
    refine ⟨r, r1, fun e he => ⟨(r2 e he).1, ?_⟩⟩
    obtain ⟨σ, o⟩ := B.on e he
    have q1 := B.q0 e he
    have n1 := B.nq e he
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = cdist Q (mk e) := ⟨_, rfl⟩
    have R : (r e : ℝ) + 1 ≤ k * δ := by
      rw [hδ]
      refine le_trans ?_ (B.dens e he)
      exact_mod_cast (r2 e he).2
    have r0 : (0 : ℝ) ≤ r e := Nat.cast_nonneg _
    have key : ∀ {l t p : ℝ}, 0 < l → Q.L ≤ 2 * A * l → δ ≤ t - p → δ ≤ p + Q.L - t → (mk e).q ≤ p + Q.L - t → p ≤ t → t ≤ p + Q.L →
        (6 * (r e : ℝ) + 10) + 1 ≤ l / Q.L * (3 / 4 * (t - p)) ∧ (6 * (r e : ℝ) + 10) + (mk e).n ≤ l / Q.L * (3 / 4 * (p + Q.L - t)) := by
      intro l t p hl hl' d1 d2 d3 t1 t2
      have hlL : 1 / (2 * A) ≤ l / Q.L := by
        rw [div_le_div_iff₀ (by positivity) hL]; linarith
      have hs : 0 < l / Q.L := by positivity
      have hδ0 : 0 < δ := by
        by_contra hh
        have hk0 : k ≤ 1 / 100 := by
          by_contra hk'
          have : 100 * A * k > 1 := by nlinarith
          linarith
        rcases le_total 0 k with h' | h'
        · have : k * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h' (not_lt.1 hh)
          linarith
        · -- the distance is not negative
          have : (mk e).q ≤ δ := by
            rw [hδ]; unfold cdist
            cases σ <;> obtain ⟨c1, c2, c3, c4⟩ := o <;> rw [c1] <;> simp only [if_true, if_false, Bool.false_eq_true] <;> exact le_min (by linarith) (by linarith)
          linarith
      have k1 : 50 * k ≤ l / Q.L := by
        refine le_trans ?_ hlL
        rw [le_div_iff₀ (by positivity)]; linarith
      have k2 : 50 * (k * δ) ≤ l / Q.L * δ := by
        calc 50 * (k * δ) = (50 * k) * δ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right k1 hδ0.le
      have k3 : l / Q.L * δ ≤ l / Q.L * (t - p) := mul_le_mul_of_nonneg_left d1 hs.le
      have k4 : l / Q.L * δ ≤ l / Q.L * (p + Q.L - t) := mul_le_mul_of_nonneg_left d2 hs.le
      have k5 := nn q1 n1 hl'
      have k6 : (mk e).q * l / (2 * Q.L) ≤ 1 / 2 * (l / Q.L * (p + Q.L - t)) := by
        calc (mk e).q * l / (2 * Q.L) = 1 / 2 * (l / Q.L * (mk e).q) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d3 hs.le) (by norm_num)
      have e1 : l / Q.L * (3 / 4 * (t - p)) = 3 / 4 * (l / Q.L * (t - p)) := by ring
      have e2 : l / Q.L * (3 / 4 * (p + Q.L - t)) = 3 / 4 * (l / Q.L * (p + Q.L - t)) := by ring
      rw [e1, e2]
      constructor <;> linarith
    simp only
    rw [o.cpin hL]
    cases σ
    · obtain ⟨c1, c2, c3, c4⟩ := o
      unfold cdist at hδ; rw [c1] at hδ; simp only [if_true] at hδ
      obtain ⟨m1, m2⟩ := key h0' hh (t := (mk e).y) (p := Q.y) (hδ ▸ min_le_left _ _) (hδ ▸ min_le_right _ _) (by linarith) (by linarith) (by linarith)
      exact far_side Z.fl Z.fb Z.ft h0 h1 Z.l0 Z.b0 Z.l6 Z.t6 hL h0' (by simp only; linarith) m1 m2 (by linarith) (by linarith) (by positivity)
    · obtain ⟨c1, c2, c3, c4⟩ := o
      unfold cdist at hδ; rw [c1] at hδ; simp only [if_true] at hδ
      obtain ⟨m1, m2⟩ := key h0' hh (t := (mk e).y) (p := Q.y) (hδ ▸ min_le_left _ _) (hδ ▸ min_le_right _ _) (by linarith) (by linarith) (by linarith)
      exact far_side Z.fr Z.fb Z.ft h0 h1 Z.r2 Z.b2 Z.r4 Z.t4 hL h0' (by simp only; linarith) m1 m2 (by linarith) (by linarith) (by positivity)
    · obtain ⟨c1, c2, c3, c4⟩ := o
      unfold cdist at hδ; rw [c1] at hδ; simp only [if_false, Bool.false_eq_true] at hδ
      obtain ⟨m1, m2⟩ := key w0 hw (t := (mk e).x) (p := Q.x) (hδ ▸ min_le_left _ _) (hδ ▸ min_le_right _ _) (by linarith) (by linarith) (by linarith)
      exact far_side (a := (z.y0, z.x0)) (b := (z.y2, z.x2)) Z.fb Z.fl Z.fr h0 h1 Z.b0 Z.l0 Z.b2 Z.r2 hL w0 (by simp only; linarith) m1 m2 (by linarith) (by linarith) (by positivity)
    · obtain ⟨c1, c2, c3, c4⟩ := o
      unfold cdist at hδ; rw [c1] at hδ; simp only [if_false, Bool.false_eq_true] at hδ
      obtain ⟨m1, m2⟩ := key w0 hw (t := (mk e).x) (p := Q.x) (hδ ▸ min_le_left _ _) (hδ ▸ min_le_right _ _) (by linarith) (by linarith) (by linarith)
      exact far_side (a := (z.y6, z.x6)) (b := (z.y4, z.x4)) Z.ft Z.fl Z.fr h0 h1 Z.t6 Z.l6 Z.t4 Z.r4 hL w0 (by simp only; linarith) m1 m2 (by linarith) (by linarith) (by positivity)

end

end PlanarLayout
