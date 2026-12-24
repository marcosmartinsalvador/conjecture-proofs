import conjectures.planar_layout_area.Canon
import conjectures.planar_layout_area.Frame4
import conjectures.planar_layout_area.Fits

/-! Frames stretched by a diagonal map, and canonical pins that are good. -/

noncomputable section

namespace PlanarLayout

open Reg

namespace Fr

/-- stretch by `α` in one direction and by `1/α` in the other -/
def scale (z : Fr) (α : ℝ) : Fr := ⟨α * z.x0, z.y0 / α, α * z.x2, z.y2 / α, α * z.x4, z.y4 / α, α * z.x6, z.y6 / α, α * z.al, α * z.be, z.ga / α, z.ze / α⟩

theorem scale_area (z : Fr) {α : ℝ} (hα : 0 < α) : (z.scale α).area = z.area := by
  simp only [area, scale]; field_simp

theorem scale_kid (z : Fr) {α : ℝ} (s tL tR : ℝ) (r u : Bool) : (z.scale α).kid (α * s) (tL / α) (tR / α) r u = (z.kid s tL tR r u).scale α := by
  cases r <;> cases u <;> simp only [kid, scale, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy] <;> ext <;> simp only [] <;> ring

variable {z : Fr} {l e lam α A : ℝ}

theorem abs_le_add {a b c d x y : ℝ} (h1 : |a| ≤ x) (h2 : |b| ≤ y) (h : c = a + b) (hd : x + y ≤ d) : |c| ≤ d := by
  rw [h]; exact (abs_add_le _ _).trans (by linarith)

/-- the differences of the corners of a frame of small distortion -/
theorem corners (hP : z.Psi l ≤ e ^ 2) (he : 0 ≤ e) :
    |z.x6 - z.x0| ≤ 3 * e ∧ |z.x2 - z.x0 - l| ≤ 3 * e ∧ |z.x4 - z.x0 - l| ≤ 3 * e ∧ |z.y2 - z.y0| ≤ 3 * e ∧ |z.y6 - z.y0 - l| ≤ 3 * e ∧ |z.y4 - z.y0 - l| ≤ 3 * e ∧
      |z.al| ≤ e / 10 ∧ |z.be| ≤ e / 10 ∧ |z.ga| ≤ e / 10 ∧ |z.ze| ≤ e / 10 := by
  have q := hP
  have p1 := sq_nonneg (z.sxx l)
  have p2 := sq_nonneg z.sxy
  have p3 := sq_nonneg z.syx
  have p4 := sq_nonneg (z.syy l)
  have t1 := sq_nonneg z.tx
  have t2 := sq_nonneg z.ty
  have t3 := sq_nonneg z.al
  have t4 := sq_nonneg z.be
  have t5 := sq_nonneg z.ga
  have t6 := sq_nonneg z.ze
  unfold Psi Q at q
  have ae : ∀ {x : ℝ}, x ^ 2 ≤ e ^ 2 → |x| ≤ e := fun hx => abs_le_of_sq_le_sq hx he
  have ae' : ∀ {x : ℝ}, 100 * x ^ 2 ≤ e ^ 2 → |x| ≤ e / 10 := fun {x} hx => abs_le_of_sq_le_sq (by rw [div_pow]; linarith) (by linarith)
  have b1 := abs_le.1 (ae (x := z.sxx l) (by linarith))
  have b2 := abs_le.1 (ae (x := z.sxy) (by linarith))
  have b3 := abs_le.1 (ae (x := z.syx) (by linarith))
  have b4 := abs_le.1 (ae (x := z.syy l) (by linarith))
  have b5 := abs_le.1 (ae (x := z.tx) (by linarith))
  have b6 := abs_le.1 (ae (x := z.ty) (by linarith))
  have c1 := ae' (x := z.al) (by linarith)
  have c2 := ae' (x := z.be) (by linarith)
  have c3 := ae' (x := z.ga) (by linarith)
  have c4 := ae' (x := z.ze) (by linarith)
  have d1 := abs_le.1 c1
  have d2 := abs_le.1 c2
  have d3 := abs_le.1 c3
  have d4 := abs_le.1 c4
  unfold sxx at b1; unfold sxy at b2; unfold syx at b3; unfold syy at b4; unfold tx at b5; unfold ty at b6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, c1, c2, c3, c4⟩ <;> rw [abs_le] <;> constructor <;>
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]

theorem scale_nr (hP : z.Psi l ≤ e ^ 2) (he : 0 ≤ e) (hl : 0 < l) (hel : 300 * e ≤ l) (hα : 0 < α) : (z.scale α).Nr (α * z.x0) (z.y0 / α) (α * l) (l / α) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := corners hP he
  have m : ∀ {a b : ℝ}, |b| ≤ 3 * e → a = α * b → |a| ≤ α * l / 100 := by
    intro a b h1 h2
    rw [h2, abs_mul, abs_of_pos hα, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hα.le
  have d : ∀ {a b : ℝ}, |b| ≤ 3 * e → a = b / α → |a| ≤ l / α / 100 := by
    intro a b h1 h2
    rw [h2, abs_div, abs_of_pos hα, div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) hα.le
  constructor <;> (try simp only [scale])
  · positivity
  · positivity
  · rw [sub_self, abs_zero]; positivity
  · exact m c1 (by ring)
  · exact m (c8.trans (by linarith)) rfl
  · exact m c2 (by ring)
  · exact m c3 (by ring)
  · exact m (c7.trans (by linarith)) rfl
  · rw [sub_self, abs_zero]; positivity
  · exact d c4 (by ring)
  · exact d (c9.trans (by linarith)) rfl
  · exact d c5 (by ring)
  · exact d c6 (by ring)
  · exact d (c10.trans (by linarith)) rfl

theorem scale_fl (hP : z.Psi l ≤ e ^ 2) (he : 0 ≤ e) (hl : 0 < l) (hel : 300 * e ≤ l) (hA : 1 ≤ A) (hα : 1 ≤ A * α) (hα' : α ≤ A) (hlam : 10 * A ^ 2 * e ≤ lam * l) (h0 : 0 ≤ lam) : (z.scale α).Fl lam := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := corners hP he
  have a0 : 0 < α := by by_contra h; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (neg_nonneg.2 (not_lt.1 h))]
  have b2 := abs_le.1 c2; have b3 := abs_le.1 c3; have b1 := abs_le.1 c1; have b4 := abs_le.1 c4; have b5 := abs_le.1 c5; have b6 := abs_le.1 c6
  have s1 : α ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ a0.le hα' 2
  have s2 : 1 ≤ A ^ 2 * α ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ hα
  -- a steep side
  have st : ∀ {u v p q k : ℝ}, |v - u| ≤ 6 * e → |k| ≤ e / 10 → l * (9 / 10) ≤ q - p → |α * v - α * u| + 2 * |α * k| ≤ lam * (q / α - p / α) := by
    intro u v p q k h1 h2 h3
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos a0, ← sub_div, ← mul_div_assoc, le_div_iff₀ a0]
    have : (α * |v - u| + 2 * (α * |k|)) * α = α ^ 2 * (|v - u| + 2 * |k|) := by ring
    rw [this]
    calc α ^ 2 * (|v - u| + 2 * |k|) ≤ A ^ 2 * (|v - u| + 2 * |k|) := mul_le_mul_of_nonneg_right s1 (by positivity)
      _ ≤ A ^ 2 * (9 * e) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 9 / 10 * (10 * A ^ 2 * e) := by ring
      _ ≤ 9 / 10 * (lam * l) := mul_le_mul_of_nonneg_left hlam (by norm_num)
      _ = lam * (l * (9 / 10)) := by ring
      _ ≤ lam * (q - p) := mul_le_mul_of_nonneg_left h3 h0
  -- a level side
  have lv : ∀ {u v p q k : ℝ}, |v - u| ≤ 6 * e → |k| ≤ e / 10 → l * (9 / 10) ≤ q - p → |v / α - u / α| + 2 * |k / α| ≤ lam * (α * q - α * p) := by
    intro u v p q k h1 h2 h3
    rw [← sub_div, abs_div, abs_div, abs_of_pos a0, ← mul_div_assoc, ← add_div, div_le_iff₀ a0]
    calc |v - u| + 2 * |k| ≤ 9 * e := by linarith
      _ ≤ (A ^ 2 * α ^ 2) * (9 * e) := le_mul_of_one_le_left (by linarith) s2
      _ = α ^ 2 * (9 / 10 * (10 * A ^ 2 * e)) := by ring
      _ ≤ α ^ 2 * (9 / 10 * (lam * l)) := by gcongr
      _ = α ^ 2 * (lam * (l * (9 / 10))) := by ring
      _ ≤ α ^ 2 * (lam * (q - p)) := by gcongr
      _ = _ := by ring
  have dv : ∀ {p q : ℝ}, p < q → p / α < q / α := fun h => div_lt_div_of_pos_right h a0
  have mu : ∀ {p q : ℝ}, p < q → α * p < α * q := fun h => mul_lt_mul_of_pos_left h a0
  constructor <;> simp only [scale]
  · exact dv (by linarith)
  · exact dv (by linarith)
  · exact mu (by linarith)
  · exact mu (by linarith)
  · exact st (c1.trans (by linarith)) c8 (by linarith)
  · exact st (abs_le.2 ⟨by linarith, by linarith⟩) c7 (by linarith)
  · exact lv (c4.trans (by linarith)) c9 (by linarith)
  · exact lv (abs_le.2 ⟨by linarith, by linarith⟩) c10 (by linarith)

end Fr

/-- An order of the edges by a real number. -/
theorem exists_rank {α : Type*} [DecidableEq α] (B : Finset α) (δ : α → ℝ) :
    ∃ r : α → ℕ, (∀ e ∈ B, ∀ e' ∈ B, r e = r e' → e = e') ∧ ∀ e ∈ B, r e < B.card ∧ r e + 1 ≤ (B.filter fun e' => δ e' ≤ δ e).card := by
  classical
  let f : α → ℕ := fun a => B.toList.idxOf a
  have f2 : ∀ a ∈ B, ∀ b ∈ B, f a = f b → a = b := fun a ha b hb hab => (List.idxOf_inj (Finset.mem_toList.2 ha)).1 hab
  let R : α → α → Prop := fun a b => δ a < δ b ∨ (δ a = δ b ∧ f a < f b)
  let r : α → ℕ := fun e => (B.filter fun e' => R e' e).card
  have irr : ∀ a, ¬ R a a := by rintro a (h | ⟨-, h⟩) <;> exact absurd h (lt_irrefl _)
  have tr : ∀ a b c, R a b → R b c → R a c := by
    rintro a b c (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact Or.inl (h.trans k)
    · exact Or.inl (k ▸ h)
    · exact Or.inl (h ▸ k)
    · exact Or.inr ⟨h.trans k, h'.trans k'⟩
  have lt : ∀ a ∈ B, ∀ b, R a b → r a < r b := by
    intro a ha b hab
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, tr _ _ _ hx.2 hab⟩
    · exact irr a (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨ha, hab⟩))).2
  refine ⟨r, fun e he e' he' h => ?_, fun e he => ⟨?_, ?_⟩⟩
  · by_contra hne
    rcases lt_trichotomy (δ e) (δ e') with h1 | h1 | h1
    · exact absurd h (lt e he e' (Or.inl h1)).ne
    · rcases lt_trichotomy (f e) (f e') with h2 | h2 | h2
      · exact absurd h (lt e he e' (Or.inr ⟨h1, h2⟩)).ne
      · exact hne (f2 e he e' he' h2)
      · exact absurd h (lt e' he' e (Or.inr ⟨h1.symm, h2⟩)).ne'
    · exact absurd h (lt e' he' e (Or.inl h1)).ne'
  · exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => irr e (Finset.mem_filter.1 (h he)).2⟩
  · have : (B.filter fun e' => R e' e) ⊂ B.filter fun e' => δ e' ≤ δ e := by
      refine ⟨fun x hx => ?_, fun h => ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.elim (fun h => h.le) fun h => h.1.le⟩
      · exact irr e (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨he, le_rfl⟩))).2
    exact Finset.card_lt_card this

/-- the distance of a mark from the corners of the square -/
def cdist (Q : Sq) (m : Mark) : ℝ := if m.ver then min (m.y - Q.y) (Q.y + Q.L - m.y) else min (m.x - Q.x) (Q.x + Q.L - m.x)

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E}

/-- few marks near the corners -/
def Dens (G : Net N E) (mk : Sym2 N → Mark) (k : ℝ) (Q : Sq) (T : Finset N) : Prop :=
  ∀ e ∈ cut G T, (((cut G T).filter fun e' => cdist Q (mk e') ≤ cdist Q (mk e)).card : ℝ) ≤ k * cdist Q (mk e)

/-- a level curve and a steep curve through a corner: the distance to the corner is not lost -/
theorem far_num {lam : ℝ} {f g : ℝ → ℝ} (hf : Flat lam f) (hg : Flat lam g) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 4) {c : ℝ × ℝ} (e1 : f c.2 = c.1) (e2 : g c.1 = c.2) (y : ℝ) :
    |g (f y) - c.2| ≤ 1 / 16 * |y - c.2| := by
  have a1 : |f y - c.1| ≤ lam * |y - c.2| := by rw [← e1]; exact hf _ _
  have a2 : |g (f y) - c.2| ≤ lam * |f y - c.1| := by rw [← e2]; exact hg _ _
  calc |g (f y) - c.2| ≤ lam * (lam * |y - c.2|) := a2.trans (mul_le_mul_of_nonneg_left a1 h0)
    _ = (lam * lam) * |y - c.2| := by ring
    _ ≤ 1 / 16 * |y - c.2| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

theorem far_side {lam : ℝ} {f g1 g2 : ℝ → ℝ} (hf : Flat lam f) (hg1 : Flat lam g1) (hg2 : Flat lam g2) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 4) {a b : ℝ × ℝ}
    (e1 : f a.2 = a.1) (e2 : g1 a.1 = a.2) (e3 : f b.2 = b.1) (e4 : g2 b.1 = b.2) {t p L D : ℝ} {n : ℕ} (hL : 0 < L) {l : ℝ} (hl : 0 < l) (hab : l * (9 / 10) ≤ b.2 - a.2)
    (hD : D + 1 ≤ l / L * (3 / 4 * (t - p))) (hD' : D + n ≤ l / L * (3 / 4 * (p + L - t))) (t1 : p ≤ t) (t2 : t ≤ p + L) (hD0 : 0 ≤ D) :
    g1 (f ((⌊a.2 + (b.2 - a.2) * ((t - p) / L)⌋ + n : ℤ) : ℝ)) + D ≤ ((⌊a.2 + (b.2 - a.2) * ((t - p) / L)⌋ + n : ℤ) : ℝ) ∧
      ((⌊a.2 + (b.2 - a.2) * ((t - p) / L)⌋ + n : ℤ) : ℝ) ≤ g2 (f ((⌊a.2 + (b.2 - a.2) * ((t - p) / L)⌋ + n : ℤ) : ℝ)) - D := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((⌊a.2 + (b.2 - a.2) * ((t - p) / L)⌋ + n : ℤ) : ℝ) := ⟨_, rfl⟩
  rw [← hy]
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have i1 := Int.floor_le (a.2 + (b.2 - a.2) * ((t - p) / L))
  have i2 := Int.lt_floor_add_one (a.2 + (b.2 - a.2) * ((t - p) / L))
  have k1 : l / L * (9 / 10 * (t - p)) ≤ (b.2 - a.2) * ((t - p) / L) := by
    calc l / L * (9 / 10 * (t - p)) = l * (9 / 10) * ((t - p) / L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (div_nonneg (by linarith) hL.le)
  have k2 : l / L * (9 / 10 * (p + L - t)) ≤ (b.2 - a.2) * (1 - (t - p) / L) := by
    calc l / L * (9 / 10 * (p + L - t)) = l * (9 / 10) * ((p + L - t) / L) := by ring
      _ ≤ (b.2 - a.2) * ((p + L - t) / L) := mul_le_mul_of_nonneg_right hab (div_nonneg (by linarith) hL.le)
      _ = _ := by field_simp; ring
  have hlL : 0 < l / L := by positivity
  have y1 : l / L * (9 / 10 * (t - p)) - 1 ≤ y - a.2 := by rw [hy]; push_cast; linarith
  have y2 : l / L * (9 / 10 * (p + L - t)) - n ≤ b.2 - y := by rw [hy]; push_cast; linarith
  have p1 : 0 ≤ l / L * (t - p) := mul_nonneg hlL.le (by linarith)
  have p2 : 0 ≤ l / L * (p + L - t) := mul_nonneg hlL.le (by linarith)
  have q1 : l / L * (9 / 10 * (t - p)) = 9 / 10 * (l / L * (t - p)) := by ring
  have q2 : l / L * (3 / 4 * (t - p)) = 3 / 4 * (l / L * (t - p)) := by ring
  have q3 : l / L * (9 / 10 * (p + L - t)) = 9 / 10 * (l / L * (p + L - t)) := by ring
  have q4 : l / L * (3 / 4 * (p + L - t)) = 3 / 4 * (l / L * (p + L - t)) := by ring
  rw [q1] at y1; rw [q3] at y2; rw [q2] at hD; rw [q4] at hD'
  have r1 := far_num hf hg1 h0 h1 e1 e2 y
  have r2 := far_num hf hg2 h0 h1 e3 e4 y
  have s1 : 0 ≤ y - a.2 := by linarith
  have s2 : 0 ≤ b.2 - y := by linarith
  rw [abs_of_nonneg s1] at r1
  rw [abs_sub_comm y, abs_of_nonneg s2] at r2
  have u1 := (abs_le.1 r1).2
  have u2 := (abs_le.1 r2).1
  constructor <;> linarith

end PlanarLayout
