import conjectures.planar_layout_area.Region

/-! A closed track at a given depth. -/

namespace PlanarLayout

open Reg

/-- the lattice points at depth between `t` and `t + 3` -/
def Reg.ann (V : Reg) (t : ℝ) : Set (ℤ × ℤ) := {p | p ∈ (V.shrink t).lat ∧ p ∉ (V.shrink (t + 3)).lat}

theorem Reg.ann_swap {V : Reg} {t : ℝ} : {a : ℤ × ℤ | a.swap ∈ V.ann t} = V.swap.ann t := by
  ext p
  simp only [ann, Set.mem_ofPred_eq]
  rw [← mem_lat_swap, ← mem_lat_swap]; rfl

variable {V : Reg} {lam x0 x1 y0 y1 η t : ℝ}

/-- One steep side of the track, between two corners. -/
theorem rail_side (hB : V.Box lam x0 x1 y0 y1 η) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 10) (ht : 0 ≤ t) (hh : 2 * η + 2 * t + 20 ≤ y1 - y0)
    {f : ℝ → ℝ} (hf : Flat lam f)
    (hside : ∀ x y : ℝ, |x - f y| ≤ 1 → V.l y + t < x ∧ x ≤ V.r y - t ∧ ¬ (V.l y + (t + 3) < x ∧ x ≤ V.r y - (t + 3)))
    {xa ya xb yb : ℤ} (a1 : |(xa : ℝ) - f ya| ≤ 1) (a2 : |(ya : ℝ) - (V.b xa + t + 3 / 2)| ≤ 1)
    (b1 : |(xb : ℝ) - f yb| ≤ 1) (b2 : |(yb : ℝ) - (V.t xb - t - 3 / 2)| ≤ 1) :
    Joined (V.ann t) (xa, ya) (xb, yb) ∧
    ∀ x y : ℤ, ∀ u : ℝ, |u - f y| ≤ t + 2 → V.b u + 2 * t + 10 ≤ y → (y : ℝ) ≤ V.t u - 2 * t - 10 → |(x : ℝ) - f y| ≤ 1 → Joined (V.ann t) (xa, ya) (x, y) := by
  have hbb := hB.hb xa
  have htt := hB.ht xb
  have hab : ya ≤ yb := by
    rw [abs_le] at a2 b2
    have : (ya : ℝ) ≤ yb := by linarith [a2.1, a2.2, b2.1, b2.2, hbb.1, hbb.2, htt.1, htt.2]
    exact_mod_cast this
  have hS : ∀ x y : ℤ, ya ≤ y → y ≤ yb → |(x : ℝ) - f y| ≤ 1 → (x, y) ∈ V.ann t := by
    intro x y h2 h3 hx
    obtain ⟨s1, s2, s3⟩ := hside x y hx
    have h2' : (ya : ℝ) ≤ y := by exact_mod_cast h2
    have h3' : (y : ℝ) ≤ yb := by exact_mod_cast h3
    have k1 := hf y ya
    have k2 := hf y yb
    have k3 := hB.fb x xa
    have k4 := hB.ft x xb
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y : ℝ) - ya)] at k1
    rw [abs_of_nonpos (by linarith : (y : ℝ) - yb ≤ 0)] at k2
    have e1 : |(x : ℝ) - xa| ≤ 2 + ((y : ℝ) - ya) := by
      have : lam * ((y : ℝ) - ya) ≤ ((y : ℝ) - ya) := by nlinarith
      rw [abs_le] at *; constructor <;> linarith [hx.1, hx.2, a1.1, a1.2, k1.1, k1.2]
    have e2 : |(x : ℝ) - xb| ≤ 2 + ((yb : ℝ) - y) := by
      have : lam * (-((y : ℝ) - yb)) ≤ ((yb : ℝ) - y) := by nlinarith
      rw [abs_le] at *; constructor <;> linarith [hx.1, hx.2, b1.1, b1.2, k2.1, k2.2]
    have e3 : lam * |(x : ℝ) - xa| ≤ 1 / 10 * (2 + ((y : ℝ) - ya)) := by nlinarith [abs_nonneg ((x : ℝ) - xa)]
    have e4 : lam * |(x : ℝ) - xb| ≤ 1 / 10 * (2 + ((yb : ℝ) - y)) := by nlinarith [abs_nonneg ((x : ℝ) - xb)]
    rw [abs_le] at a2 b2 k3 k4
    refine ⟨⟨⟨s1, s2⟩, ?_, ?_⟩, fun h => s3 h.1⟩
    · change V.b x + t < y
      linarith [a2.1, k3.2]
    · change (y : ℝ) ≤ V.t x - t
      linarith [b2.2, k4.1]
  refine ⟨rail hf (by linarith) hab hS a1 b1, fun x y u hu h2 h3 hx => ?_⟩
  have k1 := hf y ya
  have k2 := hf y yb
  have k3 := hB.fb u xa
  have k4 := hB.ft u xb
  have h4 : ya ≤ y := by
    by_contra hc
    push Not at hc
    have hc' : (y : ℝ) < ya := by exact_mod_cast hc
    rw [abs_of_nonpos (by linarith : (y : ℝ) - ya ≤ 0)] at k1
    have e1 : |u - xa| ≤ t + 3 + 1 / 10 * ((ya : ℝ) - y) := by
      have : lam * (-((y : ℝ) - ya)) ≤ 1 / 10 * ((ya : ℝ) - y) := by nlinarith
      rw [abs_le] at *; constructor <;> linarith [hu.1, hu.2, a1.1, a1.2, k1.1, k1.2]
    have e3 : lam * |u - xa| ≤ 1 / 10 * (t + 3 + 1 / 10 * ((ya : ℝ) - y)) := by nlinarith [abs_nonneg (u - xa)]
    rw [abs_le] at a2 k3
    linarith [a2.2, k3.1]
  have h5 : y ≤ yb := by
    by_contra hc
    push Not at hc
    have hc' : (yb : ℝ) < y := by exact_mod_cast hc
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y : ℝ) - yb)] at k2
    have e1 : |u - xb| ≤ t + 3 + 1 / 10 * ((y : ℝ) - yb) := by
      have : lam * ((y : ℝ) - yb) ≤ 1 / 10 * ((y : ℝ) - yb) := by nlinarith
      rw [abs_le] at *; constructor <;> linarith [hu.1, hu.2, b1.1, b1.2, k2.1, k2.2]
    have e3 : lam * |u - xb| ≤ 1 / 10 * (t + 3 + 1 / 10 * ((y : ℝ) - yb)) := by nlinarith [abs_nonneg (u - xb)]
    rw [abs_le] at b2 k4
    linarith [b2.1, k4.2]
  exact rail hf (by linarith) h4 (fun x z h h' => hS x z h (h'.trans h5)) a1 hx

theorem flat_add {lam c : ℝ} {f : ℝ → ℝ} (hf : Flat lam f) : Flat lam (fun y => f y + c) := by
  intro u v; have := hf u v; simpa using this

/-- The track at depth `t` is connected, and passes every line that enters the region far from the corners. -/
theorem track (hB : V.Box lam x0 x1 y0 y1 η) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 10) (ht : 0 ≤ t) (hw : 2 * η + 2 * t + 20 ≤ x1 - x0) (hh : 2 * η + 2 * t + 20 ≤ y1 - y0) :
    ∃ p0 : ℤ × ℤ,
      (∀ x y : ℤ, V.b (V.l y) + 2 * t + 10 ≤ y → (y : ℝ) ≤ V.t (V.l y) - 2 * t - 10 → |(x : ℝ) - (V.l y + t + 3 / 2)| ≤ 1 → Joined (V.ann t) p0 (x, y)) ∧
      (∀ x y : ℤ, V.b (V.r y) + 2 * t + 10 ≤ y → (y : ℝ) ≤ V.t (V.r y) - 2 * t - 10 → |(x : ℝ) - (V.r y - t - 3 / 2)| ≤ 1 → Joined (V.ann t) p0 (x, y)) ∧
      (∀ x y : ℤ, V.l (V.b x) + 2 * t + 10 ≤ x → (x : ℝ) ≤ V.r (V.b x) - 2 * t - 10 → |(y : ℝ) - (V.b x + t + 3 / 2)| ≤ 1 → Joined (V.ann t) p0 (x, y)) ∧
      (∀ x y : ℤ, V.l (V.t x) + 2 * t + 10 ≤ x → (x : ℝ) ≤ V.r (V.t x) - 2 * t - 10 → |(y : ℝ) - (V.t x - t - 3 / 2)| ≤ 1 → Joined (V.ann t) p0 (x, y)) := by
  let fl : ℝ → ℝ := fun y => V.l y + (t + 3 / 2)
  let fr : ℝ → ℝ := fun y => V.r y + (-t - 3 / 2)
  let fb : ℝ → ℝ := fun x => V.b x + (t + 3 / 2)
  let ft : ℝ → ℝ := fun x => V.t x + (-t - 3 / 2)
  have Fl : Flat lam fl := flat_add hB.fl
  have Fr : Flat lam fr := flat_add hB.fr
  have Fb : Flat lam fb := flat_add hB.fb
  have Ft : Flat lam ft := flat_add hB.ft
  have h2 : lam ≤ 1 / 2 := by linarith
  have rew1 : ∀ z c : ℝ, c + (t + 3 / 2) = c + t + 3 / 2 := fun _ _ => by ring
  have rew2 : ∀ z c : ℝ, c + (-t - 3 / 2) = c - t - 3 / 2 := fun _ _ => by ring
  obtain ⟨x00, y00, a1, a2⟩ := corner Fl Fb h0 h2
  obtain ⟨x01, y01, b1, b2⟩ := corner Fl Ft h0 h2
  obtain ⟨x10, y10, c1, c2⟩ := corner Fr Fb h0 h2
  obtain ⟨x11, y11, d1, d2⟩ := corner Fr Ft h0 h2
  have sl : ∀ x y : ℝ, |x - fl y| ≤ 1 → V.l y + t < x ∧ x ≤ V.r y - t ∧ ¬ (V.l y + (t + 3) < x ∧ x ≤ V.r y - (t + 3)) := by
    intro x y h
    have := hB.hl y; have := hB.hr y
    rw [abs_le] at h; simp only [fl] at h
    refine ⟨by linarith, by linarith, fun h' => by linarith [h'.1]⟩
  have sr : ∀ x y : ℝ, |x - fr y| ≤ 1 → V.l y + t < x ∧ x ≤ V.r y - t ∧ ¬ (V.l y + (t + 3) < x ∧ x ≤ V.r y - (t + 3)) := by
    intro x y h
    have := hB.hl y; have := hB.hr y
    rw [abs_le] at h; simp only [fr] at h
    refine ⟨by linarith, by linarith, fun h' => by linarith [h'.2]⟩
  have hB' := hB.swap
  have sb : ∀ x y : ℝ, |x - fb y| ≤ 1 → V.swap.l y + t < x ∧ x ≤ V.swap.r y - t ∧ ¬ (V.swap.l y + (t + 3) < x ∧ x ≤ V.swap.r y - (t + 3)) := by
    intro x y h
    have := hB'.hl y; have := hB'.hr y
    rw [abs_le] at h; simp only [fb] at h
    refine ⟨by simp only [Reg.swap] at *; linarith, by simp only [Reg.swap] at *; linarith, fun h' => by have := h'.1; simp only [Reg.swap] at *; linarith⟩
  have st : ∀ x y : ℝ, |x - ft y| ≤ 1 → V.swap.l y + t < x ∧ x ≤ V.swap.r y - t ∧ ¬ (V.swap.l y + (t + 3) < x ∧ x ≤ V.swap.r y - (t + 3)) := by
    intro x y h
    have := hB'.hl y; have := hB'.hr y
    rw [abs_le] at h; simp only [ft] at h
    refine ⟨by simp only [Reg.swap] at *; linarith, by simp only [Reg.swap] at *; linarith, fun h' => by have := h'.2; simp only [Reg.swap] at *; linarith⟩
  have L := rail_side hB h0 h1 ht hh Fl sl a1 (by rw [← rew1 0]; exact a2) b1 (by rw [← rew2 0]; exact b2)
  have R := rail_side hB h0 h1 ht hh Fr sr c1 (by rw [← rew1 0]; exact c2) d1 (by rw [← rew2 0]; exact d2)
  have B := rail_side hB' h0 h1 ht hw Fb sb a2 (by rw [← rew1 0]; exact a1) c2 (by rw [← rew2 0]; exact c1)
  have T := rail_side hB' h0 h1 ht hw Ft st b2 (by rw [← rew1 0]; exact b1) d2 (by rw [← rew2 0]; exact d1)
  have sw : ∀ {a b c d : ℤ}, Joined (V.swap.ann t) (a, b) (c, d) → Joined (V.ann t) (b, a) (d, c) := by
    intro a b c d h
    have := h.swap
    rwa [Reg.ann_swap] at this
  have abs3 : ∀ u c : ℝ, |u - (u + (t + 3 / 2))| ≤ t + 2 ∧ |u - (u + (-t - 3 / 2))| ≤ t + 2 := by
    intro u c; constructor <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨(x00, y00), ?_, ?_, ?_, ?_⟩
  · intro x y h3 h4 h5
    exact L.2 x y (V.l y) (abs3 _ 0).1 h3 h4 (by rw [← rew1 0] at h5; exact h5)
  · intro x y h3 h4 h5
    exact (sw B.1).trans (R.2 x y (V.r y) (abs3 _ 0).2 h3 h4 (by rw [← rew2 0] at h5; exact h5))
  · intro x y h3 h4 h5
    exact sw (B.2 y x (V.b x) (abs3 _ 0).1 h3 h4 (by rw [← rew1 0] at h5; exact h5))
  · intro x y h3 h4 h5
    exact L.1.trans (sw (T.2 y x (V.t x) (abs3 _ 0).2 h3 h4 (by rw [← rew2 0] at h5; exact h5)))

end PlanarLayout
