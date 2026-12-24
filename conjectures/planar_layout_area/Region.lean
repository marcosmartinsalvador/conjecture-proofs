import conjectures.planar_layout_area.Basic

/-! Regions of the chip between four flat curves, and tracks inside them. -/

namespace PlanarLayout

/-- A region: `l y < x ≤ r y` and `b x < y ≤ t x`. -/
structure Reg where
  l : ℝ → ℝ
  r : ℝ → ℝ
  b : ℝ → ℝ
  t : ℝ → ℝ

namespace Reg

/-- real points -/
def pts (V : Reg) : Set (ℝ × ℝ) := {p | (V.l p.2 < p.1 ∧ p.1 ≤ V.r p.2) ∧ (V.b p.1 < p.2 ∧ p.2 ≤ V.t p.1)}

/-- lattice points -/
def lat (V : Reg) : Set (ℤ × ℤ) := {p | (V.l p.2 < p.1 ∧ p.1 ≤ V.r p.2) ∧ (V.b p.1 < p.2 ∧ p.2 ≤ V.t p.1)}

def swap (V : Reg) : Reg := ⟨V.b, V.t, V.l, V.r⟩

/-- the region at depth `d` -/
def shrink (V : Reg) (d : ℝ) : Reg := ⟨fun y => V.l y + d, fun y => V.r y - d, fun x => V.b x + d, fun x => V.t x - d⟩

theorem mem_lat_swap {V : Reg} {p : ℤ × ℤ} : p ∈ V.swap.lat ↔ p.swap ∈ V.lat := by
  simp only [lat, swap, Set.mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]; tauto

/-- a flat curve -/
def Flat (lam : ℝ) (f : ℝ → ℝ) : Prop := ∀ u v, |f u - f v| ≤ lam * |u - v|

/-- The sides are flat and stay within `η` of the sides of the box. -/
structure Box (V : Reg) (lam x0 x1 y0 y1 η : ℝ) : Prop where
  fl : Flat lam V.l
  fr : Flat lam V.r
  fb : Flat lam V.b
  ft : Flat lam V.t
  hl : ∀ y, x0 ≤ V.l y ∧ V.l y ≤ x0 + η
  hr : ∀ y, x1 - η ≤ V.r y ∧ V.r y ≤ x1
  hb : ∀ x, y0 ≤ V.b x ∧ V.b x ≤ y0 + η
  ht : ∀ x, y1 - η ≤ V.t x ∧ V.t x ≤ y1

theorem Box.swap {V : Reg} {lam x0 x1 y0 y1 η : ℝ} (h : V.Box lam x0 x1 y0 y1 η) : V.swap.Box lam y0 y1 x0 x1 η :=
  ⟨h.fb, h.ft, h.fl, h.fr, h.hb, h.ht, h.hl, h.hr⟩

end Reg

open Reg

theorem GridStep.swap {p q : ℤ × ℤ} (h : GridStep p q) : GridStep p.swap q.swap := by
  unfold GridStep at *; simp only [Prod.fst_swap, Prod.snd_swap]; omega

theorem Joined.swap {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ} (h : Joined S p q) : Joined {a | a.swap ∈ S} p.swap q.swap := by
  obtain ⟨h0, h⟩ := h
  refine ⟨by simpa using h0, ?_⟩
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1.swap, by simpa using hbc.2⟩

/-- nearest integer -/
theorem near (z : ℝ) : ∃ n : ℤ, |(n : ℝ) - z| ≤ 1 / 2 := ⟨round z, by rw [abs_sub_comm]; exact abs_sub_round z⟩

/-- Moving along a flat curve. -/
theorem rail {S : Set (ℤ × ℤ)} {lam : ℝ} {f : ℝ → ℝ} (hf : Flat lam f) (hlam : lam ≤ 1 / 2) {y1 y2 : ℤ} (h12 : y1 ≤ y2)
    (hS : ∀ x y : ℤ, y1 ≤ y → y ≤ y2 → |(x : ℝ) - f y| ≤ 1 → (x, y) ∈ S) {x1 x2 : ℤ} (h1 : |(x1 : ℝ) - f y1| ≤ 1) (h2 : |(x2 : ℝ) - f y2| ≤ 1) :
    Joined S (x1, y1) (x2, y2) := by
  have hrow : ∀ (y x x' : ℤ), y1 ≤ y → y ≤ y2 → |(x : ℝ) - f y| ≤ 1 → |(x' : ℝ) - f y| ≤ 1 → Joined S (x, y) (x', y) := by
    intro y x x' hy hy' hx hx'
    refine Joined.row fun z hz hz' => hS z y hy hy' ?_
    rw [abs_le] at *
    have a1 : ((min x x' : ℤ) : ℝ) ≤ z := by exact_mod_cast hz
    have a2 : (z : ℝ) ≤ ((max x x' : ℤ) : ℝ) := by exact_mod_cast hz'
    push_cast at a1 a2
    constructor
    · have : f y - 1 ≤ min (x : ℝ) x' := le_min (by linarith) (by linarith)
      linarith
    · have : max (x : ℝ) x' ≤ f y + 1 := max_le (by linarith) (by linarith)
      linarith
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y2 = y1 + n := ⟨(y2 - y1).toNat, by omega⟩
  have key : ∀ m : ℕ, m ≤ n → ∀ x : ℤ, |(x : ℝ) - f ((y1 + m : ℤ) : ℝ)| ≤ 1 → Joined S (x1, y1) (x, y1 + m) := by
    intro m
    induction m with
    | zero => intro _ x hx; simpa using hrow y1 x1 x le_rfl (by omega) h1 (by simpa using hx)
    | succ m ih =>
      intro hm x hx
      obtain ⟨z, hz⟩ := near (f ((y1 + m : ℤ) : ℝ))
      have h3 := hf ((y1 + m : ℤ) : ℝ) ((y1 + (m + 1 : ℕ) : ℤ) : ℝ)
      have h4 : |(((y1 + m : ℤ) : ℝ)) - ((y1 + (m + 1 : ℕ) : ℤ) : ℝ)| = 1 := by
        push_cast
        rw [show ((y1 : ℝ) + m - (y1 + (m + 1))) = -1 by ring]; norm_num
      rw [h4, mul_one] at h3
      have h5 : |(z : ℝ) - f ((y1 + (m + 1 : ℕ) : ℤ) : ℝ)| ≤ 1 := by
        rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, hz.1, hz.2]
      refine ((ih (by omega) z (hz.trans (by norm_num))).step ?_ (hS _ _ (by omega) (by omega) h5)).trans (hrow _ z x (by omega) (by omega) h5 hx)
      left; exact ⟨rfl, Or.inl (by push_cast; ring)⟩
  exact key n le_rfl x2 h2

/-- Two flat curves, one steep and one level, meet; a lattice point near the meeting point. -/
theorem corner {lam : ℝ} {f g : ℝ → ℝ} (hf : Flat lam f) (hg : Flat lam g) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) :
    ∃ x y : ℤ, |(x : ℝ) - f y| ≤ 1 ∧ |(y : ℝ) - g x| ≤ 1 := by
  have hc : ContractingWith (1 / 2) (fun y => g (f y)) := by
    refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    calc |g (f u) - g (f v)| ≤ lam * |f u - f v| := hg _ _
      _ ≤ lam * (lam * |u - v|) := by gcongr; exact hf _ _
      _ ≤ 1 / 2 * |u - v| := by
        have := abs_nonneg (u - v)
        nlinarith [mul_nonneg h0 this, mul_nonneg h0 (mul_nonneg h0 this)]
  obtain ⟨y, hy⟩ : ∃ y, g (f y) = y := ⟨_, hc.fixedPoint_isFixedPt⟩
  obtain ⟨m, hm⟩ := near (f y)
  obtain ⟨n, hn⟩ := near y
  refine ⟨m, n, ?_, ?_⟩
  · have := hf n y
    have h2 : lam * |(n : ℝ) - y| ≤ 1 / 4 := by nlinarith [abs_nonneg ((n : ℝ) - y)]
    calc |(m : ℝ) - f n| = |((m : ℝ) - f y) - (f n - f y)| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ 1 := by linarith
  · have := hg m (f y)
    rw [hy] at this
    have h2 : lam * |(m : ℝ) - f y| ≤ 1 / 4 := by nlinarith [abs_nonneg ((m : ℝ) - f y)]
    calc |(n : ℝ) - g m| = |((n : ℝ) - y) - (g m - y)| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ 1 := by linarith

end PlanarLayout
