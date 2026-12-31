import conjectures.robot_wall_lower_bound.Boxes
import conjectures.robot_wall_lower_bound.Tower

/-! The good route in each scene. -/

namespace WallLower

open RobotWall Set

noncomputable section

/-- there is a free way from `p` to `q` of length at most `r` -/
def Rch (S : Scene) (p q : ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ γ : Path p q, (∀ t, γ t ∈ S.free) ∧ eVariationOn γ Set.univ ≤ ENNReal.ofReal r

namespace Rch

variable {S : Scene} {p q w : ℂ} {r r' : ℝ}

lemma mono (h : Rch S p q r) (hr : r ≤ r') : Rch S p q r' := by
  obtain ⟨h0, γ, h1, h2⟩ := h
  exact ⟨h0.trans hr, γ, h1, h2.trans (ENNReal.ofReal_le_ofReal hr)⟩

lemma trans (h : Rch S p q r) (h' : Rch S q w r') : Rch S p w (r + r') := by
  obtain ⟨h0, γ, h1, h2⟩ := h
  obtain ⟨h0', γ', h1', h2'⟩ := h'
  refine ⟨add_nonneg h0 h0', γ.trans γ', fun t => ?_, ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    · exact h1 _
    · exact h1' _
  · have hc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    let c : unitInterval := ⟨1 / 2, hc⟩
    have e : (Set.univ : Set unitInterval) = Iic c ∪ Ici c := Set.Iic_union_Ici.symm
    rw [e, eVariationOn.union _ (x := c) isGreatest_Iic isLeast_Ici,
      ENNReal.ofReal_add h0 h0']
    refine add_le_add (le_trans ?_ h2) (le_trans ?_ h2')
    · let φ : unitInterval → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
      have h3 : EqOn (γ.trans γ') (γ ∘ φ) (Iic c) := by
        intro t ht
        have ht' : (t : ℝ) ≤ 1 / 2 := ht
        rw [Path.trans_apply, dif_pos ht']
        simp only [Function.comp, φ]
        congr 1
        rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]
      rw [eVariationOn.congr h3]
      exact eVariationOn.comp_le_of_monotoneOn γ φ (fun x _ y _ hxy =>
        Set.monotone_projIcc zero_le_one (by have : (x : ℝ) ≤ y := hxy; linarith)) fun _ _ => trivial
    · let φ : unitInterval → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
      have h3 : EqOn (γ.trans γ') (γ' ∘ φ) (Ici c) := by
        intro t ht
        have ht' : 1 / 2 ≤ (t : ℝ) := ht
        rw [Path.trans_apply]
        simp only [Function.comp, φ]
        split_ifs with h4
        · have h5 : (t : ℝ) = 1 / 2 := le_antisymm h4 ht'
          have e1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h4⟩⟩ : unitInterval)
              = 1 := Subtype.ext (by simp only [h5]; norm_num)
          have e2 : Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) = (0 : unitInterval) := by
            rw [h5]; exact Set.projIcc_of_le_left zero_le_one (by norm_num)
          rw [e1, e2, γ.target, γ'.source]
        · congr 1
          rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]
      rw [eVariationOn.congr h3]
      exact eVariationOn.comp_le_of_monotoneOn γ' φ (fun x _ y _ hxy =>
        Set.monotone_projIcc zero_le_one (by have : (x : ℝ) ≤ y := hxy; linarith)) fun _ _ => trivial

/-- a straight way -/
lemma seg (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p + t * (q - p) ∈ S.free) : Rch S p q ‖q - p‖ := by
  let f : ℝ → ℂ := fun t => p + t * (q - p)
  let γ : Path p q :=
    { toFun := fun t => f t
      continuous_toFun := by simp only [f]; fun_prop
      source' := by simp [f]
      target' := by simp [f] }
  refine ⟨norm_nonneg _, γ, fun t => h t t.2.1 t.2.2, ?_⟩
  have hf : LipschitzWith ‖q - p‖₊ f := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, Real.dist_eq]
    have : f s - f t = ((s - t : ℝ) : ℂ) * (q - p) := by simp only [f]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]; rfl
  have h1 : eVariationOn (Subtype.val : unitInterval → ℝ) Set.univ ≤ ENNReal.ofReal 1 := by
    have h2 := MonotoneOn.eVariationOn_le (f := (Subtype.val : unitInterval → ℝ)) (s := Set.univ)
      (fun x _ y _ hxy => hxy) (Set.mem_univ 0) (Set.mem_univ 1)
    have h3 : (Set.univ : Set unitInterval) ∩ Icc 0 1 = Set.univ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => ⟨trivial, x.2.1, x.2.2⟩⟩
    rw [h3] at h2
    simpa using h2
  have h4 := hf.lipschitzOnWith (s := Set.univ) |>.comp_eVariationOn_le
    (g := (Subtype.val : unitInterval → ℝ)) (s := Set.univ) (fun _ _ => trivial)
  refine h4.trans ((mul_le_mul_right h1 _).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_one, mul_one]
  exact (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm

end Rch

/-- a point of the plane -/
def pt (x y : ℝ) : ℂ := ⟨x, y⟩

namespace Geo

variable {g : Geo} {B : ℤ → Str → Bool}

lemma hseg {x₁ x₂ y : ℝ} (hx : x₁ ≤ x₂)
    (h : ∀ x, x₁ ≤ x → x ≤ x₂ → pt x y ∈ (g.scn B).free) :
    Rch (g.scn B) (pt x₁ y) (pt x₂ y) (x₂ - x₁) := by
  have e : pt x₂ y - pt x₁ y = ((x₂ - x₁ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pt]
  have h1 := Rch.seg (S := g.scn B) (p := pt x₁ y) (q := pt x₂ y) (fun t h0 h1 => by
    have : pt x₁ y + t * (pt x₂ y - pt x₁ y) = pt (x₁ + t * (x₂ - x₁)) y := by
      apply Complex.ext <;> simp [pt]
    rw [this]
    refine h _ ?_ ?_ <;> nlinarith)
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
  exact h1

lemma vseg (m : ℤ) {x : ℝ} (hx : x = m) (y₁ y₂ : ℝ) :
    Rch (g.scn B) (pt x y₁) (pt x y₂) |y₂ - y₁| := by
  have e : pt x y₂ - pt x y₁ = ((y₂ - y₁ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [pt]
  have h1 := Rch.seg (S := g.scn B) (p := pt x y₁) (q := pt x y₂) (fun t h0 h1 => by
    refine g.free_int m ?_
    simp [pt, hx])
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

/-- along the bottom of a strip without boxes -/
lemma run_open {a : Str} (ha : g.W a) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (h : ∀ z : ℤ, x₁ < 2 * z + 2 → 2 * (z : ℝ) + 1 < x₂ → B z a = false) :
    Rch (g.scn B) (pt x₁ (g.bot a)) (pt x₂ (g.bot a)) (x₂ - x₁) := by
  have hV := g.hV
  refine hseg hx fun x h1 h2 => ?_
  by_cases hi : ∃ m : ℤ, x = m
  · obtain ⟨m, hm⟩ := hi
    exact g.free_int m hm
  · push_neg at hi
    have h3 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm (hi _))
    have h4 := Int.lt_floor_add_one x
    have h5 := g.ex_nonneg ⌊x⌋
    refine g.free_strip ha ⌊x⌋ h3 h4 ⟨?_, ?_⟩ fun z hz hB => ?_
    · simp only [pt]; linarith
    · simp only [pt]; linarith
    · rw [hz] at h3 h4
      push_cast at h3 h4
      rw [h z (by linarith) (by linarith)] at hB
      exact absurd hB (by simp)

/-- past one place, with or without a box -/
lemma box_step {a : Str} (ha : g.W a) (z : ℤ) :
    Rch (g.scn B) (pt (2 * z) (g.bot a)) (pt (2 * z + 2) (g.bot a)) (2 + g.V * 2) := by
  have hV := g.hV
  have h1 : Rch (g.scn B) (pt (2 * z) (g.bot a)) (pt (2 * z + 1) (g.bot a)) (2 * z + 1 - 2 * z) := by
    refine run_open ha (by linarith) fun w h1 h2 => ?_
    have h3 : (2 * z : ℤ) < 2 * w + 2 := by exact_mod_cast h1
    have h4 : (2 * w + 1 : ℤ) < 2 * z + 1 := by exact_mod_cast h2
    omega
  have h2 : Rch (g.scn B) (pt (2 * z + 1) (g.bot a - g.V)) (pt (2 * z + 2) (g.bot a - g.V))
      (2 * z + 2 - (2 * z + 1)) := by
    refine hseg (by linarith) fun x h1 h2 => ?_
    rcases h1.eq_or_lt with h1 | h1
    · exact g.free_int (2 * z + 1) (by simp only [pt]; push_cast; exact h1.symm)
    rcases h2.eq_or_lt with h2 | h2
    · exact g.free_int (2 * z + 2) (by simp only [pt]; push_cast; exact h2)
    refine g.free_strip ha (2 * z + 1) (by simp only [pt]; push_cast; exact h1)
      (by simp only [pt]; push_cast; linarith) ?_ fun _ _ _ => Or.inl rfl
    rw [ex_odd]
    simp only [pt]
    constructor <;> linarith
  have h3 := vseg (g := g) (B := B) (2 * z + 1) (x := 2 * z + 1) (by push_cast; rfl) (g.bot a)
    (g.bot a - g.V)
  have h4 := vseg (g := g) (B := B) (2 * z + 2) (x := 2 * z + 2) (by push_cast; rfl) (g.bot a - g.V)
    (g.bot a)
  refine ((h1.trans h3).trans (h2.trans h4)).mono (le_of_eq ?_)
  rw [show g.bot a - g.V - g.bot a = -g.V by ring, show g.bot a - (g.bot a - g.V) = g.V by ring,
    abs_neg, abs_of_nonneg (by linarith : 0 ≤ g.V)]
  ring

lemma bot_update {a : Str} (ha : g.W a) {l : ℕ} (hl : l < g.L) (h : a l = false) :
    g.W (Function.update a l true) ∧ g.bot (Function.update a l true) = g.bot a + g.S l := by
  have hW : g.W (Function.update a l true) := fun j hj => by
    rw [Function.update_of_ne (by omega)]; exact ha j hj
  refine ⟨hW, ?_⟩
  have h1 := base_congr (l := l + 1) hW ha fun j hj => Function.update_of_ne (by omega) _ _
  have h2 := g.base_succ l (Function.update a l true)
  have h3 := g.base_succ l a
  rw [h] at h3
  simp only [Function.update_self, if_true, if_false, reduceCtorEq, add_zero] at h2 h3
  have h4 : g.lo l (Function.update a l true) = g.lo l a :=
    g.lo_congr l fun i hi => Function.update_of_ne (by omega) _ _
  unfold base at h1 h2 h3
  linarith

section Route

variable {T N : ℕ} [NeZero N] [NeZero T] {M m m' : ℕ} {D : ℕ → ℝ}

/-- **The route through a copy**, from the bottom of its left end to the bottom of its right end. -/
theorem route (hS : ∀ l < g.L, g.S l ≤ 4 * g.V * D l) (l : ℕ) (hl : l ≤ g.L) :
    ∀ (ω : Cnt (LL T N M m m') l) (κ : ℤ) (a : Str), g.W a → (∀ j < l, a j = false) →
      (∀ z b, Ein T l (upr l a, κ) z b → B z b = blk (LL T N M m m') l ω z b) →
      Rch (g.scn B) (pt (2 * ((κ * qq T l : ℤ) : ℝ)) (g.bot a))
        (pt (2 * (((κ + 1) * qq T l : ℤ) : ℝ)) (g.bot a))
        (2 * ((qq T l : ℤ) : ℝ) + g.V * rt (fun l => 2 * D l) l ω) := by
  classical
  have hV := g.hV
  induction l with
  | zero =>
    intro ω κ a ha _ _
    have h1 := box_step (B := B) ha κ
    have e : (2 * (((κ + 1) * qq T 0 : ℤ) : ℝ)) = 2 * κ + 2 := by simp only [qq]; push_cast; ring
    have e' : (2 * ((κ * qq T 0 : ℤ) : ℝ)) = 2 * κ := by simp only [qq]; push_cast; ring
    rw [e, e']
    refine h1.mono (le_of_eq ?_)
    simp only [qq, rt]; push_cast; ring
  | succ l ih =>
    intro ω κ a ha h0 hB
    have hq := qq_pos (T := T) l
    have hqr : (0 : ℝ) < ((qq T l : ℤ) : ℝ) := by exact_mod_cast hq
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = !ω.1.1 := ⟨_, rfl⟩
    -- the strip on the good side
    obtain ⟨b, hb, hb0, hbl, hbu, hbot⟩ : ∃ b : Str, g.W b ∧ (∀ j < l, b j = false) ∧ b l = σ ∧
        (∀ j, l + 1 ≤ j → b j = a j) ∧ (g.bot b = g.bot a ∨ g.bot b = g.bot a + g.S l) := by
      cases σ with
      | false => exact ⟨a, ha, fun j hj => h0 j (by omega), h0 l (by omega), fun _ _ => rfl, Or.inl rfl⟩
      | true =>
        obtain ⟨h1, h2⟩ := bot_update ha (l := l) (by omega) (h0 l (by omega))
        exact ⟨Function.update a l true, h1, fun j hj => by
          rw [Function.update_of_ne (by omega)]; exact h0 j (by omega), Function.update_self _ _ _,
          fun j hj => Function.update_of_ne (by omega) _ _, Or.inr h2⟩
    have hSl : 0 ≤ g.S l := by
      have h1 := g.H_pos l; have h2 := g.E_pos l; unfold S; linarith
    have habs : ∀ y y' : ℝ, (y' = y ∨ y' = y + g.S l) → |y' - y| ≤ g.S l ∧ |y - y'| ≤ g.S l := by
      rintro y y' (rfl | rfl)
      · simp [hSl]
      · rw [add_sub_cancel_left, sub_add_cancel_left, abs_neg, abs_of_nonneg hSl]
        exact ⟨le_rfl, le_rfl⟩
    have hup : upr l b = cns σ (upr (l + 1) a) := by
      refine eq_cns.2 ⟨by rw [upr_apply]; exact hbl, ?_⟩
      funext j
      rw [upr_apply, upr_apply, hbu _ (by omega)]; congr 1; omega
    let c : Fin T → ℝ := fun t => if (LL T N M m m').on ω.1 t σ = true
      then rt (fun l => 2 * D l) l (ω.2 (t, σ)) else 0
    let c' : ℕ → ℝ := fun k => if h : k < T then c ⟨k, h⟩ else 0
    -- one small copy
    have hsmall : ∀ t : Fin T, Rch (g.scn B)
        (pt (2 * (((κ * T + (t : ℕ)) * qq T l : ℤ) : ℝ)) (g.bot b))
        (pt (2 * (((κ * T + (t : ℕ) + 1) * qq T l : ℤ) : ℝ)) (g.bot b))
        (2 * ((qq T l : ℤ) : ℝ) + g.V * c t) := by
      intro t
      have hE : ∀ z d, Ein T l (upr l b, κ * T + (t : ℕ)) z d →
          B z d = ((LL T N M m m').on ω.1 t σ && blk (LL T N M m m') l (ω.2 (t, σ)) z d) := by
        intro z d hz
        rw [hup] at hz
        obtain ⟨h1, h2, h3⟩ := (ein_sub (c := (upr (l + 1) a, κ)) (t := t) (σ := σ)).1 hz
        rw [hB z d h1]
        change ((LL T N M m m').on ω.1 (slt (z / qq T l)) (upr l d 0) && _) = _
        rw [h2, h3]
      by_cases hon : (LL T N M m m').on ω.1 t σ = true
      · have h1 := ih (by omega) (ω.2 (t, σ)) (κ * T + (t : ℕ)) b hb hb0 fun z d hz => by
          rw [hE z d hz, hon, Bool.true_and]
        have h2 : c t = rt (fun l => 2 * D l) l (ω.2 (t, σ)) := if_pos hon
        rw [h2]; exact h1
      · have h2 : c t = 0 := if_neg hon
        rw [h2, mul_zero, add_zero]
        have h3 := run_open (B := B) hb
          (x₁ := 2 * (((κ * T + (t : ℕ)) * qq T l : ℤ) : ℝ))
          (x₂ := 2 * (((κ * T + (t : ℕ) + 1) * qq T l : ℤ) : ℝ)) (by push_cast; nlinarith) (by
          intro z h4 h5
          have h6 : (κ * T + (t : ℕ)) * qq T l < z + 1 := by
            have : (((κ * T + (t : ℕ)) * qq T l : ℤ) : ℝ) < ((z + 1 : ℤ) : ℝ) := by
              push_cast at h4 ⊢; linarith
            exact_mod_cast this
          have h7 : z < (κ * T + (t : ℕ) + 1) * qq T l := by
            have : ((z : ℤ) : ℝ) < (((κ * T + (t : ℕ) + 1) * qq T l : ℤ) : ℝ) := by
              push_cast at h5 ⊢; linarith
            exact_mod_cast this
          have h8 : z / qq T l = κ * T + (t : ℕ) := by
            rw [Int.ediv_eq_iff_of_pos hq]
            constructor
            · omega
            · have : (κ * T + (t : ℕ) + 1) * qq T l = (κ * T + (t : ℕ)) * qq T l + qq T l := by ring
              omega
          rw [hE z b ⟨h8, rfl⟩]
          simp only [Bool.not_eq_true] at hon
          rw [hon, Bool.false_and])
        refine h3.mono (le_of_eq ?_)
        push_cast; ring
    -- all small copies
    have hall : ∀ k ≤ T, Rch (g.scn B) (pt (2 * ((κ * qq T (l + 1) : ℤ) : ℝ)) (g.bot a))
        (pt (2 * (((κ * T + (k : ℕ)) * qq T l : ℤ) : ℝ)) (g.bot b))
        (g.S l + (2 * k * ((qq T l : ℤ) : ℝ) + g.V * ∑ i ∈ Finset.range k, c' i)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have h1 := (vseg (g := g) (B := B) (2 * (κ * qq T (l + 1)))
          (x := 2 * ((κ * qq T (l + 1) : ℤ) : ℝ)) (by push_cast; ring) (g.bot a) (g.bot b)).mono
          (habs _ _ hbot).1
        have e : (2 * (((κ * T + ((0 : ℕ) : ℤ)) * qq T l : ℤ) : ℝ)) = 2 * ((κ * qq T (l + 1) : ℤ) : ℝ) := by
          simp only [qq]; push_cast; ring
        rw [e]
        refine h1.mono (le_of_eq ?_)
        simp
      | succ k ihk =>
        intro hk
        have h1 := (ihk (by omega)).trans (hsmall ⟨k, by omega⟩)
        have e : (2 * (((κ * T + ((k + 1 : ℕ) : ℤ)) * qq T l : ℤ) : ℝ))
            = 2 * (((κ * T + ((k : ℕ) : ℤ) + 1) * qq T l : ℤ) : ℝ) := by push_cast; ring
        rw [e]
        refine h1.mono (le_of_eq ?_)
        have h2 : c' k = c ⟨k, by omega⟩ := dif_pos (by omega)
        rw [Finset.sum_range_succ, h2]; push_cast; ring
    have h1 := hall T le_rfl
    have e : (2 * (((κ * T + ((T : ℕ) : ℤ)) * qq T l : ℤ) : ℝ))
        = 2 * (((κ + 1) * qq T (l + 1) : ℤ) : ℝ) := by simp only [qq]; push_cast; ring
    rw [e] at h1
    have h2 := (vseg (g := g) (B := B) (2 * ((κ + 1) * qq T (l + 1)))
      (x := 2 * (((κ + 1) * qq T (l + 1) : ℤ) : ℝ)) (by push_cast; ring) (g.bot b) (g.bot a)).mono
      (habs _ _ hbot).2
    refine (h1.trans h2).mono ?_
    have h3 : ∑ i ∈ Finset.range T, c' i = ∑ t, c t := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun t _ => dif_pos t.2
    have h4 : rt (fun l => 2 * D l) (l + 1) ω = 4 * (2 * D l) + ∑ t, c t := by
      simp only [c, hσ]; rfl
    rw [h3, h4]
    have h5 := hS l (by omega)
    have h6 : ((qq T (l + 1) : ℤ) : ℝ) = T * ((qq T l : ℤ) : ℝ) := by simp only [qq]; push_cast; ring
    rw [h6]
    nlinarith

end Route

end Geo

end

end WallLower
