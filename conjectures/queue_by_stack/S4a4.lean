import conjectures.queue_by_stack.S4a1
import conjectures.queue_by_stack.S4a2
import conjectures.queue_by_stack.Step12

/-!
# Section 4, rung R6b: `J_{A,D} f - J_{P,D} f = o_{L²}(1)`

As `S4a3.lean`, on the `(A, D)` lists with pieces
`(P, D)` and cancellation intervals `(U, D)`; at most `2K · 2K 2^(a+L)` pieces; the rest is
`E_{U,D} f`, controlled by R5.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace S4a4

open Step10 Step11 S4a1 S4a2

/-- The deterministic error of R6b: as `deltaA` with `4 K` replaced by `8 K²`. -/
def deltaB (m c : ℕ) (C4 : ℝ) : ℝ :=
  (16 / 2 ^ (Lp m / 2) : ℝ) ^ 2 +
    16 * Real.sqrt C4 * Real.sqrt (8 * (m : ℝ) ^ (2 * c) / 2 ^ (Lp m / 2))

/-- The general form of `deltaB_small`: any constant `A ≥ 0` in front of `m^c`. -/
private theorem small_gen (c : ℕ) (A C4 : ℝ) (hA : 0 ≤ A) (_hC4 : 0 ≤ C4) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (16 / 2 ^ (Lp m / 2) : ℝ) ^ 2 +
        16 * Real.sqrt C4 * Real.sqrt (A * (m : ℝ) ^ c / 2 ^ (Lp m / 2)) ≤ ε := by
  set δ : ℝ := min 1 (ε / 512) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  set s : ℝ := ε / (32 * (Real.sqrt C4 + 1) * (Real.sqrt A + 1)) with hs
  have hspos : 0 < s := by positivity
  obtain ⟨m₁, hm₁⟩ := Step12.decay 0 2 (by norm_num) δ hδpos
  obtain ⟨m₂, hm₂⟩ := Step12.decay c 2 (by norm_num) (s ^ 2) (by positivity)
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
  have h2 := hm₂ m (le_trans (le_max_right _ _) hm)
  simp only [pow_zero] at h1
  set q : ℝ := (2 : ℝ) ^ (Lp m / 2) with hq
  have hqpos : 0 < q := by positivity
  have hx0 : 0 ≤ 1 / q := by positivity
  -- first term
  have hT1 : (16 / q) ^ 2 ≤ ε / 2 := by
    have e1 : (16 / q) ^ 2 = 256 * (1 / q) ^ 2 := by field_simp; norm_num
    have hd1 : δ ≤ 1 := min_le_left _ _
    have hd2 : δ ≤ ε / 512 := min_le_right _ _
    have : (1 / q) ^ 2 ≤ 1 / q := by
      have : 1 / q ≤ 1 := le_trans h1 hd1
      nlinarith
    rw [e1]
    nlinarith
  -- second term
  have hT2 : 16 * Real.sqrt C4 * Real.sqrt (A * (m : ℝ) ^ c / q) ≤ ε / 2 := by
    have hmc : 0 ≤ (m : ℝ) ^ c / q := by positivity
    have e2 : A * (m : ℝ) ^ c / q = A * ((m : ℝ) ^ c / q) := by ring
    have hsq : Real.sqrt (A * (m : ℝ) ^ c / q) ≤ Real.sqrt A * s := by
      rw [e2, Real.sqrt_mul hA]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc Real.sqrt ((m : ℝ) ^ c / q) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt h2
        _ = s := Real.sqrt_sq hspos.le
    have hC : 0 ≤ Real.sqrt C4 := Real.sqrt_nonneg _
    have hA' : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
    calc 16 * Real.sqrt C4 * Real.sqrt (A * (m : ℝ) ^ c / q)
        ≤ 16 * Real.sqrt C4 * (Real.sqrt A * s) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ε / 2 * (Real.sqrt C4 * Real.sqrt A / ((Real.sqrt C4 + 1) * (Real.sqrt A + 1))) := by
          rw [hs]; field_simp; ring
      _ ≤ ε / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          nlinarith
      _ = ε / 2 := mul_one _
  linarith

theorem deltaB_small (c : ℕ) (C4 : ℝ) (hC4 : 0 ≤ C4) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → deltaB m c C4 ≤ ε :=
  small_gen (2 * c) 8 C4 (by norm_num) hC4 ε hε

/-- `16 b / w = 16 / 2^l` for `b = 2^e`, `w = 2^(e+l)`. -/
private theorem ratio_eq (e l : ℕ) :
    (16 * ((2 ^ e : ℕ) : ℝ) / ((2 ^ (e + l) : ℕ) : ℝ)) = 16 / 2 ^ l := by
  push_cast
  rw [pow_add]
  field_simp

/-- `2 w #P / n ≤ A K / 2^l` from `#(P, D) ≤ (A/2) 2^(a+L)` (all in `ℕ` first). -/
private theorem strip_frac_le {m e l a L N B : ℕ} (hm : e + (a + L) + L = m) (hl : l + l ≤ L)
    (hN : N ≤ B * 2 ^ (a + L)) :
    (2 * ((2 ^ (e + l) : ℕ) : ℝ) * (N : ℝ) / 2 ^ m) ≤ 2 * (B : ℝ) / 2 ^ l := by
  have key : 2 * 2 ^ (e + l) * N * 2 ^ l ≤ 2 * B * 2 ^ m := by
    calc 2 * 2 ^ (e + l) * N * 2 ^ l ≤ 2 * 2 ^ (e + l) * (B * 2 ^ (a + L)) * 2 ^ l := by
          gcongr
      _ = 2 * B * 2 ^ (e + (a + L) + (l + l)) := by ring
      _ ≤ 2 * B * 2 ^ (e + (a + L) + L) := by
          gcongr
      _ = 2 * B * 2 ^ m := by rw [hm]
  have keyR : (2 * ((2 ^ (e + l) : ℕ) : ℝ) * (N : ℝ)) * 2 ^ l ≤ 2 * (B : ℝ) * 2 ^ m := by
    exact_mod_cast key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact keyR

/-- R6b for one instance, one `(a, r)` and one residue `S i`. -/
theorem r6b_det (hJ2 : JContraction) (C4 : ℝ) (hJ4 : JL4 C4) {m c : ℕ}
    {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ} {C : Fin (64 * m) → Pt m → Fin (m ^ c)}
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) (hL : 2 ≤ Lp m)
    (a : ℕ) (ha : a ≤ m - Tp m) (r : ℕ) (i : Fin (64 * m)) :
    normSq (fun x => J Y (labAD a (S i) (C i)) (chi r) x -
        J Y (labPD Y a (S i) (C i)) (chi r) x) ≤
      2 * deltaB m c C4 + 8 * normSq (condExp (labUD Y a (S i) (C i)) (chi r)) := by
  have hY := hC.rank_injective
  obtain ⟨hTm, hL4, hTe⟩ := Step12.levels hL
  set L := Lp m with hLdef
  set l := L / 2 with hldef
  set e := m - (a + 2 * L) with hedef
  have hl1 : 1 ≤ l := by omega
  have hll : l + l ≤ L := by omega
  have ha2 : a + 2 * L ≤ m := by omega
  have he2 : 2 ≤ e := by omega
  have hme : e + (a + L) + L = m := by omega
  set W := labAD a (S i) (C i) with hW
  set W' := labPD Y a (S i) (C i) with hW'
  set Q := labUD Y a (S i) (C i) with hQ
  set f : Pt m → ℂ := chi r with hf
  set ee : Pt m → ℂ := condExp Q f with hee
  set g : Pt m → ℂ := fun y => f y - ee y with hg
  -- localisation term
  have hloc : normSq (fun x => J Y W g x - J Y W' g x) ≤ deltaB m c C4 := by
    have hw : 4 ≤ 2 ^ (e + l) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (e + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbw : 2 * 2 ^ e ≤ 2 ^ (e + l) := by
      calc 2 * 2 ^ e = 2 ^ (e + 1) := by ring
        _ ≤ 2 ^ (e + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb : ∀ x, fibreCard Q x ≤ 2 ^ e := fun x =>
      fibreCard_labAYD_le Y hY a (a + 2 * L) (S i) (C i) x
    have hgb : ∀ x, ‖g x‖ ≤ 2 := by
      intro x
      have h1 : ‖f x‖ = 1 := norm_chi_eq r x
      have h2 : ‖ee x‖ ≤ 1 := norm_condExp_le _ f 1 (fun y => (norm_chi_eq r y).le) x
      calc ‖g x‖ = ‖f x - ee x‖ := rfl
        _ ≤ ‖f x‖ + ‖ee x‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hzero : ∀ x, ∑ y, (if Q y = Q x then g y else 0) = 0 := fun x =>
      sum_sub_condExp Q f x
    have hQW' : ∀ x y, Q x = Q y → W' x = W' y := fun x y h =>
      labAYD_refine Y a (j := a + L) (j' := a + 2 * L) (by omega) ha2 (S i) (C i) h
    have hmain := loc_bound Y hY W W' Q (nested_AD Y a (a + L) (S i) (C i))
      (nested_AD Y a (a + 2 * L) (S i) (C i)) hQW' (2 ^ e) (2 ^ (e + l)) hw hbw hb g hgb
      hzero C4 hJ4.1 (hJ4.2 m Y _ W g hY) (hJ4.2 m Y _ W' g hY)
    have hcard : (univ.image W').card ≤ (4 * (m ^ c) ^ 2) * 2 ^ (a + L) := by
      have := card_image_labAYD_le hC a (a + L) (by omega) (by omega) (S i) (C i)
      have e3 : 2 * m ^ c * 2 ^ (a + L) * (2 * m ^ c) = (4 * (m ^ c) ^ 2) * 2 ^ (a + L) := by
        ring
      rw [← e3]
      simpa [hW', labPD] using this
    have hfrac := strip_frac_le (l := l) hme hll hcard
    have hfrac' : (2 * ((2 ^ (e + l) : ℕ) : ℝ) * ((univ.image W').card : ℝ) / 2 ^ m)
        ≤ 8 * (m : ℝ) ^ (2 * c) / 2 ^ l := by
      calc _ ≤ 2 * (((4 * (m ^ c) ^ 2 : ℕ)) : ℝ) / 2 ^ l := hfrac
        _ = 8 * (m : ℝ) ^ (2 * c) / 2 ^ l := by push_cast; ring
    refine le_trans hmain ?_
    unfold deltaB
    rw [ratio_eq e l]
    gcongr
  -- the remaining term
  have hsplit : (fun x => J Y W f x - J Y W' f x) =
      fun x => (J Y W g x - J Y W' g x) + (J Y W ee x - J Y W' ee x) := by
    funext x
    have hfe : f = fun y => g y + ee y := by
      funext y; simp [hg]
    rw [hfe, J_add, J_add]
    ring
  have hrest : normSq (fun x => J Y W ee x - J Y W' ee x) ≤ 4 * normSq ee := by
    have h1 := normSq_sub_le (J Y W ee) (J Y W' ee)
    have h2 := hJ2 m Y _ W ee hY
    have h3 := hJ2 m Y _ W' ee hY
    linarith
  rw [hsplit]
  have h := normSq_add_le (fun x => J Y W g x - J Y W' g x)
    (fun x => J Y W ee x - J Y W' ee x)
  linarith

theorem r6b (hT : Toolkit) (h5 : R5) : R6b := by
  intro c ε hε
  obtain ⟨C4, hJ4⟩ := exists_JL4 hT.2
  obtain ⟨m₁, hm₁⟩ := h5 c (ε / 16) (by positivity)
  obtain ⟨m₂, hm₂⟩ := deltaB_small c C4 hJ4.1 (ε / 4) (by positivity)
  obtain ⟨m₃, hm₃⟩ := Step12.Lp_ge 2
  refine ⟨max m₁ (max m₂ m₃), fun m hm S Y C hC => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm3 : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hL := hm₃ m hm3
  have h1m := Step12.one_le_of_two_le_Lp hL
  have hA := hm₁ m hm1 S Y C hC
  have hD := hm₂ m hm2
  simp only at hA ⊢
  have hpt : ∀ a, a ≤ m - Tp m → ∀ r,
      avgS (fun i => normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x -
          J Y (labPD Y a (S i) (C i)) (chi r) x) ≤
        2 * deltaB m c C4 +
          8 * avgS (fun i => normSq (condExp (labUD Y a (S i) (C i)) (chi r))) := by
    intro a ha r
    calc avgS (fun i => normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x -
          J Y (labPD Y a (S i) (C i)) (chi r) x)
        ≤ avgS (fun i => (fun _ => 2 * deltaB m c C4) i +
            (fun i => 8 * normSq (condExp (labUD Y a (S i) (C i)) (chi r))) i) :=
          avgS_mono fun i => r6b_det hT.1 C4 hJ4 hC hL a ha r i
      _ = _ := by rw [avgS_add, avgS_const h1m, avgS_const_mul]
  calc avgAR m (fun a r => avgS (fun i => normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x -
          J Y (labPD Y a (S i) (C i)) (chi r) x))
      ≤ avgAR m (fun a r => (fun _ _ => 2 * deltaB m c C4) a r +
          (fun a r => 8 * avgS (fun i => normSq (condExp (labUD Y a (S i) (C i)) (chi r)))) a r) :=
        avgAR_mono_on fun a ha ρ _ => hpt a ha _
    _ = 2 * deltaB m c C4 + 8 * avgAR m (fun a r =>
          avgS (fun i => normSq (condExp (labUD Y a (S i) (C i)) (chi r)))) := by
        rw [avgAR_add, avgAR_const h1m, avgAR_const_mul]
    _ ≤ 2 * (ε / 4) + 8 * (ε / 16) := by gcongr
    _ = ε := by ring

end S4a4

end

end QueueByStack.Analysis
