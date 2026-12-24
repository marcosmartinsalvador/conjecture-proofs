import conjectures.planar_layout_area.Pay3
import conjectures.planar_layout_area.Cont

/-! The bad squares of a rectangle, and the stage that they give. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ cf L η : ℝ} {m J : ℕ}

/-- all squares up to level `J` -/
def sqs (J : ℕ) : Finset Dq := ((Finset.range (J + 1) ×ˢ (Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J))).image fun a => (⟨a.1, a.2.1, a.2.2⟩ : Dq)).filter Dq.Ins

theorem mem_sqs {U : Dq} : U ∈ sqs J ↔ U.j ≤ J ∧ U.Ins := by
  unfold sqs
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, h, rfl⟩, h2⟩
    have := Finset.mem_range.1 (Finset.mem_product.1 h).1
    exact ⟨by show a.1 ≤ J; omega, h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : 2 ^ U.j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) h1
    have a1 := h2.1
    have a2 := h2.2
    exact ⟨⟨(U.j, U.i, U.k), Finset.mem_product.2 ⟨Finset.mem_range.2 (by show U.j < J + 1; omega), Finset.mem_product.2 ⟨Finset.mem_range.2 (by show U.i < 2 ^ J; omega), Finset.mem_range.2 (by show U.k < 2 ^ J; omega)⟩⟩, rfl⟩, h2⟩

/-- too many steps leave `R` in the square -/
def Bc (P : Pic G C0) (R : Rct) (l κc : ℝ) (U : Dq) : Prop := κc * U.sd l < ((∑ x ∈ nc R l U, xb P R x : ℕ) : ℝ)

/-- **The bad squares.** -/
def bad (P : Pic G C0) (R : Rct) (l cf L δ κc : ℝ) (J : ℕ) : Finset Dq := (sqs J).filter fun U => Bd P R l cf L δ U ∨ Bc P R l κc U

theorem mem_bad {U : Dq} : U ∈ bad P R l cf L δ κc J ↔ (U.j ≤ J ∧ U.Ins) ∧ (Bd P R l cf L δ U ∨ Bc P R l κc U) := by
  unfold bad; rw [Finset.mem_filter, mem_sqs]

theorem sd_div (hl : 0 < l) (U : Dq) : U.sd l / l = 1 / 2 ^ U.j := by unfold sd; field_simp

/-- the last level: all squares are small there -/
structure Lev (P : Pic G C0) (R : Rct) (cf L : ℝ) (J : ℕ) : Prop where
  lo : P.n R.cells * (1 / 2 ^ J) ^ 2 ≤ cf * L
  up : cf * L < 4 * (P.n R.cells * (1 / 2 ^ J) ^ 2)

theorem lev_ex (h0 : 0 < cf * L) (h : cf * L < P.n R.cells) : ∃ J, Lev P R cf L J := by
  have hn : 0 < P.n R.cells := h0.trans h
  have ex : ∃ J : ℕ, P.n R.cells * (1 / 2 ^ J) ^ 2 ≤ cf * L := by
    obtain ⟨J, hJ⟩ := exists_nat_gt (P.n R.cells / (cf * L))
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ h0] at hJ
    have h1 : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 h0.le, mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ J) h0.le)]
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  have hp : 0 < Nat.find ex := by
    by_contra hh
    have h1 := Nat.find_spec ex
    rw [show Nat.find ex = 0 by omega] at h1
    simp only [pow_zero, div_one, one_pow, mul_one] at h1
    linarith
  have h1 := not_le.1 (Nat.find_min ex (m := Nat.find ex - 1) (by omega))
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := ⟨Nat.find ex - 1, by omega⟩
  rw [hk] at h1 ⊢
  simp only [Nat.add_sub_cancel] at h1
  refine h1.trans_eq ?_
  rw [show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]; field_simp; norm_num

theorem bad_J (hl : 0 < l) (H : Lev P R cf L J) {p : ℝ × ℝ} (h : In l p) : at' l J p ∈ bad P R l cf L δ κc J := by
  refine mem_bad.2 ⟨⟨le_rfl, at_ins hl h J⟩, Or.inl (Or.inr (Or.inr ?_))⟩
  rw [sd_div hl]; exact H.lo

theorem bad_til (hl : 0 < l) (hg : 1 ≤ g) (H : Lev P R cf L J) : Til l g (bad P R l cf L δ κc J) := ⟨hl, hg, J, fun _ h => bad_J hl H h⟩

/-- tiles are not too small -/
theorem lev_tile (hl : 0 < l) (hg : g = 3 * 2 ^ m) (H : Lev P R cf L J) (W : Tl l g (bad P R l cf L δ κc J)) (hj : 0 < W.1.j) : W.1.j + m < J := by
  have g1 : 1 ≤ g := by rw [hg]; have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
                        linarith
  have T := bad_til (δ := δ) (κc := κc) hl g1 H
  obtain ⟨W, p, hp, rfl⟩ := W
  simp only at hj ⊢
  obtain ⟨Q, q1, q2, q3⟩ := T.par hp hj
  have h1 := q2 _ (bad_J (δ := δ) (κc := κc) hl H hp)
  have h2 := dc_le q1 (at_mem hl hp J)
  have h3 : pd p p = 0 := by simp [pd]
  have h4 : (at' l J p).sd l = l / 2 ^ J := rfl
  have h5 : (tl l g (bad P R l cf L δ κc J) p).sd l = l / 2 ^ (tl l g (bad P R l cf L δ κc J) p).j := rfl
  rw [q3, h4] at h1 h2
  rw [h3] at h2
  obtain ⟨w, hw⟩ : ∃ w, w = (tl l g (bad P R l cf L δ κc J) p).j := ⟨_, rfl⟩
  rw [← hw] at h5 ⊢
  rw [h5] at h1 h2
  have e1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = l / 2 ^ J := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = l / 2 ^ w := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  rw [← hx, ← hy] at h2
  rw [← hx, ← hy, hg] at h1
  have h6 : 2 ^ m * x < y := by nlinarith
  rw [hx, hy, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)] at h6
  have h7 : (2 : ℝ) ^ (w + m) < 2 ^ J := by
    rw [pow_add]
    have := (mul_lt_mul_iff_right₀ hl).1 (show l * (2 ^ w * 2 ^ m) < l * 2 ^ J by linarith)
    exact this
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h7

theorem fin_tiles (hl : 0 < l) (hg : g = 3 * 2 ^ m) (H : Lev P R cf L J) : Finite (Tl l g (bad P R l cf L δ κc J)) := by
  have g1 : 1 ≤ g := by rw [hg]; have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
                        linarith
  have T := bad_til (δ := δ) (κc := κc) hl g1 H
  have h : ∀ W : Tl l g (bad P R l cf L δ κc J), W.1 ∈ sqs J := by
    intro W
    refine mem_sqs.2 ⟨?_, W.ins T⟩
    rcases Nat.eq_zero_or_pos W.1.j with h | h
    · omega
    · have := lev_tile hl hg H W h; omega
  exact Finite.of_injective (fun W => (⟨W.1, h W⟩ : {x // x ∈ sqs J})) fun a b e => Subtype.ext (by simpa using e)

/-- sides of a rectangle with ratio at most 3 -/
theorem wd_sq (hR : R.Ok) : P.n R.cells ≤ 6 * R.wd ^ 2 ∧ P.n R.cells ≤ 6 * R.ht ^ 2 := by
  have h1 : P.n R.cells ≤ 2 * R.ar := by
    rw [← Rct.card_cells hR]
    refine (Finset.sum_le_card_nsmul _ _ 2 fun x _ => P.m_le x).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
  have := hR.wd_pos
  have := hR.ht_pos
  have := hR.wd_le
  have := hR.ht_le
  unfold Rct.ar at h1
  constructor <;> nlinarith

/-- the size of the squares of the last level -/
theorem unitJ (hl : 0 < l) (hR : R.Ok) (hL : 1 ≤ L) (hc : 0 < cf) (H : Lev P R cf L J) {x t : ℝ} (hx : t * (l / 2 ^ J) ≤ x) (ht : 0 ≤ t) (h : 24 * ρ ^ 2 ≤ t ^ 2 * cf) : ρ * l ≤ x * R.wd ∧ ρ * l ≤ x * R.ht := by
  have key : ∀ w : ℝ, 1 ≤ w → P.n R.cells ≤ 6 * w ^ 2 → ρ * l ≤ x * w := by
    intro w w0 h1
    have h2 := H.up
    have e0 : (0 : ℝ) < (1 / 2 ^ J) ^ 2 := by positivity
    have h3 : cf < 24 * (w * (1 / 2 ^ J)) ^ 2 := by
      have : P.n R.cells * (1 / 2 ^ J) ^ 2 ≤ 6 * w ^ 2 * (1 / 2 ^ J) ^ 2 := mul_le_mul_of_nonneg_right h1 e0.le
      have h4 : cf ≤ cf * L := by nlinarith
      linarith
    have h5 : ρ ^ 2 ≤ (t * (w * (1 / 2 ^ J))) ^ 2 := by
      have : t ^ 2 * cf ≤ t ^ 2 * (24 * (w * (1 / 2 ^ J)) ^ 2) := mul_le_mul_of_nonneg_left h3.le (sq_nonneg _)
      rw [mul_pow]; linarith
    have h6 : ρ ≤ t * (w * (1 / 2 ^ J)) := abs_le_of_sq_le_sq' h5 (by positivity) |>.2
    calc ρ * l ≤ t * (w * (1 / 2 ^ J)) * l := mul_le_mul_of_nonneg_right h6 hl.le
      _ = t * (l / 2 ^ J) * w := by ring
      _ ≤ x * w := mul_le_mul_of_nonneg_right hx (by linarith)
  exact ⟨key _ hR.wd_pos (wd_sq hR).1, key _ hR.ht_pos (wd_sq hR).2⟩

theorem bad_unit (hl : 0 < l) (hR : R.Ok) (hL : 1 ≤ L) (hc : 0 < cf) (H : Lev P R cf L J) (η0 : 0 < η) (h : 24 ≤ η ^ 2 * cf) {U : Dq} (hU : U.j ≤ J) : l ≤ η * U.sd l * R.wd ∧ l ≤ η * U.sd l * R.ht := by
  have h1 : 1 * (l / 2 ^ J) ≤ U.sd l := by
    rw [one_mul]; unfold sd
    exact div_le_div_of_nonneg_left hl.le (by positivity) (pow_le_pow_right₀ (by norm_num) hU)
  have := unitJ (ρ := 1 / η) hl hR hL hc H h1 zero_le_one (by rw [div_pow, one_pow, one_mul, mul_one_div, div_le_iff₀ (by positivity)]; linarith)
  constructor
  · have h2 := mul_le_mul_of_nonneg_left this.1 η0.le
    rw [← mul_assoc, mul_one_div_cancel η0.ne', one_mul] at h2; linarith
  · have h2 := mul_le_mul_of_nonneg_left this.2 η0.le
    rw [← mul_assoc, mul_one_div_cancel η0.ne', one_mul] at h2; linarith

theorem tile_sd (hl : 0 < l) (hg : g = 3 * 2 ^ m) (H : Lev P R cf L J) (W : Tl l g (bad P R l cf L δ κc J)) (hj : 0 < W.1.j) : 2 ^ (m + 1) * (l / 2 ^ J) ≤ W.1.sd l := by
  have h := lev_tile hl hg H W hj
  unfold sd
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 : ℝ) ^ (m + 1) * 2 ^ W.1.j ≤ 2 ^ J := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

/-- **The stage of a rectangle.** -/
theorem mk_stg (hR : R.Ok) (hl : 0 < l) (hlam : 0 < lam) (ll : l ^ 2 = lam ^ 2 * P.n R.cells) (hm : 14 ≤ m) (hg : g = 3 * 2 ^ m) (hL : 1 ≤ L) (hc : 0 < cf) (H : Lev P R cf L J) (hρ : 8 * 2 ^ m ≤ ρ) (hρ2 : 24 * ρ ^ 2 ≤ (2 ^ (m + 1)) ^ 2 * cf)
    (hs : Spl l g (bad P R l cf L δ κc J) ⟨0, 0, 0⟩) : Stg P R l g δ lam κc ρ m (bad P R l cf L δ κc J) := by
  have g1 : 1 ≤ g := by rw [hg]; have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
                        linarith
  have T := bad_til (δ := δ) (κc := κc) hl g1 H
  have hj : ∀ W : Tl l g (bad P R l cf L δ κc J), 0 < W.1.j := by
    intro W
    obtain ⟨W, p, hp, rfl⟩ := W
    by_contra hh
    have h0 : (tl l g (bad P R l cf L δ κc J) p).j = 0 := by simp only at hh; omega
    have h1 := T.tl_ins hp
    have h2 := T.tl_ns hp
    unfold Ins at h1; rw [h0] at h1
    have : tl l g (bad P R l cf L δ κc J) p = ⟨0, 0, 0⟩ := Dq.ext h0 (by show (tl l g _ p).i = 0; omega) (by show (tl l g _ p).k = 0; omega)
    rw [this] at h2; exact h2 hs
  have ev : ∀ U : Dq, U.Ins → (U ∉ bad P R l cf L δ κc J ∧ ∃ W : Tl l g (bad P R l cf L δ κc J), U.j ≤ W.1.j + m) → ¬ Bd P R l cf L δ U ∧ ¬ Bc P R l κc U := by
    rintro U h1 ⟨h2, W, h3⟩
    have := lev_tile hl hg H W (hj W)
    by_contra hh
    exact h2 (mem_bad.2 ⟨⟨by omega, h1⟩, by tauto⟩)
  refine ⟨hR, T, hm, hg, hlam, ll, hs, fun U h1 h2 => ?_, fun U h1 h2 => ?_, fun U h1 h2 => ?_, hρ, fun W => ?_⟩
  · have h3 := (ev U h1 h2).1
    unfold Bd at h3; push_neg at h3
    have h4 := h3.2.1
    have e : lam ^ 2 * ((U.sd l / l) ^ 2 * P.n R.cells) = U.sd l ^ 2 := by
      have : lam ^ 2 * ((U.sd l / l) ^ 2 * P.n R.cells) = (U.sd l / l) ^ 2 * l ^ 2 := by rw [ll]; ring
      rw [this]; field_simp
    have e2 : lam ^ 2 * P.n (nc R l U) - U.sd l ^ 2 = lam ^ 2 * (P.n (nc R l U) - (U.sd l / l) ^ 2 * P.n R.cells) := by rw [mul_sub, e]
    rw [e2, abs_mul, abs_of_pos (by positivity : 0 < lam ^ 2)]
    have := mul_le_mul_of_nonneg_left h4.le (sq_nonneg lam)
    calc _ ≤ _ := this
      _ = δ * (lam ^ 2 * ((U.sd l / l) ^ 2 * P.n R.cells)) := by ring
      _ = _ := by rw [e]
  · have h3 := (ev U h1 h2).1
    unfold Bd at h3; push_neg at h3
    exact h3.1.le
  · exact not_lt.1 (ev U h1 h2).2
  · exact unitJ hl hR hL hc H (tile_sd hl hg H W (hj W)) (by positivity) hρ2

/-- tiles are larger than a unit -/
theorem tile_lam (hl : 0 < l) (hlam : 0 < lam) (ll : l ^ 2 = lam ^ 2 * P.n R.cells) (hg : g = 3 * 2 ^ m) (hL : 1 ≤ L) (hc : 1 ≤ cf) (H : Lev P R cf L J) (W : Tl l g (bad P R l cf L δ κc J)) (hj : 0 < W.1.j) : lam * √L ≤ W.1.sd l := by
  have h1 := tile_sd hl hg H W hj
  have h2 := H.up
  have L0 : 0 ≤ L := by linarith
  have h3 : 2 * (l / 2 ^ J) ≤ W.1.sd l := by
    refine le_trans ?_ h1
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have : (2 : ℝ) ≤ 2 ^ (m + 1) := by rw [pow_succ]; linarith
    gcongr
  refine le_trans ?_ h3
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt L0]
  have e : (2 * (l / 2 ^ J)) ^ 2 = 4 * lam ^ 2 * (P.n R.cells * (1 / 2 ^ J) ^ 2) := by
    have : (2 * (l / 2 ^ J)) ^ 2 = 4 * (1 / 2 ^ J) ^ 2 * l ^ 2 := by ring
    rw [this, ll]; ring
  rw [e]
  have : lam ^ 2 * L ≤ lam ^ 2 * (cf * L) := by gcongr; nlinarith
  nlinarith [mul_lt_mul_of_pos_left h2 (by positivity : 0 < lam ^ 2)]

end PlanarLayout
