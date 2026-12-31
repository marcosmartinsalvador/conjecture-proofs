import conjectures.dirac_motzkin_explicit.Big

/-! The second point of a conic on a line through `y`, as a reflection. -/

namespace DME

open Classical

/-- the bilinear form of a quadratic form, doubled -/
def pb (Q : V → ℝ) (x y : V) : ℝ := Q (x + y) - Q x - Q y

lemma pb_symm (Q : V → ℝ) (x y : V) : pb Q x y = pb Q y x := by unfold pb; rw [add_comm]; ring

lemma pb_comb {Q : V → ℝ} (hQ : Q ∈ M 2) (x y z : V) (a b : ℝ) :
    pb Q (a • x + b • y) z = a * pb Q x z + b * pb Q y z := by
  refine M_ind (p := fun Q => pb Q (a • x + b • y) z = a * pb Q x z + b * pb Q y z) ?_ ?_ ?_ ?_ hQ
  · rintro ⟨i, j, k⟩ he
    simp only at he
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    obtain rfl : k = 2 - i - j := by omega
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) |
      (simp only [pb, mono, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  · simp [pb]
  · intro f g hf hg
    simp only [pb, Pi.add_apply] at *; linarith
  · intro c f hf
    simp only [pb, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * hf

lemma Q_comb {Q : V → ℝ} (hQ : Q ∈ M 2) (x y : V) (a b : ℝ) :
    Q (a • x + b • y) = a ^ 2 * Q x + a * b * pb Q x y + b ^ 2 * Q y := by
  obtain ⟨B, hB⟩ := quad_expand hQ x y
  have h1 := hB 1 1
  rw [one_smul, one_smul] at h1
  rw [hB]; unfold pb; rw [h1]; ring

lemma pb_smul {Q : V → ℝ} (hQ : Q ∈ M 2) (x z : V) (a : ℝ) : pb Q (a • x) z = a * pb Q x z := by
  have := pb_comb hQ x x z a 0
  simpa using this

lemma pb_self {Q : V → ℝ} (hQ : Q ∈ M 2) (x : V) : pb Q x x = 2 * Q x := by
  unfold pb
  have := homog hQ 2 x
  rw [two_smul] at this; rw [this]; ring

/-- the reflection in `y`, scaled -/
def rf (Q : V → ℝ) (y v : V) : V := Q y • v - pb Q v y • y

lemma rf_smul {Q : V → ℝ} (hQ : Q ∈ M 2) (y v : V) (c : ℝ) : rf Q y (c • v) = c • rf Q y v := by
  unfold rf; rw [pb_smul hQ]; funext i; simp; ring

lemma pb_sub {Q : V → ℝ} (hQ : Q ∈ M 2) (x y z : V) (a b : ℝ) :
    pb Q (a • x - b • y) z = a * pb Q x z - b * pb Q y z := by
  have := pb_comb hQ x y z a (-b)
  rw [neg_smul, ← sub_eq_add_neg] at this; rw [this]; ring

lemma rf_rf {Q : V → ℝ} (hQ : Q ∈ M 2) (y v : V) : rf Q y (rf Q y v) = Q y ^ 2 • v := by
  unfold rf; rw [pb_sub hQ, pb_self hQ]; funext i; simp; ring

lemma Q_rf {Q : V → ℝ} (hQ : Q ∈ M 2) (y v : V) : Q (rf Q y v) = Q y ^ 2 * Q v := by
  have := Q_comb hQ v y (Q y) (-pb Q v y)
  rw [neg_smul, ← sub_eq_add_neg] at this
  unfold rf; rw [this]; ring

/-- **five reflections** in points of a line -/
lemma five_rf {Q : V → ℝ} (hQ : Q ∈ M 2) (y z s : V) (a b : ℝ) :
    rf Q z (rf Q y (rf Q (a • y + b • z) (rf Q z (rf Q y s)))) =
      (Q y ^ 2 * Q z ^ 2) • rf Q (a • y + b • z) s := by
  have e : ∀ v, pb Q v (a • y + b • z) = a * pb Q v y + b * pb Q v z := by
    intro v; rw [pb_symm, pb_comb hQ, pb_symm Q y, pb_symm Q z]
  unfold rf
  simp only [pb_sub hQ, e, pb_comb hQ, Q_comb hQ, pb_self hQ, pb_symm Q z y]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- the same point of the projective plane -/
def Pj (x y : V) : Prop := ∃ c : ℝ, c ≠ 0 ∧ y = c • x

lemma Pj.symm {x y : V} (h : Pj x y) : Pj y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

lemma Pj.trans {x y z : V} (h : Pj x y) (h' : Pj y z) : Pj x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := h'
  exact ⟨d * c, mul_ne_zero d0 c0, by rw [smul_smul]⟩

lemma Pj.refl (x : V) : Pj x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

lemma Pj.cr {x y : V} (h : Pj x y) : cr x y = 0 := by
  obtain ⟨c, c0, rfl⟩ := h; rw [cr_smul_right, cr_self, smul_zero]

lemma Pj.rf {Q : V → ℝ} (hQ : Q ∈ M 2) {x y : V} (h : Pj x y) (z : V) : Pj (rf Q z x) (rf Q z y) := by
  obtain ⟨c, c0, rfl⟩ := h; exact ⟨c, c0, rf_smul hQ _ _ _⟩

lemma Pj.rf_back {Q : V → ℝ} (hQ : Q ∈ M 2) {x y z : V} (hz : Q z ≠ 0) (h : Pj (DME.rf Q z x) y) :
    Pj (DME.rf Q z y) x := by
  have h1 := (h.rf hQ z).symm
  rw [rf_rf hQ] at h1
  exact h1.trans (Pj.symm ⟨_, pow_ne_zero 2 hz, rfl⟩)

/-- **The chain.** -/
lemma chain5 {Q : V → ℝ} (hQ : Q ∈ M 2) {y z r s t q p v w : V} (hy : Q y ≠ 0) (hz : Q z ≠ 0)
    (hyz : cr y z ≠ 0) (hr : D y z r = 0) (h1 : Pj (rf Q y s) t) (h2 : Pj (rf Q z t) q)
    (h3 : Pj (rf Q r q) p) (h4 : Pj (rf Q y p) v) (h5 : Pj (rf Q z v) w) : Pj (rf Q r s) w := by
  obtain ⟨a, b, rfl⟩ := col_span hyz hr
  have e := five_rf hQ y z s a b
  have h6 := (((((h1.rf hQ z).trans h2).rf hQ (a • y + b • z)).trans h3).rf hQ y).trans h4
  have h7 := (h6.rf hQ z).trans h5
  rw [e] at h7
  exact Pj.trans ⟨_, mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hz), rfl⟩ h7

/-- the second point on a line through `y` -/
lemma rf_line {Q : V → ℝ} (hQ : Q ∈ M 2) {p t y : V} (hp : Q p = 0) (ht : Q t = 0) (hpt : cr p t ≠ 0)
    (hy : Q y ≠ 0) (hD : D p t y = 0) : Pj (rf Q y p) t := by
  obtain ⟨a, b, rfl⟩ := col_span hpt hD
  have h1 := Q_comb hQ p t a b
  rw [hp, ht] at h1
  have h2 : a * b * pb Q p t ≠ 0 := by intro h0; apply hy; rw [h1]; linarith
  have b0 : b ≠ 0 := by rintro rfl; simp at h2
  have m0 : pb Q p t ≠ 0 := by intro h0; simp [h0] at h2
  refine Pj.symm ⟨-(b ^ 2 * pb Q p t), neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 b0) m0), ?_⟩
  unfold rf
  rw [h1, pb_symm Q p (a • p + b • t), pb_comb hQ, pb_self hQ, hp, pb_symm Q t p]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma line_rf {Q : V → ℝ} {p t y : V} (h : Pj (rf Q y p) t) : D p t y = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  unfold rf
  simp only [D_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- a point that is its own second point -/
lemma rf_tan {Q : V → ℝ} {p y : V} (hpy : cr p y ≠ 0) (h : Pj (rf Q y p) p) : pb Q p y = 0 := by
  obtain ⟨c, c0, e⟩ := h
  by_contra h0
  apply hpy
  have h1 : (c * pb Q p y) • y = (c * Q y - 1) • p := by
    unfold rf at e
    funext i
    have := congrFun e i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have h2 : (c * pb Q p y) • cr p y = 0 := by
    rw [← cr_smul_right, h1, cr_smul_right, cr_self, smul_zero]
  exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero c0 h0)

lemma tan_rf {Q : V → ℝ} {p y : V} (hy : Q y ≠ 0) (h : pb Q p y = 0) : Pj (rf Q y p) p := by
  refine Pj.symm ⟨Q y, hy, ?_⟩
  unfold rf; rw [h, zero_smul, sub_zero]

/-! ### Good points -/

variable {P : Finset V}

noncomputable def ord (P : Finset V) (x : V) : ℕ := ((Two P).filter (fun l => x ∈ l)).card

lemma sum_ord : ∑ x ∈ P, ord P x = 2 * (Two P).card := by
  have h1 : ∀ x, ord P x = ∑ l ∈ Two P, if x ∈ l then 1 else 0 := by
    intro x; unfold ord; rw [Finset.card_filter]
  simp only [h1]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
  rw [← Finset.card_filter, ← hl2]
  congr 1; ext x; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Ls_sub hl1 h, h⟩⟩

noncomputable def Bad (P : Finset V) (g : ℕ) : Finset V := P.filter (fun x => g < ord P x)

lemma bad_card (g : ℕ) : (g + 1) * (Bad P g).card ≤ 2 * (Two P).card := by
  rw [← sum_ord]
  calc (g + 1) * (Bad P g).card = ∑ x ∈ Bad P g, (g + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ Bad P g, ord P x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ P, ord P x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- lines through `x` with one more point, except for the points of `E` -/
lemma good_miss (h : Cfg P) {x : V} (hx : x ∈ P) {E X : Finset V} (hX : X ⊆ P)
    (H : ∀ q ∈ X, q ≠ x ∧ q ∉ E ∧ ∀ z ∈ ln P x q, z = x ∨ z = q ∨ z ∈ E) (hxE : x ∉ E) :
    X.card ≤ ord P x + E.card := by
  have key : ∀ q ∈ X, ∀ q' ∈ X, ln P x q' = ln P x q → q' = q := by
    intro q hq q' hq' e
    have h1 : q' ∈ ln P x q := by rw [← e]; exact ln_self_right (hX hq')
    rcases (H q hq).2.2 q' h1 with h2 | h2 | h2
    · exact absurd h2 (H q' hq').1
    · exact h2
    · exact absurd h2 (H q' hq').2.1
  set X1 := X.filter (fun q => ln P x q ∈ Two P)
  set X2 := X.filter (fun q => ¬ ln P x q ∈ Two P)
  have c1 : X1.card ≤ ord P x := by
    refine Finset.card_le_card_of_injOn (ln P x) ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, ln_self_left hx⟩
    · intro q hq q' hq' e
      exact (key q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1 e.symm).symm
  have h3 : ∀ q ∈ X2, ∃ z ∈ E, z ≠ x ∧ z ∈ ln P x q := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    by_contra hc
    push Not at hc
    apply h2
    have e : ln P x q = {x, q} := by
      ext z
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rcases (H q h1).2.2 z hz with h4 | h4 | h4
        · exact Or.inl h4
        · exact Or.inr h4
        · by_cases hzx : z = x
          · exact Or.inl hzx
          · exact absurd hz (hc z h4 hzx)
      · rintro (rfl | rfl)
        · exact ln_self_left hx
        · exact ln_self_right (hX h1)
    refine Finset.mem_filter.mpr ⟨ln_Ls hx (hX h1) (H q h1).1.symm, ?_⟩
    rw [e, Finset.card_pair (H q h1).1.symm]
  choose! z hz1 hz2 hz3 using h3
  have c2 : X2.card ≤ E.card := by
    refine Finset.card_le_card_of_injOn z (fun q hq => hz1 q hq) ?_
    intro q hq q' hq' e
    have hq1 := (Finset.mem_filter.mp hq).1
    have hq1' := (Finset.mem_filter.mp hq').1
    have e1 := ln_eq h hx (hX hq1) (H q hq1).1.symm (hz3 q hq) (hz2 q hq)
    have e2 := ln_eq h hx (hX hq1') (H q' hq1').1.symm (hz3 q' hq') (hz2 q' hq')
    have e' : z q = z q' := e
    rw [e'] at e1
    exact (key q hq1 q' hq1' (e2.symm.trans e1)).symm
  have : X1.card + X2.card = X.card := Finset.card_filter_add_card_filter_not (s := X) (fun q => ln P x q ∈ Two P)
  omega

end DME
