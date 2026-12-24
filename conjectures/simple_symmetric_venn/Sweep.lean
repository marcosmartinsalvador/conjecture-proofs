import conjectures.simple_symmetric_venn.Star

/-! From a sweep (orders of the curves at whole times, one swap of neighbours at a time) to the diagram. -/

open Set Bornology Complex Topology Filter

namespace SymmVenn

/-- `R t i` is the place of curve `i` at time `t`. -/
structure Sweep (n m : ℕ) where
  R : ℤ → ZMod n → ℤ
  nonneg : ∀ t i, 0 ≤ R t i
  inj : ∀ t, Function.Injective (R t)
  step : ∀ t, ∃ a b, a ≠ b ∧ R t b = R t a + 1 ∧ R (t + 1) a = R t b ∧ R (t + 1) b = R t a ∧
    ∀ c, c ≠ a → c ≠ b → R (t + 1) c = R t c
  sym : ∀ t i, R (t + m) (i + 1) = R t i
  reg : ∀ S : Set (ZMod n), S.Nonempty → S ≠ univ → ∃ a b : ℤ, a ≤ b ∧ b + 1 < a + (n * m : ℕ) ∧
    ∀ t, (∀ i ∈ S, ∀ j ∉ S, R t j < R t i) ↔ ∃ k : ℤ, a + k * (n * m : ℕ) ≤ t ∧ t ≤ b + k * (n * m : ℕ)

/-- Linear interpolation of a sequence. -/
noncomputable def lin (r : ℤ → ℝ) (t : ℝ) : ℝ := (1 - Int.fract t) * r ⌊t⌋ + Int.fract t * r (⌊t⌋ + 1)

lemma lin_eq (r : ℤ → ℝ) (k : ℤ) {t : ℝ} (h1 : k ≤ t) (h2 : t ≤ k + 1) :
    lin r t = (1 - (t - k)) * r k + (t - k) * r (k + 1) := by
  rcases h2.lt_or_eq with h2 | h2
  · have : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨h1, h2⟩
    unfold lin
    rw [Int.fract, this]
  · have : ⌊t⌋ = k + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold lin
    rw [Int.fract, this, h2]
    push_cast
    ring

lemma continuous_lin (r : ℤ → ℝ) : Continuous (lin r) := by
  rw [continuous_iff_continuousAt]
  intro t
  -- near `t` the function is glued from two linear pieces
  have key : ∀ k : ℤ, ContinuousOn (lin r) (Icc (k:ℝ) (k + 1)) := by
    intro k
    refine ContinuousOn.congr (f := fun t : ℝ => (1 - (t - k)) * r k + (t - k) * r (k + 1)) ?_ ?_
    · fun_prop
    · intro x hx; exact lin_eq r k hx.1 hx.2
  have h2 : ContinuousOn (lin r) (Icc ((⌊t⌋ - 1 : ℤ) : ℝ) ((⌊t⌋ - 1 : ℤ) + 1) ∪ Icc (⌊t⌋ : ℝ) (⌊t⌋ + 1)) :=
    (key _).union_of_isClosed (key _) isClosed_Icc isClosed_Icc
  refine h2.continuousAt ?_
  have : Ioo ((⌊t⌋ : ℝ) - 1) (⌊t⌋ + 1) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [Int.floor_le t]) (Int.lt_floor_add_one t)
  refine mem_of_superset this ?_
  rintro x ⟨h3, h4⟩
  push_cast
  rcases le_total x ⌊t⌋ with h | h
  · left; exact ⟨h3.le, by linarith⟩
  · right; exact ⟨h, h4.le⟩

lemma lin_shift (r : ℤ → ℝ) (t : ℝ) (k : ℤ) : lin r (t + k) = lin (fun x => r (x + k)) t := by
  unfold lin
  rw [Int.fract_add_intCast, Int.floor_add_intCast]
  congr 3
  ring

namespace Sweep
variable {n m : ℕ} (W : Sweep n m)

/-- The radius of curve `i` at time `t`. -/
noncomputable def h (i : ZMod n) (t : ℝ) : ℝ := 1 + lin (fun k => W.R k i) t

lemma h_eq (i : ZMod n) (t : ℝ) :
    W.h i t = 1 + ((1 - Int.fract t) * W.R ⌊t⌋ i + Int.fract t * W.R (⌊t⌋ + 1) i) := rfl

lemma h_shift (i : ZMod n) (t : ℝ) : W.h (i + 1) (t + m) = W.h i t := by
  unfold h
  have := lin_shift (fun k => (W.R k (i + 1) : ℝ)) t m
  simp only [Int.cast_natCast] at this
  rw [this]
  simp only [W.sym]

lemma h_shift_nat (i : ZMod n) (t : ℝ) (k : ℕ) : W.h (i + k) (t + k * m) = W.h i t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := W.h_shift (i + k) (t + k * m)
    rw [ih] at this
    rw [← this]
    congr 1
    · push_cast; ring
    · push_cast; ring

lemma good (i : ZMod n) : Good (n * m : ℕ) (W.h i) := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [h_eq]
    have h1 := Int.fract_nonneg t
    have h2 := (Int.fract_lt_one t).le
    have h3 : (0:ℝ) ≤ W.R ⌊t⌋ i := by exact_mod_cast W.nonneg _ _
    have h4 : (0:ℝ) ≤ W.R (⌊t⌋ + 1) i := by exact_mod_cast W.nonneg _ _
    have := mul_nonneg (sub_nonneg.2 h2) h3
    have := mul_nonneg h1 h4
    linarith
  · unfold h; exact (continuous_const (y := (1:ℝ))).add (continuous_lin fun k => (W.R k i : ℝ))
  · intro t
    have := W.h_shift_nat i t n
    simpa using this

/-- Comparing two curves between whole times. -/
lemma lt_iff {i j : ZMod n} (hij : i ≠ j) (t : ℝ) : W.h j t < W.h i t ↔
    (Int.fract t ≤ 1 / 2 → W.R ⌊t⌋ j < W.R ⌊t⌋ i) ∧
    (1 / 2 ≤ Int.fract t → W.R (⌊t⌋ + 1) j < W.R (⌊t⌋ + 1) i) := by
  obtain ⟨a, b, hab, h1, h2, h3, h4⟩ := W.step ⌊t⌋
  have hinj := W.inj ⌊t⌋
  have hs0 := Int.fract_nonneg t
  have hs1 := Int.fract_lt_one t
  rw [h_eq, h_eq]
  generalize Int.fract t = s at *
  generalize hR : W.R ⌊t⌋ = r at *
  generalize hR' : W.R (⌊t⌋ + 1) = r' at *
  have hne : ∀ x y, x ≠ y → r x ≠ r y := fun x y h h' => h (hinj h')
  by_cases hia : i = a
  · subst hia
    by_cases hjb : j = b
    · subst hjb
      rw [h2, h3, h1]; push_cast
      constructor
      · intro h; constructor <;> intro h' <;> [nlinarith; omega]
      · rintro ⟨h5, h6⟩
        rcases le_total s (1/2) with h | h
        · have := h5 h; omega
        · rcases h.eq_or_lt with h | h
          · have := h5 h.ge; omega
          · nlinarith
    · rw [h4 j (Ne.symm hij) hjb, h2, h1]
      have e1 := hne j i (Ne.symm hij); have e2 := hne j b hjb
      push_cast
      rcases lt_or_gt_of_ne e1 with h | h
      · have h' : (r j : ℝ) + 1 ≤ r i := by exact_mod_cast h
        exact ⟨fun _ => ⟨fun _ => h, fun _ => by omega⟩, fun _ => by nlinarith⟩
      · have h' : (r i : ℝ) + 2 ≤ r j := by have : r i + 2 ≤ r j := by omega
                                            exact_mod_cast this
        refine ⟨fun _ => by nlinarith, fun ⟨h5, h6⟩ => ?_⟩
        rcases le_total s (1/2) with h7 | h7
        · have := h5 h7; omega
        · have := h6 h7; omega
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a
      · subst hja
        rw [h2, h3, h1]; push_cast
        constructor
        · intro h; constructor <;> intro h' <;> [omega; nlinarith]
        · rintro ⟨h5, h6⟩
          rcases le_total (1/2) s with h | h
          · have := h6 h; omega
          · rcases h.eq_or_lt with h | h
            · have := h6 h.ge; omega
            · nlinarith
      · rw [h4 j hja (Ne.symm hij), h3, h1]
        have e1 := hne j a hja; have e2 := hne j i (Ne.symm hij)
        push_cast
        rcases lt_or_gt_of_ne e1 with h | h
        · have h' : (r j : ℝ) + 1 ≤ r a := by exact_mod_cast h
          exact ⟨fun _ => ⟨fun _ => by omega, fun _ => h⟩, fun _ => by nlinarith⟩
        · have h' : (r a : ℝ) + 2 ≤ r j := by have : r a + 2 ≤ r j := by omega
                                              exact_mod_cast this
          refine ⟨fun _ => by nlinarith, fun ⟨h5, h6⟩ => ?_⟩
          rcases le_total s (1/2) with h7 | h7
          · have := h5 h7; omega
          · have := h6 h7; omega
    · rw [h4 i hia hib]
      by_cases hja : j = a
      · subst hja
        rw [h2, h1]
        have e1 := hne i j hij; have e2 := hne i b hib
        push_cast
        rcases lt_or_gt_of_ne e1 with h | h
        · have h' : (r i : ℝ) + 1 ≤ r j := by exact_mod_cast h
          refine ⟨fun _ => by nlinarith, fun ⟨h5, h6⟩ => ?_⟩
          rcases le_total s (1/2) with h7 | h7
          · have := h5 h7; omega
          · have := h6 h7; omega
        · have h' : (r j : ℝ) + 2 ≤ r i := by have : r j + 2 ≤ r i := by omega
                                              exact_mod_cast this
          exact ⟨fun _ => ⟨fun _ => by omega, fun _ => by omega⟩, fun _ => by nlinarith⟩
      · by_cases hjb : j = b
        · subst hjb
          rw [h3, h1]
          have e1 := hne i j hij; have e2 := hne i a hia
          push_cast
          rcases lt_or_gt_of_ne e2 with h | h
          · have h' : (r i : ℝ) + 1 ≤ r a := by exact_mod_cast h
            refine ⟨fun _ => by nlinarith, fun ⟨h5, h6⟩ => ?_⟩
            rcases le_total s (1/2) with h7 | h7
            · have := h5 h7; omega
            · have := h6 h7; omega
          · have h' : (r a : ℝ) + 2 ≤ r i := by have : r a + 2 ≤ r i := by omega
                                                exact_mod_cast this
            exact ⟨fun _ => ⟨fun _ => by omega, fun _ => by omega⟩, fun _ => by nlinarith⟩
        · rw [h4 j hja hjb]
          constructor
          · intro h
            have : (r j : ℝ) < r i := by nlinarith
            have : r j < r i := by exact_mod_cast this
            exact ⟨fun _ => this, fun _ => this⟩
          · rintro ⟨h5, h6⟩
            have : r j < r i := by
              rcases le_total s (1/2) with h7 | h7
              · exact h5 h7
              · exact h6 h7
            have : (r j : ℝ) < r i := by exact_mod_cast this
            nlinarith

/-- Two curves meet only half way between whole times, and change sides there. -/
lemma of_eq {i j : ZMod n} (hij : i ≠ j) {t : ℝ} (h : W.h i t = W.h j t) :
    Int.fract t = 1 / 2 ∧ (W.R ⌊t⌋ j < W.R ⌊t⌋ i ↔ W.R (⌊t⌋ + 1) i < W.R (⌊t⌋ + 1) j) := by
  have h1 := (W.lt_iff hij t).not.1 (by rw [h]; exact lt_irrefl _)
  have h2 := (W.lt_iff hij.symm t).not.1 (by rw [h]; exact lt_irrefl _)
  have e1 : W.R ⌊t⌋ i ≠ W.R ⌊t⌋ j := fun h => hij (W.inj _ h)
  have e2 : W.R (⌊t⌋ + 1) i ≠ W.R (⌊t⌋ + 1) j := fun h => hij (W.inj _ h)
  by_cases h3 : Int.fract t ≤ 1 / 2 <;> by_cases h4 : 1 / 2 ≤ Int.fract t
  · refine ⟨le_antisymm h3 h4, ?_⟩
    simp only [h3, h4, true_implies] at h1 h2
    omega
  · simp only [h3, h4, true_implies, false_implies, and_true] at h1 h2
    omega
  · simp only [h3, h4, true_implies, false_implies, true_and] at h1 h2
    omega
  · push Not at h3 h4; linarith

/-- Three curves never meet. -/
lemma not_three {i j k : ZMod n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {t : ℝ}
    (h1 : W.h i t = W.h j t) (h2 : W.h j t = W.h k t) : False := by
  have a1 := (W.of_eq hij h1).2
  have a2 := (W.of_eq hjk h2).2
  have a3 := (W.of_eq hik (h1.trans h2)).2
  obtain ⟨a, b, hab, b1, b2, b3, b4⟩ := W.step ⌊t⌋
  have hinj := W.inj ⌊t⌋
  have e1 : W.R ⌊t⌋ i ≠ W.R ⌊t⌋ j := fun h => hij (W.inj _ h)
  have e2 : W.R ⌊t⌋ j ≠ W.R ⌊t⌋ k := fun h => hjk (W.inj _ h)
  have e3 : W.R ⌊t⌋ i ≠ W.R ⌊t⌋ k := fun h => hik (W.inj _ h)
  -- one of the three is not in the swapped pair
  have key : ∀ x y, x ≠ y → (W.R ⌊t⌋ y < W.R ⌊t⌋ x ↔ W.R (⌊t⌋ + 1) x < W.R (⌊t⌋ + 1) y) →
      (x = a ∨ x = b) := by
    intro x y hxy hs
    by_contra hx
    push Not at hx
    rw [b4 x hx.1 hx.2] at hs
    have f0 : W.R ⌊t⌋ x ≠ W.R ⌊t⌋ y := fun h => hxy (W.inj _ h)
    have f1 : W.R ⌊t⌋ x ≠ W.R ⌊t⌋ a := fun h => hx.1 (W.inj _ h)
    have f2 : W.R ⌊t⌋ x ≠ W.R ⌊t⌋ b := fun h => hx.2 (W.inj _ h)
    by_cases hya : y = a
    · subst hya; omega
    · by_cases hyb : y = b
      · subst hyb; omega
      · rw [b4 y hya hyb] at hs; omega
  have a1' : (W.R ⌊t⌋ i < W.R ⌊t⌋ j ↔ W.R (⌊t⌋ + 1) j < W.R (⌊t⌋ + 1) i) := (W.of_eq hij.symm h1.symm).2
  have a2' : (W.R ⌊t⌋ j < W.R ⌊t⌋ k ↔ W.R (⌊t⌋ + 1) k < W.R (⌊t⌋ + 1) j) := (W.of_eq hjk.symm h2.symm).2
  rcases key i j hij a1 with rfl | rfl <;> rcases key j i hij.symm a1' with rfl | rfl <;>
    rcases key k j hjk.symm a2' with rfl | rfl <;> simp_all

end Sweep
end SymmVenn
