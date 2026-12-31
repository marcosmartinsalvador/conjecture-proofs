import Mathlib

/-! Forms of degree `d` in three variables, as functions on `ℝ³`. -/

namespace DME

abbrev V := Fin 3 → ℝ

/-- the exponents of the monomials of degree `d` -/
def exps (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
    (fun e => e.1 + e.2.1 + e.2.2 = d)

lemma mem_exps {d : ℕ} {e : ℕ × ℕ × ℕ} : e ∈ exps d ↔ e.1 + e.2.1 + e.2.2 = d := by
  unfold exps; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- a monomial as a function -/
def mono (e : ℕ × ℕ × ℕ) : V → ℝ := fun v => v 0 ^ e.1 * v 1 ^ e.2.1 * v 2 ^ e.2.2

/-- the forms of degree `d` -/
def M (d : ℕ) : Submodule ℝ (V → ℝ) := Submodule.span ℝ (mono '' (exps d : Set (ℕ × ℕ × ℕ)))

lemma mono_mem {d : ℕ} {e : ℕ × ℕ × ℕ} (h : e.1 + e.2.1 + e.2.2 = d) : mono e ∈ M d :=
  Submodule.subset_span ⟨e, by simpa using mem_exps.mpr h, rfl⟩

instance (d : ℕ) : FiniteDimensional ℝ (M d) :=
  FiniteDimensional.span_of_finite ℝ ((exps d).finite_toSet.image _)

lemma finrank_M_le (d : ℕ) : Module.finrank ℝ (M d) ≤ (exps d).card := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ((exps d).image mono)
  rw [Finset.coe_image] at h
  exact h.trans Finset.card_image_le

lemma M_ind {d : ℕ} {p : (V → ℝ) → Prop} (hm : ∀ e : ℕ × ℕ × ℕ, e.1 + e.2.1 + e.2.2 = d → p (mono e))
    (h0 : p 0) (ha : ∀ f g, p f → p g → p (f + g)) (hs : ∀ (c : ℝ) f, p f → p (c • f))
    {f : V → ℝ} (hf : f ∈ M d) : p f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨e, he, rfl⟩ := hx; exact hm e (mem_exps.mp (by simpa using he))
  | zero => exact h0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hs c x hx

lemma mul_mem {a b : ℕ} {f g : V → ℝ} (hf : f ∈ M a) (hg : g ∈ M b) : f * g ∈ M (a + b) := by
  refine M_ind (p := fun f => f * g ∈ M (a + b)) ?_ ?_ ?_ ?_ hf
  · intro e he
    refine M_ind (p := fun g => mono e * g ∈ M (a + b)) ?_ ?_ ?_ ?_ hg
    · intro e' he'
      have : mono e * mono e' = mono (e.1 + e'.1, e.2.1 + e'.2.1, e.2.2 + e'.2.2) := by
        funext v; simp only [mono, Pi.mul_apply]; ring
      rw [this]; exact mono_mem (by simp only; omega)
    · simp
    · intro f g hf hg; rw [mul_add]; exact add_mem hf hg
    · intro c f hf; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf
  · simp
  · intro f g hf hg; rw [add_mul]; exact add_mem hf hg
  · intro c f hf; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf

/-- the linear form with coefficients `l` -/
def lin (l : V) : V → ℝ := fun v => l 0 * v 0 + l 1 * v 1 + l 2 * v 2

lemma lin_mem (l : V) : lin l ∈ M 1 := by
  have : lin l = l 0 • mono (1,0,0) + l 1 • mono (0,1,0) + l 2 • mono (0,0,1) := by
    funext v; simp [lin, mono]
  rw [this]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (mono_mem rfl)) (Submodule.smul_mem _ _ (mono_mem rfl)))
    (Submodule.smul_mem _ _ (mono_mem rfl))

lemma one_mem : (1 : V → ℝ) ∈ M 0 := by
  have : (1 : V → ℝ) = mono (0,0,0) := by funext v; simp [mono]
  rw [this]; exact mono_mem rfl

lemma pow_mem {a : ℕ} {f : V → ℝ} (hf : f ∈ M a) (k : ℕ) : f ^ k ∈ M (a * k) := by
  induction k with
  | zero => simpa using one_mem
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact mul_mem ih hf

lemma M_cast {a b : ℕ} (h : a = b) {f : V → ℝ} (hf : f ∈ M a) : f ∈ M b := h ▸ hf

/-- substitution of three linear forms -/
lemma comp_mem {d : ℕ} {f : V → ℝ} (hf : f ∈ M d) (l m k : V) :
    (fun v => f ![lin l v, lin m v, lin k v]) ∈ M d := by
  refine M_ind (p := fun f => (fun v => f ![lin l v, lin m v, lin k v]) ∈ M d) ?_ ?_ ?_ ?_ hf
  · intro e he
    have : (fun v => mono e ![lin l v, lin m v, lin k v])
        = lin l ^ e.1 * lin m ^ e.2.1 * lin k ^ e.2.2 := by
      funext v; simp [mono]
    rw [this]
    have := mul_mem (mul_mem (pow_mem (lin_mem l) e.1) (pow_mem (lin_mem m) e.2.1))
      (pow_mem (lin_mem k) e.2.2)
    exact M_cast (by omega) this
  · exact zero_mem _
  · intro f g hf hg; exact add_mem hf hg
  · intro c f hf; exact Submodule.smul_mem _ c hf

lemma homog {d : ℕ} {f : V → ℝ} (hf : f ∈ M d) (c : ℝ) (v : V) : f (c • v) = c ^ d * f v := by
  refine M_ind (p := fun f => f (c • v) = c ^ d * f v) ?_ ?_ ?_ ?_ hf
  · intro e he; simp only [mono, Pi.smul_apply, smul_eq_mul]; rw [← he]; ring
  · simp
  · intro f g hf hg; simp only [Pi.add_apply, hf, hg]; ring
  · intro c f hf; simp only [Pi.smul_apply, smul_eq_mul, hf]; ring

open Polynomial in
/-- a form along a polynomial curve of degree at most `k` -/
lemma curve_poly {d : ℕ} {f : V → ℝ} (hf : f ∈ M d) (k : ℕ) (q : Fin 3 → ℝ[X])
    (hq : ∀ i, (q i).natDegree ≤ k) :
    ∃ r : ℝ[X], r.natDegree ≤ d * k ∧ ∀ t, f (fun i => (q i).eval t) = r.eval t := by
  refine M_ind (p := fun f => ∃ r : ℝ[X], r.natDegree ≤ d * k ∧
    ∀ t, f (fun i => (q i).eval t) = r.eval t) ?_ ?_ ?_ ?_ hf
  · intro e he
    refine ⟨q 0 ^ e.1 * q 1 ^ e.2.1 * q 2 ^ e.2.2, ?_, fun t => by simp [mono]⟩
    have h0 : (q 0 ^ e.1).natDegree ≤ e.1 * k := natDegree_pow_le_of_le _ (hq 0)
    have h1 : (q 1 ^ e.2.1).natDegree ≤ e.2.1 * k := natDegree_pow_le_of_le _ (hq 1)
    have h2 : (q 2 ^ e.2.2).natDegree ≤ e.2.2 * k := natDegree_pow_le_of_le _ (hq 2)
    have h3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le h0 h1) h2
    rw [← he]; calc _ ≤ _ := h3
      _ = _ := by ring
  · exact ⟨0, by simp, fun t => by simp⟩
  · rintro f g ⟨r, hr, hr'⟩ ⟨s, hs, hs'⟩
    exact ⟨r + s, natDegree_add_le_of_degree_le hr hs, fun t => by simp [hr', hs']⟩
  · rintro c f ⟨r, hr, hr'⟩
    exact ⟨C c * r, (natDegree_C_mul_le _ _).trans hr, fun t => by simp [hr']⟩

open Polynomial in
/-- a form along a line -/
lemma line_poly {d : ℕ} {f : V → ℝ} (hf : f ∈ M d) (x y : V) :
    ∃ r : ℝ[X], r.natDegree ≤ d ∧ ∀ t : ℝ, f (x + t • y) = r.eval t := by
  obtain ⟨r, hr, h⟩ := curve_poly hf 1 (fun i => C (x i) + X * C (y i)) (fun i => by
    compute_degree)
  refine ⟨r, by simpa using hr, fun t => ?_⟩
  rw [← h t]; congr 1; funext i; simp; ring

/-- a form with too many zeros on a line vanishes on it -/
lemma zero_on_line {d : ℕ} {f : V → ℝ} (hf : f ∈ M d) (x y : V) (T : Finset ℝ) (hT : d < T.card)
    (h : ∀ t ∈ T, f (x + t • y) = 0) (a b : ℝ) : f (a • x + b • y) = 0 := by
  obtain ⟨r, hr, hr'⟩ := line_poly hf x y
  have r0 : r = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' r T
    (fun t ht => by rw [← hr' t]; exact h t ht) (lt_of_le_of_lt hr hT)
  have h1 : ∀ t : ℝ, f (x + t • y) = 0 := fun t => by rw [hr', r0]; simp
  by_cases ha : a = 0
  · subst ha
    obtain ⟨s, _, hs'⟩ := line_poly hf y x
    have s0 : s = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.Infinite.mono (s := Set.Ioi (0:ℝ)) _ (Set.Ioi_infinite 0)
      intro t ht
      have ht' : t ≠ 0 := ne_of_gt ht
      show s.eval t = 0
      rw [← hs' t]
      have : y + t • x = t • (x + t⁻¹ • y) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht', one_smul, add_comm]
      rw [this, homog hf, h1, mul_zero]
    have h2 := hs' 0
    rw [s0] at h2
    have h3 : f y = 0 := by simpa using h2
    have : (0:ℝ) • x + b • y = b • y := by simp
    rw [this, homog hf, h3, mul_zero]
  · have : a • x + b • y = a • (x + (b / a) • y) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha]
    rw [this, homog hf, h1, mul_zero]

/-- the linear form of a sum -/
lemma lin_add (l v w : V) : lin l (v + w) = lin l v + lin l w := by simp [lin]; ring
lemma lin_smul (l v : V) (c : ℝ) : lin l (c • v) = c * lin l v := by simp [lin]; ring
lemma lin_sub (l v w : V) : lin l (v - w) = lin l v - lin l w := by simp [lin]; ring

lemma lin_ne {l : V} (h : l ≠ 0) : ∃ w, lin l w = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨(l i)⁻¹ • Pi.single i 1, ?_⟩
  rw [lin_smul]
  have : lin l (Pi.single i 1) = l i := by fin_cases i <;> simp [lin]
  rw [this]; exact inv_mul_cancel₀ hi

/-- difference of a form and its projection along `w` to the plane of `l` -/
lemma proj_dvd (l w : V) {d : ℕ} {f : V → ℝ} (hf : f ∈ M (d + 1)) :
    ∃ g ∈ M d, ∀ v, f v - f (v - lin l v • w) = lin l v * g v := by
  -- for products of a coordinate and a form
  have comp : ∀ {k : ℕ} {f : V → ℝ}, f ∈ M k → (fun v => f (v - lin l v • w)) ∈ M k := by
    intro k f hf
    have h := comp_mem hf (Pi.single 0 1 - w 0 • l) (Pi.single 1 1 - w 1 • l) (Pi.single 2 1 - w 2 • l)
    have e : (fun v => f (v - lin l v • w)) = (fun v => f ![lin (Pi.single 0 1 - w 0 • l) v,
        lin (Pi.single 1 1 - w 1 • l) v, lin (Pi.single 2 1 - w 2 • l) v]) := by
      funext v; congr 1; funext i
      fin_cases i <;> simp [lin] <;> ring
    rw [e]; exact h
  have step : ∀ (k : ℕ) (e : ℕ × ℕ × ℕ), e.1 + e.2.1 + e.2.2 = k + 1 →
      ∃ g ∈ M k, ∀ v, mono e v - mono e (v - lin l v • w) = lin l v * g v := by
    intro k
    induction k with
    | zero =>
      intro e he
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, mono e = fun v => v i := by
        obtain ⟨a, b, c⟩ := e
        simp only at he
        have : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
        rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨0, by funext v; simp [mono]⟩
        · exact ⟨1, by funext v; simp [mono]⟩
        · exact ⟨2, by funext v; simp [mono]⟩
      refine ⟨w i • (1 : V → ℝ), Submodule.smul_mem _ _ one_mem, fun v => ?_⟩
      rw [hi]; simp
    | succ k ih =>
      intro e he
      -- take off one coordinate
      obtain ⟨i, e', he', hi⟩ : ∃ (i : Fin 3) (e' : ℕ × ℕ × ℕ), e'.1 + e'.2.1 + e'.2.2 = k + 1 ∧
          ∀ v, mono e v = v i * mono e' v := by
        obtain ⟨a, b, c⟩ := e
        simp only at he
        rcases a with _ | a
        · rcases b with _ | b
          · rcases c with _ | c
            · omega
            · exact ⟨2, (0, 0, c), by simp only; omega, fun v => by simp [mono]; ring⟩
          · exact ⟨1, (0, b, c), by simp only; omega, fun v => by simp [mono]; ring⟩
        · exact ⟨0, (a, b, c), by simp only; omega, fun v => by simp [mono]; ring⟩
      obtain ⟨g, hg, hg'⟩ := ih e' he'
      refine ⟨(lin (Pi.single i 1)) * g + w i • (fun v => mono e' (v - lin l v • w)), ?_, ?_⟩
      · refine add_mem ?_ (Submodule.smul_mem _ _ (comp (mono_mem he')))
        exact M_cast (by omega) (mul_mem (lin_mem _) hg)
      · intro v
        have h1 := hg' v
        have h2 : lin (Pi.single i 1) v = v i := by fin_cases i <;> simp [lin]
        rw [hi, hi]
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, h2]
        linear_combination (v i) * h1
  refine M_ind (p := fun f => ∃ g ∈ M d, ∀ v, f v - f (v - lin l v • w) = lin l v * g v)
    ?_ ?_ ?_ ?_ hf
  · exact step d
  · exact ⟨0, zero_mem _, fun v => by simp⟩
  · rintro f g ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a + b, add_mem ha hb, fun v => ?_⟩
    have h1 := ha' v; have h2 := hb' v
    simp only [Pi.add_apply]; linear_combination h1 + h2
  · rintro c f ⟨a, ha, ha'⟩
    refine ⟨c • a, Submodule.smul_mem _ _ ha, fun v => ?_⟩
    have h1 := ha' v
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h1

/-- division by a linear form -/
lemma lin_dvd {l : V} (hl : l ≠ 0) {d : ℕ} {f : V → ℝ} (hf : f ∈ M (d + 1))
    (h : ∀ v, lin l v = 0 → f v = 0) : ∃ g ∈ M d, ∀ v, f v = lin l v * g v := by
  obtain ⟨w, hw⟩ := lin_ne hl
  obtain ⟨g, hg, hg'⟩ := proj_dvd l w hf
  refine ⟨g, hg, fun v => ?_⟩
  rw [← hg' v, h (v - lin l v • w) (by rw [lin_sub, lin_smul, hw]; ring)]; ring

/-- `n` conditions on a space of larger dimension -/
lemma exists_form {d n : ℕ} (p : Fin n → V) (hn : n < Module.finrank ℝ (M d)) :
    ∃ f ∈ M d, f ≠ 0 ∧ ∀ i, f (p i) = 0 := by
  let E : M d →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f i => f.1 (p i)
      map_add' := fun f g => by funext i; simp
      map_smul' := fun c f => by funext i; simp }
  have h : LinearMap.ker E ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt; simpa using hn
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨f.1, f.2, fun h => hf0 (Subtype.ext h), fun i => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hf) i

end DME
