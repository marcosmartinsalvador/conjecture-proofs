import Mathlib

/-! Graphs with three edges at each node, one of each colour, and the electrical network on them. The colours are the involutions `m 0`, `m 1`, `m 2`; `sg` is a two-colouring of the nodes. -/

noncomputable section

namespace PlanarLayout

open Classical Finset

structure Gem (X : Type*) where
  m : Fin 3 → X → X
  sg : X → ℤ
  mm : ∀ k x, m k (m k x) = x
  sm : ∀ k x, sg (m k x) = - sg x
  s1 : ∀ x, sg x = 1 ∨ sg x = -1

variable {X : Type*} [Fintype X] (S : Gem X)

namespace Gem

omit [Fintype X] in
theorem ne (k : Fin 3) (x : X) : S.m k x ≠ x := fun h => by
  have h1 := S.sm k x
  rw [h] at h1
  rcases S.s1 x with h2 | h2 <;> omega

/-- conductances between 1 and 2 -/
structure Cd (c : Fin 3 → X → ℚ) : Prop where
  sym : ∀ k x, c k (S.m k x) = c k x
  lo : ∀ k x, 1 ≤ c k x
  hi : ∀ k x, c k x ≤ 2

/-- the current that leaves each node -/
def lap (c : Fin 3 → X → ℚ) (g : X → ℚ) (x : X) : ℚ := ∑ k, c k x * (g x - g (S.m k x))
/-- current one in at one end of an edge and out at the other -/
def dl (e : Fin 3 × X) (y : X) : ℚ := (if y = e.2 then 1 else 0) - (if y = S.m e.1 e.2 then 1 else 0)
/-- the voltage at an edge -/
def df (e : Fin 3 × X) (g : X → ℚ) : ℚ := g e.2 - g (S.m e.1 e.2)

variable {S}

theorem sum_dl (e : Fin 3 × X) (g : X → ℚ) : ∑ y, g y * S.dl e y = S.df e g := by
  unfold dl df
  simp [mul_sub, Finset.sum_sub_distrib]

omit [Fintype X] in
theorem inv_bij (k : Fin 3) : Function.Bijective (S.m k) := (Function.Involutive.bijective (S.mm k))

theorem sum_inv (k : Fin 3) (F : X → ℚ) : ∑ x, F (S.m k x) = ∑ x, F x := (inv_bij (S := S) k).sum_comp F

variable {c : Fin 3 → X → ℚ}

theorem energy (hc : ∀ k x, c k (S.m k x) = c k x) (f g : X → ℚ) : ∑ x, f x * S.lap c g x = 1 / 2 * ∑ k, ∑ x, c k x * (S.df (k, x) f * S.df (k, x) g) := by
  unfold lap
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := sum_inv (S := S) k fun x => f x * (c k x * (g x - g (S.m k x)))
  have h2 : ∀ x, 1 / 2 * (c k x * (S.df (k, x) f * S.df (k, x) g)) = 1 / 2 * (f x * (c k x * (g x - g (S.m k x)))) + 1 / 2 * (f (S.m k x) * (c k (S.m k x) * (g (S.m k x) - g (S.m k (S.m k x))))) := by
    intro x
    unfold df
    simp only
    rw [S.mm, hc]; ring
  simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1]; ring

/-- without currents all voltages are zero -/
theorem flat (hc : S.Cd c) {g : X → ℚ} (h : ∑ x, g x * S.lap c g x ≤ 0) (e : Fin 3 × X) : S.df e g = 0 := by
  rw [energy hc.sym] at h
  have p : ∀ k x, 0 ≤ c k x * (S.df (k, x) g * S.df (k, x) g) := fun k x => mul_nonneg (by linarith [hc.lo k x]) (mul_self_nonneg _)
  have h1 : c e.1 e.2 * (S.df e g * S.df e g) ≤ ∑ k, ∑ x, c k x * (S.df (k, x) g * S.df (k, x) g) :=
    (Finset.single_le_sum (f := fun x => c e.1 x * (S.df (e.1, x) g * S.df (e.1, x) g)) (fun x _ => p e.1 x) (Finset.mem_univ e.2)).trans
      (Finset.single_le_sum (f := fun k => ∑ x, c k x * (S.df (k, x) g * S.df (k, x) g)) (fun k _ => Finset.sum_nonneg fun x _ => p k x) (Finset.mem_univ e.1))
  have h2 : S.df e g * S.df e g ≤ 0 := by nlinarith [hc.lo e.1 e.2, mul_self_nonneg (S.df e g)]
  exact mul_self_eq_zero.1 (le_antisymm h2 (mul_self_nonneg _))

def lapL (S : Gem X) (c : Fin 3 → X → ℚ) : (X → ℚ) →ₗ[ℚ] (X → ℚ) where
  toFun := S.lap c
  map_add' f g := by
    funext x; unfold lap; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  map_smul' t g := by
    funext x; unfold lap; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- equal currents, equal voltages -/
theorem uniq (hc : S.Cd c) {g g' : X → ℚ} (h : S.lap c g = S.lap c g') (e : Fin 3 × X) : S.df e g = S.df e g' := by
  have h1 : S.lap c (g - g') = 0 := by
    have := (lapL S c).map_sub g g'
    change S.lap c (g - g') = S.lap c g - S.lap c g' at this
    rw [this, h, sub_self]
  have h2 := flat hc (g := g - g') (le_of_eq (by rw [h1]; simp)) e
  unfold df at h2 ⊢
  simp only [Pi.sub_apply] at h2
  linarith

/-- the network can be solved -/
theorem solve (hc : S.Cd c) (e : Fin 3 × X) : ∃ g, S.lap c g = S.dl e := by
  by_contra hcon
  have h1 : S.dl e ∉ LinearMap.range (lapL S c) := fun ⟨g, hg⟩ => hcon ⟨g, hg⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem h1
  obtain ⟨a, ha⟩ : ∃ a : X → ℚ, a = fun x => f (Pi.single x 1) := ⟨_, rfl⟩
  have hf : ∀ b : X → ℚ, f b = ∑ x, a x * b x := by
    intro b
    conv_lhs => rw [← Finset.univ_sum_single b, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (Pi.single x (b x) : X → ℚ) = b x • Pi.single x 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, ha, mul_comm]
  have h2 : ∑ x, a x * S.lap c a x = 0 := by
    rw [← hf]
    exact LinearMap.mem_ker.1 (f2 ⟨a, rfl⟩)
  have h3 := flat hc h2.le e
  apply f1
  rw [hf, sum_dl, h3]

/-- the potential for current one at the edge `e`, and its voltage at `f` -/
def gr (S : Gem X) (c : Fin 3 → X → ℚ) (e : Fin 3 × X) : X → ℚ := if h : ∃ g, S.lap c g = S.dl e then h.choose else 0
def yy (S : Gem X) (c : Fin 3 → X → ℚ) (e f : Fin 3 × X) : ℚ := S.df f (S.gr c e)

theorem gr_lap (hc : S.Cd c) (e : Fin 3 × X) : S.lap c (S.gr c e) = S.dl e := by
  have h := solve hc e
  unfold gr; rw [dif_pos h]; exact h.choose_spec

theorem yy_eq (hc : S.Cd c) {e f : Fin 3 × X} {g : X → ℚ} (h : S.lap c g = S.dl e) : S.yy c e f = S.df f g := uniq hc ((gr_lap hc e).trans h.symm) f

theorem yy_comm (hc : S.Cd c) (e f : Fin 3 × X) : S.yy c e f = S.yy c f e := by
  have h1 : ∑ x, S.gr c e x * S.lap c (S.gr c f) x = S.yy c e f := by rw [gr_lap hc, sum_dl]; rfl
  have h2 : ∑ x, S.gr c f x * S.lap c (S.gr c e) x = S.yy c f e := by rw [gr_lap hc, sum_dl]; rfl
  rw [energy hc.sym] at h1 h2
  rw [← h1, ← h2]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem yy_self (hc : S.Cd c) (e : Fin 3 × X) : 0 < S.yy c e e := by
  have h1 : ∑ x, S.gr c e x * S.lap c (S.gr c e) x = S.yy c e e := by rw [gr_lap hc, sum_dl]; rfl
  by_contra hh
  have h2 := fun f => flat hc (h1.le.trans (not_lt.1 hh)) f
  have h3 : S.lap c (S.gr c e) e.2 = 0 := by
    unfold lap
    exact Finset.sum_eq_zero fun k _ => by rw [show S.gr c e e.2 - S.gr c e (S.m k e.2) = 0 from h2 (k, e.2), mul_zero]
  rw [gr_lap hc] at h3
  unfold dl at h3
  rw [if_pos rfl, if_neg (S.ne _ _).symm] at h3
  norm_num at h3

omit [Fintype X] in
theorem df_swap (e : Fin 3 × X) (g : X → ℚ) : S.df (e.1, S.m e.1 e.2) g = - S.df e g := by unfold df; simp only; rw [S.mm]; ring

/-- one conductance changed -/
def up (S : Gem X) (c : Fin 3 → X → ℚ) (f : Fin 3 × X) (t : ℚ) : Fin 3 → X → ℚ := fun k y => if k = f.1 ∧ (y = f.2 ∨ y = S.m f.1 f.2) then c k y + t else c k y

omit [Fintype X] in
theorem up_cd (hc : S.Cd c) {f : Fin 3 × X} {t : ℚ} (h1 : 1 ≤ c f.1 f.2 + t) (h2 : c f.1 f.2 + t ≤ 2) : S.Cd (S.up c f t) := by
  have e1 : ∀ k x, (k = f.1 ∧ (S.m k x = f.2 ∨ S.m k x = S.m f.1 f.2)) ↔ (k = f.1 ∧ (x = f.2 ∨ x = S.m f.1 f.2)) := by
    intro k x
    refine and_congr_right fun hk => ?_
    subst hk
    constructor
    · rintro (h | h)
      · right; rw [← h, S.mm]
      · left; exact (inv_bij _).1 h
    · rintro (h | h)
      · right; rw [h]
      · left; rw [h, S.mm]
  have e2 : ∀ k x, (k = f.1 ∧ (x = f.2 ∨ x = S.m f.1 f.2)) → c k x = c f.1 f.2 := by
    rintro k x ⟨rfl, rfl | rfl⟩
    · rfl
    · exact hc.sym _ _
  refine ⟨fun k x => ?_, fun k x => ?_, fun k x => ?_⟩
  · unfold up; simp only [e1, hc.sym]
  · unfold up; split_ifs with h
    · rw [e2 k x h]; exact h1
    · exact hc.lo k x
  · unfold up; split_ifs with h
    · rw [e2 k x h]; exact h2
    · exact hc.hi k x

omit [Fintype X] in
theorem up_lap (f : Fin 3 × X) (t : ℚ) (g : X → ℚ) (y : X) : S.lap (S.up c f t) g y = S.lap c g y + t * S.df f g * S.dl f y := by
  have h1 : ∀ k, S.up c f t k y * (g y - g (S.m k y)) = c k y * (g y - g (S.m k y)) + if k = f.1 then t * S.df f g * S.dl f y else 0 := by
    intro k
    unfold up df dl
    by_cases hk : k = f.1
    · subst hk
      by_cases h1 : y = f.2
      · subst h1; simp only [true_and, true_or, if_true, if_neg (S.ne f.1 f.2).symm]; ring
      · by_cases h2 : y = S.m f.1 f.2
        · subst h2; simp only [true_and, or_true, if_true, if_neg (S.ne f.1 f.2), S.mm]; ring
        · simp [h1, h2]
    · simp [hk]
  unfold lap
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ f.1, if_pos (Finset.mem_univ _)]

/-- the voltages after the change -/
theorem up_yy (hc : S.Cd c) {f : Fin 3 × X} {t : ℚ} (h1 : 1 ≤ c f.1 f.2 + t) (h2 : c f.1 f.2 + t ≤ 2) (h3 : 1 + t * S.yy c f f ≠ 0) (e r : Fin 3 × X) :
    S.yy (S.up c f t) e r = S.yy c e r - t * S.yy c e f / (1 + t * S.yy c f f) * S.yy c f r := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = t * S.yy c e f / (1 + t * S.yy c f f) := ⟨_, rfl⟩
  have e1 : ∀ q, S.df q (S.gr c e - μ • S.gr c f) = S.yy c e q - μ * S.yy c f q := fun q => by
    unfold yy df; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [← hμ, ← e1, yy_eq (up_cd hc h1 h2)]
  funext y
  rw [up_lap, e1]
  have e2 : S.lap c (S.gr c e - μ • S.gr c f) = S.dl e - μ • S.dl f := by
    have := (lapL S c).map_sub (S.gr c e) (μ • S.gr c f)
    rw [(lapL S c).map_smul] at this
    change S.lap c _ = S.lap c _ - μ • S.lap c _ at this
    rw [this, gr_lap hc, gr_lap hc]
  rw [e2]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e3 : t * (S.yy c e f - μ * S.yy c f f) = μ := by rw [hμ]; field_simp; ring
  rw [e3]; ring

end Gem

end PlanarLayout
