import conjectures.robot_wall_lower_bound.Step
import conjectures.robot_wall_lower_bound.Law

/-! The randomness of one level: the hidden bad side, two walks (one hides it from a robot that comes
from the left, one from a robot that comes from the right), a noise for each small copy, and a die. -/

namespace WallLower

open Finset

noncomputable section

variable (T N : ℕ) [NeZero N]

/-- bad side; steps of the first walk and noises; steps of the second walk; dice -/
abbrev Tht : Type := Bool × (Ix T → ZMod N) × (Fin T → ZMod N) × (Fin T × Bool → Fin 4)

variable {T N}

/-- laws of the steps (spread `m`) and of the noises (spread `m'`) -/
def PP (m m' : ℕ) : Ix T → ZMod N → ℝ
  | .inl _ => pw m
  | .inr _ => pw m'

lemma PP_pos (m m' : ℕ) (c : Ix T) (v : ZMod N) : 0 < PP m m' c v := by
  cases c <;> exact pw_pos _ _

lemma PP_sum (m m' : ℕ) (c : Ix T) : ∑ v : ZMod N, PP m m' c v = 1 := by
  cases c <;> exact pw_sum _

def quarter : Fin T × Bool → Fin 4 → ℝ := fun _ _ => 1 / 4

lemma quarter_sum (B : Fin T × Bool) : ∑ v, quarter B v = 1 := by
  simp [quarter]

/-- the chance of a point -/
def ww (m m' : ℕ) (θ : Tht T N) : ℝ :=
  1 / 2 * wt (PP m m') θ.2.1 * wt (fun _ => pw m) θ.2.2.1 * wt quarter θ.2.2.2

lemma ww_nonneg (m m' : ℕ) (θ : Tht T N) : 0 ≤ ww m m' θ := by
  unfold ww
  have h1 := wt_nonneg (fun c v => (PP_pos m m' c v).le) θ.2.1
  have h2 : 0 ≤ wt (fun _ => pw (m : ℝ)) θ.2.2.1 := wt_nonneg (fun _ v => (pw_pos _ v).le) _
  have h3 : 0 ≤ wt (quarter (T := T)) θ.2.2.2 := wt_nonneg (fun _ _ => by norm_num [quarter]) _
  positivity

/-- expectation -/
def Ex (m m' : ℕ) (F : Tht T N → ℝ) : ℝ := ∑ θ, ww m m' θ * F θ

variable {m m' : ℕ}

lemma Ex_eq (F : Tht T N → ℝ) : Ex m m' F = ∑ b, ∑ x, ∑ x', ∑ r,
    1 / 2 * wt (PP m m') x * wt (fun _ => pw m) x' * wt quarter r * F (b, x, x', r) := by
  unfold Ex
  simp_rw [Fintype.sum_prod_type]
  rfl

lemma Ex_add (F F' : Tht T N → ℝ) : Ex m m' (fun θ => F θ + F' θ) = Ex m m' F + Ex m m' F' := by
  unfold Ex; rw [← sum_add_distrib]; exact sum_congr rfl fun θ _ => by ring

lemma Ex_mul (a : ℝ) (F : Tht T N → ℝ) : Ex m m' (fun θ => a * F θ) = a * Ex m m' F := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring

lemma Ex_sum {ι : Type*} (s : Finset ι) (F : ι → Tht T N → ℝ) :
    Ex m m' (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, Ex m m' (F i) := by
  unfold Ex; rw [sum_comm]; exact sum_congr rfl fun θ _ => by rw [mul_sum]

lemma Ex_mono {F F' : Tht T N → ℝ} (h : ∀ θ, F θ ≤ F' θ) : Ex m m' F ≤ Ex m m' F' :=
  sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ) (ww_nonneg _ _ θ)

lemma Ex_one : Ex m m' (fun _ : Tht T N => 1) = 1 := by
  rw [Ex_eq]
  simp_rw [mul_one]
  have h1 : ∑ x, wt (PP (T := T) (N := N) m m') x = 1 := sum_wt (PP_sum m m')
  have h2 : ∑ x : Fin T → ZMod N, wt (fun _ => pw (m : ℝ)) x = 1 := sum_wt fun _ => pw_sum _
  have h3 : ∑ r, wt (quarter (T := T)) r = 1 := sum_wt quarter_sum
  simp_rw [← mul_sum, h3, mul_one, ← mul_sum, h2, mul_one, ← mul_sum, h1]
  simp

lemma Ex_const (a : ℝ) : Ex m m' (fun _ : Tht T N => a) = a := by
  have := Ex_mul (T := T) (N := N) (m := m) (m' := m') a fun _ => 1
  simpa [Ex_one] using this

/-- a die may be thrown afresh -/
lemma Ex_die (B : Fin T × Bool) (f : Tht T N → Fin 4 → ℝ)
    (hf : ∀ b x x' r v u, f (b, x, x', Function.update r B v) u = f (b, x, x', r) u) :
    Ex m m' (fun θ => f θ (θ.2.2.2 B)) = Ex m m' (fun θ => ∑ v, 1 / 4 * f θ v) := by
  rw [Ex_eq, Ex_eq]
  refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  have := resample (P := quarter (T := T)) quarter_sum B (fun r v => f (b, x, x', r) v)
    (fun r v u => hf b x x' r v u)
  have e : ∀ g : (Fin T × Bool → Fin 4) → ℝ, ∑ r, 1 / 2 * wt (PP m m') x *
      wt (fun _ => pw (m : ℝ)) x' * wt quarter r * g r
      = 1 / 2 * wt (PP m m') x * wt (fun _ => pw (m : ℝ)) x' * ∑ r, wt quarter r * g r := by
    intro g; rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  rw [e, e, this]
  rfl

/-- a step or a noise may be drawn afresh -/
lemma Ex_noise (c : Ix T) (f : Tht T N → ZMod N → ℝ)
    (hf : ∀ b x x' r v u, f (b, Function.update x c v, x', r) u = f (b, x, x', r) u) :
    Ex m m' (fun θ => f θ (θ.2.1 c)) = Ex m m' (fun θ => ∑ v, PP m m' c v * f θ v) := by
  rw [Ex_eq, Ex_eq]
  refine sum_congr rfl fun b _ => ?_
  have key : ∀ g : (Ix T → ZMod N) → (Fin T → ZMod N) → (Fin T × Bool → Fin 4) → ℝ,
      ∑ x, ∑ x', ∑ r, 1 / 2 * wt (PP m m') x * wt (fun _ => pw (m : ℝ)) x' * wt quarter r * g x x' r
      = ∑ x', ∑ r, 1 / 2 * wt (fun _ => pw (m : ℝ)) x' * wt quarter r *
        ∑ x, wt (PP m m') x * g x x' r := by
    intro g
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [key fun x x' r => f (b, x, x', r) (x c),
    key fun x x' r => ∑ v, PP m m' c v * f (b, x, x', r) v]
  refine sum_congr rfl fun x' _ => sum_congr rfl fun r _ => ?_
  rw [resample (P := PP m m') (PP_sum m m') c (fun x v => f (b, x, x', r) v)
    (fun x v u => hf b x x' r v u)]

lemma Ex_noise' (c : Fin T) (f : ZMod N → ℝ) :
    Ex m m' (fun θ : Tht T N => f (θ.2.2.1 c)) = ∑ v, pw m v * f v := by
  rw [← Ex_const (T := T) (N := N) (m := m) (m' := m') (∑ v, pw m v * f v), Ex_eq, Ex_eq]
  refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have := resample (P := fun _ : Fin T => pw (N := N) (m : ℝ)) (fun _ => pw_sum _) c
    (fun _ v => f v) (fun _ _ _ => rfl)
  have e : ∀ g : (Fin T → ZMod N) → ℝ, ∑ x', 1 / 2 * wt (PP m m') x *
      wt (fun _ => pw (m : ℝ)) x' * wt quarter r * g x'
      = 1 / 2 * wt (PP m m') x * wt quarter r * ∑ x', wt (fun _ => pw (m : ℝ)) x' * g x' := by
    intro g; rw [mul_sum]; exact sum_congr rfl fun x' _ => by ring
  rw [e, e, this]

/-- the second walk, read from the right -/
def wr (x' : Fin T → ZMod N) (t : ℕ) : ZMod N := mwalk (ext0 x') (T - 1 - t)

/-- what the die says: off, on, or by the number `g` -/
def die (M : ℕ) (r : Fin 4) (g : ZMod N) : Bool :=
  if r = 0 then false else if r = 1 then true else decide (g.val < M)

/-- which small copies are there -/
def onn (M : ℕ) (θ : Tht T N) (t : Fin T) (σ : Bool) : Bool :=
  die M (θ.2.2.2 (t, σ)) (lev (wr θ.2.2.1) θ.1 θ.2.1 t σ)

/-- the walks at slot `t` -/
def YY (θ : Tht T N) (t : Fin T) : ZMod N := mwalk (ext0 fun i => θ.2.1 (.inl i)) t + wr θ.2.2.1 t

lemma die_sum (M : ℕ) (g : ZMod N) :
    ∑ v : Fin 4, 1 / 4 * b2r (die M v g) = 1 / 4 + 1 / 2 * if g.val < M then 1 else 0 := by
  rw [Fin.sum_univ_four]
  by_cases h : g.val < M <;> simp [die, b2r, h] <;> norm_num

lemma lev_die (θ : Tht T N) (t : Fin T) (σ : Bool) : lev (wr θ.2.2.1) θ.1 θ.2.1 t σ
    = θ.2.1 (.inr (t, σ)) + (YY θ t + if σ = θ.1 then 1 else 0) := rfl

/-- chance that the small copy on side `s` is there, if the choice of `s` does not depend on the
noise and the dice of this slot -/
lemma Ex_on (M : ℕ) (t : Fin T) (s : Tht T N → Bool)
    (h1 : ∀ b x x' r σ v, s (b, x, x', Function.update r (t, σ) v) = s (b, x, x', r))
    (h2 : ∀ b x x' r σ v, s (b, Function.update x (.inr (t, σ)) v, x', r) = s (b, x, x', r)) :
    Ex m m' (fun θ => b2r (onn M θ t (s θ)))
      = Ex m m' (fun θ => 1 / 4 + 1 / 2 * GG M m' (YY θ t + if s θ = θ.1 then 1 else 0)) := by
  have e1 : ∀ (f : Bool → ℝ) (a : Bool), f a = ∑ σ, if a = σ then f σ else 0 := by
    intro f a; simp
  have e2 : ∀ θ : Tht T N, b2r (onn M θ t (s θ)) = ∑ σ, if s θ = σ then b2r (onn M θ t σ) else 0 :=
    fun θ => e1 (fun σ => b2r (onn M θ t σ)) (s θ)
  have e3 : ∀ θ : Tht T N, 1 / 4 + 1 / 2 * GG M m' (YY θ t + if s θ = θ.1 then 1 else 0)
      = ∑ σ, if s θ = σ then 1 / 4 + 1 / 2 * GG M m' (YY θ t + if σ = θ.1 then 1 else 0) else 0 :=
    fun θ => e1 (fun σ => 1 / 4 + 1 / 2 * GG M m' (YY θ t + if σ = θ.1 then 1 else 0)) (s θ)
  simp_rw [e2, e3]
  rw [Ex_sum, Ex_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h3 := Ex_die (m := m) (m' := m') (t, σ) (fun (θ : Tht T N) v =>
    if s θ = σ then b2r (die M v (lev (wr θ.2.2.1) θ.1 θ.2.1 t σ)) else 0)
    (fun b x x' r v u => by dsimp only; rw [h1])
  have h4 := Ex_noise (m := m) (m' := m') (.inr (t, σ)) (fun (θ : Tht T N) v =>
    if s θ = σ then 1 / 4 + 1 / 2 * (if (v + (YY θ t + if σ = θ.1 then 1 else 0)).val < M
      then (1 : ℝ) else 0) else 0)
    (fun b x x' r v u => by
      dsimp only; rw [h2]
      have : YY ((b, Function.update x (.inr (t, σ)) v, x', r) : Tht T N) t
          = YY ((b, x, x', r) : Tht T N) t := by
        unfold YY; simp
      rw [this])
  refine h3.trans ?_
  have e4 : (fun θ : Tht T N => ∑ v : Fin 4, 1 / 4 *
      if s θ = σ then b2r (die M v (lev (wr θ.2.2.1) θ.1 θ.2.1 t σ)) else 0)
      = fun θ => if s θ = σ then 1 / 4 + 1 / 2 * (if (θ.2.1 (.inr (t, σ)) + (YY θ t +
        if σ = θ.1 then 1 else 0)).val < M then (1 : ℝ) else 0) else 0 := by
    funext θ
    by_cases h : s θ = σ
    · simp only [if_pos h]; rw [die_sum, lev_die]
    · simp [if_neg h]
  rw [e4, h4]
  congr 1
  funext θ
  by_cases h : s θ = σ
  · simp only [if_pos h]
    unfold GG
    have h5 := pw_sum (N := N) (m' : ℝ)
    simp only [PP, mul_add, sum_add_distrib, ← sum_mul, h5, one_mul]
    congr 1
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  · simp [if_neg h]

end

end WallLower
