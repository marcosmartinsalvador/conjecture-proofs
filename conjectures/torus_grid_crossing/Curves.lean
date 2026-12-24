import conjectures.torus_grid_crossing.Cylinder
import Mathlib.Data.ZMod.Basic

/-!
# The curves of the drawing with `(m - 2) n` crossings

On the cylinder `(ℝ / n) × ℝ` the vertex `(i, j)` is the point `(j, i)`. The cycle `C_n` number `i`
is the circle at height `i`; the path `(0, j), (1, j), …, (m-1, j)` is vertical; and the closing
edge from `(m-1, j)` back to `(0, j)` is a flat arc just beside this path, which crosses the
circles `1, …, m-2` once each and nothing else.
-/

namespace TorusGridCrossing

open Set

/-- The flat arc: `0` at heights `0` and `m - 1`, between `0` and `1` at the heights between. -/
noncomputable def bump (m : ℕ) (h : ℝ) : ℝ := h * (m - 1 - h) / m ^ 2

lemma bump_zero (m : ℕ) : bump m 0 = 0 := by simp [bump]
lemma bump_end (m : ℕ) : bump m (m - 1) = 0 := by simp [bump]

lemma bump_pos {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (h0 : 0 < h) (h1 : h < m - 1) : 0 < bump m h := by
  have : 0 < m := by omega
  exact div_pos (mul_pos h0 (by linarith)) (by positivity)

lemma bump_lt {m : ℕ} (hm : 3 ≤ m) (h : ℝ) : bump m h < 1 := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [bump, div_lt_one (by positivity)]
  nlinarith [sq_nonneg (2 * h - (m - 1))]

lemma bump_cont (m : ℕ) : Continuous (bump m) := by unfold bump; fun_prop

/-- Comparing first coordinates on the cylinder. -/
lemma coord {n a b : ℕ} (ha : a < n) (hb : b < n) {s t : ℝ} (h1 : s - t < 1) (h2 : t - s < 1)
    {k : ℤ} (h : (a : ℝ) + s = b + t + k * n) : a = b ∧ s = t := by
  have h3 : (((a : ℤ) - b - k * n : ℤ) : ℝ) = t - s := by push_cast; linarith
  have h4 : (a : ℤ) - b - k * n < 1 := by
    have : (((a : ℤ) - b - k * n : ℤ) : ℝ) < 1 := by rw [h3]; exact h2
    exact_mod_cast this
  have h5 : -1 < (a : ℤ) - b - k * n := by
    have : (-1 : ℝ) < (((a : ℤ) - b - k * n : ℤ) : ℝ) := by rw [h3]; linarith
    exact_mod_cast this
  have h6 : (a : ℤ) - b - k * n = 0 := by omega
  have h7 : s = t := by rw [h6] at h3; push_cast at h3; linarith
  refine ⟨?_, h7⟩
  have h8 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · have : k * n ≤ (-1) * n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have : 1 * (n : ℤ) ≤ k * n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  rw [h8] at h6; omega

variable {m n : ℕ}

/-- The curve of an edge on the cylinder: `inl v` is the edge `v — v + (1,0)`, and `inr v` the
edge `v — v + (0,1)`. -/
noncomputable def lift (m n : ℕ) (a : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) (t : ℝ) : ℝ × ℝ :=
  match a with
  | .inl v => if v.1.val + 1 < m then ((v.2.val : ℝ) + 0, (v.1.val : ℝ) + t)
      else ((v.2.val : ℝ) + bump m ((m - 1) * t), (m - 1) * t)
  | .inr v => ((v.2.val : ℝ) + t, (v.1.val : ℝ))

lemma lift_path {v : ZMod m × ZMod n} (h : v.1.val + 1 < m) (t : ℝ) :
    lift m n (.inl v) t = ((v.2.val : ℝ) + 0, (v.1.val : ℝ) + t) := by
  simp only [lift, h, ite_true]

lemma lift_arc {v : ZMod m × ZMod n} (h : ¬ v.1.val + 1 < m) (t : ℝ) :
    lift m n (.inl v) t = ((v.2.val : ℝ) + bump m ((m - 1) * t), (m - 1) * t) := by
  simp only [lift, h, ite_false]

lemma lift_circle (v : ZMod m × ZMod n) (t : ℝ) :
    lift m n (.inr v) t = ((v.2.val : ℝ) + t, (v.1.val : ℝ)) := rfl

lemma lift_cont (a : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) : Continuous (lift m n a) := by
  have := bump_cont m
  rcases a with v | v
  · by_cases h : v.1.val + 1 < m
    · rw [funext (lift_path h)]; fun_prop
    · rw [funext (lift_arc h)]; fun_prop
  · rw [funext (lift_circle v)]; fun_prop

/-- `a` is a closing arc, `c` a circle edge, and `p` the point where they cross. -/
def IsX (a c : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) (p : ℝ × ℝ) : Prop :=
  ∃ v w : ZMod m × ZMod n, a = .inl v ∧ c = .inr w ∧ ¬ v.1.val + 1 < m ∧ w.2 = v.2 ∧
    0 < w.1.val ∧ w.1.val + 1 < m ∧ p = cyl n ((w.2.val : ℝ) + bump m w.1.val, w.1.val)

variable [NeZero m] [NeZero n]

lemma ext_val {v w : ZMod m × ZMod n} (h1 : v.1.val = w.1.val) (h2 : v.2.val = w.2.val) : v = w :=
  Prod.ext (ZMod.val_injective m h1) (ZMod.val_injective n h2)

lemma mid (hm : 3 ≤ m) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < ((m : ℝ) - 1) * t ∧ ((m : ℝ) - 1) * t < m - 1 := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · exact mul_pos (by linarith) h0
  · nlinarith

lemma last {v : ZMod m} (h : ¬ v.val + 1 < m) : v.val = m - 1 := by
  have := ZMod.val_lt v; omega

/-- The only meetings of two different edges are those of a closing arc and a circle. -/
lemma cross (hm : 3 ≤ m) (a c : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) (hne : a ≠ c)
    {s t : ℝ} (s0 : 0 < s) (s1 : s < 1) (t0 : 0 < t) (t1 : t < 1)
    (h : cyl n (lift m n a s) = cyl n (lift m n c t)) :
    IsX a c (cyl n (lift m n a s)) ∨ IsX c a (cyl n (lift m n a s)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key : ∀ (v w : ZMod m × ZMod n) (s t : ℝ), 0 < s → s < 1 → 0 < t → t < 1 →
      cyl n (lift m n (.inl v) s) = cyl n (lift m n (.inr w) t) →
      IsX (.inl v) (.inr w) (cyl n (lift m n (.inl v) s)) := by
    intro v w s t s0 s1 t0 t1 h
    by_cases hv : v.1.val + 1 < m
    · rw [lift_path hv, lift_circle, cyl_eq hn] at h
      obtain ⟨-, k, hk⟩ := h
      have := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).2
      linarith
    · obtain ⟨q0, q1⟩ := mid hm s0 s1
      have b0 := bump_pos hm q0 q1
      have b1 := bump_lt hm ((m - 1) * s)
      rw [lift_arc hv] at h ⊢
      rw [lift_circle, cyl_eq hn] at h
      obtain ⟨hh, k, hk⟩ := h
      have hj := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).1
      have hj' : w.2 = v.2 := ZMod.val_injective n hj.symm
      rw [hh] at q0 q1 ⊢
      refine ⟨v, w, rfl, rfl, hv, hj', by exact_mod_cast q0, ?_, by rw [hj]⟩
      have : ((w.1.val + 1 : ℕ) : ℝ) < m := by push_cast; linarith
      exact_mod_cast this
  rcases a with v | v <;> rcases c with w | w
  · exfalso
    apply hne
    by_cases hv : v.1.val + 1 < m <;> by_cases hw : w.1.val + 1 < m
    · rw [lift_path hv, lift_path hw, cyl_eq hn] at h
      obtain ⟨hh, k, hk⟩ := h
      have hj := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).1
      have hi := (coord (k := 0) (ZMod.val_lt v.1) (ZMod.val_lt w.1) (s := s) (t := t)
        (by linarith) (by linarith) (by rw [hh]; simp)).1
      rw [ext_val hi hj]
    · obtain ⟨q0, q1⟩ := mid hm t0 t1
      have b0 := bump_pos hm q0 q1
      have b1 := bump_lt hm ((m - 1) * t)
      rw [lift_path hv, lift_arc hw, cyl_eq hn] at h
      obtain ⟨hh, k, hk⟩ := h
      have := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).2
      linarith
    · obtain ⟨q0, q1⟩ := mid hm s0 s1
      have b0 := bump_pos hm q0 q1
      have b1 := bump_lt hm ((m - 1) * s)
      rw [lift_arc hv, lift_path hw, cyl_eq hn] at h
      obtain ⟨hh, k, hk⟩ := h
      have := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).2
      linarith
    · rw [lift_arc hv, lift_arc hw, cyl_eq hn] at h
      obtain ⟨hh, k, hk⟩ := h
      rw [hh] at hk
      have hj := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).1
      rw [ext_val ((last hv).trans (last hw).symm) hj]
  · exact Or.inl (key v w s t s0 s1 t0 t1 h)
  · right; rw [h]; exact key w v t s t0 t1 s0 s1 h.symm
  · exfalso
    apply hne
    rw [lift_circle, lift_circle, cyl_eq hn] at h
    obtain ⟨hh, k, hk⟩ := h
    have hj := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).1
    rw [ext_val (by exact_mod_cast hh) hj]

/-- No interior point of an edge is a vertex. -/
lemma avoid (hm : 3 ≤ m) (a : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) {t : ℝ} (t0 : 0 < t)
    (t1 : t < 1) (w : ZMod m × ZMod n) : cyl n (lift m n a t) ≠ cyl n (w.2.val, w.1.val) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e : ((w.2.val : ℝ), (w.1.val : ℝ)) = ((w.2.val : ℝ) + 0, (w.1.val : ℝ)) := by simp
  intro h
  rw [e] at h
  rcases a with v | v
  · by_cases hv : v.1.val + 1 < m
    · rw [lift_path hv, cyl_eq hn] at h
      have := (coord (k := 0) (ZMod.val_lt v.1) (ZMod.val_lt w.1) (s := t) (t := 0)
        (by linarith) (by linarith) (by rw [h.1]; simp)).2
      linarith
    · obtain ⟨q0, q1⟩ := mid hm t0 t1
      have b0 := bump_pos hm q0 q1
      have b1 := bump_lt hm ((m - 1) * t)
      rw [lift_arc hv, cyl_eq hn] at h
      obtain ⟨hh, k, hk⟩ := h
      have := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).2
      linarith
  · rw [lift_circle, cyl_eq hn] at h
    obtain ⟨hh, k, hk⟩ := h
    have := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).2
    linarith

/-- Every edge is drawn as an injective curve. -/
lemma lift_inj (hm : 3 ≤ m) (hn3 : 3 ≤ n) (a : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) {s t : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : cyl n (lift m n a s) = cyl n (lift m n a t)) : s = t := by
  have hn : 0 < n := by omega
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  rcases a with v | v
  · by_cases hv : v.1.val + 1 < m
    · rw [lift_path hv, lift_path hv, cyl_eq hn] at h
      linarith [h.1]
    · rw [lift_arc hv, lift_arc hv, cyl_eq hn] at h
      exact mul_left_cancel₀ (by linarith) h.1
  · rw [lift_circle, lift_circle, cyl_eq hn] at h
    obtain ⟨-, k, hk⟩ := h
    have h1 : (k : ℝ) * n = s - t := by linarith
    have h2 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hk' | hk'
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
    rw [h2] at h1; simp at h1; linarith

end TorusGridCrossing
