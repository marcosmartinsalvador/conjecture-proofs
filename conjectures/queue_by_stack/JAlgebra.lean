import conjectures.queue_by_stack.Basic

/-!
Algebraic properties of the list Hilbert transform `J` of the Hilbert-transform part of the written proof that need no
analysis: it is linear and real, it is skew-adjoint, and it commutes with every permutation
of the points that carries lists onto lists preserving the order inside each list.
-/

namespace QueueByStack.Analysis

open Finset

variable {m : ℕ}

namespace JAlgebra

theorem Phi_neg (t : ℝ) : Phi (-t) = -Phi t := by
  unfold Phi; rw [abs_neg]; ring

theorem lrank_perm {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι)
    (σ : Equiv.Perm (Pt m)) (hW : ∀ x y, W (σ x) = W (σ y) ↔ W x = W y)
    (hY : ∀ x y, W x = W y → (Y (σ x) < Y (σ y) ↔ Y x < Y y)) (x : Pt m) :
    lrank Y W (σ x) = lrank Y W x := by
  unfold lrank
  symm
  refine Finset.card_bij (fun z _ => σ z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨(hW z x).2 hz.1, (hY z x hz.1).2 hz.2⟩
  · intro a _ b _ h; exact σ.injective h
  · intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have h1 : W (σ.symm y) = W x := by
      rw [← hW]; simpa using hy.1
    refine ⟨h1, ?_⟩
    rw [← hY _ _ h1]; simpa using hy.2

end JAlgebra

theorem kappa_neg (k : ℤ) : kappa (-k) = -kappa k := by
  unfold kappa
  have h1 : ((-k : ℤ) : ℝ) + 1 = -((k : ℝ) - 1) := by push_cast; ring
  have h2 : ((-k : ℤ) : ℝ) = -(k : ℝ) := by push_cast; ring
  have h3 : ((-k : ℤ) : ℝ) - 1 = -((k : ℝ) + 1) := by push_cast; ring
  rw [h1, h3, h2, JAlgebra.Phi_neg, JAlgebra.Phi_neg, JAlgebra.Phi_neg]
  ring

theorem kappa_zero : kappa 0 = 0 := by
  have := kappa_neg 0
  simp only [neg_zero] at this
  linarith

theorem J_add {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (g h : Pt m → ℂ)
    (x : Pt m) : J Y W (fun y => g y + h y) x = J Y W g x + J Y W h x := by
  unfold J
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem J_sub {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (g h : Pt m → ℂ)
    (x : Pt m) : J Y W (fun y => g y - h y) x = J Y W g x - J Y W h x := by
  unfold J
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem J_smul {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (c : ℂ) (g : Pt m → ℂ)
    (x : Pt m) : J Y W (fun y => c * g y) x = c * J Y W g x := by
  unfold J
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- `J` is real: it commutes with complex conjugation. -/
theorem J_conj {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (g : Pt m → ℂ)
    (x : Pt m) :
    J Y W (fun y => (starRingEnd ℂ) (g y)) x = (starRingEnd ℂ) (J Y W g x) := by
  unfold J
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- `J` is skew-adjoint. -/
theorem inner_J {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (g h : Pt m → ℂ) :
    inner g (J Y W h) = -inner (J Y W g) h := by
  unfold inner mean J
  rw [← neg_div]
  congr 1
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : W x = W y
  · have hyx : W y = W x := hxy.symm
    simp only [hyx, ↓reduceIte]
    have hk : ((lrank Y W x : ℤ) - (lrank Y W y : ℤ)) = -((lrank Y W y : ℤ) - (lrank Y W x : ℤ)) := by ring
    rw [hk, kappa_neg]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · have hyx : ¬ W y = W x := fun h => hxy h.symm
    simp only [hyx, hxy, ↓reduceIte]
    simp

theorem re_inner_J_self {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι)
    (g : Pt m → ℂ) : (inner g (J Y W g)).re = 0 := by
  have h1 := inner_J Y W g g
  have h2 : inner (J Y W g) g = (starRingEnd ℂ) (inner g (J Y W g)) := by
    unfold inner mean
    rw [map_div₀, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [mul_comm]
    · rw [map_pow, map_ofNat]
  rw [h2] at h1
  have := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith

/-- `J` commutes with pullback by a permutation of the points that maps lists onto lists
and preserves the order of `Y` inside each list. -/
theorem J_comp_perm {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι)
    (σ : Equiv.Perm (Pt m)) (hW : ∀ x y, W (σ x) = W (σ y) ↔ W x = W y)
    (hY : ∀ x y, W x = W y → (Y (σ x) < Y (σ y) ↔ Y x < Y y)) (g : Pt m → ℂ) (x : Pt m) :
    J Y W (fun y => g (σ y)) x = J Y W g (σ x) := by
  unfold J
  rw [← Equiv.sum_comp σ (fun y => if W y = W (σ x) then
    ((kappa ((lrank Y W (σ x) : ℤ) - (lrank Y W y : ℤ)) : ℝ) : ℂ) * g y else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [JAlgebra.lrank_perm Y W σ hW hY, hW]

end QueueByStack.Analysis
