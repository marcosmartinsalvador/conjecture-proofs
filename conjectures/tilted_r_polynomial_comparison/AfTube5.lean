import conjectures.tilted_r_polynomial_comparison.AfTube4

/-!
# Tube elements, part 5: chains give walks (endpoint (i))

An upward chain out of `w(u) = T(x, u, μ + wt(x,u))` is followed by *runs* of step records:
the state is `(x', z', c)` with tube element `T(x', z', μ + cochar c)` (`stEl`); an X-step
changes `x'`, a Z-step changes `z'`, both add `mult • β^∨` to `c` (`xzNext`).
* Step 1 (`xz_classify`): out of a state with `c ≥ 0` and strictly decreasing levels, an upward
  reflection whose result is no longer than some `w_{μ,x'}(v')` is a non-crossing upward X- or
  Z-step (`tube_up_classify` gives the step; crossing would cost too much length: with
  `N = ℓ(w_0)`, `ℓ(f t) ≥ -N + ⟨μ,2ρ⟩ + 2|c| + 2 mult` (`affLen_tubeEl_ge`) against
  `ℓ(w_{μ,x'}(v')) ≤ 3N + ⟨μ,2ρ⟩`, while crossing a level forces `|c| + mult ≥ 2N + 1`).
  Along a chain: `chain_xz`.
* Step 2 (`xz_core`, finite): a run of upward steps from `(x, u, W)` to `(x, v, W + wt(u,v))`
  has no X-steps, every Z-step has `d = [z i > z j]`, and the labels form a minimal-weight walk.
* Endpoint (i) (`minWalk_of_chain`, He-Yu Prop. 4.12(2)): every chain `w(u) → ⋯ → w(v)` is the
  `tubeChain` of a minimal-weight walk.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ## Runs of step records -/

/-- The tube element of a state `(x', z', c)`. -/
def stEl (μ : Fin n → ℤ) (s : Perm n × Perm n × (Fin n → ℤ)) : Equiv.Perm ℤ :=
  tubeEl n s.1 s.2.1 (μ + corootEps s.2.2)

/-- The state after a step record: `(x', z', c)`, `c` in simple-coroot coordinates. -/
def xzNext (s : Perm n × Perm n × (Fin n → ℤ)) (st : Bool × PosRoot n × ℕ) :
    Perm n × Perm n × (Fin n → ℤ) :=
  if st.1 then (mulRefl s.1 st.2.1, s.2.1, s.2.2 + (st.2.2 : ℤ) • coroot st.2.1)
  else (s.1, mulRefl s.2.1 st.2.1, s.2.2 + (st.2.2 : ℤ) • coroot st.2.1)

def xzEnd : Perm n × Perm n × (Fin n → ℤ) → List (Bool × PosRoot n × ℕ) →
    Perm n × Perm n × (Fin n → ℤ)
  | s, [] => s
  | s, st :: l => xzEnd (xzNext s st) l

/-- The reflections of a run. -/
def xzRun (μ : Fin n → ℤ) :
    Perm n × Perm n × (Fin n → ℤ) → List (Bool × PosRoot n × ℕ) → List (Equiv.Perm ℤ)
  | _, [] => []
  | s, st :: l => tubeStepRefl s.1 (μ + corootEps s.2.2) st :: xzRun μ (xzNext s st) l

/-- Every step of the run is non-crossing and upward. -/
def xzValid (μ : Fin n → ℤ) :
    Perm n × Perm n × (Fin n → ℤ) → List (Bool × PosRoot n × ℕ) → Prop
  | _, [] => True
  | s, st :: l => tubeStepOK s.1 s.2.1 (μ + corootEps s.2.2) st ∧ xzValid μ (xzNext s st) l

/-- The Z-steps of a walk, with the minimal multiplicities `d = [z i > z j]`. -/
def zSteps : Perm n → List (PosRoot n) → List (Bool × PosRoot n × ℕ)
  | _, [] => []
  | z, β :: l => (false, β, if z β.1.2 < z β.1.1 then 1 else 0) :: zSteps (mulRefl z β) l

/-- The invariants of a state: `c ≥ 0`, last coordinate of `c` zero, levels strictly
decreasing. -/
def StInv (μ : Fin n → ℤ) (s : Perm n × Perm n × (Fin n → ℤ)) : Prop :=
  0 ≤ s.2.2 ∧ (∀ m : Fin n, m.val + 1 = n → s.2.2 m = 0) ∧ StrictAnti (μ + corootEps s.2.2)

theorem tubeStepNext_lev (x z : Perm n) (ν : Fin n → ℤ) (st : Bool × PosRoot n × ℕ) :
    (tubeStepNext x z ν st).2.2 = ν + (st.2.2 : ℤ) • corootEps (coroot st.2.1) := by
  unfold tubeStepNext; cases st.1 <;> rfl

theorem xzNext_tube (μ : Fin n → ℤ) (s : Perm n × Perm n × (Fin n → ℤ))
    (st : Bool × PosRoot n × ℕ) :
    tubeStepNext s.1 s.2.1 (μ + corootEps s.2.2) st =
      ((xzNext s st).1, (xzNext s st).2.1, μ + corootEps (xzNext s st).2.2) := by
  unfold tubeStepNext xzNext
  cases st.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, corootEps_add, corootEps_smul, add_assoc]

theorem stEl_mul (μ : Fin n → ℤ) (s : Perm n × Perm n × (Fin n → ℤ))
    (st : Bool × PosRoot n × ℕ) :
    stEl μ s * tubeStepRefl s.1 (μ + corootEps s.2.2) st = stEl μ (xzNext s st) := by
  unfold stEl
  rw [tubeEl_mul_tubeStepRefl, xzNext_tube]

theorem xzNext_c (s : Perm n × Perm n × (Fin n → ℤ)) (st : Bool × PosRoot n × ℕ) :
    (xzNext s st).2.2 = s.2.2 + (st.2.2 : ℤ) • coroot st.2.1 := by
  unfold xzNext; cases st.1 <;> rfl

theorem stInv_next {μ : Fin n → ℤ} {s : Perm n × Perm n × (Fin n → ℤ)}
    {st : Bool × PosRoot n × ℕ} (hinv : StInv μ s)
    (hok : tubeStepOK s.1 s.2.1 (μ + corootEps s.2.2) st) : StInv μ (xzNext s st) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  rw [StInv, xzNext_c]
  refine ⟨?_, ?_, ?_⟩
  · intro m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact add_nonneg (h1 m) (mul_nonneg (by positivity) (coroot_nonneg st.2.1 m))
  · intro m hm
    simp [h2 m hm, coroot_last st.2.1 m hm]
  · rw [corootEps_add, corootEps_smul, ← add_assoc]
    exact strictAnti_add_eps h3 st.2.1 (by positivity) hok.1

/-! ## Step 1 -/

theorem sum_corootEps_lev {μ : Fin n → ℤ} (hsum : ∑ i, μ i = 0) {c : Fin n → ℤ}
    (hc : ∀ m : Fin n, m.val + 1 = n → c m = 0) : ∑ k, (μ + corootEps c) k = 0 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, sum_corootEps hc, add_zero]

/-- An upward reflection step out of an admissible state, whose result is not longer than some
`w_{μ,x'}(v')`, is a non-crossing upward X- or Z-step. -/
theorem xz_classify (hn : 2 ≤ n) {μ : Fin n → ℤ} (hsum : ∑ i, μ i = 0)
    (hμ : GapGe μ (tubeGap n)) (s : Perm n × Perm n × (Fin n → ℤ)) (hinv : StInv μ s)
    {t : Equiv.Perm ℤ} (ht : IsAffRefl n t)
    (hup : affLen n (stEl μ s) < affLen n (stEl μ s * t)) (x' v' : Perm n)
    (htop : affLen n (stEl μ s * t) ≤ affLen n (hyEmb n μ x' v')) :
    ∃ st : Bool × PosRoot n × ℕ, tubeStepOK s.1 s.2.1 (μ + corootEps s.2.2) st ∧
      t = tubeStepRefl s.1 (μ + corootEps s.2.2) st := by
  obtain ⟨hc, hcl, hν⟩ := hinv
  unfold stEl at hup htop
  obtain ⟨st, hstup, rfl⟩ :=
    tube_up_classify hn s.1 s.2.1 hν (sum_corootEps_lev hsum hcl) ht hup
  refine ⟨st, ⟨?_, hstup⟩, rfl⟩
  obtain ⟨b, ⟨⟨i, j⟩, hij⟩, d⟩ := st
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := by positivity
  have hij' : i.val < j.val := hij
  have hji : (1 : ℤ) ≤ ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) := by omega
  have hbound : ∑ m, s.2.2 m + (d : ℤ) * (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ≤
      2 * (invCount (Fin.revPerm : Perm n) : ℤ) := by
    have e1 := affLen_tubeEl_ge
      (tubeStepNext s.1 s.2.1 (μ + corootEps s.2.2) (b, ⟨(i, j), hij⟩, d)).1
      (tubeStepNext s.1 s.2.1 (μ + corootEps s.2.2) (b, ⟨(i, j), hij⟩, d)).2.1
      (tubeStepNext s.1 s.2.1 (μ + corootEps s.2.2) (b, ⟨(i, j), hij⟩, d)).2.2
    rw [← tubeEl_mul_tubeStepRefl, tubeStepNext_lev, pairSum_add, pairSum_add,
      pairSum_corootEps hcl, pairSum_eps] at e1
    dsimp only at e1
    have e2 := affLen_hyEmb hμ x' v'
    have i1 : (invCount v' : ℤ) ≤ invCount (Fin.revPerm : Perm n) := by
      exact_mod_cast invCount_le v'
    have i2 : (invCount
        (tubeStepNext s.1 s.2.1 (μ + corootEps s.2.2) (b, ⟨(i, j), hij⟩, d)).1 : ℤ) ≤
        invCount (Fin.revPerm : Perm n) := by exact_mod_cast invCount_le _
    have i3 := sum_depthVec_le x' v'
    have i4 : ((affLen n (tubeEl n s.1 s.2.1 (μ + corootEps s.2.2) *
        tubeStepRefl s.1 (μ + corootEps s.2.2) (b, ⟨(i, j), hij⟩, d)) : ℕ) : ℤ) ≤
        affLen n (hyEmb n μ x' v') := by exact_mod_cast htop
    have i5 : (0 : ℤ) ≤
        invCount (tubeStepNext s.1 s.2.1 (μ + corootEps s.2.2) (b, ⟨(i, j), hij⟩, d)).2.1 := by
      positivity
    have i6 : (0 : ℤ) ≤ invCount x' := by positivity
    linarith
  have hdmul : (d : ℤ) ≤ d * (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) := le_mul_of_one_le_right hd0 hji
  have hG : tubeGap n = 2 * (invCount (Fin.revPerm : Perm n) : ℤ) + 1 := rfl
  show (∀ k : Fin n, k < i → _ + (d : ℤ) < _) ∧ (∀ k : Fin n, j < k → _ < _ - (d : ℤ))
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · by_contra hcon
    have hk' : k.val < i.val := hk
    have hp1 : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp only; omega)
    have hkp : k ≤ (⟨i.val - 1, by omega⟩ : Fin n) := by
      rw [Fin.le_def]; simp only; omega
    have h1 := hν.antitone hkp
    have h2 := gap_add_corootEps_ge (μ := μ) hc ⟨i.val - 1, by omega⟩ (by simp only; omega)
    have h3 := hμ ⟨i.val - 1, by omega⟩ (by simp only; omega)
    simp only [hp1] at h2 h3
    linarith
  · by_contra hcon
    have hk' : j.val < k.val := hk
    have hj1 : j.val + 1 < n := by have := k.isLt; omega
    have hkp : (⟨j.val + 1, hj1⟩ : Fin n) ≤ k := by rw [Fin.le_def]; exact hk'
    have h1 := hν.antitone hkp
    have h2 := gap_add_corootEps_ge (μ := μ) hc j hj1
    have h3 := hμ j hj1
    linarith

/-- Step 1 along a chain: an `AffChain` out of an admissible state whose end is no longer than
some `w_{μ,x'}(v')` is a valid run. -/
theorem chain_xz (hn : 2 ≤ n) {μ : Fin n → ℤ} (hsum : ∑ i, μ i = 0)
    (hμ : GapGe μ (tubeGap n)) (x' v' : Perm n) :
    ∀ (ts : List (Equiv.Perm ℤ)) (s : Perm n × Perm n × (Fin n → ℤ)) (h : Equiv.Perm ℤ),
      StInv μ s → AffChain n (stEl μ s) h ts → affLen n h ≤ affLen n (hyEmb n μ x' v') →
      ∃ steps : List (Bool × PosRoot n × ℕ), xzValid μ s steps ∧ ts = xzRun μ s steps ∧
        h = stEl μ (xzEnd s steps) ∧ StInv μ (xzEnd s steps) := by
  intro ts
  induction ts with
  | nil =>
    intro s h hinv hch _
    exact ⟨[], trivial, rfl, (show stEl μ s = h from hch).symm, hinv⟩
  | cons t ts ih =>
    intro s h hinv hch htop
    obtain ⟨ht, hup, hrest⟩ := hch
    have hle := hrest.affLen_le
    obtain ⟨st, hok, rfl⟩ := xz_classify hn hsum hμ s hinv ht hup x' v' (le_trans hle htop)
    rw [stEl_mul] at hrest
    obtain ⟨steps, hv, hts, hh, hinv'⟩ :=
      ih (xzNext s st) h (stInv_next hinv hok) hrest htop
    exact ⟨st :: steps, ⟨hok, hv⟩, by rw [hts]; rfl, hh, hinv'⟩

/-! ## Step 2 (finite) -/

/-- `[z i > z j]` -/
def indZ (z : Perm n) (β : PosRoot n) : ℤ := if z β.1.2 < z β.1.1 then 1 else 0

/-- The Z-labels of a run. -/
def zLab : Perm n × Perm n × (Fin n → ℤ) → List (Bool × PosRoot n × ℕ) → List (PosRoot n)
  | _, [] => []
  | s, st :: l => if st.1 then zLab (xzNext s st) l else st.2.1 :: zLab (xzNext s st) l

/-- The excess of a run over the weight of its Z-walk. -/
def xzExc : Perm n × Perm n × (Fin n → ℤ) → List (Bool × PosRoot n × ℕ) → Fin n → ℤ
  | _, [] => 0
  | s, st :: l =>
    (if st.1 then (st.2.2 : ℤ) • coroot st.2.1
      else ((st.2.2 : ℤ) - indZ s.2.1 st.2.1) • coroot st.2.1) + xzExc (xzNext s st) l

/-- The number of X-steps. -/
def nX : List (Bool × PosRoot n × ℕ) → ℕ
  | [] => 0
  | st :: l => (if st.1 then 1 else 0) + nX l

theorem xz_walk : ∀ (steps : List (Bool × PosRoot n × ℕ)) (s : Perm n × Perm n × (Fin n → ℤ)),
    (walk (zLab s steps) univ s.2.1).1 = (xzEnd s steps).2.1 ∧
      (xzEnd s steps).2.2 = s.2.2 + (walk (zLab s steps) univ s.2.1).2 + xzExc s steps := by
  intro steps
  induction steps with
  | nil => intro s; simp [zLab, xzEnd, xzExc, walk_univ_nil]
  | cons st l ih =>
    intro s
    obtain ⟨b, β, d⟩ := st
    obtain ⟨ih1, ih2⟩ := ih (xzNext s (b, β, d))
    cases b
    · simp only [zLab, xzEnd, xzExc, Bool.false_eq_true, ↓reduceIte, walk_univ_cons]
      simp only [xzNext, Bool.false_eq_true, ↓reduceIte] at ih1 ih2 ⊢
      refine ⟨ih1, ?_⟩
      rw [ih2, edgeWt_eq_ind]
      unfold indZ
      rw [sub_smul]
      abel
    · simp only [zLab, xzEnd, xzExc, ↓reduceIte]
      simp only [xzNext, ↓reduceIte] at ih1 ih2 ⊢
      refine ⟨ih1, ?_⟩
      rw [ih2]
      abel

theorem xz_count {μ : Fin n → ℤ} : ∀ (steps : List (Bool × PosRoot n × ℕ))
    (s : Perm n × Perm n × (Fin n → ℤ)), xzValid μ s steps →
    0 ≤ xzExc s steps ∧
      (invCount (xzEnd s steps).1 : ℤ) + nX steps ≤ invCount s.1 + 2 * ∑ m, xzExc s steps m := by
  intro steps
  induction steps with
  | nil => intro s _; simp [xzExc, xzEnd, nX]
  | cons st l ih =>
    intro s hv
    obtain ⟨b, β, d⟩ := st
    obtain ⟨hok, hv'⟩ := hv
    obtain ⟨ih1, ih2⟩ := ih _ hv'
    have hup := hok.2
    have hcor := coroot_nonneg β
    have hsc := sum_coroot β
    have hji : β.1.1.val < β.1.2.val := β.2
    cases b
    · simp only [tubeStepUp, Bool.false_eq_true, ↓reduceIte] at hup
      simp only [xzNext, Bool.false_eq_true, ↓reduceIte] at ih1 ih2 ⊢
      have hdi : 0 ≤ (d : ℤ) - indZ s.2.1 β := by
        unfold indZ; split_ifs with h
        · have := hup h; omega
        · omega
      have he : 0 ≤ ((d : ℤ) - indZ s.2.1 β) • coroot β := smul_nonneg hdi hcor
      have hse : 0 ≤ ∑ m, (((d : ℤ) - indZ s.2.1 β) • coroot β) m :=
        Finset.sum_nonneg fun m _ => he m
      simp only [xzExc, xzEnd, nX, xzNext, Bool.false_eq_true, ↓reduceIte, zero_add]
      refine ⟨add_nonneg he ih1, ?_⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      linarith
    · simp only [tubeStepUp, ↓reduceIte] at hup
      simp only [xzNext, ↓reduceIte] at ih1 ih2 ⊢
      have he : 0 ≤ (d : ℤ) • coroot β := smul_nonneg (by positivity) hcor
      have hse : ∑ m, ((d : ℤ) • coroot β) m = d * ((β.1.2.val : ℤ) - β.1.1.val) := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsc]
      have hinv : (invCount (mulRefl s.1 β) : ℤ) + 1 ≤
          invCount s.1 + 2 * (d * ((β.1.2.val : ℤ) - β.1.1.val)) := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0
          have hx : s.1 β.1.2 < s.1 β.1.1 := by
            rcases lt_or_gt_of_ne (fun e => (ne_of_lt β.2) (s.1.injective e)) with h | h
            · have := hup h; omega
            · exact h
          have := invCount_mulRefl_gt s.1 β hx
          push_cast; linarith
        · have := invCount_mulRefl_upper s.1 β
          have h1 : (1 : ℤ) ≤ d := by exact_mod_cast h0
          have h2 : (1 : ℤ) ≤ (β.1.2.val : ℤ) - β.1.1.val := by omega
          nlinarith
      simp only [xzExc, xzEnd, nX, xzNext, ↓reduceIte]
      refine ⟨add_nonneg he ih1, ?_⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib, hse]
      push_cast
      linarith

theorem xz_tight {μ : Fin n → ℤ} : ∀ (steps : List (Bool × PosRoot n × ℕ))
    (s : Perm n × Perm n × (Fin n → ℤ)), xzValid μ s steps → xzExc s steps = 0 →
    nX steps = 0 → steps = zSteps s.2.1 (zLab s steps) := by
  intro steps
  induction steps with
  | nil => intro s _ _ _; rfl
  | cons st l ih =>
    intro s hv he hx
    obtain ⟨b, β, d⟩ := st
    obtain ⟨hok, hv'⟩ := hv
    cases b
    · simp only [nX, Bool.false_eq_true, ↓reduceIte, zero_add] at hx
      have hup := hok.2
      simp only [tubeStepUp, Bool.false_eq_true, ↓reduceIte] at hup
      have h1 := (xz_count l _ hv').1
      have hdi : 0 ≤ (d : ℤ) - indZ s.2.1 β := by
        unfold indZ; split_ifs with h
        · have := hup h; omega
        · omega
      have hcor := coroot_nonneg β
      simp only [xzExc, Bool.false_eq_true, ↓reduceIte] at he
      have hfst := congrFun he β.1.1
      have hrest : xzExc (xzNext s (false, β, d)) l = 0 := by
        funext m
        have a1 := congrFun he m
        have a2 := h1 m
        have a3 : 0 ≤ (((d : ℤ) - indZ s.2.1 β) • coroot β) m := smul_nonneg hdi (hcor m)
        simp only [Pi.add_apply, Pi.zero_apply] at a1 a2 a3 ⊢
        linarith
      rw [hrest] at hfst
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coroot_fst, mul_one, Pi.zero_apply,
        add_zero] at hfst
      have hd : d = if s.2.1 β.1.2 < s.2.1 β.1.1 then 1 else 0 := by
        unfold indZ at hfst; split_ifs at hfst ⊢ <;> omega
      have ih' := ih _ hv' hrest hx
      simp only [zLab, Bool.false_eq_true, ↓reduceIte, zSteps]
      rw [← hd]
      exact congrArg (List.cons _) ih'
    · simp [nX] at hx

/-- Step 2: a valid run from `(x, u, W)` to `(x, v, W + wt(u,v))` consists of the Z-steps of a
minimal-weight walk with minimal multiplicities. -/
theorem xz_core {μ : Fin n → ℤ} {x u v : Perm n} {W : Fin n → ℤ}
    {steps : List (Bool × PosRoot n × ℕ)} (hv : xzValid μ (x, u, W) steps)
    (hend : xzEnd (x, u, W) steps = (x, v, W + depthVec u v)) :
    ∃ l : List (PosRoot n), walk l univ u = (v, depthVec u v) ∧ steps = zSteps u l := by
  obtain ⟨hw1, hw2⟩ := xz_walk steps (x, u, W)
  obtain ⟨hc1, hc2⟩ := xz_count steps (x, u, W) hv
  rw [hend] at hw1 hw2 hc2
  simp only at hw1 hw2 hc2
  set l := zLab (x, u, W) steps
  set E := (walk l univ u).2
  set ex := xzExc (x, u, W) steps
  have hge := walk_wt_ge l univ u
  rw [hw1] at hge
  have hex : ex = 0 := by
    funext m
    have a1 := congrFun hw2 m
    have a2 := hge m
    have a3 := hc1 m
    simp only [Pi.add_apply, Pi.zero_apply] at a1 a2 a3 ⊢
    linarith
  have hE : E = depthVec u v := by
    funext m
    have a1 := congrFun hw2 m
    have a3 := congrFun hex m
    simp only [Pi.add_apply, Pi.zero_apply] at a1 a3
    linarith
  have hnx : nX steps = 0 := by
    rw [hex] at hc2
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero] at hc2
    omega
  refine ⟨l, Prod.ext hw1 hE, xz_tight steps (x, u, W) hv hex hnx⟩

/-- Along a minimal-weight walk through `x`, the run of its Z-steps is `tubeChain`. -/
theorem xzRun_zSteps (μ : Fin n → ℤ) {x u v : Perm n}
    (hx : depthVec x u + depthVec u v = depthVec x v) {l : List (PosRoot n)}
    (hl : walk l univ u = (v, depthVec u v)) :
    xzRun μ (x, u, depthVec x u) (zSteps u l) = tubeChain n μ x u l := by
  induction l generalizing u with
  | nil => rfl
  | cons β l ih =>
    obtain ⟨hst, hx', hl'⟩ := minWalk_cons hx hl
    simp only [zSteps, xzRun, tubeChain, List.cons.injEq]
    constructor
    · simp only [tubeStepRefl, Bool.false_eq_true, ↓reduceIte, tubeRefl, hyLabel, hyNu_eq]
      push_cast
      ring_nf
    · have e : xzNext (x, u, depthVec x u) (false, β, if u β.1.2 < u β.1.1 then 1 else 0) =
          (x, mulRefl u β, depthVec x (mulRefl u β)) := by
        simp only [xzNext, Bool.false_eq_true, ↓reduceIte, hst, edgeWt_eq_ind]
        push_cast
        rfl
      rw [e]
      exact ih hx' hl'

/-! ## Endpoint (i) -/

/-- **Endpoint (i)** (He-Yu Prop. 4.12(2)): for `u ⩽_x v`, every chain
`w(u) = g_0 → g_1 → ⋯ → g_k = w(v)` (`AffChain`) is the chain of a minimal-weight walk
`u = z_0 → ⋯ → z_k = v`: its reflections are `tubeChain n μ x u l`. -/
theorem minWalk_of_chain (hn : 2 ≤ n) {μ : Fin n → ℤ} (hsum : ∑ i, μ i = 0)
    (hμ : GapGe μ (tubeGap n)) {x u v : Perm n} (hx : tiltLe x u v) {ts : List (Equiv.Perm ℤ)}
    (hch : AffChain n (hyEmb n μ x u) (hyEmb n μ x v) ts) :
    ∃ l : List (PosRoot n), walk l univ u = (v, depthVec u v) ∧ ts = tubeChain n μ x u l := by
  rw [tiltLe_iff] at hx
  have hs0 : stEl μ (x, u, depthVec x u) = hyEmb n μ x u := by
    rw [hyEmb_eq_tubeEl, hyNu_eq]; rfl
  have hinv0 : StInv μ (x, u, depthVec x u) := by
    refine ⟨depthVec_nonneg x u, depthVec_last x u, ?_⟩
    have := hyNu_strictAnti hμ x u
    rwa [hyNu_eq] at this
  rw [← hs0] at hch
  obtain ⟨steps, hv, hts, hh, hinv⟩ := chain_xz hn hsum hμ x v ts _ _ hinv0 hch le_rfl
  rw [hyEmb_eq_tubeEl] at hh
  unfold stEl at hh
  obtain ⟨h1, h2, h3⟩ := tubeEl_inj (hyNu_strictAnti hμ x v) hinv.2.2 hh
  rw [hyNu_eq] at h3
  have h4 : depthVec x v = (xzEnd (x, u, depthVec x u) steps).2.2 :=
    corootEps_injective (add_left_cancel h3)
  have hend : xzEnd (x, u, depthVec x u) steps = (x, v, depthVec x u + depthVec u v) := by
    refine Prod.ext h1.symm (Prod.ext h2.symm ?_)
    rw [hx]; exact h4.symm
  obtain ⟨l, hl, hsteps⟩ := xz_core hv hend
  refine ⟨l, hl, ?_⟩
  rw [hts, hsteps, xzRun_zSteps μ hx hl]

end TiltedCore
