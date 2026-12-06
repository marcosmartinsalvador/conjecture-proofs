import conjectures.tilted_r_polynomial_comparison.AfTube3
import conjectures.tilted_r_polynomial_comparison.AfBridge2

/-!
# Tube elements, part 4: walks give chains (endpoint (ii))

* Walks of the tilted Bruhat graph are label lists `l : List (PosRoot n)`: `walk l univ u` is the
  walk from `u` with labels `l`; it has *minimal weight* iff `walk l univ u = (v, depthVec u v)`.
* `tubeChain n μ x u l`: the reflections `t_{x i, x j + M n}` with He-Yu's label
  `M = ⟨μ + wt(x,z), α_ij⟩ + [z i > z j]` (`hyLabel`) along the walk.
* Endpoint (ii) (`affChain_of_minWalk`, He-Yu Prop. 4.12(1)): for `u ⩽_x v` the chain of a
  minimal-weight walk is an `AffChain` from `w(u)` to `w(v)`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

theorem AffChain.affLen_le {u v : Equiv.Perm ℤ} {ts : List (Equiv.Perm ℤ)}
    (h : AffChain n u v ts) : affLen n u ≤ affLen n v := by
  induction ts generalizing u with
  | nil => rw [show u = v from h]
  | cons t ts ih =>
    obtain ⟨-, hl, h'⟩ := h
    exact le_trans hl.le (ih h')

/-! ## Walks as label lists -/

theorem walk_univ_nil (u : Perm n) : walk [] univ u = (u, 0) := rfl

theorem walk_univ_cons (β : PosRoot n) (l : List (PosRoot n)) (u : Perm n) :
    walk (β :: l) univ u =
      ((walk l univ (mulRefl u β)).1, edgeWt u β + (walk l univ (mulRefl u β)).2) := by
  rw [walk_cons]
  simp

/-- An `L`-walk with label set `S` is the label-list walk along `L.filter (· ∈ S)`. -/
theorem walk_eq_walk_filter (L : List (PosRoot n)) (S : Finset (PosRoot n)) (u : Perm n) :
    walk L S u = walk (L.filter (· ∈ S)) univ u := by
  induction L generalizing u with
  | nil => rfl
  | cons β L ih =>
    rw [walk_cons, List.filter_cons]
    by_cases hβ : β ∈ S
    · simp only [hβ, ↓reduceIte, decide_true]
      rw [walk_univ_cons, ih]
    · simp only [hβ, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact ih u

/-- One step of a minimal-weight walk through `x`: the first edge raises `wt(x, ·)` by its
weight, `u t_β ⩽_x v`, and the rest is a minimal-weight walk. -/
theorem minWalk_cons {x u v : Perm n} (hx : depthVec x u + depthVec u v = depthVec x v)
    {β : PosRoot n} {l : List (PosRoot n)} (hl : walk (β :: l) univ u = (v, depthVec u v)) :
    depthVec x (mulRefl u β) = depthVec x u + edgeWt u β ∧
      depthVec x (mulRefl u β) + depthVec (mulRefl u β) v = depthVec x v ∧
      walk l univ (mulRefl u β) = (v, depthVec (mulRefl u β) v) := by
  rw [walk_univ_cons] at hl
  set u1 := mulRefl u β
  have hv : (walk l univ u1).1 = v := congrArg Prod.fst hl
  have hw : edgeWt u β + (walk l univ u1).2 = depthVec u v := congrArg Prod.snd hl
  have hge := walk_wt_ge l univ u1
  rw [hv] at hge
  have he := edgeWt_eq_depthVec u β
  have t1 := depthVec_triangle u u1 v
  have t2 := depthVec_triangle x u u1
  have t3 := depthVec_triangle x u1 v
  have hE : (walk l univ u1).2 = depthVec u1 v := by
    funext m
    have a1 := congrFun hw m
    have a2 := hge m
    have a3 := t1 m
    have a4 := congrFun he m
    simp only [Pi.add_apply] at a1 a3
    linarith
  have hd : ∀ m, depthVec x u1 m = depthVec x u m + edgeWt u β m := by
    intro m
    have a1 := congrFun hw m
    have a3 := t1 m
    have a4 := congrFun he m
    have a5 := t2 m
    have a6 := t3 m
    have a7 := congrFun hx m
    have a8 := congrFun hE m
    simp only [Pi.add_apply] at a1 a3 a5 a6 a7
    linarith
  refine ⟨funext hd, ?_, ?_⟩
  · funext m
    have a1 := congrFun hw m
    have a3 := t1 m
    have a4 := congrFun he m
    have a6 := t3 m
    have a7 := congrFun hx m
    have a8 := congrFun hE m
    have a9 := hd m
    simp only [Pi.add_apply] at a1 a3 a6 a7 ⊢
    linarith
  · rw [← hE, ← hv]

/-! ## He-Yu's labels and the chain of a walk -/

/-- He-Yu's label of the edge `z → z t_β` (Prop. 4.12(1)): `γ̃ = x(β) + M δ` with
`M = ⟨μ + wt(x,z), α_ij⟩ + [z i > z j]`. -/
noncomputable def hyLabel (μ : Fin n → ℤ) (x z : Perm n) (β : PosRoot n) : ℤ :=
  hyNu μ x z β.1.1 - hyNu μ x z β.1.2 + (if z β.1.2 < z β.1.1 then 1 else 0)

/-- The reflection `t_{x i, x j + M n}` of the edge `z → z t_β`. -/
noncomputable def tubeRefl (n : ℕ) (μ : Fin n → ℤ) (x z : Perm n) (β : PosRoot n) :
    Equiv.Perm ℤ :=
  affRefl n ((x β.1.1 : ℕ) : ℤ) ((x β.1.2 : ℕ) + hyLabel μ x z β * n)

/-- The reflections along the walk from `z` with labels `l`. -/
noncomputable def tubeChain (n : ℕ) (μ : Fin n → ℤ) (x : Perm n) :
    Perm n → List (PosRoot n) → List (Equiv.Perm ℤ)
  | _, [] => []
  | z, β :: l => tubeRefl n μ x z β :: tubeChain n μ x (mulRefl z β) l

theorem tubeChain_length (μ : Fin n → ℤ) (x z : Perm n) (l : List (PosRoot n)) :
    (tubeChain n μ x z l).length = l.length := by
  induction l generalizing z with
  | nil => rfl
  | cons β l ih => simp [tubeChain, ih]

/-- He-Yu's label is at least `1`. -/
theorem one_le_hyLabel {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) (x z : Perm n) (β : PosRoot n) :
    1 ≤ hyLabel μ x z β := by
  have := hyNu_strictAnti hμ x z β.2
  unfold hyLabel
  split_ifs <;> omega

/-- The labels determine the edges: `t_β` and `t_β'` out of the same `z` are different. -/
theorem tubeRefl_inj {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) (x z : Perm n) {β β' : PosRoot n}
    (h : tubeRefl n μ x z β = tubeRefl n μ x z β') : β = β' := by
  have hn : 0 < n := by have := β.1.1.isLt; omega
  have hM := one_le_hyLabel hμ x z β
  have hM' := one_le_hyLabel hμ x z β'
  set M := hyLabel μ x z β
  set M' := hyLabel μ x z β'
  have hij : β.1.1 ≠ β.1.2 := ne_of_lt β.2
  have hij' : β'.1.1 ≠ β'.1.2 := ne_of_lt β'.2
  have hab := tube_refl_incongr x hij M
  have hab' := tube_refl_incongr x hij' M'
  have e := congrArg (fun f => f ((x β.1.1 : ℕ) : ℤ)) h
  simp only [tubeRefl] at e
  rw [affRefl_apply_left hab, affRefl_apply hab'] at e
  unfold affReflFun at e
  rw [natCast_emod_fin, natCast_emod_fin, emod_fin_add_mul] at e
  have hxb := (x β.1.2).isLt
  have hxb' := (x β'.1.2).isLt
  have hxa := (x β.1.1).isLt
  have hxa' := (x β'.1.1).isLt
  by_cases h1 : ((x β.1.1 : ℕ) : ℤ) = ((x β'.1.1 : ℕ) : ℤ)
  · rw [if_pos h1] at e
    have h1' : β.1.1 = β'.1.1 := by
      rw [Nat.cast_inj, Fin.val_inj] at h1; exact x.injective h1
    rw [h1, sub_self, zero_add] at e
    obtain ⟨-, h2⟩ := mul_add_inj (a := M) (b := M') hn (by positivity) (by exact_mod_cast hxb)
      (by positivity) (by exact_mod_cast hxb') e
    have h2' : β.1.2 = β'.1.2 := by
      rw [Nat.cast_inj, Fin.val_inj] at h2; exact x.injective h2
    exact Subtype.ext (Prod.ext h1' h2')
  · rw [if_neg h1] at e
    by_cases h2 : ((x β.1.1 : ℕ) : ℤ) = ((x β'.1.2 : ℕ) : ℤ)
    · rw [if_pos h2, h2] at e
      exfalso
      have e' : ((x β.1.2 : ℕ) : ℤ) + M * n = ((x β'.1.1 : ℕ) : ℤ) + (-M') * n := by linarith
      obtain ⟨h3, -⟩ := mul_add_inj hn (by positivity) (by exact_mod_cast hxb)
        (by positivity) (by exact_mod_cast hxa') e'
      omega
    · rw [if_neg h2] at e
      exfalso
      have e' : ((x β.1.2 : ℕ) : ℤ) + M * n = ((x β.1.1 : ℕ) : ℤ) + 0 * n := by linarith
      obtain ⟨h3, -⟩ := mul_add_inj hn (by positivity) (by exact_mod_cast hxb)
        (by positivity) (by exact_mod_cast hxa) e'
      omega

theorem tubeChain_injective {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) (x z : Perm n)
    {l l' : List (PosRoot n)} (h : tubeChain n μ x z l = tubeChain n μ x z l') : l = l' := by
  induction l generalizing z l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons β' l' => simp [tubeChain] at h
  | cons β l ih =>
    cases l' with
    | nil => simp [tubeChain] at h
    | cons β' l' =>
      simp only [tubeChain, List.cons.injEq] at h
      have hb := tubeRefl_inj hμ x z h.1
      subst hb
      rw [ih (mulRefl z β) h.2]

theorem edgeWt_eq_ind (z : Perm n) (β : PosRoot n) :
    edgeWt z β = ((if z β.1.2 < z β.1.1 then 1 else 0 : ℤ)) • coroot β := by
  have hne : z β.1.1 ≠ z β.1.2 := fun e => (ne_of_lt β.2) (z.injective e)
  unfold edgeWt
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

/-- One step of endpoint (ii): if the edge `z → z t_β` raises `wt(x, ·)` by its weight, then
`w(z) · t_{x i, x j + M n} = w(z t_β)`, this goes up, and it is a reflection. -/
theorem hyEmb_mul_tubeRefl (hn : 2 ≤ n) {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n))
    {x z : Perm n} {β : PosRoot n}
    (hst : depthVec x (mulRefl z β) = depthVec x z + edgeWt z β) :
    hyEmb n μ x z * tubeRefl n μ x z β = hyEmb n μ x (mulRefl z β) ∧
      affLen n (hyEmb n μ x z) < affLen n (hyEmb n μ x (mulRefl z β)) ∧
      IsAffRefl n (tubeRefl n μ x z β) := by
  refine ⟨?_, ?_, isAffRefl_tube hn x (ne_of_lt β.2) _⟩
  · rw [hyEmb_eq_tubeEl, hyEmb_eq_tubeEl, tubeRefl, hyLabel, tubeEl_mul_zRefl, hyNu_eq, hyNu_eq,
      hst, edgeWt_eq_ind, corootEps_add, corootEps_smul, add_assoc]
  · have e1 := affLen_hyEmb hμ x z
    have e2 := affLen_hyEmb hμ x (mulRefl z β)
    rw [hst] at e2
    simp only [Pi.add_apply, Finset.sum_add_distrib] at e2
    have hne : z β.1.1 ≠ z β.1.2 := fun e => (ne_of_lt β.2) (z.injective e)
    have key : (affLen n (hyEmb n μ x z) : ℤ) < affLen n (hyEmb n μ x (mulRefl z β)) := by
      rcases lt_or_gt_of_ne hne with h | h
      · have := invCount_mulRefl_lt z β h
        have h0 : edgeWt z β = 0 := by simp [edgeWt, h]
        rw [h0] at e2
        simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at e2
        linarith
      · have := invCount_mulRefl_upper (mulRefl z β) β
        rw [mulRefl_mulRefl] at this
        have h0 : edgeWt z β = coroot β := by simp [edgeWt, not_lt_of_gt h]
        rw [h0, sum_coroot] at e2
        linarith
    exact_mod_cast key

/-- **Endpoint (ii)** (He-Yu Prop. 4.12(1) "⇐"): for `u ⩽_x v` and a minimal-weight walk `l`
from `u` to `v`, the reflections `tubeChain n μ x u l` form an `AffChain` from `w(u)` to
`w(v)`. -/
theorem affChain_of_minWalk (hn : 2 ≤ n) {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n))
    {x u v : Perm n} (hx : tiltLe x u v) {l : List (PosRoot n)}
    (hl : walk l univ u = (v, depthVec u v)) :
    AffChain n (hyEmb n μ x u) (hyEmb n μ x v) (tubeChain n μ x u l) := by
  rw [tiltLe_iff] at hx
  induction l generalizing u with
  | nil =>
    have : u = v := congrArg Prod.fst hl
    subst this
    rfl
  | cons β l ih =>
    obtain ⟨hst, hx', hl'⟩ := minWalk_cons hx hl
    obtain ⟨e, hup, hr⟩ := hyEmb_mul_tubeRefl hn hμ hst
    refine ⟨hr, by rw [e]; exact hup, ?_⟩
    rw [e]
    exact ih hx' hl'

end TiltedCore
