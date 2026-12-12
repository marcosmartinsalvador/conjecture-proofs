import conjectures.queue_by_stack.Lemma7b

/-!
# Lemma 7 from Calderón's commutator estimate

`lemma7_of_calderon : CalderonJump → Lemma7` (the stability lemma of the written proof, in closed form).

Interpolate the widths linearly from `p` to `p'`; the pairing `G t` is continuous on
`[0, 1]`, differentiable inside, and `CalderonJump` bounds its derivative by
`(|C| / π) √(δ / min t (1 - t))` with `δ = ∑ |p j - p' j|` (`Lemma7a`, `Lemma7b`).
Integrating this bound over each half of `[0, 1]` gives the constant `4 |C| / π`.
-/

namespace QueueByStack.Analysis

namespace Lemma7

open Finset Filter Topology Set Lemma7a Lemma7b

noncomputable section

/-- A continuous function whose derivative on `(0, c)` is at most `K / √t` moves by at most
`2 K √c` on `[0, c]`. -/
theorem half_bound {F F' : ℝ → ℂ} {K c : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hF : Continuous F)
    (hD : ∀ t ∈ Ioo 0 c, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ioo 0 c, ‖F' t‖ ≤ K / Real.sqrt t) :
    ‖F c - F 0‖ ≤ 2 * K * Real.sqrt c := by
  have heps : ∀ ε ∈ Ioo 0 c, ‖F c - F ε‖ ≤ 2 * K * Real.sqrt c := by
    intro ε hε
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun t => F t - F ε) (a := ε) (b := c) (f' := F')
      (B := fun t => 2 * K * (Real.sqrt t - Real.sqrt ε)) (B' := fun t => K / Real.sqrt t)
      ((hF.sub continuous_const).continuousOn)
      (fun x hx => by
        have hx' : x ∈ Ioo 0 c := ⟨lt_of_lt_of_le hε.1 hx.1, hx.2⟩
        exact ((hD x hx').sub_const (F ε)).hasDerivWithinAt)
      (by simp)
      (by fun_prop)
      (fun x hx => by
        have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
        have hs := Real.hasDerivAt_sqrt hxpos.ne'
        have h2 := ((hs.sub_const (Real.sqrt ε)).const_mul (2 * K)).hasDerivWithinAt
          (s := Ici x)
        have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
        convert h2 using 1
        field_simp)
      (fun x hx => hb x ⟨lt_of_lt_of_le hε.1 hx.1, hx.2⟩)
      (x := c) ⟨hε.2.le, le_rfl⟩
    calc ‖F c - F ε‖ ≤ 2 * K * (Real.sqrt c - Real.sqrt ε) := key
      _ ≤ 2 * K * Real.sqrt c := by
          have := Real.sqrt_nonneg ε
          nlinarith
  have hlim : Tendsto (fun ε => ‖F c - F ε‖) (𝓝[>] 0) (𝓝 ‖F c - F 0‖) :=
    ((tendsto_const_nhds.sub (hF.tendsto 0)).norm).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε using heps ε hε

end

end Lemma7

open Lemma7 Lemma7a Lemma7b Set

theorem lemma7_of_calderon : CalderonJump → Lemma7 := by
  rintro ⟨C, hC⟩
  refine ⟨4 * (|C| / Real.pi), ?_⟩
  intro N p p' u v hp hp' hs hs' hu hv
  set δ := ∑ j, |p j - p' j| with hδ
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun j _ => abs_nonneg _
  set K := |C| / Real.pi * Real.sqrt δ with hK
  have hK0 : 0 ≤ K := by positivity
  have hsqrt_half : Real.sqrt (1 / 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  -- bound on the derivative near an end point
  have hbound : ∀ t, 0 < t → t < 1 → ∀ m, 0 < m → m ≤ min t (1 - t) →
      ‖GD p p' u v t‖ ≤ |C| / Real.pi * Real.sqrt (δ / m) := by
    intro t ht0 ht1 m hm hmle
    refine (norm_GD_le hC p p' u v hp hp' hs hs' hu hv ht0 ht1).trans ?_
    gcongr
  have hsplit : ∀ m, 0 < m → |C| / Real.pi * Real.sqrt (δ / m) = K / Real.sqrt m := by
    intro m hm
    rw [Real.sqrt_div' _ hm.le, hK]; ring
  -- left half
  have hleft : ‖GT p p' u v (1 / 2) - GT p p' u v 0‖ ≤ 2 * K * Real.sqrt (1 / 2) := by
    refine half_bound (F' := GD p p' u v) (by norm_num) hK0 (continuous_GT p p' u v)
      (fun t ht => hasDerivAt_GT p p' u v hp hp' ht.1 (by linarith [ht.2])) ?_
    intro t ht
    rw [← hsplit t ht.1]
    exact hbound t ht.1 (by linarith [ht.2]) t ht.1 (le_min le_rfl (by linarith [ht.2]))
  -- right half, run backwards
  have hright : ‖GT p p' u v (1 - 1 / 2) - GT p p' u v (1 - 0)‖ ≤
      2 * K * Real.sqrt (1 / 2) := by
    refine half_bound (F := fun s => GT p p' u v (1 - s))
      (F' := fun s => (-1 : ℝ) • GD p p' u v (1 - s)) (by norm_num) hK0
      ((continuous_GT p p' u v).comp (by fun_prop)) ?_ ?_
    · intro s hs
      have haff : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub 1
      exact (hasDerivAt_GT p p' u v hp hp' (t := 1 - s) (by linarith [hs.2])
        (by linarith [hs.1])).scomp s haff
    · intro s hs
      rw [norm_smul, norm_neg, norm_one, one_mul, ← hsplit s hs.1]
      exact hbound (1 - s) (by linarith [hs.2]) (by linarith [hs.1]) s hs.1
        (le_min (by linarith [hs.2]) (by linarith))
  have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e1, sub_zero] at hright
  rw [← GT_zero p p' u v, ← GT_one p p' u v]
  generalize GT p p' u v 0 = g0 at hleft ⊢
  generalize GT p p' u v (1 / 2) = gh at hleft hright ⊢
  generalize GT p p' u v 1 = g1 at hright ⊢
  have htri : ‖g0 - g1‖ ≤ ‖gh - g0‖ + ‖gh - g1‖ := by
    rw [norm_sub_rev gh g0]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h4 : 2 * K * Real.sqrt (1 / 2) ≤ 2 * K := by nlinarith
  calc ‖g0 - g1‖ ≤ 2 * K + 2 * K := by linarith
    _ = 4 * (|C| / Real.pi) * Real.sqrt δ := by rw [hK]; ring

end QueueByStack.Analysis
