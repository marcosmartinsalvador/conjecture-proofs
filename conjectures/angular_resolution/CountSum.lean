import conjectures.angular_resolution.Count

/-!
Two sums over coarse places: the weights `wt`, and the places of three near points.
-/

open Finset

namespace AngRes

variable {N : ℕ} {δ γ : ℝ}

/-- The harmonic sum over the differences to a fixed number. -/
theorem sum_inv_diff (k : Fin N) :
    ∑ k' ∈ univ.erase k, 1 / |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)| ≤ 2 * (1 + Real.log N) := by
  classical
  have hmap : ∀ k' ∈ univ.erase k, Int.natAbs (((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ)) ∈ Finset.Icc 1 N := by
    intro k' hk'
    have h1 : k' ≠ k := (Finset.mem_erase.1 hk').1
    have h2 : (k' : ℕ) ≠ k := fun h => h1 (Fin.ext h)
    have := k.isLt
    have := k'.isLt
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hle : ∀ j ∈ Finset.Icc 1 N,
      ∑ k' ∈ (univ.erase k).filter (fun k' : Fin N => Int.natAbs (((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ)) = j),
        1 / |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)| ≤ 2 * ((j : ℝ))⁻¹ := by
    intro j hj
    have hj1 := (Finset.mem_Icc.1 hj).1
    have hcard : #((univ.erase k).filter (fun k' : Fin N => Int.natAbs (((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ)) = j)) ≤ 2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 hcon
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hx hy hz
      have a1 : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
      have a2 : (x : ℕ) ≠ z := fun h => hxz (Fin.ext h)
      have a3 : (y : ℕ) ≠ z := fun h => hyz (Fin.ext h)
      omega
    have hterm : ∀ k' ∈ (univ.erase k).filter (fun k' : Fin N => Int.natAbs (((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ)) = j), 1 / |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)| = ((j : ℝ))⁻¹ := by
      intro k' hk'
      have h := (Finset.mem_filter.1 hk').2
      have h2 : |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)| = (j : ℝ) := by
        rw [← h, Nat.cast_natAbs]; push_cast; rfl
      rw [h2, one_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

/-- The sum of the weights. -/
theorem sum_wt (hδ0 : 0 < δ) (k : Fin N) :
    ∑ k' : Fin N, wt δ k k' ≤ 1 + 34 / δ * (1 + Real.log N) := by
  classical
  rw [← Finset.add_sum_erase _ _ (mem_univ k)]
  have h1 : wt δ k k = 1 := by unfold wt; simp
  have h2 : ∑ k' ∈ univ.erase k, wt δ k k' =
      17 / δ * ∑ k' ∈ univ.erase k, 1 / |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have h1 : k ≠ k' := fun h => (Finset.mem_erase.1 hk').1 h.symm
    unfold wt; rw [ite_eq_right h1, div_mul_div_comm, mul_one]
  rw [h1, h2]
  have h3 := mul_le_mul_of_nonneg_left (sum_inv_diff k) (by positivity : 0 ≤ 17 / δ)
  have e : 17 / δ * (2 * (1 + Real.log N)) = 34 / δ * (1 + Real.log N) := by ring
  linarith

/-- Three near points whose triangle is dangerously flat; `b` is between `a` and `c`. -/
def Near (δ γ : ℝ) (a b c : Fin N × Fin N) : Prop :=
  |tt c - tt a| < γ ∧ |tt b - tt a| ≤ |tt c - tt a| ∧ |tt c - tt b| ≤ |tt c - tt a| ∧
    |area (tt a) (hh δ a) (tt b) (hh δ b) (tt c) (hh δ c)| ≤
      8 * (1 / N) * |tt c - tt a| ^ 2 + 3 * (1 / N) * δ

theorem tt_diff (a c : Fin N × Fin N) :
    |tt c - tt a| = |((c.1 : ℕ) : ℝ) - ((a.1 : ℕ) : ℝ)| / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast a.1.pos
  unfold tt; rw [← sub_div, abs_div, abs_of_pos hN]

open Classical in
/-- With `a` and `c` given there are few places for the middle point. -/
theorem count_near_b (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ : 384 * δ ≤ γ ^ 2)
    (a c : Fin N × Fin N) :
    (#{b : Fin N × Fin N | Near δ γ a b c} : ℝ) ≤ N * (48 * γ ^ 2 / δ + 3 * γ + 18) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast a.1.pos
  by_cases hγc : |tt c - tt a| < γ
  swap
  · have : #{b : Fin N × Fin N | Near δ γ a b c} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ h; exact hγc h.1
    rw [this]; simp; positivity
  set J : ℝ := |((c.1 : ℕ) : ℝ) - ((a.1 : ℕ) : ℝ)| with hJ
  have hT : |tt c - tt a| = J / N := tt_diff a c
  have hJ0 : 0 ≤ J := abs_nonneg _
  have hJγ : J < γ * N := by rw [hT, div_lt_iff₀ hN] at hγc; exact hγc
  -- the possible columns
  let I : Finset (Fin N) := {i | |((i : ℕ) : ℝ) - ((a.1 : ℕ) : ℝ)| ≤ J}
  have hI : (#I : ℝ) ≤ 2 * J + 1 := by
    refine card_le_of_diff I (by positivity) ?_
    intro i hi j hj
    simp only [I, mem_filter, mem_univ, true_and] at hi hj
    have e : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) =
      (((i : ℕ) : ℝ) - ((a.1 : ℕ) : ℝ)) - (((j : ℕ) : ℝ) - ((a.1 : ℕ) : ℝ)) := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  -- the possible heights in one column
  have hcol : ∀ i : Fin N, (#{k : Fin N | Near δ γ a (i, k) c} : ℝ) ≤ N := by
    intro i
    have := Finset.card_le_univ ({k : Fin N | Near δ γ a (i, k) c} : Finset (Fin N))
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have hcount : (#{b : Fin N × Fin N | Near δ γ a b c} : ℝ) ≤
      ∑ i ∈ I, (#{k : Fin N | Near δ γ a (i, k) c} : ℝ) := by
    have hsub : ({b : Fin N × Fin N | Near δ γ a b c} : Finset _) ⊆
        I.biUnion fun i => ({k : Fin N | Near δ γ a (i, k) c} : Finset (Fin N)).image
          fun k => (i, k) := by
      intro b hb
      rw [mem_filter] at hb
      rw [mem_biUnion]
      refine ⟨b.1, ?_, mem_image.2 ⟨b.2, by simpa using hb.2, rfl⟩⟩
      simp only [I, mem_filter, mem_univ, true_and]
      have h1 := hb.2.2.1
      rw [tt_diff, tt_diff, div_le_div_iff_of_pos_right hN] at h1
      exact h1
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ i ∈ I, #(({k : Fin N | Near δ γ a (i, k) c} : Finset (Fin N)).image
        fun k => (i, k)) ≤ ∑ i ∈ I, #{k : Fin N | Near δ γ a (i, k) c} :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le
    exact_mod_cast h1.trans h2
  refine hcount.trans ?_
  rcases hJ0.eq_or_lt with hJz | hJpos
  · -- all three in one column
    have h1 : ∑ i ∈ I, (#{k : Fin N | Near δ γ a (i, k) c} : ℝ) ≤ ∑ i ∈ I, (N : ℝ) :=
      Finset.sum_le_sum fun i _ => hcol i
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (#I : ℝ) * N ≤ 1 * N := by
      refine mul_le_mul_of_nonneg_right ?_ hN.le
      rw [← hJz] at hI; linarith
    have h3 : (0 : ℝ) ≤ N * (48 * γ ^ 2 / δ + 3 * γ) := by positivity
    nlinarith
  · have hJ1 : 1 ≤ J := by
      have h1 : (c.1 : ℕ) ≠ a.1 := by
        intro h; rw [hJ, h, sub_self, abs_zero] at hJpos; exact lt_irrefl _ hJpos
      rw [hJ]
      have h2 : (1 : ℤ) ≤ |((c.1 : ℕ) : ℤ) - ((a.1 : ℕ) : ℤ)| := by
        have h3 : ((c.1 : ℕ) : ℤ) - ((a.1 : ℕ) : ℤ) ≠ 0 := by omega
        exact Int.one_le_abs h3
      exact_mod_cast h2
    have hk : ∀ i : Fin N, (#{k : Fin N | Near δ γ a (i, k) c} : ℝ) ≤
        16 * γ / δ + 6 * N / J + 1 := by
      intro i
      have h0 : (#{k : Fin N | Near δ γ a (i, k) c} : ℝ) ≤ (16 * (J / N) / δ + 6 * N / J) + 1 := by
        refine card_le_of_diff _ (by positivity) ?_
        intro k hk k' hk'
        simp only [mem_filter, mem_univ, true_and] at hk hk'
        have h1 := hk.2.2.2
        have h2 := hk'.2.2.2
        have e : area (tt a) (hh δ a) (tt (i, k)) (hh δ (i, k)) (tt c) (hh δ c) -
            area (tt a) (hh δ a) (tt (i, k')) (hh δ (i, k')) (tt c) (hh δ c) =
            -((tt c - tt a) * (δ / N * (((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)))) := by
          have e1 : (tt (i, k) : ℝ) = tt (i, k') := rfl
          rw [e1]; unfold area hh; ring
        have h3 := abs_sub (area (tt a) (hh δ a) (tt (i, k)) (hh δ (i, k)) (tt c) (hh δ c))
          (area (tt a) (hh δ a) (tt (i, k')) (hh δ (i, k')) (tt c) (hh δ c))
        rw [e, abs_neg, abs_mul, abs_mul, hT, abs_of_pos (by positivity : 0 < δ / (N : ℝ))] at h3
        rw [hT] at h1 h2
        have h4 : J / N * (δ / N * |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)|) ≤
            2 * (8 * (1 / N) * (J / N) ^ 2 + 3 * (1 / N) * δ) := by linarith
        have e2 : 16 * (J / N) / δ + 6 * N / J =
            2 * (8 * (1 / N) * (J / N) ^ 2 + 3 * (1 / N) * δ) / (J / N * (δ / N)) := by
          field_simp; ring
        rw [e2, le_div_iff₀ (by positivity)]
        calc _ = J / N * (δ / N * |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)|) := by ring
          _ ≤ _ := h4
      refine h0.trans ?_
      have h5 : 16 * (J / N) / δ ≤ 16 * γ / δ := by
        refine div_le_div_of_nonneg_right ?_ hδ0.le
        have : J / N ≤ γ := by rw [div_le_iff₀ hN]; exact hJγ.le
        linarith
      linarith
    calc ∑ i ∈ I, (#{k : Fin N | Near δ γ a (i, k) c} : ℝ)
        ≤ ∑ i ∈ I, (16 * γ / δ + 6 * N / J + 1) := Finset.sum_le_sum fun i _ => hk i
      _ = #I * (16 * γ / δ + 6 * N / J + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * J) * (16 * γ / δ + 6 * N / J + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = J * (48 * γ / δ + 3) + 18 * N := by field_simp; ring
      _ ≤ (γ * N) * (48 * γ / δ + 3) + 18 * N := by
          have := mul_le_mul_of_nonneg_right hJγ.le (by positivity : 0 ≤ 48 * γ / δ + 3)
          linarith
      _ = _ := by ring

end AngRes
