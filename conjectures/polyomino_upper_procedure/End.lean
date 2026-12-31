import conjectures.polyomino_upper_procedure.Forest
import conjectures.polyomino_upper_procedure.HTree
import conjectures.polyomino_upper_procedure.Guided

/-! Many open cells and many closed twigs together keep the bounds away from `θ`. -/

namespace KlarnerRivest
open Filter Topology
open scoped ENNReal

instance : Fintype L := ⟨{.L1, .L2, .L3, .L4, .L5}, by intro x; cases x <;> simp⟩

theorem fin_closed (N : ℕ) : {w : List L | w.length ≤ N ∧ Closed w}.Finite :=
  (List.finite_length_le L N).subset fun _ h => h.1

/-- The words without open cells of length at most `N`. -/
noncomputable def CF (N : ℕ) : Finset (List L) := (fin_closed N).toFinset

theorem mem_CF {N : ℕ} {w : List L} : w ∈ CF N ↔ w.length ≤ N ∧ Closed w := by simp [CF]

noncomputable def G (N : ℕ) (y : ℝ≥0∞) : ℝ≥0∞ := ∑ w ∈ CF N, y ^ w.length

theorem opens_eq {w : List L} {b : ℕ} (h : HasOpen w b) : opens w = b := by
  obtain ⟨T, h1, h2⟩ := h; simp [opens, h1, h2]

theorem closed_pos {w : List L} (h : Closed w) : 1 ≤ w.length := by
  rcases w with _ | ⟨x, w⟩
  · obtain ⟨T, h1, h2⟩ := h
    simp only [grow, List.foldlM_nil] at h1
    have : start = T := by simpa using h1
    subst this; simp [start] at h2
  · simp

theorem seq_mem {N i b k n : ℕ} {h : List L} (hN : N < i) (hh : HasOpen h b) (hl : h.length = i)
    (hb : 1 ≤ b) {v : Fin (k * (b - 1) + 1) → List L} (hv : ∀ j, v j ∈ CF N)
    (hn : k * i + ∑ j, (v j).length = n) :
    (∀ w ∈ List.replicate k h ++ List.ofFn v, w ∈ C i) ∧
    ((List.replicate k h ++ List.ofFn v).map fun w => w.length + opens w - 1).sum + 1 = n ∧
    ((List.replicate k h ++ List.ofFn v).map fun w => w.length).sum = n := by
  have hv' := fun j => mem_CF.1 (hv j)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · rw [List.eq_of_mem_replicate hw]; exact Or.inl ⟨hl, b, hh⟩
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' v w).1 hw
      exact Or.inr ⟨by have := (hv' j).1; omega, (hv' j).2⟩
  · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, List.map_ofFn,
      List.sum_ofFn, opens_eq hh, hl]
    have e : ∑ j, ((fun w : List L => w.length + opens w - 1) ∘ v) j + (k * (b - 1) + 1) =
        ∑ j, (v j).length := by
      have : ∑ j : Fin (k * (b - 1) + 1), 1 = k * (b - 1) + 1 := by simp
      refine (congrArg (_ + ·) this.symm).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := closed_pos (hv' j).2
      simp only [Function.comp, opens_eq (hv' j).2]; omega
    have e2 : k * (i + b - 1) = k * i + k * (b - 1) := by rw [← mul_add]; congr 1; omega
    rw [smul_eq_mul, e2]; omega
  · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, List.map_ofFn,
      List.sum_ofFn, hl, smul_eq_mul, ← hn]; rfl

theorem count {N i b k : ℕ} {h : List L} (hN : N < i) (hh : HasOpen h b) (hl : h.length = i)
    (hb : 1 ≤ b) (y : ℝ≥0∞) :
    y ^ (k * i) * G N y ^ (k * (b - 1) + 1) ≤ ∑' n, ((l i (n + k * i) : ℕ∞) : ℝ≥0∞) * y ^ (n + k * i) := by
  classical
  set m := k * (b - 1) + 1 with hm
  let P : Finset (Fin m → List L) := Fintype.piFinset fun _ => CF N
  have e1 : G N y ^ m = ∑ v ∈ P, y ^ ∑ j, (v j).length := by
    have := Finset.prod_univ_sum (fun _ : Fin m => CF N) (fun _ w => y ^ w.length)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [G, this]; exact Finset.sum_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _
  let f : (Fin m → List L) → ℕ := fun v => ∑ j, (v j).length
  have e2 : ∑ v ∈ P, y ^ f v = ∑ n ∈ P.image f, ((P.filter fun v => f v = n).card : ℝ≥0∞) * y ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := P.image f) (g := f) fun v hv => Finset.mem_image_of_mem f hv]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => y ^ n) fun v hv => by rw [(Finset.mem_filter.1 hv).2],
      Finset.sum_const, nsmul_eq_mul]
  have e3 : ∀ n, ((P.filter fun v => f v = n).card : ℝ≥0∞) ≤ ((l i (n + k * i) : ℕ∞) : ℝ≥0∞) := by
    intro n
    have : (((P.filter fun v => f v = n).card : ℕ) : ℕ∞) ≤ l i (n + k * i) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      refine Set.encard_le_encard_of_injOn (f := fun v => List.replicate k h ++ List.ofFn v) ?_ ?_
      · intro v hv
        simp only [Finset.coe_filter, Set.mem_setOf_eq, P, Fintype.mem_piFinset] at hv
        exact seq_mem hN hh hl hb hv.1 (by rw [← hv.2, add_comm])
      · intro v _ v' _ e
        exact List.ofFn_injective (List.append_cancel_left e)
    exact_mod_cast ENat.toENNReal_le.2 this
  calc y ^ (k * i) * G N y ^ m = ∑ n ∈ P.image f, ((P.filter fun v => f v = n).card : ℝ≥0∞) * y ^ (n + k * i) := by
        rw [e1, e2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [pow_add]; ring
    _ ≤ ∑ n ∈ P.image f, ((l i (n + k * i) : ℕ∞) : ℝ≥0∞) * y ^ (n + k * i) :=
        Finset.sum_le_sum fun n _ => mul_le_mul_left (e3 n) _
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem lam_ge {N i b : ℕ} {h : List L} (hN : N < i) (hh : HasOpen h b) (hl : h.length = i)
    (hb : 1 ≤ b) {y : ℝ≥0∞} (hG1 : 1 ≤ G N y)
    (hG : 1 ≤ y ^ i * G N y ^ (b - 1)) : y⁻¹ ≤ lam i := by
  by_contra hc
  obtain ⟨r, hr1, hr2⟩ := exists_between (not_le.1 hc)
  have hry : r * y < 1 := by
    rw [← one_div] at hr2; exact ENNReal.mul_lt_of_lt_div hr2
  have ev := eventually_lt_of_limsup_lt hr1
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ev
  have le : ∀ n ≥ n0 + 1, ((l i n : ℕ∞) : ℝ≥0∞) ≤ r ^ n := by
    intro n hn
    have h1 := (hn0 n (by omega)).le
    have h2 := pow_le_pow_left₀ (zero_le) h1 n
    rwa [one_div, ENNReal.rpow_inv_natCast_pow (by omega)] at h2
  have big : ∀ k, n0 + 1 ≤ k → 1 ≤ (r * y) ^ k * (1 - r * y)⁻¹ := by
    intro k hk
    have hki : k ≤ k * i := Nat.le_mul_of_pos_right _ (by omega)
    calc (1 : ℝ≥0∞) ≤ (y ^ i * G N y ^ (b - 1)) ^ k * G N y := one_le_mul (one_le_pow₀ hG) hG1
      _ = y ^ (k * i) * G N y ^ (k * (b - 1) + 1) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ, mul_comm i, mul_comm (b - 1), mul_assoc]
      _ ≤ _ := count hN hh hl hb y
      _ ≤ ∑' n, (r * y) ^ (n + k * i) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [mul_pow]
          exact mul_le_mul_left (le _ (by omega)) _
      _ = (r * y) ^ (k * i) * (1 - r * y)⁻¹ := by
          rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun n => by rw [pow_add, mul_comm]
      _ ≤ _ := mul_le_mul_left (pow_le_pow_of_le_one (zero_le) hry.le hki) _
  have lim : Tendsto (fun k => (r * y) ^ k * (1 - r * y)⁻¹) atTop (𝓝 (0 * (1 - r * y)⁻¹)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hry)
      (Or.inr (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hry).ne'))
  rw [zero_mul] at lim
  have := ge_of_tendsto lim (eventually_atTop.2 ⟨n0 + 1, big⟩)
  simp at this

/-- **The end of the proof**, once the closed twigs are known to be many. -/
theorem finish (h1 : θ ≠ ⊤) (h2 : θ⁻¹ ≤ 1 → ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ N, B ≤ G N θ⁻¹) : Claim := by
  obtain ⟨y, N, hy, hy1, hG⟩ : ∃ y N, y < θ⁻¹ ∧ y ≤ 1 ∧ 1 ≤ y ^ 52 * G N y := by
    rcases le_or_gt θ⁻¹ 1 with h | h
    · have h0 : θ⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 h1
      have ht : θ⁻¹ ≠ ⊤ := (h.trans_lt ENNReal.one_lt_top).ne
      obtain ⟨N, hN⟩ := h2 h (2 * (θ⁻¹ ^ 52)⁻¹)
        (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (pow_ne_zero _ h0)))
      have hf : Continuous fun y : ℝ≥0∞ => ∑ w ∈ CF N, y ^ (52 + w.length) :=
        continuous_finsetSum _ fun w _ => ENNReal.continuous_pow _
      have e : ∀ y, y ^ 52 * G N y = ∑ w ∈ CF N, y ^ (52 + w.length) := fun y => by
        rw [G, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => (pow_add _ _ _).symm
      have hbig : 1 < ∑ w ∈ CF N, θ⁻¹ ^ (52 + w.length) := by
        rw [← e]
        calc (1 : ℝ≥0∞) < 2 := by norm_num
          _ = θ⁻¹ ^ 52 * (2 * (θ⁻¹ ^ 52)⁻¹) := by
            rw [mul_left_comm, ENNReal.mul_inv_cancel (pow_ne_zero _ h0) (ENNReal.pow_ne_top ht), mul_one]
          _ ≤ _ := mul_le_mul_right hN _
      have ev : ∀ᶠ y in 𝓝[<] θ⁻¹, 1 < ∑ w ∈ CF N, y ^ (52 + w.length) :=
        (hf.tendsto _).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hbig)
      haveI : (𝓝[<] θ⁻¹).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      obtain ⟨y, hy1, hy2⟩ := (ev.and self_mem_nhdsWithin).exists
      exact ⟨y, N, hy2, (le_of_lt hy2).trans h, by rw [e]; exact hy1.le⟩
    · refine ⟨1, 1, h, le_rfl, ?_⟩
      have : [L.L1] ∈ CF 1 := mem_CF.2 ⟨by simp, _, by simp [grow, step, start, newOpen]; rfl, rfl⟩
      have := Finset.single_le_sum (f := fun w : List L => (1 : ℝ≥0∞) ^ w.length) (fun _ _ => zero_le) this
      simpa [G] using this
  have hG1 : 1 ≤ G N y := hG.trans (mul_le_of_le_one_left (zero_le) (pow_le_one₀ (zero_le) hy1))
  have hc : θ < y⁻¹ := by rwa [ENNReal.lt_inv_iff_lt_inv]
  have hev : ∀ᶠ i in atTop, y⁻¹ ≤ lam i := by
    refine eventually_atTop.2 ⟨N + 52, fun i hi => ?_⟩
    obtain ⟨w, b, hw1, hw2, hw3⟩ := many_open i (by omega)
    refine lam_ge (by omega) hw1 hw2 (by omega) hG1 ?_
    calc (1 : ℝ≥0∞) ≤ (y ^ 52 * G N y) ^ (b - 1) := one_le_pow₀ hG
      _ = y ^ (52 * (b - 1)) * G N y ^ (b - 1) := by rw [mul_pow, pow_mul]
      _ ≤ _ := mul_le_mul_left (pow_le_pow_of_le_one (zero_le) hy1 (by omega)) _
  exact ⟨fun ht => absurd (ge_of_tendsto ht hev) (not_le.2 hc), _, hc, hev⟩

end KlarnerRivest
