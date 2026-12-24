import conjectures.meir_moser_squares.Gaps

/-!
One stage, the rows: what is left of the rows, the new rows from the gaps, and the ends that have to be cut.
-/

namespace MeirMoser

open Finset

theorem Om_sum {I : Type*} (s : Finset I) (q k : ℕ) (R : I → Multiset Row) : Om q k (∑ x ∈ s, R x) = ∑ x ∈ s, Om q k (R x) := by
  have : ∀ R, Om q k R = (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (om q k))) R := fun R => rfl
  simp only [this, map_sum]

theorem boxes_sum {I : Type*} (s : Finset I) (R : I → Multiset Row) : boxes (∑ x ∈ s, R x) = ∑ x ∈ s, boxes (R x) :=
  map_sum (Multiset.mapAddMonoidHom fun r : Row => (r.1, r.2.1)) _ _

/-- The sum of the potentials of the ends in `E`. -/
noncomputable def pots (K : ℕ) (E : Multiset (ℝ × ℝ)) : ℝ := (E.map fun e => pot K e.1 e.2).sum

@[simp] theorem pots_add (K E E') : pots K (E + E') = pots K E + pots K E' := by simp [pots]

theorem pots_sum {I : Type*} (s : Finset I) (K : ℕ) (E : I → Multiset (ℝ × ℝ)) : pots K (∑ x ∈ s, E x) = ∑ x ∈ s, pots K (E x) := by
  have : ∀ R, pots K R = (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun e : ℝ × ℝ => pot K e.1 e.2)) R := fun R => rfl
  simp only [this, map_sum]

/-- The rows of one stage, for a finite family of rows. -/
theorem rows_family {q q' : ℕ} (hq : 2 ^ 15 ≤ q) (hqq : q < q') (hq2 : 25 * q' ≤ 26 * q + 24) {I : Type*} [Fintype I] (W H : I → ℝ) (m : I → ℕ)
    (hH : ∀ x, 0 < H x) (hj1 : ∀ x, q ≤ bin (H x) + 19) (hj2 : ∀ x, bin (H x) + 4 < q') (hm : ∀ x, m x * H x ≤ W x)
    (hcap : ∀ k, q ≤ k → k < q' → ∑ x, load q k (H x) (m x) ≤ 0.992) :
    ∃ (D : Finset ℕ) (κ : ℕ → ℕ) (R' : Multiset Row) (E : Multiset (ℝ × ℝ)), D ⊆ Ico (L q) (L q') ∧
      (∀ n ∈ D, κ n ∈ Ico (q - 19) (q' - 4) ∧ 1 / (n : ℝ) ≤ b (κ n)) ∧
      FMove (∑ x, {(W x, H x)}) (Ico (L q) (L q') \ D) (boxes R' + E) ∧
      (∀ r ∈ R' + D.val.map (fun n : ℕ => whole (1 / n) (b (κ n) - 1 / n)), RowOK q' r) ∧
      (∀ e ∈ E, 0 ≤ e.2 ∧ e.2 ≤ e.1 ∧ e.2 ≤ b (q - 19)) ∧
      ∀ K, q' ≤ K → Om q' K (R' + D.val.map (fun n : ℕ => whole (1 / n) (b (κ n) - 1 / n))) + pots K E ≤
        ∑ x, om q K (W x, H x, m x) + ((K : ℝ) - 4) / 48 * win q q' K + (if K < q' + 15 then 1030000 / (q' : ℝ) ^ 2 else 0) +
          5.3 * (2 * ∑ n ∈ Ico (L q) (L q'), gmx n) := by
  classical
  obtain ⟨F, h, f1, f2, f3, f4, f5, f6, f7⟩ := round hq hqq H m hH hj1 hj2 hcap
  set Λ0 := Ico (L q) (L q') with hΛ0
  have hF0 : ∀ x, F x ⊆ Λ0 := fun x => (f1 x).trans (Ico_subset_Ico (L_mono (le_max_right _ _)) (min_le_right _ _))
  have hbin : ∀ n ∈ Λ0, ∃ k, q ≤ k ∧ k < q' ∧ L k ≤ n ∧ n < L (k + 1) ∧ bin (1 / (n : ℝ)) = k := fun n hn => by
    obtain ⟨k1, k2, k3, k4⟩ := (groups hq).1 n hn
    exact ⟨_, k1, k2, k3, k4, bin_label (by omega) k3 k4⟩
  have hn1 : ∀ n ∈ Λ0, 1 ≤ n := fun n hn => (L_pos (by omega)).trans (mem_Ico.1 hn).1
  -- the gaps in the rows
  have g1 : ∀ x, ∀ n ∈ F x, 0 < H x - 1 / (n : ℝ) ∧ H x - 1 / (n : ℝ) ≤ gmx n := fun x n hn => by
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := hbin n (hF0 x hn)
    obtain ⟨a1, a2⟩ := mem_Ico.1 (f1 x hn)
    have hjx := hj1 x
    have h0 : L (bin (H x) + 4) ≤ n := (L_mono (le_max_left _ _)).trans a1
    have a4 := (L_le (by omega) (hn1 n (hF0 x hn))).1 h0
    have a5 : b (bin (H x) + 4) < b (bin (H x) + 1) := b_lt (by omega) (by omega)
    have a6 := b_bin_lt (hH x)
    have a7 : k < bin (H x) + 20 := ((in_bin k3 k4).2).1 (a2.trans_le (min_le_left _ _))
    refine ⟨by linarith, ?_⟩
    rw [gmx, k5]
    exact (gap_le (by omega) (hn1 n (hF0 x hn)) ((le_b_bin (hH x) (by omega)).trans (b_anti (by omega) (by omega))) k4).le
  let D : Finset ℕ := {n ∈ Λ0 | ∀ x, n ∉ F x}
  let κ : ℕ → ℕ := fun n => bin (1 / (n : ℝ)) - 4 - h n
  have hD0 : D ⊆ Λ0 := filter_subset _ _
  have g2 : ∀ n ∈ D, κ n ∈ Ico (q - 19) (q' - 4) ∧ 0 < b (κ n) - 1 / (n : ℝ) ∧ b (κ n) - 1 / (n : ℝ) ≤ gmx n := fun n hn => by
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := hbin n (hD0 hn)
    have h16 := f5 n
    simp only [κ, k5]
    have a1 : b k < b (k - 4 - h n) := b_lt (by omega) (by omega)
    have a2 := (L_le (by omega) (hn1 n (hD0 hn))).1 k3
    refine ⟨mem_Ico.2 ⟨by omega, by omega⟩, by linarith, ?_⟩
    rw [gmx, k5]
    exact (gap_le (by omega) (hn1 n (hD0 hn)) (b_anti (by omega) (by omega)) k4).le
  have hbi : univ.biUnion F = Λ0 \ D := by
    ext n
    simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, D, mem_filter, not_and, not_forall, not_not]
    exact ⟨fun ⟨x, hx⟩ => ⟨hF0 x hx, fun _ => ⟨x, hx⟩⟩, fun ⟨h1, h2⟩ => h2 h1⟩
  have hFn : ∀ x, ∀ n ∈ F x, 1 / (n : ℝ) ≤ H x := fun x n hn => by linarith [(g1 x n hn).1]
  have hold := fun x K (hK : 4 ≤ K) => old_row hK (F x) (f3 x) (hFn x) (hm x)
  let W' : I → ℝ := fun x => W x - ∑ n ∈ F x, 1 / (n : ℝ)
  have hW' : ∀ x, ((m x - #(F x) : ℕ) : ℝ) * H x ≤ W' x := fun x => (hold x 4 le_rfl).1
  have hW0 : ∀ x, 0 ≤ W' x := fun x => (mul_nonneg (Nat.cast_nonneg _) (hH x).le).trans (hW' x)
  let Rw : I → Multiset Row := fun x => if q' < bin (H x) + 20 then {(W' x, H x, m x - #(F x))} else 0
  let Ew : I → Multiset (ℝ × ℝ) := fun x => if q' < bin (H x) + 20 then 0 else {ord (W' x, H x)}
  let Rg : I → Multiset Row := fun x => (F x).val.map fun n : ℕ => whole (1 / n) (H x - 1 / n)
  refine ⟨D, κ, ∑ x, Rw x + ∑ x, Rg x, ∑ x, Ew x, hD0, fun n hn => ⟨(g2 n hn).1, by linarith [(g2 n hn).2.1]⟩, ?_, ?_, ?_, fun K hK => ?_⟩
  · have m1 := fill_rows W H F f2 hFn (fun x => by have := hW0 x; simp only [W'] at this; linarith)
    rw [hbi] at m1
    have m2 : FMove (∑ x, {(W' x, H x)}) ((univ : Finset I).biUnion fun _ => ∅) (∑ x, (boxes (Rw x) + Ew x)) := by
      refine FMove.sum _ _ _ _ (fun x _ => ?_) (fun _ _ _ _ _ => disjoint_empty_left _)
      by_cases hc : q' < bin (H x) + 20
      · simp only [Rw, Ew, hc, ite_true, add_zero]
        simpa [boxes] using FMove.refl {(W' x, H x)}
      · simp only [Rw, Ew, hc, ite_false]
        simpa [boxes] using FMove.ord (W' x, H x)
    have h4 : ((univ : Finset I).biUnion fun _ => (∅ : Finset ℕ)) = ∅ := by ext; simp
    rw [h4] at m2
    have m3 := m1.trans_empty (m2.frame _)
    convert m3 using 1
    rw [boxes_add, boxes_sum, boxes_sum, sum_add_distrib]
    have : ∀ x, boxes (Rg x) = (F x).val.map fun n : ℕ => (1 / (n : ℝ), H x - 1 / n) := fun x => by
      simp only [boxes, Rg, Multiset.map_map]; rfl
    simp only [this]
    rw [add_right_comm]
  · intro r hr
    rcases Multiset.mem_add.1 hr with hr | hr
    · rcases Multiset.mem_add.1 hr with hr | hr
      · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hr
        by_cases hc : q' < bin (H x) + 20
        · simp only [Rw, hc, ite_true, Multiset.mem_singleton] at hx
          subst hx
          exact ⟨hH x, by simp only; omega, hW' x⟩
        · simp only [Rw, hc, ite_false, Multiset.notMem_zero] at hx
      · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hr
        obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 hx
        exact (new_gap hq hq2 (g1 x n hn).1 (hF0 x hn) (g1 x n hn).2).1
    · obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 hr
      exact (new_gap hq hq2 (g2 n hn).2.1 (hD0 hn) (g2 n hn).2.2).1
  · intro e he
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 he
    by_cases hc : q' < bin (H x) + 20
    · simp only [Ew, hc, ite_true, Multiset.notMem_zero] at hx
    · simp only [Ew, hc, ite_false, Multiset.mem_singleton] at hx
      subst hx
      have hjx := hj1 x
      exact ⟨le_min (hW0 x) (hH x).le, min_le_max, (min_le_right _ _).trans ((le_b_bin (hH x) (by omega)).trans (b_anti (by omega) (by omega)))⟩
  · have hK4 : 4 ≤ K := by omega
    have p1 : ∀ x, Om q' K (Rw x) + pots K (Ew x) ≤ load q' K (H x) (m x - #(F x)) + pot K (max (H x) (W x - m x * H x)) (H x) +
        5.3 * ∑ n ∈ F x, (H x - 1 / (n : ℝ)) := fun x => by
      have h2 := (hold x K hK4).2
      by_cases hc : q' < bin (H x) + 20
      · simp only [Rw, Ew, hc, ite_true, pots, Multiset.map_zero, Multiset.sum_zero, Om, Multiset.map_singleton, Multiset.sum_singleton, om, W']
        linarith
      · simp only [Rw, Ew, hc, ite_false, pots, Multiset.map_zero, Multiset.sum_zero, Om, Multiset.map_singleton, Multiset.sum_singleton, ord]
        have h3 := f4 x (by omega)
        rw [h3, Nat.sub_self] at h2 ⊢
        have h4 : load q' K (H x) 0 = 0 := by simp [load]
        have h5 : pot K (max (W' x) (H x)) (min (W' x) (H x)) ≤ pot K (max (H x) (W' x)) (H x) := by
          rw [max_comm]
          exact pot_mono_right hK4 ((hH x).le.trans (le_max_left _ _)) (min_le_right _ _)
        simp only [Nat.cast_zero, zero_mul, sub_zero] at h2
        simp only [W'] at h5 ⊢
        rw [h4]; linarith
    have p2 : ∀ x, Om q' K (Rg x) ≤ (∑ n ∈ F x, wd K (H x - 1 / n) n) * (((K : ℝ) - 4) / 48) + 5.3 * ∑ n ∈ F x, gmx n := fun x => by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      simp only [Om, Rg, Multiset.map_map]
      exact sum_le_sum fun n hn => (new_gap hq hq2 (g1 x n hn).1 (hF0 x hn) (g1 x n hn).2).2 K hK4
    have p3 : Om q' K (D.val.map (fun n : ℕ => whole (1 / n) (b (κ n) - 1 / n))) ≤
        (∑ n ∈ D, wd K (b (κ n) - 1 / n) n) * (((K : ℝ) - 4) / 48) + 5.3 * ∑ n ∈ D, gmx n := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      simp only [Om, Multiset.map_map]
      exact sum_le_sum fun n hn => (new_gap hq hq2 (g2 n hn).2.1 (hD0 hn) (g2 n hn).2.2).2 K hK4
    have p4 : ∑ x, ∑ n ∈ F x, (H x - 1 / (n : ℝ)) ≤ ∑ x, ∑ n ∈ F x, gmx n := sum_le_sum fun x _ => sum_le_sum fun n hn => (g1 x n hn).2
    have p5 : ∑ x, ∑ n ∈ F x, gmx n + ∑ n ∈ D, gmx n = ∑ n ∈ Λ0, gmx n := by
      rw [← sum_biUnion (fun x _ y _ hxy => f2 hxy), hbi, sum_sdiff hD0]
    have p6 : 0 ≤ ∑ n ∈ D, gmx n := sum_nonneg fun n _ => by unfold gmx; positivity
    have p7 := f6 K hK
    have p8 := f7 K hK
    have hK0 : 0 ≤ ((K : ℝ) - 4) / 48 := by
      have : (4 : ℝ) ≤ K := by exact_mod_cast hK4
      exact div_nonneg (by linarith) (by norm_num)
    have q1 := sum_le_sum fun x (_ : x ∈ univ) => p1 x
    have q2 := sum_le_sum fun x (_ : x ∈ univ) => p2 x
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at q1 q2
    have e1 : ∑ x, om q K (W x, H x, m x) = ∑ x, load q K (H x) (m x) + ∑ x, pot K (max (H x) (W x - m x * H x)) (H x) := by
      rw [← sum_add_distrib]; rfl
    have q3 := mul_le_mul_of_nonneg_right p7 hK0
    rw [Om_add, Om_add, Om_sum, Om_sum, pots_sum, e1]
    linarith

end MeirMoser
