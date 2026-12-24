import conjectures.hibbard_deletion.Upper

/-! The lower bound for both rules, in the grid model. -/

namespace HD

open Finset Function

variable {n M R L : ℕ}

open Classical in
/-- What can be missing in the lower bound. -/
noncomputable def lack (M R L T : ℕ) (f : ℕ → ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) : ℝ :=
  n / 4 * (R * (if num (run c l) (fun a => a ≤ 2 * R * L) ≤ n / 4 then 1 else 0) +
    ∑ j ∈ range R, out L (2 * R + j) (2 * R + j + 1) (late M (T - f j) c l))

lemma lack_nonneg (M R L T : ℕ) (f : ℕ → ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) :
    0 ≤ lack M R L T f c l := by
  have h1 : 0 ≤ ∑ j ∈ range R, out L (2 * R + j) (2 * R + j + 1) (late M (T - f j) c l) :=
    sum_nonneg fun _ _ => out_nonneg _ _ _ _
  unfold lack
  split_ifs <;> positivity

lemma num_le_countP {t : BinaryTree ℕ} {c : Fin n → ℕ} (h : Inv t c) (hc : Injective c) (h0 : ℕ) :
    num c (fun a => a ≤ h0) ≤ t.keys.countP (· < h0 + 1) := by
  rw [num, ← card_image_of_injective _ hc, List.countP_eq_length_filter]
  refine (card_le_card ?_).trans (List.toFinset_card_le _)
  intro a ha
  simp only [mem_image, mem_filter, mem_univ, true_and] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  rw [List.mem_toFinset, List.mem_filter]
  exact ⟨(h.2 _).2 ⟨k, rfl⟩, by simpa using Nat.lt_succ_of_le hk⟩

lemma le_depth {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : BinaryTree.Keeps join)
    (hw : Walks join) {t : BinaryTree ℕ} {c : Fin n → ℕ} (h : Inv t c)
    (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l) (hg : Good c l)
    (hM : M = 4 * R * L) (T : ℕ) (f : ℕ → ℕ) :
    (n * R / 4 : ℝ) - lack M R L T f c l ≤ ((trun join t c l).depthSum 0 : ℝ) := by
  classical
  have hinv := inv_run hj h hg
  set V : ℕ → ℕ := fun j => late M (T - f j) c l with hV
  set J : Finset ℕ := (range R).filter fun j =>
    (2 * R + j) * L < V j ∧ V j ≤ (2 * R + j + 1) * L with hJ
  have h1 : ∑ j ∈ range R, out L (2 * R + j) (2 * R + j + 1) (V j) = R - J.card := by
    have h2 : ∀ j ∈ range R, out L (2 * R + j) (2 * R + j + 1) (V j) = 1 -
        (if (2 * R + j) * L < V j ∧ V j ≤ (2 * R + j + 1) * L then (1 : ℝ) else 0) := by
      intro j _
      unfold out
      split_ifs <;> norm_num
    rw [sum_congr rfl h2, sum_sub_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul, mul_one]
  have h2 : J.card ≤ (trun join t c l).spine.countP (2 * R * L + 1 ≤ ·) := by
    rw [List.countP_eq_length_filter]
    have hinj : Set.InjOn V J := by
      intro a ha b hb hab
      simp only [hJ, coe_filter, Set.mem_ofPred_eq] at ha hb
      have h3 : (2 * R + a) * L < (2 * R + b + 1) * L := lt_of_lt_of_le ha.2.1 (hab ▸ hb.2.2)
      have h4 : (2 * R + b) * L < (2 * R + a + 1) * L := lt_of_lt_of_le hb.2.1 (hab ▸ ha.2.2)
      have h5 := Nat.lt_of_mul_lt_mul_right h3
      have h6 := Nat.lt_of_mul_lt_mul_right h4
      omega
    rw [← card_image_of_injOn hinj]
    refine (card_le_card ?_).trans (List.toFinset_card_le _)
    intro a ha
    obtain ⟨j, hjJ, rfl⟩ := mem_image.1 ha
    rw [hJ, mem_filter, mem_range] at hjJ
    obtain ⟨hjR, h3, h4⟩ := hjJ
    rw [List.mem_toFinset, List.mem_filter]
    have h5 : (2 * R + j + 1) * L ≤ 4 * R * L := Nat.mul_le_mul_right _ (by omega)
    have h6 : 2 * R * L ≤ (2 * R + j) * L := Nat.mul_le_mul_right _ (by omega)
    refine ⟨(late_mem hj hw h hc hl hg _).resolve_right (by simp only [hV] at h4; omega), ?_⟩
    simpa using lt_of_le_of_lt h6 h3
  have h3 := num_le_countP hinv (good_run hg) (2 * R * L)
  have h4 := BinaryTree.mul_le_depthSum (2 * R * L + 1) hinv.1
  have h5 : ((num (run c l) (fun a => a ≤ 2 * R * L) : ℝ)) * J.card ≤
      ((trun join t c l).depthSum 0 : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul h3 h2).trans h4
  refine le_trans ?_ h5
  unfold lack
  rw [h1]
  have hJ0 : (0 : ℝ) ≤ J.card := by positivity
  have hJR : (J.card : ℝ) ≤ R := by
    have := card_filter_le (range R) (fun j =>
      (2 * R + j) * L < V j ∧ V j ≤ (2 * R + j + 1) * L)
    rw [card_range] at this
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by positivity
  split_ifs with h6
  · have h7 : (0 : ℝ) ≤ (num (run c l) (fun a => a ≤ 2 * R * L) : ℝ) * J.card := by positivity
    refine le_trans ?_ h7
    have h8 : 0 ≤ (n : ℝ) * (R - J.card) := mul_nonneg hn0 (by linarith)
    linarith
  · have h7 : (n : ℝ) / 4 ≤ num (run c l) (fun a => a ≤ 2 * R * L) := by
      have h8 : n ≤ 4 * num (run c l) (fun a => a ≤ 2 * R * L) := by omega
      have : (n : ℝ) ≤ 4 * num (run c l) (fun a => a ≤ 2 * R * L) := by exact_mod_cast h8
      linarith
    calc _ = (n : ℝ) / 4 * J.card := by ring
      _ ≤ _ := by gcongr

/-- **The lower bound in the model.** -/
theorem lower_model (hR : 0 < R) (hRn : 320000 * R ^ 2 ≤ n) (hML : M = 4 * R * L)
    (hM : n ^ 2 ≤ M) {T : ℕ} (hT : n ^ 2 ≤ T) :
    ∃ B : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ, (∀ c l, 0 ≤ B c l) ∧
      EE n M T B ≤ n * R / 16 ∧
      ∀ (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (t : BinaryTree ℕ) (c : Fin n → ℕ)
        (l : List (Fin n × ℕ)), BinaryTree.Keeps join → Walks join → Inv t c →
        (∀ k, c k ∈ Icc 1 M) → Fits M l → Good c l →
          (n * R / 4 : ℝ) - B c l ≤ ((trun join t c l).depthSum 0 : ℝ) := by
  classical
  have hn1 : 320000 ≤ n := by nlinarith
  have hn : 16 ≤ n := by omega
  have hn' : (320000 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hRn' : 320000 * (R : ℝ) ^ 2 ≤ n := by exact_mod_cast hRn
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hG : 4 * (4 * R) ≤ n ^ 2 := by nlinarith
  have hex : ∀ j : ℕ, ∃ w, w ≤ n ^ 2 ∧ (j < R →
      EE n M w (fun c l => out L (2 * R + j) (2 * R + j + 1) (go (hop1 M) c (nxt M c 0) l)) ≤
        1 / 8) := by
    intro j
    by_cases h : j < R
    · obtain ⟨w, hw, h1⟩ := hit hn hM hML hG (a := 2 * R + j) (b := 2 * R + j + 1) (by omega)
        (by omega)
      refine ⟨w, hw, fun _ => h1.trans ?_⟩
      have e : (((2 * R + j + 1 : ℕ) : ℝ) - ((2 * R + j : ℕ) : ℝ)) = 1 := by push_cast; ring
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      nlinarith
    · exact ⟨0, Nat.zero_le _, fun h1 => absurd h1 h⟩
  choose f hf1 hf2 using hex
  refine ⟨lack M R L T f, lack_nonneg M R L T f, ?_, ?_⟩
  · have h1 : ∀ j ∈ range R, EE n M T (fun c l =>
        out L (2 * R + j) (2 * R + j + 1) (late M (T - f j) c l)) ≤ 1 / 8 := by
      intro j hj
      exact (EE_late (by omega) hM0 ((hf1 j).trans hT) (out_nonneg L _ _)).trans
        (hf2 j (mem_range.1 hj))
    have h2 : EE n M T (fun c l =>
        if num (run c l) (fun a => a ≤ 2 * R * L) ≤ n / 4 then (1 : ℝ) else 0) ≤ 1 / 8 := by
      refine (EE_final (by omega) hM0 T (F := fun c =>
        if num c (fun a => a ≤ 2 * R * L) ≤ n / 4 then (1 : ℝ) else 0)
        (fun c => by split_ifs <;> simp)).trans ?_
      have h3 : ∀ c : Fin n → ℕ, (if num c (fun a => a ≤ 2 * R * L) ≤ n / 4 then (1 : ℝ) else 0) ≤
          2 ^ (n / 4) * (1 / 2 : ℝ) ^ num c (fun a => a ≤ 2 * R * L) := by
        intro c
        split_ifs with h
        · calc (1 : ℝ) = 2 ^ (n / 4) * (1 / 2) ^ (n / 4) := by
                rw [← mul_pow]; norm_num
            _ ≤ _ := by
                gcongr 2 ^ (n / 4) * ?_
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        · positivity
      refine (cav_mono fun c _ => h3 c).trans ?_
      rw [cav_const_mul, cav_pow hM0]
      have h4 : (Icc 1 M).filter (fun a => a ≤ 2 * R * L) = Icc 1 (2 * R * L) := by
        ext a
        simp only [mem_filter, mem_Icc]
        have : 2 * R * L ≤ 4 * R * L := Nat.mul_le_mul_right _ (by omega)
        omega
      have h5 : ((2 * R * L : ℕ) : ℝ) / M = 1 / 2 := by
        rw [div_eq_iff hM0'.ne', hML]; push_cast; ring
      rw [h4, Nat.card_Icc, Nat.add_sub_cancel, h5]
      have h6 : (1 : ℝ) + (1 / 2 - 1) * (1 / 2) = 3 / 4 := by norm_num
      rw [h6]
      calc (2 : ℝ) ^ (n / 4) * (3 / 4) ^ n ≤ 2 ^ (n / 4) * (3 / 4) ^ (4 * (n / 4)) := by
            gcongr 2 ^ (n / 4) * ?_
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le _ _)
        _ = (81 / 128 : ℝ) ^ (n / 4) := by
            rw [pow_mul, ← mul_pow]; norm_num
        _ ≤ (81 / 128 : ℝ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ 1 / 8 := by norm_num
    have e : EE n M T (lack M R L T f) = n / 4 * (R * EE n M T (fun c l =>
        if num (run c l) (fun a => a ≤ 2 * R * L) ≤ n / 4 then (1 : ℝ) else 0) +
          ∑ j ∈ range R, EE n M T (fun c l =>
            out L (2 * R + j) (2 * R + j + 1) (late M (T - f j) c l))) := by
      rw [← EE_sum, ← EE_const_mul, ← EE_add, ← EE_const_mul]
      rfl
    rw [e]
    have h3 : ∑ j ∈ range R, EE n M T (fun c l =>
        out L (2 * R + j) (2 * R + j + 1) (late M (T - f j) c l)) ≤ R * (1 / 8) := by
      calc _ ≤ ∑ _j ∈ range R, (1 / 8 : ℝ) := sum_le_sum h1
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ (n : ℝ) / 4 * (R * (1 / 8) + R * (1 / 8)) := by gcongr
      _ = _ := by ring
  · intro join t c l hj hw h hc hl hg
    exact le_depth hj hw h hc hl hg hML T f

end HD
