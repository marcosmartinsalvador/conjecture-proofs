import conjectures.hibbard_deletion.Tags

/-! The upper bound for both rules, in the grid model. -/

namespace HD

open Finset Function

variable {n M q L : ℕ}

/-- `1` for neighbouring cells; for others, whether the walker that starts `f` updates before the
end misses the gap between them. -/
noncomputable def far (M L N : ℕ) (f : ℕ → ℕ → ℕ) (s s' : ℕ) (c : Fin n → ℕ)
    (l : List (Fin n × ℕ)) : ℝ :=
  if max s s' - min s s' < 2 then 1
  else out L (min s s' + 1) (max s s') (late M (N - f (min s s' + 1) (max s s')) c l)

lemma far_nonneg (M L N : ℕ) (f : ℕ → ℕ → ℕ) (s s' : ℕ) (c : Fin n → ℕ)
    (l : List (Fin n × ℕ)) : 0 ≤ far M L N f s s' c l := by
  unfold far; split_ifs; exacts [zero_le_one, out_nonneg _ _ _ _]

lemma cell_of (hL : 0 < L) (hM : M = q * L) {a : ℕ} (ha : a ∈ Icc 1 M) :
    ∃ s ∈ range q, InCell L s a := by
  rw [mem_Icc] at ha
  refine ⟨(a - 1) / L, ?_, ?_⟩
  · rw [mem_range, Nat.div_lt_iff_lt_mul hL]; omega
  · have h1 := Nat.div_mul_le_self (a - 1) L
    have h2 := Nat.lt_div_mul_add (a := a - 1) hL
    unfold InCell
    rw [Nat.succ_mul]
    omega

/-- The pairs with no spine key between them, counted in cells. -/
lemma closePairs_le {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : BinaryTree.Keeps join)
    (hw : Walks join) {t : BinaryTree ℕ} {c : Fin n → ℕ} (h : Inv t c)
    (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l) (hg : Good c l)
    (hL : 0 < L) (hM : M = q * L) (N : ℕ) (f : ℕ → ℕ → ℕ) :
    ((trun join t c l).closePairs.card : ℝ) ≤ ∑ s ∈ range q, ∑ s' ∈ range q,
      (num (run c l) (InCell L s) : ℝ) * num (run c l) (InCell L s') * far M L N f s s' c l := by
  classical
  have hinv := inv_run hj h hg
  have hr := run_mem hc hl
  set K : ℕ → Finset ℕ := fun s => (univ.filter fun k => InCell L s (run c l k)).image (run c l)
    with hK
  have hKc : ∀ s, (K s).card ≤ num (run c l) (InCell L s) := fun s => card_image_le
  set P : Finset (ℕ × ℕ) := (range q ×ˢ range q).filter fun p => far M L N f p.1 p.2 c l ≠ 0 with hP
  have hsub : (trun join t c l).closePairs ⊆ P.biUnion fun p => K p.1 ×ˢ K p.2 := by
    rintro ⟨a, b⟩ hab
    rw [BinaryTree.mem_closePairs, hinv.2, hinv.2] at hab
    obtain ⟨⟨⟨k, rfl⟩, ⟨k', rfl⟩⟩, hsp⟩ := hab
    obtain ⟨s, hs, hs1⟩ := cell_of hL hM (hr k)
    obtain ⟨s', hs', hs2⟩ := cell_of hL hM (hr k')
    rw [mem_biUnion]
    refine ⟨(s, s'), ?_, ?_⟩
    · rw [hP, mem_filter, mem_product]
      refine ⟨⟨hs, hs'⟩, ?_⟩
      simp only
      unfold far
      split_ifs with h1
      · exact one_ne_zero
      · unfold out
        split_ifs with h2
        · exfalso
          rw [mem_range] at hs hs'
          set V := late M (N - f (min s s' + 1) (max s s')) c l with hV
          have hVM : V ≤ M := by
            refine h2.2.trans ?_
            rw [hM]; gcongr; omega
          have hVs := (late_mem hj hw h hc hl hg (N - f (min s s' + 1) (max s s'))).resolve_right
            (by rw [← hV]; omega)
          refine hsp _ hVs ?_
          rw [← hV]
          unfold InCell at hs1 hs2
          rcases le_total s s' with h3 | h3
          · rw [min_eq_left h3, max_eq_right h3] at h2
            constructor
            · exact lt_of_le_of_lt (min_le_left _ _) (by omega)
            · exact lt_of_lt_of_le (by omega) (le_max_right _ _)
          · rw [min_eq_right h3, max_eq_left h3] at h2
            constructor
            · exact lt_of_le_of_lt (min_le_right _ _) (by omega)
            · exact lt_of_lt_of_le (by omega) (le_max_left _ _)
        · exact one_ne_zero
    · simp only [hK, mem_product, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨⟨k, hs1, rfl⟩, ⟨k', hs2, rfl⟩⟩
  have h1 : ((trun join t c l).closePairs.card : ℝ) ≤ ∑ p ∈ P, ((K p.1).card : ℝ) * (K p.2).card := by
    have := (card_le_card hsub).trans card_biUnion_le
    simp only [card_product] at this
    exact_mod_cast this
  refine h1.trans ?_
  rw [← sum_product', hP, sum_filter]
  refine sum_le_sum fun p _ => ?_
  have hn1 : ((K p.1).card : ℝ) ≤ num (run c l) (InCell L p.1) := by exact_mod_cast hKc _
  have hn2 : ((K p.2).card : ℝ) ≤ num (run c l) (InCell L p.2) := by exact_mod_cast hKc _
  split_ifs with h2
  · have h3 : far M L N f p.1 p.2 c l = 1 := by
      unfold far out at h2 ⊢
      split_ifs at h2 ⊢ <;> simp_all
    rw [h3, mul_one]; gcongr
  · have := far_nonneg M L N f p.1 p.2 c l
    positivity

/-- The keys above a walker, counted in cells. -/
lemma above_le (hL : 0 < L) (hM : M = q * L) {c : Fin n → ℕ} (hc : ∀ k, c k ∈ Icc 1 M) (W : ℕ) :
    ((univ.filter fun k => W ≤ c k).card : ℝ) ≤
      ∑ s ∈ range q, (num c (InCell L s) : ℝ) * (if W ≤ (s + 1) * L then 1 else 0) := by
  classical
  have hsub : (univ.filter fun k => W ≤ c k) ⊆
      ((range q).filter fun s => W ≤ (s + 1) * L).biUnion
        fun s => univ.filter fun k => InCell L s (c k) := by
    intro k hk
    rw [mem_filter] at hk
    obtain ⟨s, hs, hs1⟩ := cell_of hL hM (hc k)
    rw [mem_biUnion]
    exact ⟨s, mem_filter.2 ⟨hs, hk.2.trans hs1.2⟩, mem_filter.2 ⟨mem_univ k, hs1⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ((univ.filter fun k => W ≤ c k).card : ℝ) ≤
      ∑ s ∈ (range q).filter (fun s => W ≤ (s + 1) * L), (num c (InCell L s) : ℝ) := by
    exact_mod_cast h1
  refine h2.trans (le_of_eq ?_)
  rw [sum_filter]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

/-- The keys in the first cells. -/
lemma below_le (hL : 0 < L) (hM : M = q * L) {c : Fin n → ℕ} (hc : ∀ k, c k ∈ Icc 1 M) (m : ℕ)
    {N : ℕ} (hN : ∀ s ∈ range q, num c (InCell L s) ≤ N) :
    (univ.filter fun k => c k ≤ m * L).card ≤ m * N := by
  classical
  have hsub : (univ.filter fun k => c k ≤ m * L) ⊆
      ((range q).filter fun s => s < m).biUnion fun s => univ.filter fun k => InCell L s (c k) := by
    intro k hk
    rw [mem_filter] at hk
    obtain ⟨s, hs, hs1⟩ := cell_of hL hM (hc k)
    rw [mem_biUnion]
    refine ⟨s, mem_filter.2 ⟨hs, ?_⟩, mem_filter.2 ⟨mem_univ k, hs1⟩⟩
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hs1.1 hk.2) (Nat.zero_le L)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _s ∈ (range q).filter (fun s => s < m), N :=
        sum_le_sum fun s hs => hN s (mem_filter.1 hs).1
    _ ≤ ∑ _s ∈ range m, N := by
        refine sum_le_sum_of_subset fun s hs => ?_
        exact mem_range.2 (mem_filter.1 hs).2
    _ = _ := by simp

/-- What bounds the sum of the depths after `n ^ 2` updates. -/
noncomputable def cost (M q L v : ℕ) (f : ℕ → ℕ → ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) : ℝ :=
  open Classical in
  (n * (4 * q) * ∑ s ∈ range q, (if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) +
    n * (Qs M (512 * L) (run c (l.take v)) ((l.take (n ^ 2 / 2)).drop v)).card +
    n * (Qs M (512 * L) (run c (l.take (n ^ 2 / 2))) (l.drop (n ^ 2 / 2))).card) +
    (4 * q) ^ 2 * ∑ s ∈ range q, ∑ s' ∈ range q, far M L (n ^ 2) f s s' c l +
    n ^ 2 * (if Crowded q L (run c l) then 1 else 0) + n * (2048 * q)

lemma cost_nonneg (M q L v : ℕ) (f : ℕ → ℕ → ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) :
    0 ≤ cost M q L v f c l := by
  classical
  have h1 : 0 ≤ ∑ s ∈ range q, ∑ s' ∈ range q, far M L (n ^ 2) f s s' c l :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => far_nonneg _ _ _ _ _ _ _ _
  have h2 : 0 ≤ ∑ s ∈ range q, (if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> simp
  unfold cost
  split_ifs <;> positivity

lemma keys_length {t : BinaryTree ℕ} {c : Fin n → ℕ} (h : Inv t c) (hc : Injective c) :
    t.keys.length = n := by
  have h1 : t.keys.toFinset = univ.image c := by
    ext a; rw [List.mem_toFinset, h.2, mem_image]; simp
  rw [← List.toFinset_card_of_nodup (h.1.imp fun h => h.ne), h1, card_image_of_injective _ hc,
    card_univ, Fintype.card_fin]

lemma depth_le_cost {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : BinaryTree.Keeps join)
    (hw : Walks join) (hadd : Adds join) {t : BinaryTree ℕ} {c : Fin n → ℕ} (h : Inv t c)
    (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l) (hg : Good c l)
    (hL : 0 < L) (hM : M = q * L) (f : ℕ → ℕ → ℕ) {v : ℕ} (hv : v ≤ n ^ 2 / 2) :
    ((trun join t c l).depthSum 0 : ℝ) ≤ cost M q L v f c l +
      n * tags join M (512 * L) (trun join t c (l.take v)) (run c (l.take v)) (l.drop v) := by
  classical
  have hinv := inv_run hj h hg
  have hlen := keys_length hinv (good_run hg)
  have hr := run_mem hc hl
  have htag : 0 ≤ tags join M (512 * L) (trun join t c (l.take v)) (run c (l.take v)) (l.drop v) :=
    tags_nonneg _ _ _ _
  have h2 : 0 ≤ ∑ s ∈ range q, ∑ s' ∈ range q, far M L (n ^ 2) f s s' c l :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => far_nonneg _ _ _ _ _ _ _ _
  by_cases hcr : Crowded q L (run c l)
  · have h1 : ((trun join t c l).depthSum 0 : ℝ) ≤ n ^ 2 := by
      have := BinaryTree.depthSum_le_sq (trun join t c l)
      rw [hlen] at this
      exact_mod_cast this
    refine h1.trans ?_
    have h3 : 0 ≤ ∑ s ∈ range q, (if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> simp
    unfold cost
    rw [ite_eq_left hcr, mul_one, add_assoc, add_assoc]
    rw [add_left_comm]
    refine le_add_of_nonneg_right ?_
    positivity
  · have hN0 : ∀ s ∈ range q, num (run c l) (InCell L s) ≤ 4 * q := by
      intro s hs
      unfold Crowded at hcr
      push Not at hcr
      exact hcr s hs
    have hN : ∀ s ∈ range q, (num (run c l) (InCell L s) : ℝ) ≤ 4 * q := fun s hs => by
      exact_mod_cast hN0 s hs
    -- the updates in three parts
    set l0 := l.take v with hl0
    set l1 := (l.take (n ^ 2 / 2)).drop v with hl1
    set l2 := l.drop (n ^ 2 / 2) with hl2
    have e0 : (l.take (n ^ 2 / 2)).take v = l0 := by rw [List.take_take, min_eq_left hv]
    have e1 : l0 ++ l1 = l.take (n ^ 2 / 2) := by rw [← e0, hl1, List.take_append_drop]
    have e2 : l1 ++ l2 = l.drop v := by
      have h3 : l0 ++ (l1 ++ l2) = l0 ++ l.drop v := by
        rw [← List.append_assoc, e1, hl2, List.take_append_drop, hl0, List.take_append_drop]
      exact List.append_cancel_left h3
    have hg' : Good c (l0 ++ (l1 ++ l2)) := by rwa [e2, hl0, List.take_append_drop]
    obtain ⟨hg0, hg1⟩ := good_append.1 hg'
    have h1 := BinaryTree.depthSum_le (trun join t c l)
    have h2 := BinaryTree.blocks_le hinv.1
    have h3 := spine_card hj hadd (512 * L) (inv_run hj h hg0) (run_mem hc (hl.take v))
      ((hl.take (n ^ 2 / 2)).drop v) (hl.drop (n ^ 2 / 2)) hg1
    rw [← trun_append, ← run_append, ← run_append, e1, e2, hl0, List.take_append_drop] at h3
    rw [hlen] at h1
    have h4 := closePairs_le hj hw h hc hl hg hL hM (n ^ 2) f
    have h5 := above_le hL hM hr (late M v c l)
    have h6 : go (hop1 M) (run c (l.take v)) (nxt M (run c (l.take v)) 0) (l.drop v) =
      late M v c l := rfl
    rw [h6] at h3
    have h7 : ∑ s ∈ range q, ∑ s' ∈ range q,
        (num (run c l) (InCell L s) : ℝ) * num (run c l) (InCell L s') *
          far M L (n ^ 2) f s s' c l ≤
        (4 * q) ^ 2 * ∑ s ∈ range q, ∑ s' ∈ range q, far M L (n ^ 2) f s s' c l := by
      simp only [mul_sum]
      refine sum_le_sum fun s hs => sum_le_sum fun s' hs' => ?_
      have := far_nonneg M L (n ^ 2) f s s' c l
      rw [pow_two (4 * (q : ℝ))]
      gcongr
      · exact hN s hs
      · exact hN s' hs'
    have h8 : ∑ s ∈ range q, (num (run c l) (InCell L s) : ℝ) *
        (if late M v c l ≤ (s + 1) * L then 1 else 0) ≤
        (4 * q) * ∑ s ∈ range q, (if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      have := hN s hs
      split_ifs
      · simpa using this
      · simp
    have h9 : ((trun join t c l).depthSum 0 : ℝ) ≤
        n * (trun join t c l).spine.length + (trun join t c l).closePairs.card := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    have h10 : ((univ.filter fun k => run c l k ≤ 512 * L).card : ℝ) ≤ 2048 * q := by
      have h11 := below_le hL hM hr 512 hN0
      have h12 : 512 * (4 * q) = 2048 * q := by ring
      rw [h12] at h11
      exact_mod_cast h11
    unfold cost
    rw [ite_eq_right hcr, mul_zero, add_zero]
    have h13 := h3.trans (add_le_add (add_le_add (add_le_add (add_le_add h10 (h5.trans h8))
      le_rfl) le_rfl) le_rfl)
    have h11 := mul_le_mul_of_nonneg_left h13 (by positivity : (0 : ℝ) ≤ n)
    have h12 := h4.trans h7
    linarith

/-- The average of the bound. -/
theorem EE_cost (hn : 16 ≤ n) (hq1 : n ≤ q ^ 2) (hq2 : q ^ 2 ≤ 4 * n) (hL : 0 < L)
    (hML : M = q * L) (hM : n ^ 2 ≤ M) (hq512 : 8192 ≤ q) {v : ℕ} (hv : v ≤ n ^ 2 / 2)
    (hvq : v * q ≤ 64 * n ^ 2) :
    ∃ f : ℕ → ℕ → ℕ, EE n M (n ^ 2) (cost M q L v f) ≤ 6100000 * (n * √n) := by
  classical
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · omega
    · exact h
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hq2' : (q : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast hq2
  have hML' : (M : ℝ) = q * L := by exact_mod_cast hML
  have h4q : 4 * q ≤ n ^ 2 := by
    have h1 : q ≤ 2 * n := by nlinarith
    nlinarith
  -- the times
  have hex : ∀ a b : ℕ, ∃ w, w ≤ n ^ 2 ∧ (a < b → b ≤ q →
      EE n M w (fun c l => out L a b (go (hop1 M) c (nxt M c 0) l)) ≤
        2500 * (q : ℝ) ^ 2 / (n * ((b : ℝ) - a) ^ 2)) := by
    intro a b
    by_cases h : a < b ∧ b ≤ q
    · obtain ⟨w, hw, h1⟩ := hit hn hM hML h4q h.1 h.2
      exact ⟨w, hw, fun _ _ => h1⟩
    · exact ⟨0, Nat.zero_le _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf1 hf2 using hex
  refine ⟨f, ?_⟩
  have hs1 : 1 ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; linarith
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hqs : (q : ℝ) ≤ 2 * √n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hss]; linarith
  -- pairs of cells
  have hfar : ∀ s ∈ range q, ∀ s' ∈ range q,
      EE n M (n ^ 2) (far M L (n ^ 2) f s s') ≤ dec (max s s' - min s s') := by
    intro s hs s' hs'
    rw [mem_range] at hs hs'
    unfold dec
    split_ifs with h
    · refine (EE_mono fun c l _ _ _ _ => ?_).trans (EE_const_le (by omega) hM0 _ zero_le_one)
      unfold far; rw [ite_eq_left h]
    · obtain ⟨a, ha⟩ : ∃ a, a = min s s' + 1 := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = max s s' := ⟨_, rfl⟩
      have hab : a < b := by omega
      have hbq : b ≤ q := by omega
      have h1 : EE n M (n ^ 2) (far M L (n ^ 2) f s s') ≤
          EE n M (n ^ 2) (fun c l => out L a b (late M (n ^ 2 - f a b) c l)) := by
        refine EE_mono fun c l _ _ _ _ => ?_
        unfold far; rw [ite_eq_right h, ha, hb]
      refine h1.trans ((EE_late (by omega) hM0 (hf1 a b) (out_nonneg L a b)).trans
        ((hf2 a b hab hbq).trans ?_))
      have e : ((max s s' - min s s' : ℕ) : ℝ) - 1 = (b : ℝ) - a := by
        rw [Nat.cast_sub (by omega), ha, hb]; push_cast; ring
      rw [e]
      have hba : (0 : ℝ) < (b : ℝ) - a := by rw [sub_pos]; exact_mod_cast hab
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      generalize (b : ℝ) - a = d at hba ⊢
      calc 2500 * (q : ℝ) ^ 2 * d ^ 2 ≤ 2500 * (4 * n) * d ^ 2 := by gcongr
        _ = _ := by ring
  -- keys above the walker
  have hvn : v ≤ n ^ 2 := hv.trans (Nat.div_le_self _ _)
  have habove : ∀ s ∈ range q, EE n M (n ^ 2) (fun c l =>
      if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) ≤
        (if s ≤ q - 64 then dec (q - 64 - s) else 0) + (if q - 64 < s then 1 else 0) := by
    intro s hs
    rw [mem_range] at hs
    have h0 : ∀ y : ℕ, (0 : ℝ) ≤ if y ≤ (s + 1) * L then (1 : ℝ) else 0 := by
      intro y; split_ifs <;> simp
    have htriv : EE n M (n ^ 2) (fun c l =>
        if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) ≤ 1 :=
      (EE_mono fun c l _ _ _ _ => by split_ifs <;> simp).trans
        (EE_const_le (by omega) hM0 _ zero_le_one)
    by_cases hsq : s ≤ q - 64
    swap
    · rw [ite_eq_right hsq, ite_eq_left (by omega), zero_add]; exact htriv
    rw [ite_eq_left hsq, ite_eq_right (by omega), add_zero]
    unfold dec
    split_ifs with h
    · exact htriv
    · have h1 := EE_late (n := n) (T := n ^ 2) (w := n ^ 2 - v) (by omega) hM0 (Nat.sub_le _ _) h0
      rw [Nat.sub_sub_self hvn] at h1
      refine h1.trans ?_
      have hd0 : (0 : ℝ) < q - 64 - (s + 1) := by
        have : ((s : ℝ) + 1 + 64) < q := by exact_mod_cast (by omega : s + 1 + 64 < q)
        linarith
      have h2 := slowP (by omega : 2 ≤ n) hM (Nat.sub_le (n ^ 2) v) (a := (s + 1) * L)
        (d := (q - 64 - (s + 1)) * L) (by positivity) (by
          have e : ((n ^ 2 - v : ℕ) : ℝ) * (M / n ^ 2) = M - v * M / n ^ 2 := by
            rw [Nat.cast_sub hvn]; push_cast; field_simp
          have e2 : (v : ℝ) * M / n ^ 2 ≤ 64 * L := by
            rw [div_le_iff₀ (by positivity), hML']
            have : (v : ℝ) * q ≤ 64 * n ^ 2 := by exact_mod_cast hvq
            nlinarith
          rw [e, hML'] at *
          linarith)
      rw [← EE_val (M := M) (hop1 M) (fun y : ℕ => if (y : ℝ) ≤ (s + 1) * L then (1 : ℝ) else 0)
        (n ^ 2 - v) (fun c : Fin n → ℕ => nxt M c 0)] at h2
      have e : ∀ y : ℕ, ((y : ℝ) ≤ (s + 1) * L) ↔ y ≤ (s + 1) * L := by
        intro y; exact_mod_cast Iff.rfl
      simp only [e] at h2
      refine h2.trans ?_
      have e2 : ((q - 64 - s : ℕ) : ℝ) - 1 = q - 64 - (s + 1) := by
        rw [Nat.cast_sub hsq, Nat.cast_sub (by omega)]; push_cast; ring
      rw [e2, hML', div_le_div_iff₀ (by positivity) (by positivity)]
      generalize (q : ℝ) - 64 - (s + 1) = d at hd0 ⊢
      have h4 : 0 ≤ (L : ℝ) ^ 2 * d ^ 2 := by positivity
      calc 30 * ((q : ℝ) * L) ^ 2 * d ^ 2 = 30 * (q : ℝ) ^ 2 * (L ^ 2 * d ^ 2) := by ring
        _ ≤ 30 * (4 * n) * (L ^ 2 * d ^ 2) := by gcongr
        _ ≤ 10000 * n * (L ^ 2 * d ^ 2) := mul_le_mul_of_nonneg_right (by linarith) h4
        _ = _ := by ring
  -- the walkers from the first keys above the level
  have hlev : 16 * (512 * L) ≤ M := by rw [hML]; nlinarith
  have hw12 : n ^ 2 / 2 + (n ^ 2 - n ^ 2 / 2) = n ^ 2 := by omega
  have hQ1 : EE n M (n ^ 2) (fun c l =>
      ((Qs M (512 * L) (run c (l.take v)) ((l.take (n ^ 2 / 2)).drop v)).card : ℝ)) ≤
        100000 * √n := by
    have h1 := EE_prefix (n := n) (M := M) (by omega) hM0 (n ^ 2 / 2) (n ^ 2 - n ^ 2 / 2)
      (F := fun c l => ((Qs M (512 * L) (run c (l.take v)) (l.drop v)).card : ℝ))
      (fun _ _ => by positivity)
    rw [hw12] at h1
    have h2 := EE_window (n := n) (M := M) (by omega) hM0 v (n ^ 2 / 2 - v)
      (F := fun c l => ((Qs M (512 * L) c l).card : ℝ)) (fun _ _ => by positivity)
    rw [Nat.add_sub_cancel' hv] at h2
    refine le_trans ?_ (h1.trans (h2.trans (EE_Qs hn hM hlev (by omega))))
    refine EE_mono fun c l _ _ _ _ => ?_
    beta_reduce
    rw [List.take_take, min_eq_left hv]
  have hQ2 : EE n M (n ^ 2) (fun c l =>
      ((Qs M (512 * L) (run c (l.take (n ^ 2 / 2))) (l.drop (n ^ 2 / 2))).card : ℝ)) ≤
        100000 * √n := by
    have h1 := EE_window (n := n) (M := M) (by omega) hM0 (n ^ 2 / 2) (n ^ 2 - n ^ 2 / 2)
      (F := fun c l => ((Qs M (512 * L) c l).card : ℝ)) (fun _ _ => by positivity)
    rw [hw12] at h1
    exact h1.trans (EE_Qs hn hM hlev (by omega))
  have hcr : (n : ℝ) ^ 2 * EE n M (n ^ 2) (fun c l =>
      if Crowded q L (run c l) then (1 : ℝ) else 0) ≤ 2 := by
    refine le_trans ?_ (crowded (n := n) hq0 hL hML hq1)
    gcongr
    exact EE_final (by omega) hM0 (n ^ 2)
      (F := fun c => if Crowded q L c then (1 : ℝ) else 0) (fun c => by split_ifs <;> simp)
  have hsumfar : EE n M (n ^ 2) (fun c l => ∑ s ∈ range q, ∑ s' ∈ range q,
      far M L (n ^ 2) f s s' c l) ≤ q * 40004 := by
    rw [EE_sum]
    calc _ ≤ ∑ _s ∈ range q, (40004 : ℝ) := by
          refine sum_le_sum fun s hs => ?_
          rw [EE_sum]
          exact (sum_le_sum fun s' hs' => hfar s hs s' hs').trans (sum_dec_dist q s)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hsumabove : EE n M (n ^ 2) (fun c l => ∑ s ∈ range q,
      if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) ≤ 20100 := by
    rw [EE_sum]
    refine (sum_le_sum habove).trans ?_
    rw [sum_add_distrib]
    have h1 := sum_dec_down q (q - 64)
    have h2 : ∑ s ∈ range q, (if q - 64 < s then (1 : ℝ) else 0) ≤ 64 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have h3 : ((range q).filter fun s => q - 64 < s) ⊆ Ioc (q - 64) q := by
        intro s hs
        simp only [mem_filter, mem_range, mem_Ioc] at hs ⊢
        omega
      have h4 := card_le_card h3
      rw [Nat.card_Ioc] at h4
      exact_mod_cast h4.trans (by omega)
    linarith
  have e : EE n M (n ^ 2) (cost M q L v f) ≤
      (n * (4 * q) * EE n M (n ^ 2) (fun c l => ∑ s ∈ range q,
          if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) +
        n * EE n M (n ^ 2) (fun c l => ((Qs M (512 * L) (run c (l.take v)) ((l.take (n ^ 2 / 2)).drop v)).card : ℝ)) +
        n * EE n M (n ^ 2) (fun c l =>
          ((Qs M (512 * L) (run c (l.take (n ^ 2 / 2))) (l.drop (n ^ 2 / 2))).card : ℝ))) +
      (4 * q) ^ 2 * EE n M (n ^ 2) (fun c l => ∑ s ∈ range q, ∑ s' ∈ range q,
        far M L (n ^ 2) f s s' c l) +
      n ^ 2 * EE n M (n ^ 2) (fun c l => if Crowded q L (run c l) then (1 : ℝ) else 0) +
      n * (2048 * q) := by
    refine le_trans (le_of_eq ?_) (add_le_add_right (EE_const_le (n := n) (M := M) (by omega) hM0
      (n ^ 2) (by positivity : (0 : ℝ) ≤ n * (2048 * q))) _)
    rw [← EE_const_mul, ← EE_const_mul, ← EE_const_mul, ← EE_const_mul, ← EE_const_mul,
      ← EE_add, ← EE_add, ← EE_add, ← EE_add, ← EE_add]
    rfl
  refine e.trans ?_
  have ha0 : 0 ≤ EE n M (n ^ 2) (fun c l => ∑ s ∈ range q,
      if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) :=
    EE_nonneg fun c l _ _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp
  have h1 : (n : ℝ) * (4 * q) * EE n M (n ^ 2) (fun c l => ∑ s ∈ range q,
      if late M v c l ≤ (s + 1) * L then (1 : ℝ) else 0) ≤
        n * (4 * (2 * √n)) * 20100 := by gcongr
  have h2 := mul_le_mul_of_nonneg_left hQ1 hn0.le
  have h3 := mul_le_mul_of_nonneg_left hQ2 hn0.le
  have hf0 : 0 ≤ EE n M (n ^ 2) (fun c l => ∑ s ∈ range q, ∑ s' ∈ range q,
      far M L (n ^ 2) f s s' c l) := EE_nonneg fun c l _ _ _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => far_nonneg _ _ _ _ _ _ _ _
  have h4 : (4 * (q : ℝ)) ^ 2 * EE n M (n ^ 2) (fun c l => ∑ s ∈ range q, ∑ s' ∈ range q,
      far M L (n ^ 2) f s s' c l) ≤ (16 * (4 * n)) * (2 * √n * 40004) := by
    have h5 : (4 * (q : ℝ)) ^ 2 ≤ 16 * (4 * n) := by nlinarith
    have h6 : EE n M (n ^ 2) (fun c l => ∑ s ∈ range q, ∑ s' ∈ range q,
        far M L (n ^ 2) f s s' c l) ≤ 2 * √n * 40004 := hsumfar.trans (by gcongr)
    calc _ ≤ (4 * (q : ℝ)) ^ 2 * (2 * √n * 40004) := by gcongr
      _ ≤ _ := by gcongr
  have h5 : (1 : ℝ) ≤ n * √n := by nlinarith
  have h6 : (n : ℝ) * (2048 * q) ≤ n * (2048 * (2 * √n)) := by gcongr
  nlinarith

/-- In the model, the extra walkers of the textbook rule are very rare. -/
lemma bad_small (hn : 16 ≤ n) (hq1 : n ≤ q ^ 2) (hq2 : q ^ 2 ≤ 4 * n) (hML : M = q * L)
    (hM : n ^ 2 ≤ M) (hq512 : 8192 ≤ q) {h v : ℕ} (hh : h = M / (8 * n)) (hv : v = 64 * n ^ 2 / q) :
    (1 + 1 / (h : ℝ)) ^ L * (1 - 3 / (8 * (n : ℝ))) ^ v +
        3 * Real.exp (17 / 16 * v / n - ((512 * L : ℕ) : ℝ) * (n - 1) / (4 * M)) +
          (1 - (L : ℝ) / M) ^ n ≤ 5000 / n ^ 2 := by
  have hn16 : 16777216 ≤ n := by nlinarith
  have hn' : (16777216 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hM' : (n : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
  have hML' : (M : ℝ) = q * L := by exact_mod_cast hML
  have hL0 : (0 : ℝ) < L := by
    rcases (Nat.cast_nonneg L : (0 : ℝ) ≤ L).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hML'; linarith
    · exact h0
  have hq1' : (n : ℝ) ≤ q ^ 2 := by exact_mod_cast hq1
  have hq2' : (q : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast hq2
  set x : ℝ := n / q with hx
  have hx0 : 0 < x := by positivity
  have hx4 : (n : ℝ) ^ 2 ≤ 16 * x ^ 4 := by
    have h1 : 16 * x ^ 4 = 16 * n ^ 4 / (q ^ 2) ^ 2 := by rw [hx]; field_simp
    rw [h1, le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ 2 * (q ^ 2) ^ 2 ≤ n ^ 2 * (4 * n) ^ 2 := by gcongr
      _ = _ := by ring
  -- the times
  have hv1 : (v : ℝ) ≤ 64 * n * x := by
    have : (v : ℝ) ≤ (64 * n ^ 2 : ℕ) / (q : ℝ) := by rw [hv]; exact Nat.cast_div_le
    refine this.trans (le_of_eq ?_)
    rw [hx]; push_cast; ring
  have hv2 : 64 * n * x ≤ v + 1 := by
    have h1 : 64 * n ^ 2 < q * (64 * n ^ 2 / q + 1) := Nat.lt_mul_div_succ _ (by omega)
    rw [← hv] at h1
    have h2 : 64 * (n : ℝ) ^ 2 ≤ q * (v + 1) := by exact_mod_cast h1.le
    have h3 : 64 * n * x = 64 * (n : ℝ) ^ 2 / q := by rw [hx]; ring
    rw [h3, div_le_iff₀ hq0]; linarith
  have hh1 : M ≤ 9 * n * h := by
    have h1 : M < 8 * n * (M / (8 * n) + 1) := Nat.lt_mul_div_succ _ (by omega)
    rw [← hh] at h1
    have h2 : 8 * n ≤ n * h := by
      have : 9 ≤ h := by
        rw [hh, Nat.le_div_iff_mul_le (by omega)]
        nlinarith
      nlinarith
    nlinarith
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hh1; omega
    · exact h0
  have hh0' : (0 : ℝ) < h := by exact_mod_cast hh0
  have hh1' : (M : ℝ) ≤ 9 * n * h := by exact_mod_cast hh1
  -- first term
  have t1 : (1 + 1 / (h : ℝ)) ^ L * (1 - 3 / (8 * (n : ℝ))) ^ v ≤ 3 * Real.exp (-x) := by
    have h1 : (1 + 1 / (h : ℝ)) ^ L ≤ Real.exp (9 * x) := by
      have h2 : (1 + 1 / (h : ℝ)) ^ L ≤ Real.exp (L * (1 / h)) := by
        rw [Real.exp_nat_mul]; gcongr
        have := Real.add_one_le_exp (1 / (h : ℝ)); linarith
      refine h2.trans (Real.exp_le_exp.2 ?_)
      rw [mul_one_div, div_le_iff₀ hh0', hx]
      have h3 : (L : ℝ) = M / q := by rw [hML']; field_simp
      rw [h3, div_le_iff₀ hq0]
      calc (M : ℝ) ≤ 9 * n * h := hh1'
        _ = _ := by field_simp
    have h2 : (1 - 3 / (8 * (n : ℝ))) ^ v ≤ Real.exp (1 - 10 * x) := by
      have h3 : (1 - 3 / (8 * (n : ℝ))) ^ v ≤ Real.exp (v * -(3 / (8 * n))) := by
        rw [Real.exp_nat_mul]
        refine pow_le_pow_left₀ ?_ ?_ _
        · rw [sub_nonneg, div_le_one (by positivity)]; linarith
        · have := Real.add_one_le_exp (-(3 / (8 * (n : ℝ)))); linarith
      refine h3.trans (Real.exp_le_exp.2 ?_)
      have h4 : (v : ℝ) * (3 / (8 * n)) = 3 * v / (8 * n) := by ring
      rw [mul_neg, h4]
      have h5 : 10 * x - 1 ≤ 3 * v / (8 * n) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 < n * x := by positivity
        nlinarith
      linarith
    calc _ ≤ Real.exp (9 * x) * Real.exp (1 - 10 * x) := by
          refine mul_le_mul h1 h2 (pow_nonneg ?_ _) (Real.exp_pos _).le
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
      _ = Real.exp 1 * Real.exp (-x) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr; exact Real.exp_one_lt_three.le
  -- second term
  have t2 : 3 * Real.exp (17 / 16 * v / n - ((512 * L : ℕ) : ℝ) * (n - 1) / (4 * M)) ≤
      9 * Real.exp (-x) := by
    have h1 : 17 / 16 * (v : ℝ) / n ≤ 68 * x := by
      rw [div_le_iff₀ hn0]; linarith
    have h2 : 128 * x - 1 ≤ ((512 * L : ℕ) : ℝ) * (n - 1) / (4 * M) := by
      have h3 : ((512 * L : ℕ) : ℝ) * ((n : ℝ) - 1) / (4 * M) = 128 * ((n - 1) / q) := by
        rw [hML']; push_cast; field_simp; ring
      have h4 : (128 : ℝ) / q ≤ 1 := by
        rw [div_le_one hq0]; exact_mod_cast (by omega : 128 ≤ q)
      have h5 : 128 * (((n : ℝ) - 1) / q) = 128 * x - 128 / q := by rw [hx]; ring
      rw [h3, h5]; linarith
    have h3 : Real.exp (17 / 16 * v / n - ((512 * L : ℕ) : ℝ) * (n - 1) / (4 * M)) ≤
        Real.exp 1 * Real.exp (-x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    have h4 : Real.exp 1 * Real.exp (-x) ≤ 3 * Real.exp (-x) := by
      gcongr; exact Real.exp_one_lt_three.le
    linarith
  -- third term
  have t3 : (1 - (L : ℝ) / M) ^ n ≤ Real.exp (-x) := by
    have h1 : (L : ℝ) / M = 1 / q := by rw [hML']; field_simp
    have h2 : (1 : ℝ) / q ≤ 1 := by
      rw [div_le_one hq0]; exact_mod_cast (by omega : 1 ≤ q)
    rw [h1]
    have h3 : (1 - 1 / (q : ℝ)) ^ n ≤ Real.exp (n * -(1 / q)) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by linarith) ?_ _
      have := Real.add_one_le_exp (-(1 / (q : ℝ))); linarith
    refine h3.trans (le_of_eq ?_)
    rw [hx]; ring_nf
  have h4 : Real.exp (-x) ≤ 24 / x ^ 4 := by
    have h5 := Real.pow_div_factorial_le_exp x hx0.le 4
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h6 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h6] at h5
    linarith
  have h5 : 24 / x ^ 4 ≤ 384 / n ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h6 : 13 * (384 / (n : ℝ) ^ 2) ≤ 5000 / n ^ 2 := by
    rw [mul_div_assoc']; gcongr; norm_num
  linarith

/-- **The upper bound in the model.** -/
theorem upper_model {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : BinaryTree.Keeps join)
    (hw : Walks join) (hadd : Adds join) (hn : 16 ≤ n) (hq1 : n ≤ q ^ 2) (hq2 : q ^ 2 ≤ 4 * n)
    (hL : 0 < L) (hML : M = q * L) (hM : n ^ 2 ≤ M) (hq512 : 8192 ≤ q) {T : ℕ} (hT : n ^ 2 ≤ T)
    (t : (Fin n → ℕ) → BinaryTree ℕ) (ht : ∀ c, Injective c → Inv (t c) c) :
    EE n M T (fun c l => ((trun join (t c) c l).depthSum 0 : ℝ)) ≤ 6200000 * (n * √n) := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs1 : 1 ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨v, hv⟩ : ∃ v, v = 64 * n ^ 2 / q := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = M / (8 * n) := ⟨_, rfl⟩
  have hvq : v * q ≤ 64 * n ^ 2 := by rw [hv]; exact Nat.div_mul_le_self _ _
  have hv2 : v ≤ n ^ 2 / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  have hvn : v ≤ n ^ 2 := hv2.trans (Nat.div_le_self _ _)
  have hhM : 8 * n * h ≤ M := by rw [hh]; exact Nat.mul_div_le _ _
  have hh0 : 0 < h := by
    rw [hh]; refine Nat.div_pos ?_ (by omega)
    nlinarith
  have hLM : 2 * L ≤ M := by rw [hML]; nlinarith
  have h5L : 512 * L ≤ M := by rw [hML]; nlinarith
  have hbad := bad_small hn hq1 hq2 hML hM hq512 hh hv
  obtain ⟨f, hf⟩ := EE_cost hn hq1 hq2 hL hML hM hq512 hv2 hvq
  obtain ⟨S, hS⟩ : ∃ S, S = T - n ^ 2 := ⟨_, rfl⟩
  have hST : S + n ^ 2 = T := by omega
  have h1 := EE_window (n := n) (M := M) (by omega) hM0 S (n ^ 2)
    (F := cost M q L v f) (fun c l => cost_nonneg _ _ _ _ _ _ _)
  rw [hST] at h1
  have h2 := EE_tags (join := join) (n := n) (M := M) (by omega) hM0 (a := 512 * L) (v := S + v) t
    (fun j hj' => (EE_bad hj hw (by omega) hn hM t ht hh0 hhM hLM h5L
      (by omega : v ≤ j)).trans hbad) (n ^ 2 - v)
  rw [(by omega : S + v + (n ^ 2 - v) = T)] at h2
  have h3 : EE n M T (fun c l => ((trun join (t c) c l).depthSum 0 : ℝ)) ≤
      EE n M T (fun c l => cost M q L v f (run c (l.take S)) (l.drop S) +
        n * tags join M (512 * L) (trun join (t c) c (l.take (S + v))) (run c (l.take (S + v)))
          (l.drop (S + v))) := by
    refine EE_mono fun c l hc _ hl hg => ?_
    have hg' : Good c (l.take S ++ l.drop S) := by rwa [List.take_append_drop]
    obtain ⟨h2, h3⟩ := good_append.1 hg'
    have h4 := depth_le_cost hj hw hadd (inv_run hj (ht c hg.inj) h2)
      (run_mem hc (hl.take _)) (hl.drop _) h3 hL hML f hv2
    rw [← trun_append, ← trun_append, ← run_append, List.take_append_drop, List.drop_drop,
      ← List.take_add] at h4
    exact h4
  refine h3.trans ?_
  rw [EE_add, EE_const_mul]
  have h4 : ((n ^ 2 - v : ℕ) : ℝ) * (5000 / n ^ 2) ≤ 5000 := by
    have : ((n ^ 2 - v : ℕ) : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.sub_le _ _
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) hn0.le
  have h6 := h1.trans hf
  have h7 : (n : ℝ) * 5000 ≤ 5000 * (n * √n) := by nlinarith
  linarith

end HD
