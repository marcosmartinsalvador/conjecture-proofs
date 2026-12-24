import conjectures.hibbard_deletion.Windows

/-! The textbook rule may put more keys on the spine when the smallest key is deleted. Such keys
start above the level `a` only if no spine key lies between the smallest key and `a`, and this is
very rare. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-! ### A walker leaves the first cell quickly -/

lemma crawl_gap (hn : 2 ≤ n) {h b : ℕ} (hhM : 8 * n * h ≤ M) (hb : 2 * b ≤ M)
    {A : Fin n → Finset ℕ} {j : Fin n} {x : ℕ} (hS : State M A j x) (hx : x ≤ b) :
    3 / 4 ≤ gapP A x h := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hS.pos
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hhM' : 8 * (n : ℝ) * h ≤ M := by exact_mod_cast hhM
  have h16 : 16 * h ≤ M := le_trans (by nlinarith [Nat.zero_le h]) hhM
  rw [hS.gap (by omega)]
  have h1 : ∀ k ∈ univ.erase j, 1 - 1 / (4 * (n : ℝ)) ≤ 1 - (h : ℝ) / (A k).card := by
    intro k hk
    have h2 := hS.le_card (ne_of_mem_erase hk)
    have h3 : (M : ℝ) ≤ 2 * (A k).card := by exact_mod_cast (by omega : M ≤ 2 * (A k).card)
    have h4 := hS.card_pos k
    have : (h : ℝ) / (A k).card ≤ 1 / (4 * n) := by
      rw [div_le_div_iff₀ h4 (by positivity)]; linarith
    linarith
  have h5 : (0 : ℝ) ≤ 1 - 1 / (4 * n) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  refine le_trans ?_ (prod_le_prod₀ (fun _ _ => h5) h1)
  rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have h6 := one_add_mul_le_pow (a := -(1 / (4 * (n : ℝ)))) (by linarith) (n - 1)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h6
  have h7 : 1 + ((n : ℝ) - 1) * -(1 / (4 * n)) = 3 / 4 + 1 / (4 * n) := by field_simp; ring
  rw [h7, ← sub_eq_add_neg] at h6
  have : 0 ≤ 1 / (4 * (n : ℝ)) := by positivity
  linarith

/-- The bound for a walker at `y` with `w` steps to go. -/
noncomputable def slowF (n h b w : ℕ) (y : ℕ) : ℝ :=
  if y ≤ b then (1 + 1 / (h : ℝ)) ^ (b - y) * (1 - 3 / (8 * (n : ℝ))) ^ w else 0

lemma crawl (hn : 2 ≤ n) {h b : ℕ} (hh : 0 < h) (hhM : 8 * n * h ≤ M) (hb : 2 * b ≤ M) (w : ℕ)
    {A : Fin n → Finset ℕ} {j : Fin n} {x : ℕ} (hS : State M A j x) :
    cav A (fun c => val M (hop1 M) (fun y => if y ≤ b then (1 : ℝ) else 0) w c x) ≤
      slowF n h b w x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hr0 : 0 ≤ 1 - 3 / (8 * (n : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hF0 : ∀ v y, 0 ≤ slowF n h b v y := by
    intro v y; unfold slowF; split_ifs
    · positivity
    · exact le_rfl
  have hψ : ∀ y : ℕ, (0 : ℝ) ≤ if y ≤ b then (1 : ℝ) else 0 := by
    intro y; split_ifs <;> simp
  -- above `b` the value is zero
  have hout : ∀ {B : Fin n → Finset ℕ} {k : Fin n} {y : ℕ} (v : ℕ), State M B k y → b < y →
      cav B (fun c => val M (hop1 M) (fun y => if y ≤ b then (1 : ℝ) else 0) v c y) ≤ 0 := by
    intro B k y v hB hy
    refine (cav_mono fun c hc => ?_).trans (cav_const hB.ne 0).le
    rw [Fintype.mem_piFinset] at hc
    refine val_le_of_closed le_rfl (fun y => b < y) (fun s hs => ?_) (fun c i s hc hs => ?_) v c
      (fun k => hB.sub k (hc k)) y hy
    · rw [ite_eq_right (by omega)]
    · exact lt_of_lt_of_le hs (le_hop1 (fun k => (mem_Icc.1 (hc k)).2) i s)
  induction w generalizing A j x with
  | zero =>
    by_cases hx : x ≤ b
    · refine (cav_mono fun c _ => ?_).trans (cav_const hS.ne _).le
      unfold val slowF
      rw [ite_eq_left hx, ite_eq_left hx, pow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ (1 + 1 / (h : ℝ)) ^ (b - x) :=
        one_le_pow₀ (by have : 0 ≤ 1 / (h : ℝ) := by positivity
                        linarith)
      split_ifs <;> linarith
    · exact (hout 0 hS (by omega)).trans (hF0 _ _)
  | succ w ih =>
    by_cases hx : x ≤ b
    swap
    · exact (hout _ hS (by omega)).trans (hF0 _ _)
    have h1 := step1 hS (ψ := fun y => if y ≤ b then (1 : ℝ) else 0) hψ (F := slowF n h b w)
      (w := w) (fun B k y _ _ hB _ _ _ => ih hB) (fun y _ _ => hF0 _ _) (by
        rw [ite_eq_right (by omega)]; exact hF0 _ _)
    refine h1.trans ?_
    have h2 : ∑ i ∈ univ.erase j, cav (update A i (Icc 1 M))
        (fun c => val M (hop1 M) (fun y => if y ≤ b then (1 : ℝ) else 0) w c x) ≤
          (n - 1) * slowF n h b w x := by
      calc _ ≤ ∑ _i ∈ univ.erase j, slowF n h b w x :=
            sum_le_sum fun i hi => ih (hS.refill (ne_of_mem_erase hi))
        _ = _ := by
          rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hhx : x + h ≤ M := by
      have : 16 * h ≤ M := le_trans (by nlinarith [Nat.zero_le h]) hhM
      omega
    have hR : (1 : ℝ) ≤ 1 + 1 / h := by
      have : 0 ≤ 1 / (h : ℝ) := by positivity
      linarith
    have hR2 : (2 : ℝ) ≤ (1 + 1 / (h : ℝ)) ^ h := by
      have h3 := one_add_mul_le_pow (a := 1 / (h : ℝ))
        (by have : 0 ≤ 1 / (h : ℝ) := by positivity
            linarith) h
      have : 1 + (h : ℝ) * (1 / h) = 2 := by field_simp; norm_num
      linarith
    have h3 : cav A (fun c => slowF n h b w (nxt M c x)) ≤ 5 / 8 * slowF n h b w x := by
      set S := slowF n h b w x with hSdef
      have hS0 : 0 ≤ S := hF0 _ _
      have h4 : ∀ c ∈ Fintype.piFinset A, slowF n h b w (nxt M c x) ≤
          S + (-(S / 2)) * (if x + h < nxt M c x then 1 else 0) := by
        intro c _
        have h5 := self_lt_nxt (M := M) (c := c) hS.le
        set y := nxt M c x with hy
        by_cases hyb : y ≤ b
        · have h6 : S = (1 + 1 / (h : ℝ)) ^ (y - x) * slowF n h b w y := by
            rw [hSdef]; unfold slowF
            rw [ite_eq_left hx, ite_eq_left hyb, ← mul_assoc, ← pow_add]
            congr 2; omega
          have h7 := hF0 w y
          split_ifs with h8
          · have h9 : (2 : ℝ) ≤ (1 + 1 / (h : ℝ)) ^ (y - x) :=
              hR2.trans (pow_le_pow_right₀ hR (by omega))
            have := mul_le_mul_of_nonneg_right h9 h7
            linarith
          · have h9 : (1 : ℝ) ≤ (1 + 1 / (h : ℝ)) ^ (y - x) := one_le_pow₀ hR
            have := mul_le_mul_of_nonneg_right h9 h7
            linarith
        · have h6 : slowF n h b w y = 0 := by unfold slowF; rw [ite_eq_right hyb]
          rw [h6]
          split_ifs <;> linarith
      refine (cav_mono h4).trans ?_
      rw [cav_add, cav_const hS.ne, cav_const_mul, cav_gap A hhx]
      have := crawl_gap hn hhM hb hS hx
      nlinarith
    have h4 : slowF n h b (w + 1) x = slowF n h b w x * (1 - 3 / (8 * n)) := by
      unfold slowF
      rw [ite_eq_left hx, ite_eq_left hx, pow_succ, mul_assoc]
    rw [h4, div_le_iff₀ (by linarith)]
    have h5 : slowF n h b w x * (1 - 3 / (8 * n)) * n =
        (n - 1) * slowF n h b w x + 5 / 8 * slowF n h b w x := by field_simp; ring
    rw [h5]
    exact add_le_add h2 h3

/-- The walker from the smallest key is rarely in the first cells for long. -/
lemma crawl0 (hn : 2 ≤ n) {h b : ℕ} (hh : 0 < h) (hhM : 8 * n * h ≤ M) (hb : 2 * b ≤ M) (w : ℕ) :
    cav (full n M) (fun c => val M (hop1 M) (fun y => if y ≤ b then (1 : ℝ) else 0) w c
      (nxt M c 0)) ≤ (1 + 1 / (h : ℝ)) ^ b * (1 - 3 / (8 * (n : ℝ))) ^ w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hhM
  have hr0 : 0 ≤ 1 - 3 / (8 * (n : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hR : (1 : ℝ) ≤ 1 + 1 / h := by
    have : 0 ≤ 1 / (h : ℝ) := by positivity
    linarith
  have hF0 : ∀ y, 0 ≤ slowF n h b w y := by
    intro y; unfold slowF; split_ifs
    · positivity
    · exact le_rfl
  have hb1 : ¬ M + 1 ≤ b := by omega
  refine (start1 hM (Nat.zero_le M) (F := slowF n h b w) (fun B k y _ _ hB _ =>
    crawl hn hh hhM hb w hB) (fun y _ _ => hF0 y) (by simp [hb1]) (by
      rw [ite_eq_right hb1]; exact hF0 _)).trans ?_
  refine (cav_mono fun c _ => ?_).trans (cav_const (full_ne hM) _).le
  unfold slowF
  split_ifs
  · have := pow_le_pow_right₀ hR (Nat.sub_le b (nxt M c 0))
    gcongr
  · positivity

/-- The walker from the smallest key is rarely far ahead: the bound for short times. -/
lemma sprint0 (hn : 2 ≤ n) (hM : n ^ 2 ≤ M) (hn16 : 16 ≤ n) (a w : ℕ) :
    cav (full n M) (fun c => val M (hop1 M) (fun y => if a + 1 ≤ y then (1 : ℝ) else 0) w c
      (nxt M c 0)) ≤ 3 * Real.exp (17 / 16 * w / n - a * (n - 1) / (4 * M)) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hM' : (n : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  set l : ℝ := (n - 1) / 2 with hl
  have hl0 : 0 ≤ l := by rw [hl]; linarith
  have hl1 : l < n - 1 := by rw [hl]; linarith
  set k : ℝ := l / M * ((M + n - 1) / (n - 1 - l)) with hk
  have hk1 : k = 1 + (n - 1) / M := by
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have e : (n : ℝ) - 1 - l = (n - 1) / 2 := by rw [hl]; ring
    rw [hk, e, hl]; field_simp; ring
  have hk2 : k ≤ 17 / 16 := by
    have : ((n : ℝ) - 1) / M ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hM0' (by norm_num)]; nlinarith
    rw [hk1]; linarith
  have hk0 : 0 ≤ k := by
    have : 0 ≤ ((n : ℝ) - 1) / M := div_nonneg (by linarith) hM0'.le
    rw [hk1]; linarith
  set t : ℝ := l / M with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    rw [ht, hl, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpos : (0 : ℝ) < (1 + t) ^ (a + 1) := by positivity
  have hlow : Real.exp (a * (n - 1) / (4 * M)) ≤ (1 + t) ^ (a + 1) := by
    have h1 : Real.exp (a * (t - t ^ 2)) ≤ (1 + t) ^ a := by
      rw [Real.exp_nat_mul]; gcongr; exact exp_sub_sq_le ht0
    have h2 : (1 + t) ^ a ≤ (1 + t) ^ (a + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    refine le_trans (Real.exp_le_exp.2 ?_) (h1.trans h2)
    have h3 : t / 2 ≤ t - t ^ 2 := by nlinarith
    have h4 : a * ((n : ℝ) - 1) / (4 * M) = a * (t / 2) := by rw [ht, hl]; field_simp; norm_num
    rw [h4]; gcongr
  have hup : (1 + k) * (1 + k / n) ^ w ≤ 3 * Real.exp (17 / 16 * w / n) := by
    have h2 : (1 + k / n) ^ w ≤ Real.exp (w * (k / n)) := by
      rw [Real.exp_nat_mul]
      gcongr
      have := Real.add_one_le_exp (k / n); linarith
    have h3 : (w : ℝ) * (k / n) ≤ 17 / 16 * w / n := by
      calc (w : ℝ) * (k / n) ≤ w * ((17 / 16) / n) := by gcongr
        _ = _ := by ring
    calc _ ≤ 3 * Real.exp (w * (k / n)) := by gcongr; linarith
      _ ≤ _ := by gcongr
  have h1 := fast0 hM0 hn (Nat.zero_le M) hl0 hl1 w
  rw [pow_zero, one_mul] at h1
  have h3 : ∀ y : ℕ, (if a + 1 ≤ y then (1 : ℝ) else 0) ≤
      (1 / (1 + t) ^ (a + 1)) * (1 + t) ^ y := by
    intro y
    split_ifs with hy
    · rw [one_div, inv_mul_eq_div, one_le_div hpos]
      exact pow_le_pow_right₀ (by linarith) hy
    · positivity
  calc _ ≤ cav (full n M) (fun c => (1 / (1 + t) ^ (a + 1)) *
          val M (hop1 M) (fun y : ℕ => (1 + t) ^ y) w c (nxt M c 0)) := by
        refine cav_mono fun c _ => ?_
        rw [← val_const_mul]
        exact val_mono h3 w c _
    _ ≤ (1 / (1 + t) ^ (a + 1)) * (3 * Real.exp (17 / 16 * w / n)) := by
        rw [cav_const_mul]
        gcongr
        exact h1.trans hup
    _ ≤ (1 / Real.exp (a * (n - 1) / (4 * M))) * (3 * Real.exp (17 / 16 * w / n)) := by gcongr
    _ = _ := by rw [Real.exp_sub]; field_simp

/-! ### Averages of the last update -/

lemma EE_last (hn : 0 < n) (hM : 0 < M) (T : ℕ) {F G : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ}
    {H : Fin n → (Fin n → ℕ) → List (Fin n × ℕ) → ℝ}
    (hF : ∀ c l p, l.length = T → Good c l → F c (l ++ [p]) ≤ G c l + H p.1 c l)
    (hG : ∀ c l, 0 ≤ G c l) (hH : ∀ i c l, 0 ≤ H i c l) :
    EE n M (T + 1) F ≤ EE n M T (fun c l => G c l + (∑ i, H i c l) / n) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold EE
  refine cav_mono fun c _ => ?_
  rw [lav_append]
  refine lav_mono fun l hl _ => ?_
  simp only [lav]
  by_cases hg : Good c l
  · rw [ite_eq_left hg]
    calc _ ≤ (∑ i, (G c l + H i c l)) / n := by
          gcongr with i _
          rw [div_le_iff₀ hM']
          calc _ ≤ ∑ _u ∈ Icc 1 M, (G c l + H i c l) := by
                refine sum_le_sum fun u _ => ?_
                split_ifs
                · exact hF c l (i, u) hl hg
                · exact add_nonneg (hG _ _) (hH _ _ _)
            _ = _ := by simp [mul_comm]; ring
      _ = _ := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  · rw [ite_eq_right hg]
    have h1 : ∀ i u, ¬ Good c (l ++ [((i : Fin n), (u : ℕ))]) := fun i u h => hg (good_append.1 h).1
    simp [h1]

open Classical in
/-- `1` if no spine key lies between the smallest key and the level `a`. -/
noncomputable def badI (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (M a : ℕ) (t : BinaryTree ℕ)
    (c : Fin n → ℕ) (l : List (Fin n × ℕ)) : ℝ :=
  if Bad M a (trun join t c l) (run c l) then 1 else 0

variable {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ}

lemma EE_tags (hn : 0 < n) (hM : 0 < M) {a v : ℕ} {δ : ℝ}
    (t : (Fin n → ℕ) → BinaryTree ℕ)
    (h : ∀ j, v ≤ j → EE n M j (fun c l => badI join M a (t c) c l) ≤ δ) (w : ℕ) :
    EE n M (v + w) (fun c l => tags join M a (trun join (t c) c (l.take v)) (run c (l.take v))
      (l.drop v)) ≤ w * δ := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction w with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Nat.add_zero]
    refine (EE_mono (G := fun _ _ => 0) fun c l _ hl _ _ => ?_).trans
      (EE_const_le hn hM _ le_rfl)
    rw [List.drop_eq_nil_of_le hl.le, tags]
  | succ w ih =>
    have h1 := EE_last (n := n) (M := M) hn hM (v + w)
      (F := fun c l => tags join M a (trun join (t c) c (l.take v)) (run c (l.take v)) (l.drop v))
      (G := fun c l => tags join M a (trun join (t c) c (l.take v)) (run c (l.take v)) (l.drop v))
      (H := fun i c l => if run c l i = nxt M (run c l) 0 ∧
        Bad M a (trun join (t c) c l) (run c l) then (n : ℝ) else 0)
      (fun c l p hl _ => by
        have e1 : (l ++ [p]).take v = l.take v := List.take_append_of_le_length (by omega)
        have e2 : (l ++ [p]).drop v = l.drop v ++ [p] := List.drop_append_of_le_length (by omega)
        beta_reduce
        rw [e1, e2, tags_append, ← trun_append, ← run_append, List.take_append_drop]
        simp only [tags, add_zero]
        exact le_rfl)
      (fun c l => tags_nonneg _ _ _ _) (fun i c l => by split_ifs <;> positivity)
    rw [← Nat.add_assoc]
    refine h1.trans ?_
    have h2 : EE n M (v + w) (fun c l =>
        tags join M a (trun join (t c) c (l.take v)) (run c (l.take v)) (l.drop v) +
          (∑ i, if run c l i = nxt M (run c l) 0 ∧ Bad M a (trun join (t c) c l) (run c l)
            then (n : ℝ) else 0) / n) ≤ EE n M (v + w) (fun c l =>
        tags join M a (trun join (t c) c (l.take v)) (run c (l.take v)) (l.drop v) +
          badI join M a (t c) c l) := by
      refine EE_mono fun c l _ _ _ hg => ?_
      gcongr
      rw [div_le_iff₀ hn']
      unfold badI
      by_cases hb : Bad M a (trun join (t c) c l) (run c l)
      · simp only [hb, and_true, ite_true, one_mul]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have h3 : (univ.filter fun i => run c l i = nxt M (run c l) 0).card ≤ 1 := by
          rw [card_le_one]
          intro i hi j hj
          rw [mem_filter] at hi hj
          exact good_run hg (hi.2.trans hj.2.symm)
        have : ((univ.filter fun i => run c l i = nxt M (run c l) 0).card : ℝ) ≤ 1 := by
          exact_mod_cast h3
        nlinarith
      · simp [hb]
    refine h2.trans ?_
    rw [EE_add]
    have h3 := h (v + w) (by omega)
    push_cast
    linarith

/-- The chance that no spine key lies between the smallest key and the level `a`. -/
lemma EE_bad (hj : BinaryTree.Keeps join) (hw : Walks join) (hn : 2 ≤ n) (hn16 : 16 ≤ n)
    (hM : n ^ 2 ≤ M) (t : (Fin n → ℕ) → BinaryTree ℕ) (ht : ∀ c, Injective c → Inv (t c) c)
    {h a b v : ℕ} (hh : 0 < h) (hhM : 8 * n * h ≤ M) (hb : 2 * b ≤ M) (haM : a ≤ M) {j : ℕ}
    (hvj : v ≤ j) :
    EE n M j (fun c l => badI join M a (t c) c l) ≤
      (1 + 1 / (h : ℝ)) ^ b * (1 - 3 / (8 * (n : ℝ))) ^ v +
        3 * Real.exp (17 / 16 * v / n - a * (n - 1) / (4 * M)) + (1 - (b : ℝ) / M) ^ n := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h1 : EE n M j (fun c l => badI join M a (t c) c l) ≤ EE n M j (fun c l =>
      ((if late M (j - v) c l ≤ b then (1 : ℝ) else 0) +
        (if a + 1 ≤ late M (j - v) c l then (1 : ℝ) else 0)) +
          (if 0 + b < nxt M (run c l) 0 then (1 : ℝ) else 0)) := by
    refine EE_mono fun c l hc _ hl hg => ?_
    have h0 : ∀ p : Prop, [Decidable p] → (0 : ℝ) ≤ if p then (1 : ℝ) else 0 := by
      intro p _; split_ifs <;> simp
    have p1 := h0 (late M (j - v) c l ≤ b)
    have p2 := h0 (a + 1 ≤ late M (j - v) c l)
    have p3 := h0 (0 + b < nxt M (run c l) 0)
    unfold badI
    by_cases hbad : Bad M a (trun join (t c) c l) (run c l)
    · rw [ite_eq_left hbad]
      have h2 := late_mem hj hw (ht c hg.inj) hc hl hg (j - v)
      by_cases h3 : a + 1 ≤ late M (j - v) c l
      · rw [ite_eq_left h3]; linarith
      · have h4 : late M (j - v) c l = nxt M (run c l) 0 := by
          rcases h2 with h2 | h2
          · exact (hbad _ h2).resolve_right (by omega)
          · omega
        by_cases h5 : late M (j - v) c l ≤ b
        · rw [ite_eq_left h5]; linarith
        · rw [ite_eq_left (by omega : 0 + b < nxt M (run c l) 0)]; linarith
    · rw [ite_eq_right hbad]; linarith
  refine h1.trans ?_
  rw [EE_add, EE_add]
  have q1 : ∀ y : ℕ, (0 : ℝ) ≤ if y ≤ b then (1 : ℝ) else 0 := by intro y; split_ifs <;> simp
  have q2 : ∀ y : ℕ, (0 : ℝ) ≤ if a + 1 ≤ y then (1 : ℝ) else 0 := by intro y; split_ifs <;> simp
  have h2 := (EE_late (n := n) (M := M) (by omega) hM0 hvj q1).trans
    ((EE_val (hop1 M) (fun y : ℕ => if y ≤ b then (1 : ℝ) else 0) v
      (fun c : Fin n → ℕ => nxt M c 0)).le.trans (crawl0 hn hh hhM hb v))
  have h3 := (EE_late (n := n) (M := M) (by omega) hM0 hvj q2).trans
    ((EE_val (hop1 M) (fun y : ℕ => if a + 1 ≤ y then (1 : ℝ) else 0) v
      (fun c : Fin n → ℕ => nxt M c 0)).le.trans (sprint0 hn hM hn16 a v))
  have h4 := EE_final (n := n) (M := M) (by omega) hM0 j
    (F := fun c => if 0 + b < nxt M c 0 then (1 : ℝ) else 0) (fun c => by split_ifs <;> simp)
  have h5 := cav_gap (M := M) (full n M) (x := 0) (z := b) (by omega)
  rw [gapP_full hM0 0 (by omega)] at h5
  rw [h5] at h4
  exact add_le_add (add_le_add h2 h3) h4

end HD
