import conjectures.path_balanced_bst.After

/-! The potential before the path is rebuilt, written as a sum over the subtrees off the path. -/

namespace PathBalance

open BinaryTree

noncomputable section

lemma nu_comm (l r : LT) : nu l r = nu r l := by
  unfold nu; rw [add_comm, min_comm]

/-- What a tree can give: the root of `f` if it is empty, `1` otherwise. -/
def RR (f : ℝ) : LT → ℝ
  | nil => √f
  | node _ _ _ => 1

lemma rr_side (l r : LT) :
    RR (lg (sz l + sz r)) l + √(lg (sz l + sz r) - ls r) ≤ √(nu l r) + 1 := by
  cases l with
  | nil =>
    have h1 : nu nil r = lg (sz nil + sz r) := by
      unfold nu; rw [ls_nil, min_eq_left (ls_nonneg r), sub_zero]
    have h2 := heavy_child (sz_pos nil) (sz_pos r)
    have h3 : max (lg (sz nil)) (lg (sz r)) = ls r := by
      have := ls_nonneg r
      rw [sz_nil, lg_one]; exact max_eq_right this
    rw [h3] at h2
    have h4 : √(lg (sz nil + sz r) - ls r) ≤ 1 := by
      exact Real.sqrt_le_one.2 h2
    rw [h1]; unfold RR; linarith
  | node v a b =>
    have : √(lg (sz (node v a b) + sz r) - ls r) ≤ √(nu (node v a b) r) := by
      apply Real.sqrt_le_sqrt
      unfold nu; linarith [min_le_right (ls (node v a b)) (ls r)]
    unfold RR; linarith

lemma rr_both (l r : LT) :
    √(lg (sz l + sz r) - ls l) + √(lg (sz l + sz r) - ls r) ≤ √(nu l r) + 1 := by
  have h2 := heavy_child (sz_pos l) (sz_pos r)
  change _ - max (ls l) (ls r) ≤ 1 at h2
  unfold nu
  rcases le_total (ls l) (ls r) with h | h
  · rw [max_eq_right h] at h2
    rw [min_eq_left h]
    have : √(lg (sz l + sz r) - ls r) ≤ 1 := Real.sqrt_le_one.2 h2
    linarith
  · rw [max_eq_left h] at h2
    rw [min_eq_right h]
    have : √(lg (sz l + sz r) - ls l) ≤ 1 := Real.sqrt_le_one.2 h2
    linarith

lemma ls_node (v : ℕ × ℝ) (l r : LT) : ls (node v l r) = lg (sz l + sz r) := by
  unfold ls; rw [sz_node]

/-- The edge terms along the search path. -/
def WP (x : ℕ) : ℝ → ℝ → LT → ℝ
  | _, _, nil => 0
  | f, ζ, node v l r => om f ζ (node v l r) +
      if x < v.1 then WP x (ls (node v l r)) v.2 l
      else if v.1 < x then WP x (ls (node v l r)) v.2 r else 0

lemma sumA_append (L₁ L₂ : List Leaf) : sumA (L₁ ++ L₂) = sumA L₁ + sumA L₂ := by simp [sumA]
lemma sumX_append (L₁ L₂ : List Leaf) : sumX (L₁ ++ L₂) = sumX L₁ + sumX L₂ := by simp [sumX]
lemma sumA_cons (i : Leaf) (L : List Leaf) :
    sumA (i :: L) = (Psi i.D + C1 * √(i.f - ls i.D) + C2 * om i.f i.x i.D) + sumA L := by
  simp [sumA, Leaf.A, Leaf.e]
lemma sumX_cons (i : Leaf) (L : List Leaf) : sumX (i :: L) = lg i.x + sumX L := by simp [sumX]
@[simp] lemma sumA_nil : sumA [] = 0 := rfl
@[simp] lemma sumX_nil : sumX [] = 0 := rfl

lemma before_sum (x : ℕ) : ∀ T : LT, Valid T → ∀ f ζ, 1 ≤ ζ →
    sumA (dec x f ζ T) - sumX (dec x f ζ T) + C2 * WP x f ζ T ≤
      Psi T + C1 * RR f T + C2 * om f ζ T
  | nil, _, f, ζ, hζ => by
      have := lg_nonneg hζ
      simp only [dec, sumA_cons, sumX_cons, sumA_nil, sumX_nil, WP, RR, ls_nil, sub_zero]
      linarith
  | node (a, y) l r, hV, f, ζ, _ => by
      have hy : 1 ≤ y := hV.1
      have il := before_sum x l hV.2.2.1 (ls (node (a, y) l r)) y hy
      have ir := before_sum x r hV.2.2.2 (ls (node (a, y) l r)) y hy
      have hl := lg_nonneg hy
      have c1 := rr_side l r
      have c2 := rr_side r l
      have c3 := rr_both l r
      rw [nu_comm, add_comm (sz r)] at c2
      rw [← ls_node (a, y)] at c1 c2 c3
      rw [Psi_node]
      simp only [dec, WP]
      set s := ls (node (a, y) l r)
      split_ifs
      · simp only [sumA_append, sumX_append, sumA_cons, sumX_cons, sumA_nil, sumX_nil, RR]
        unfold C1 C2 at *
        linarith
      · simp only [sumA_cons, sumX_cons, RR]
        unfold C1 C2 at *
        linarith
      · simp only [sumA_cons, sumX_cons, sumA_nil, sumX_nil, RR]
        unfold C1 C2 at *
        linarith

lemma szL_cons (i : Leaf) (L : List Leaf) : szL (i :: L) = sz i.D + szL L := by simp [szL]
@[simp] lemma szL_nil : szL [] = 0 := rfl

lemma szL_dec (x : ℕ) : ∀ (T : LT) f ζ, szL (dec x f ζ T) = sz T
  | nil, f, ζ => by simp [dec, szL_cons]
  | node v l r, f, ζ => by
      simp only [dec]
      split_ifs <;> simp [szL_append, szL_cons, szL_dec x l, szL_dec x r]

lemma dec_ok (x : ℕ) {N : ℝ} : ∀ T : LT, Valid T → ls T ≤ N → ∀ f ζ, ls T ≤ f → 1 ≤ ζ → ζ ≤ N →
    ∀ i ∈ dec x f ζ T, i.OK ∧ i.x ≤ N
  | nil, _, _, f, ζ, hf, h1, hN, i, hi => by
      simp only [dec, List.mem_singleton] at hi
      subst hi
      refine ⟨⟨trivial, h1, ?_⟩, hN⟩
      unfold Leaf.e; linarith
  | node v l r, hV, hT, f, ζ, hf, h1, hN, i, hi => by
      have hy := hV.1
      have hyN : v.2 ≤ N := (hV.lab_le_nu.trans (nu_le v l r)).trans hT
      have hl := ls_left v l r
      have hr := ls_right v l r
      have ol : Leaf.OK ⟨l, ls (node v l r), v.2⟩ := ⟨hV.2.2.1, hy, by unfold Leaf.e; linarith⟩
      have or : Leaf.OK ⟨r, ls (node v l r), v.2⟩ := ⟨hV.2.2.2, hy, by unfold Leaf.e; linarith⟩
      have il := dec_ok x l hV.2.2.1 (hl.trans hT) _ _ hl hy hyN i
      have ir := dec_ok x r hV.2.2.2 (hr.trans hT) _ _ hr hy hyN i
      simp only [dec] at hi
      split_ifs at hi
      · rcases List.mem_append.1 hi with h | h
        · exact il h
        · rw [List.mem_singleton] at h; subst h; exact ⟨or, hyN⟩
      · rcases List.mem_cons.1 hi with h | h
        · subst h; exact ⟨ol, hyN⟩
        · exact ir h
      · rcases List.mem_cons.1 hi with h | h
        · subst h; exact ⟨ol, hyN⟩
        · rw [List.mem_singleton] at h; subst h; exact ⟨or, hyN⟩

lemma szL_sublist {L L' : List Leaf} (h : L'.Sublist L) : szL L' ≤ szL L := by
  unfold szL
  apply (h.map _).sum_le_sum
  intro s hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hs
  exact (sz_pos _).le

lemma dec_good (x : ℕ) : ∀ T : LT, ∀ f ζ, ls T ≤ f → Good (dec x f ζ T) := by
  -- a part that contains a leaf whose parent is the root fits below the root
  have root : ∀ (T : LT) (L L' : List Leaf) (i : Leaf), L'.Sublist L → szL L = sz T → i ∈ L' →
      ls T ≤ i.f → lg (szL L') ≤ Fm L' := by
    intro T L L' i h1 h2 h3 h4
    refine le_trans ?_ (h4.trans (le_Fm h3))
    exact lg_mono (by linarith [szL_ge_one (List.ne_nil_of_mem h3)]) (h2 ▸ szL_sublist h1)
  intro T
  induction T with
  | nil =>
    intro f ζ hf L' hL' hne
    have hL := szL_dec x nil f ζ
    simp only [dec] at hL' hL
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    refine root nil _ L' i hL' hL hi ?_
    have := hL'.subset hi
    rw [List.mem_singleton] at this
    subst this; exact hf
  | node v l r ihl ihr =>
    intro f ζ _ L' hL' hne
    have hL := szL_dec x (node v l r) f ζ
    simp only [dec] at hL' hL
    split_ifs at hL' hL
    · by_cases hm : (⟨r, ls (node v l r), v.2⟩ : Leaf) ∈ L'
      · exact root _ _ L' _ hL' hL hm le_rfl
      · obtain ⟨A, B, rfl, hA, hB⟩ := List.sublist_append_iff.1 hL'
        have : B = [] := by
          rcases List.sublist_singleton.1 hB with h | h
          · exact h
          · exact (hm (by simp [h])).elim
        subst this
        rw [List.append_nil] at hne ⊢
        exact ihl _ _ (ls_left v l r) A hA hne
    · by_cases hm : (⟨l, ls (node v l r), v.2⟩ : Leaf) ∈ L'
      · exact root _ _ L' _ hL' hL hm le_rfl
      · rcases List.sublist_cons_iff.1 hL' with h | ⟨A, rfl, _⟩
        · exact ihr _ _ (ls_right v l r) L' h hne
        · exact (hm (by simp)).elim
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
      refine root _ _ L' i hL' hL hi ?_
      have := hL'.subset hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h <;> subst h <;> exact le_rfl

lemma dec_tvf (x : ℕ) : ∀ (T : LT) f ζ, ls T ≤ f →
    TV (f :: (dec x f ζ T).map Leaf.f ++ [f]) ≤ 2 * f
  | nil, f, ζ, hf => by
      rw [ls_nil] at hf
      simp [dec]; linarith
  | node v l r, f, ζ, hf => by
      have il := dec_tvf x l (ls (node v l r)) v.2 (ls_left v l r)
      have ir := dec_tvf x r (ls (node v l r)) v.2 (ls_right v l r)
      have h0 := ls_nonneg (node v l r)
      have ha : |f - ls (node v l r)| = f - ls (node v l r) := abs_of_nonneg (by linarith)
      simp only [dec]
      split_ifs
      · rw [List.map_append]
        have := TV_round_right f (ls (node v l r)) ((dec x (ls (node v l r)) v.2 l).map Leaf.f)
        rw [ha] at this
        exact this.trans (by linarith)
      · rw [List.map_cons]
        have := TV_round_left f (ls (node v l r)) ((dec x (ls (node v l r)) v.2 r).map Leaf.f)
        rw [ha] at this
        exact this.trans (by linarith)
      · have := TV_round_left f (ls (node v l r)) [ls (node v l r)]
        rw [ha] at this
        refine this.trans ?_
        simp; linarith

lemma dec_tvy (x : ℕ) {Y : ℝ} : ∀ T : LT, Valid T → √(ls T) ≤ Y → ∀ f ζ, √ζ ≤ Y →
    TV (√ζ :: (dec x f ζ T).map (fun i => √i.x) ++ [√ζ]) ≤ 4 * WP x f ζ T + 2 * (Y - √ζ)
  | nil, _, _, f, ζ, h => by
      simp [dec, WP]; linarith
  | node v l r, hV, hT, f, ζ, h => by
      have hyY : √v.2 ≤ Y := (Real.sqrt_le_sqrt (hV.lab_le_nu.trans (nu_le v l r))).trans hT
      have il := dec_tvy x l hV.2.2.1 ((Real.sqrt_le_sqrt (ls_left v l r)).trans hT)
        (ls (node v l r)) v.2 hyY
      have ir := dec_tvy x r hV.2.2.2 ((Real.sqrt_le_sqrt (ls_right v l r)).trans hT)
        (ls (node v l r)) v.2 hyY
      have o1 := om_ge f ζ (node v l r)
      have o2 := om_nonneg f ζ (node v l r)
      rw [lab_node] at o1
      have ha : 2 * |√ζ - √v.2| ≤ 4 * om f ζ (node v l r) + 2 * √v.2 - 2 * √ζ := by
        rcases abs_cases (√ζ - √v.2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
      simp only [dec, WP]
      split_ifs
      · rw [List.map_append]
        have := TV_round_right (√ζ) (√v.2) ((dec x (ls (node v l r)) v.2 l).map fun i => √i.x)
        exact this.trans (by linarith)
      · rw [List.map_cons]
        have := TV_round_left (√ζ) (√v.2) ((dec x (ls (node v l r)) v.2 r).map fun i => √i.x)
        exact this.trans (by linarith)
      · have := TV_round_left (√ζ) (√v.2) [√v.2]
        refine this.trans ?_
        simp only [List.cons_append, List.nil_append, TV_cons, TV_one, sub_self, abs_zero]
        linarith

/-! ### Deficient leaves -/

lemma df_le_sqrt (i : Leaf) : i.df ≤ √i.x := by
  unfold Leaf.df; split_ifs
  · exact le_rfl
  · positivity

/-- The leaf `r` next to the path child `l` pays with the loss of size from the parent to `l`. -/
lemma df_side {l r : LT} {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ max 1 (nu l r / 16)) :
    Leaf.df ⟨r, lg (sz l + sz r), y⟩ ≤ 2 ^ 16 * (lg (sz l + sz r) - ls l) := by
  have h0 : ls l ≤ lg (sz l + sz r) := lg_mono (sz_pos l) (by linarith [sz_pos r])
  unfold Leaf.df Leaf.e
  dsimp only
  split_ifs with hd
  · have hs : √y ≤ y := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rcases le_max_iff.1 h2 with h | h
    · have hy : y = 1 := le_antisymm h h1
      subst hy
      rw [Real.sqrt_one]
      exact step_down (sz_pos l) (sz_pos r) (by change _ - ls r ≤ 16; linarith)
    · have : min (ls l) (ls r) = ls l := by
        rcases min_choice (ls l) (ls r) with e | e
        · exact e
        · exfalso; unfold nu at h; rw [e] at h; linarith
      unfold nu at h
      rw [this] at h
      linarith
  · linarith

lemma DfL_append (L₁ L₂ : List Leaf) : DfL (L₁ ++ L₂) = DfL L₁ + DfL L₂ := by simp [DfL]
lemma DfL_cons (i : Leaf) (L : List Leaf) : DfL (i :: L) = i.df + DfL L := by simp [DfL]
@[simp] lemma DfL_nil : DfL [] = 0 := rfl

lemma sqrt_lab_le {v : ℕ × ℝ} {l r : LT} (hV : Valid (node v l r)) :
    √v.2 ≤ ls (node v l r) := by
  have h1 := hV.1
  have h2 := hV.lab_le_nu.trans (nu_le v l r)
  refine le_trans ?_ h2
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

lemma dec_df (x : ℕ) : ∀ T : LT, Valid T → T ≠ nil → ∀ f ζ,
    DfL (dec x f ζ T) ≤ 2 ^ 16 * ls T
  | nil, _, h, _, _ => (h rfl).elim
  | node v l r, hV, _, f, ζ => by
      have hs := sqrt_lab_le hV
      have h1 := ls_node_ge_one v l r
      have dl := df_le_sqrt ⟨l, ls (node v l r), v.2⟩
      have dr := df_le_sqrt ⟨r, ls (node v l r), v.2⟩
      have hr := df_side hV.1 hV.2.1
      have hl := df_side (l := r) (r := l) hV.1 (by rw [nu_comm]; exact hV.2.1)
      rw [add_comm (sz r)] at hl
      rw [← ls_node v] at hl hr
      dsimp only at dl dr
      simp only [dec]
      split_ifs
      · rw [DfL_append, DfL_cons, DfL_nil]
        by_cases hn : l = nil
        · subst hn
          simp only [dec, DfL_cons, DfL_nil]; linarith
        · linarith [dec_df x l hV.2.2.1 hn (ls (node v l r)) v.2]
      · rw [DfL_cons]
        by_cases hn : r = nil
        · subst hn
          simp only [dec, DfL_cons, DfL_nil]; linarith
        · linarith [dec_df x r hV.2.2.2 hn (ls (node v l r)) v.2]
      · simp only [DfL_cons, DfL_nil]; linarith

end

end PathBalance
