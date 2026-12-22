import conjectures.path_balanced_bst.Before
import conjectures.path_balanced_bst.Checks

/-! Path-balanced binary search trees have amortized look-up cost `O(log n)`. -/

namespace PathBalance

open BinaryTree Finset

noncomputable section

lemma length_keys : ∀ B : BinaryTree ℕ, (keys B).length = B.numNodes
  | nil => rfl
  | node a l r => by
      simp only [keys, List.length_append, List.length_cons, length_keys l, length_keys r, numNodes]
      omega

/-- The constant paid per look-up, in units of `log₂ (n + 1)`. -/
def K : ℝ := 36029 + 2 * 19383767290 + 1000 * (2 + 2 ^ 16)

/-- One look-up: half of its cost is paid by the potential, up to `K * log₂ (n + 1)`. -/
theorem one_lookup {T : LT} (hne : T ≠ nil) (hV : Valid T) {x : ℕ} {T' : BinaryTree ℕ}
    (h : LookUp x (erase T) T') :
    ∃ U : LT, erase U = T' ∧ Valid U ∧ sz U = sz T ∧
      (cost x (erase T) : ℝ) / 2 + Psi U ≤ Psi T + K * ls T := by
  obtain ⟨B, hB, hk, rfl⟩ := h
  have hN : 1 ≤ ls T := by
    cases T with
    | nil => exact (hne rfl).elim
    | node v l r => exact ls_node_ge_one v l r
  set L := dec x (ls T) 1 T with hL
  have hnum : B.numNodes = cost x (erase T) := by rw [← length_keys, hk, cost]
  have hlen : L.length = B.numLeaves := by
    rw [numLeaves_eq_numNodes_succ, hnum, hL, dec_length]
  have ok := dec_ok x T hV le_rfl (ls T) 1 le_rfl le_rfl hN
  obtain ⟨U, hU, vU, sU, main⟩ := after B hB L hlen (dec_good x T _ _ le_rfl)
    (fun i hi => (ok i hi).1)
  refine ⟨U, ?_, vU, sU.trans (szL_dec x T _ _), ?_⟩
  · rw [hU, hL, dec_erase]
  have h1 := before_sum x T hV (ls T) 1 le_rfl
  have hom : om (ls T) 1 T = 0 := by
    unfold om
    rw [sub_self, max_eq_right zero_le_one, Real.sqrt_one]
    exact max_eq_left (by linarith [(Real.one_le_sqrt).2 hV.lab_ge_one])
  have hRR : RR (ls T) T = 1 := by
    cases T with
    | nil => exact (hne rfl).elim
    | node v l r => rfl
  rw [hom, hRR, ← hL] at h1
  have hs1 : √(ls T) ≤ ls T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h2 : tvf L ≤ 2 * ls T := by
    refine le_trans ?_ (dec_tvf x T (ls T) 1 le_rfl)
    refine le_trans ?_ (TV_append _ _)
    rw [TV_one, add_zero]
    exact TV_le_cons _ _
  have h3 : tvy L ≤ 4 * WP x (ls T) 1 T + 2 * ls T := by
    have := dec_tvy x T hV le_rfl (ls T) 1 (Real.sqrt_le_sqrt hN)
    have h4 : tvy L ≤ TV (√1 :: L.map (fun i => √i.x) ++ [√1]) := by
      refine le_trans ?_ (TV_append _ _)
      rw [TV_one, add_zero]
      exact TV_le_cons _ _
    have := h4.trans this
    rw [Real.sqrt_one] at this
    linarith
  have h5 : DfL L ≤ 2 ^ 16 * ls T := dec_df x T hV hne _ _
  have h6 : sumX L ≤ sumX L.tail + ls T := by
    have hLne : L ≠ [] := by
      rw [← List.length_pos_iff, hlen]; exact B.numLeaves_pos
    obtain ⟨i, L', e⟩ := List.exists_cons_of_ne_nil hLne
    have hi := ok i (by rw [← hL, e]; simp)
    have := (lg_le_self hi.1.2.1).trans hi.2
    rw [e, sumX_cons, List.tail_cons]; linarith
  have hV0 := VL_nonneg L
  have ht0 := tvf_nonneg L
  have h7 : (1 - (4 / 5 : ℝ) ^ B.height) * (19383767290 * tvf L + 1000 * VL L) ≤
      1 * (19383767290 * tvf L + 1000 * VL L) :=
    mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (4 / 5) ^ B.height by positivity])
      (by positivity)
  have h8 : (1 : ℝ) ≤ (5 / 4) ^ B.height := one_le_pow₀ (by norm_num)
  have h9 : (0 : ℝ) ≤ B.height := Nat.cast_nonneg _
  have h10 : 0 ≤ st L U := le_max_left _ _
  have h11 := Real.sqrt_nonneg (EL L)
  rw [← hnum]
  unfold VL at *
  unfold K
  unfold C1 C2 at *
  linarith

/-! ### The starting tree -/

/-- Give every node the label `1`. -/
def start (T : BinaryTree ℕ) : LT := T.map fun a => (a, 1)

lemma erase_start : ∀ T : BinaryTree ℕ, erase (start T) = T
  | nil => rfl
  | node a l r => by
      have hl := erase_start l
      have hr := erase_start r
      simp only [start, erase, BinaryTree.map] at *
      rw [hl, hr]

lemma start_node (a : ℕ) (l r : BinaryTree ℕ) :
    start (node a l r) = node (a, 1) (start l) (start r) := rfl

lemma start_valid : ∀ T, Valid (start T)
  | nil => trivial
  | node _ l r => ⟨le_rfl, le_max_left _ _, start_valid l, start_valid r⟩

lemma lab_start : ∀ T, lab (start T) = 1
  | nil => rfl
  | node _ _ _ => rfl

lemma om_start {s : ℝ} (hs : 1 ≤ s) (T : BinaryTree ℕ) : om s 1 (start T) ≤ s := by
  unfold om
  rw [lab_start, Real.sqrt_one]
  apply max_le (by linarith)
  have h1 : √(max (s - ls (start T)) 1) ≤ √s := by
    apply Real.sqrt_le_sqrt
    exact max_le (by linarith [ls_nonneg (start T)]) hs
  have h2 : √s ≤ s := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

lemma Psi_start {N : ℝ} : ∀ T : BinaryTree ℕ, ls (start T) ≤ N →
    Psi (start T) ≤ T.numNodes * (44027 * N)
  | nil, _ => by simp [start, BinaryTree.map, Psi]
  | node a l r, h => by
      rw [start_node] at h ⊢
      have hl := Psi_start l ((ls_left _ _ _).trans h)
      have hr := Psi_start r ((ls_right _ _ _).trans h)
      have h1 := ls_node_ge_one (a, 1) (start l) (start r)
      have o1 := om_start h1 l
      have o2 := om_start h1 r
      have h2 : √(nu (start l) (start r)) ≤ ls (node (a, 1) (start l) (start r)) := by
        have a1 := nu_ge_one (start l) (start r)
        have a2 := nu_le (a, 1) (start l) (start r)
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      rw [Psi_node, lg_one]
      simp only [numNodes]
      push_cast
      unfold C1 C2
      linarith

/-! ### All look-ups together -/

lemma sz_eq (T : LT) : sz T = (erase T).numNodes + 1 := by
  unfold sz
  rw [← numLeaves_erase, numLeaves_eq_numNodes_succ]; push_cast; ring

theorem all_lookups {n m : ℕ} {T : ℕ → BinaryTree ℕ} {x : ℕ → ℕ} (hn : 1 ≤ n)
    (h0 : (T 0).numNodes = n) (h : ∀ i < m, LookUp (x i) (T i) (T (i + 1))) :
    ∀ j ≤ m, ∃ U : LT, erase U = T j ∧ Valid U ∧ sz U = n + 1 ∧
      ∑ i ∈ range j, (cost (x i) (T i) : ℝ) / 2 + Psi U ≤
        n * (44027 * lg (n + 1)) + j * (K * lg (n + 1)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hs : sz (start (T 0)) = n + 1 := by rw [sz_eq, erase_start, h0]
    refine ⟨start (T 0), erase_start _, start_valid _, hs, ?_⟩
    have := Psi_start (T 0) (N := lg (n + 1)) (by unfold ls; rw [hs])
    rw [h0] at this
    simpa using this
  | succ j ih =>
    intro hj
    obtain ⟨U, e, v, s, b⟩ := ih (by omega)
    have hne : U ≠ nil := by
      rintro rfl
      rw [sz_nil] at s
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hl := h j (by omega)
    rw [← e] at hl
    obtain ⟨U', e', v', s', b'⟩ := one_lookup hne v hl
    refine ⟨U', e', v', s'.trans s, ?_⟩
    have : ls U = lg (n + 1) := by unfold ls; rw [s]
    rw [this, e] at b'
    rw [sum_range_succ]
    push_cast
    linarith

end

end PathBalance

open PathBalance in
theorem result : Claim := by
  refine ⟨8 * K, ?_⟩
  intro n m T x hn _ h0 h
  obtain ⟨U, _, v, _, b⟩ := all_lookups (by omega) h0 (fun i hi => (h i hi).2) m le_rfl
  have hU := Psi_nonneg v
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  -- `log₂ (n + 1) ≤ 4 log n`
  have hlg : lg (n + 1) ≤ 4 * Real.log n := by
    have h1 : Real.log (n + 1) ≤ 2 * Real.log n := by
      rw [← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith)
      rw [Real.rpow_two]; nlinarith
    unfold lg Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [← Finset.sum_div] at b
  have hK : (44027 : ℝ) ≤ K := by unfold K; norm_num
  have h2 : (n : ℝ) * (44027 * lg (n + 1)) + m * (K * lg (n + 1)) ≤
      (m + n) * (K * (4 * Real.log n)) := by
    have hlg0 : 0 ≤ lg (n + 1) := lg_nonneg (by linarith)
    have a1 : 44027 * lg (n + 1) ≤ K * (4 * Real.log n) :=
      mul_le_mul hK hlg hlg0 (by linarith)
    have a2 : K * lg (n + 1) ≤ K * (4 * Real.log n) :=
      mul_le_mul_of_nonneg_left hlg (by linarith)
    have a3 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ n by linarith)
    have a4 := mul_le_mul_of_nonneg_left a2 hm
    linarith
  linarith
