import conjectures.path_balanced_bst.Trees

/-! The potential after the path has been rebuilt into a complete tree. -/

namespace PathBalance

open BinaryTree

noncomputable section

/-! ### Complete trees -/

lemma fullLevels_le_height : ∀ B : BinaryTree ℕ, fullLevels B ≤ B.height
  | nil => le_rfl
  | node _ l r => by
      have := fullLevels_le_height l
      have := fullLevels_le_height r
      simp only [fullLevels, height]; omega

lemma Complete.node {a : ℕ} {l r : BinaryTree ℕ} (h : Complete (node a l r)) :
    Complete l ∧ Complete r ∧ l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 := by
  have := fullLevels_le_height l
  have := fullLevels_le_height r
  simp only [Complete, fullLevels, height] at h ⊢
  omega

lemma numLeaves_le_pow : ∀ B : BinaryTree ℕ, B.numLeaves ≤ 2 ^ B.height
  | nil => le_rfl
  | node _ l r => by
      have h1 := numLeaves_le_pow l
      have h2 := numLeaves_le_pow r
      have h3 : 2 ^ l.height ≤ 2 ^ (max l.height r.height) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h4 : 2 ^ r.height ≤ 2 ^ (max l.height r.height) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      simp only [numLeaves, height, pow_succ]; omega

/-! ### The label that a node of the new tree can get -/

lemma sz_le_rpow {T : LT} {c : ℝ} (h : ls T ≤ c) : sz T ≤ (2 : ℝ) ^ c := by
  have : (2 : ℝ) ^ ls T = sz T := Real.rpow_logb (by norm_num) (by norm_num) (sz_pos T)
  rw [← this]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma label_step {L : List Leaf} {i : Leaf} (hi : i ∈ L) (ok : ∀ j ∈ L, j.OK) (h : ℕ)
    (hlen : L.length ≤ 2 ^ h) :
    lg i.x + 4 - h ≤ lg (max 1 (EL L)) + 10 * √(VL L) := by
  have hx := (ok i hi).2.1
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  rcases le_or_gt (√i.x) (VL L) with hc | hc
  · have h1 := label_deficient hx hc
    have h2 := lg_nonneg (le_max_left 1 (EL L))
    linarith
  · refine label_main hx (VL_nonneg L) ?_
    set y := max 1 (√i.x - VL L) with hy
    have each : ∀ j ∈ L, 16 * y ^ 2 ≤ j.e := by
      intro j hj
      have hjx := (ok j hj).2.1
      have t1 : √i.x - √j.x ≤ tvy L :=
        (le_abs_self _).trans (TV_mem _ _ (List.mem_map_of_mem hi) _ (List.mem_map_of_mem hj))
      have d0 := DfL_nonneg L
      have t0 : 0 ≤ tvy L := TV_nonneg _
      have hy1 : y ≤ √j.x := by
        apply max_le
        · rw [Real.one_le_sqrt]; exact hjx
        · unfold VL; linarith
      have hy0 : 0 ≤ y := zero_le_one.trans (le_max_left _ _)
      have hy2 : y ^ 2 ≤ j.x := by
        have := pow_le_pow_left₀ hy0 hy1 2
        rwa [Real.sq_sqrt (by linarith)] at this
      by_contra hne
      push Not at hne
      have hd : j.df = √j.x := by unfold Leaf.df; rw [ite_eq_left (by linarith)]
      have hd2 : j.df ≤ DfL L := le_sum_of_mem _ _ (fun k _ => k.df_nonneg) j hj
      unfold VL at hc
      linarith
    have h1 : szL L ≤ (2 : ℝ) ^ h * (2 : ℝ) ^ (Fm L - 16 * y ^ 2) := by
      have := List.sum_le_length_nsmul (L.map fun i => sz i.D) ((2 : ℝ) ^ (Fm L - 16 * y ^ 2)) (by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
        apply sz_le_rpow
        have a1 := each j hj
        have a2 := le_Fm hj
        unfold Leaf.e at a1
        linarith)
      rw [List.length_map, nsmul_eq_mul] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact_mod_cast hlen
    have h2 : lg (szL L) ≤ h + (Fm L - 16 * y ^ 2) := by
      refine (lg_mono (by linarith [szL_ge_one (List.ne_nil_of_mem hi)]) h1).trans ?_
      rw [lg_mul (by positivity) (by positivity), lg_pow]
      have : lg ((2 : ℝ) ^ (Fm L - 16 * y ^ 2)) = Fm L - 16 * y ^ 2 :=
        Real.logb_rpow (by norm_num) (by norm_num)
      rw [this]
    unfold EL
    linarith

/-! ### One node of the new tree -/

/-- The term of the edge above a tree whose parent is not built yet. -/
def st (L : List Leaf) (T : LT) : ℝ := max 0 (√(max 1 (EL L)) - √(lab T))

lemma sqrt_le_add {a b c : ℝ} (h : a ≤ b + c) (hb : 0 ≤ b) (hc : 0 ≤ c) : √a ≤ √b + √c := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sqrt_nonneg b, Real.sqrt_nonneg c]

lemma edge_step {L : List Leaf} {T : LT} {l y J : ℝ} (hT : ls T = lg (szL L)) (hJ : 0 ≤ J)
    (hl : l ≤ Fm L + J) (hy : y ≤ max 1 (EL L + J)) :
    om l y T ≤ √J + st L T := by
  have h1 : √(max (l - ls T) y) ≤ √(max 1 (EL L)) + √J := by
    apply sqrt_le_add _ (by positivity) hJ
    have a1 := le_max_left 1 (EL L)
    have a2 := le_max_right 1 (EL L)
    refine max_le ?_ (hy.trans (max_le ?_ ?_))
    · rw [hT]; unfold EL at *; linarith
    · linarith
    · linarith
  have h2 : √(max 1 (EL L)) - √(lab T) ≤ st L T := le_max_right _ _
  have h3 : 0 ≤ st L T := le_max_left _ _
  exact max_le (by positivity) (by linarith)

lemma node_step {L₁ L₂ : List Leaf} {i : Leaf} {T₁ T₂ : LT} (a : ℕ) (hL₁ : L₁ ≠ [])
    (hi : i ∈ L₂) (good : Good (L₁ ++ L₂)) (ok : ∀ j ∈ L₁ ++ L₂, j.OK) (h : ℕ)
    (hlen : (L₁ ++ L₂).length ≤ 2 ^ h) (v₁ : Valid T₁) (v₂ : Valid T₂)
    (s₁ : sz T₁ = szL L₁) (s₂ : sz T₂ = szL L₂) :
    ∃ y : ℝ, Valid (node (a, y) T₁ T₂) ∧
      Psi (node (a, y) T₁ T₂) + C1 * √(EL (L₁ ++ L₂)) + C2 * st (L₁ ++ L₂) (node (a, y) T₁ T₂) ≤
        (Psi T₁ + C1 * √(EL L₁) + C2 * st L₁ T₁) + (Psi T₂ + C1 * √(EL L₂) + C2 * st L₂ T₂)
        + 44027 * √|Fm L₁ - Fm L₂| + 10 * √(VL (L₁ ++ L₂)) - lg i.x - 4 + h := by
  have hL₂ : L₂ ≠ [] := List.ne_nil_of_mem hi
  have hE : 0 ≤ EL (L₁ ++ L₂) := by
    have := good _ (List.Sublist.refl _) (by simp [hL₁])
    unfold EL; linarith
  have hls₁ : ls T₁ = lg (szL L₁) := by unfold ls; rw [s₁]
  have hls₂ : ls T₂ = lg (szL L₂) := by unfold ls; rw [s₂]
  have p₁ := szL_ge_one hL₁
  have p₂ := szL_ge_one hL₂
  have hF : Fm (L₁ ++ L₂) = max (Fm L₁) (Fm L₂) := Fm_append _ _
  have hs : lg (sz T₁ + sz T₂) = lg (szL (L₁ ++ L₂)) := by rw [szL_append, s₁, s₂]
  have hl₁ : lg (szL L₁) ≤ lg (szL (L₁ ++ L₂)) := by
    rw [szL_append]; exact lg_mono (by linarith) (by linarith)
  have hl₂ : lg (szL L₂) ≤ lg (szL (L₁ ++ L₂)) := by
    rw [szL_append]; exact lg_mono (by linarith) (by linarith)
  have hn := nu_ge_one T₁ T₂
  have hnu : nu T₁ T₂ = lg (szL (L₁ ++ L₂)) - min (lg (szL L₁)) (lg (szL L₂)) := by
    unfold nu; rw [hs, hls₁, hls₂]
  have hM := match_ineq (F1 := Fm L₁) (F2 := Fm L₂) hl₁ hl₂
  rw [← hF, ← hnu] at hM
  have hlab := label_step (List.mem_append_right L₁ hi) ok h hlen
  set E := EL (L₁ ++ L₂) with hEdef
  set J := |Fm L₁ - Fm L₂| with hJ
  have hJ0 : 0 ≤ J := abs_nonneg _
  have hF₁ : Fm (L₁ ++ L₂) ≤ Fm L₁ + J := by
    rw [hF]; exact max_le (by linarith) (by linarith [neg_abs_le (Fm L₁ - Fm L₂)])
  have hF₂ : Fm (L₁ ++ L₂) ≤ Fm L₂ + J := by
    rw [hF]; exact max_le (by linarith [le_abs_self (Fm L₁ - Fm L₂)]) (by linarith)
  have hE' : E = Fm (L₁ ++ L₂) - lg (szL (L₁ ++ L₂)) := rfl
  have e₁ : EL L₁ = Fm L₁ - lg (szL L₁) := rfl
  have e₂ : EL L₂ = Fm L₂ - lg (szL L₂) := rfl
  rw [← hE', ← e₁, ← e₂] at hM
  obtain ⟨g₁, g₂⟩ := newLab_loss (n := nu T₁ T₂)
    (d := √(EL L₁) + √(EL L₂) + √J - √E - √(nu T₁ T₂)) hE
    (by linarith) (by linarith)
  have hy1 := newLab_ge_one E (nu T₁ T₂)
  have hy2 := newLab_le E (nu T₁ T₂)
  have hy3 := newLab_le' E (nu T₁ T₂)
  set y := newLab E (nu T₁ T₂) with hy
  refine ⟨y, ⟨hy1, hy2, v₁, v₂⟩, ?_⟩
  have hd0 : 0 ≤ √(EL L₁) + √(EL L₂) + √J - √E - √(nu T₁ T₂) := by
    have := Real.sqrt_le_sqrt (show nu T₁ T₂ ≤ nu T₁ T₂ + E by linarith)
    linarith
  have o₁ : om (ls (node (a, y) T₁ T₂)) y T₁ ≤ √J + st L₁ T₁ := by
    apply edge_step hls₁ hJ0
    · unfold ls; rw [sz_node, hs]; linarith
    · exact hy3.trans (max_le_max le_rfl (by linarith))
  have o₂ : om (ls (node (a, y) T₁ T₂)) y T₂ ≤ √J + st L₂ T₂ := by
    apply edge_step hls₂ hJ0
    · unfold ls; rw [sz_node, hs]; linarith
    · exact hy3.trans (max_le_max le_rfl (by linarith))
  have o₃ : st (L₁ ++ L₂) (node (a, y) T₁ T₂) ≤
      9 * (√(EL L₁) + √(EL L₂) + √J - √E - √(nu T₁ T₂)) :=
    max_le (by linarith) g₂
  rw [Psi_node]
  unfold C1 C2
  linarith

/-! ### The arithmetic of one level -/

lemma arith_step {h₁ h₂ : ℕ} {q t t₁ t₂ V V₁ V₂ : ℝ} (a : h₁ ≤ h₂ + 1) (b : h₂ ≤ h₁ + 1)
    (hq : 0 ≤ q) (hqt : q ≤ t) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ ≤ t)
    (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂) (hV : V₁ + V₂ ≤ V) :
    44027 * √q + 10 * √V + (-3 + 2 * ((max h₁ h₂ + 1 : ℕ) : ℝ) - h₁ - h₂)
      + 1 / 2 * ((5 / 4 : ℝ) ^ (max h₁ h₂ + 1) - (5 / 4) ^ h₁ - (5 / 4) ^ h₂)
      + (1 - (4 / 5 : ℝ) ^ h₁) * (19383767290 * t₁ + 1000 * V₁)
      + (1 - (4 / 5 : ℝ) ^ h₂) * (19383767290 * t₂ + 1000 * V₂)
      ≤ (1 - (4 / 5 : ℝ) ^ (max h₁ h₂ + 1)) * (19383767290 * t + 1000 * V) := by
  have hcast : 2 * ((max h₁ h₂ + 1 : ℕ) : ℝ) ≤ 3 + h₁ + h₂ := by
    have : 2 * (max h₁ h₂ + 1) ≤ 3 + h₁ + h₂ := by omega
    exact_mod_cast this
  set m := max h₁ h₂ with hm
  set P := (5 / 4 : ℝ) ^ m with hP
  set Q := (4 / 5 : ℝ) ^ m with hQ
  have hPQ : P * Q = 1 := by rw [hP, hQ, ← mul_pow]; norm_num
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hQ0 : 0 < Q := by positivity
  have hQ1 : Q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have q₁ : Q ≤ (4 / 5 : ℝ) ^ h₁ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
  have q₂ : Q ≤ (4 / 5 : ℝ) ^ h₂ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
  have hp : P + 4 / 5 * P ≤ (5 / 4 : ℝ) ^ h₁ + (5 / 4) ^ h₂ := by
    have k₁ : P ≤ (5 / 4 : ℝ) ^ (h₁ + 1) :=
      pow_le_pow_right₀ (by norm_num) (max_le (by omega) b)
    have k₂ : P ≤ (5 / 4 : ℝ) ^ (h₂ + 1) :=
      pow_le_pow_right₀ (by norm_num) (max_le a (by omega))
    rw [pow_succ] at k₁ k₂
    rcases max_choice h₁ h₂ with e | e
    · have : P = (5 / 4 : ℝ) ^ h₁ := by rw [hP, hm, e]
      linarith
    · have : P = (5 / 4 : ℝ) ^ h₂ := by rw [hP, hm, e]
      linarith
  rw [pow_succ, pow_succ]
  change _ + 1 / 2 * (P * (5 / 4) - _ - _) + _ + _ ≤ (1 - Q * (4 / 5)) * _
  have hV0 : 0 ≤ V := by linarith
  have ht0 : 0 ≤ t := by linarith
  have inv : ∀ c : ℝ, c / (P / 8) = 8 * c * Q := by
    intro c
    rw [div_eq_iff (by positivity)]
    linear_combination (-c) * hPQ
  have r₁ : 44027 * √q ≤ P / 8 + 8 * (44027 ^ 2 / 4 * q) * Q := by
    have := sqrt_split (a := 44027) hq (show 0 < P / 8 by positivity)
    rwa [inv] at this
  have r₂ : 10 * √V ≤ P / 8 + 8 * (10 ^ 2 / 4 * V) * Q := by
    have := sqrt_split (a := 10) hV0 (show 0 < P / 8 by positivity)
    rwa [inv] at this
  have w₁ : (1 - (4 / 5 : ℝ) ^ h₁) * (19383767290 * t₁ + 1000 * V₁) ≤
      (1 - Q) * (19383767290 * t₁ + 1000 * V₁) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w₂ : (1 - (4 / 5 : ℝ) ^ h₂) * (19383767290 * t₂ + 1000 * V₂) ≤
      (1 - Q) * (19383767290 * t₂ + 1000 * V₂) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w₃ : (1 - Q) * (19383767290 * (t₁ + t₂) + 1000 * (V₁ + V₂)) ≤
      (1 - Q) * (19383767290 * t + 1000 * V) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w₄ : q * Q ≤ t * Q := mul_le_mul_of_nonneg_right hqt hQ0.le
  have w₅ : 0 ≤ t * Q := by positivity
  linarith

/-! ### The whole new tree -/

/-- The share of a leaf in the potential of the old tree. -/
def Leaf.A (i : Leaf) : ℝ := Psi i.D + C1 * √i.e + C2 * om i.f i.x i.D

def sumA (L : List Leaf) : ℝ := (L.map Leaf.A).sum
def sumX (L : List Leaf) : ℝ := (L.map fun i => lg i.x).sum

theorem after : ∀ (B : BinaryTree ℕ), Complete B → ∀ L : List Leaf, L.length = B.numLeaves →
    Good L → (∀ i ∈ L, i.OK) →
    ∃ T : LT, erase T = graft B (L.map fun i => erase i.D) ∧ Valid T ∧ sz T = szL L ∧
      Psi T + C1 * √(EL L) + C2 * st L T ≤
        sumA L - sumX L.tail - (B.numNodes + B.height)
        + 1 / 2 * (B.numNodes - ((5 / 4 : ℝ) ^ B.height - 1))
        + (1 - (4 / 5 : ℝ) ^ B.height) * (19383767290 * tvf L + 1000 * VL L)
  | nil, _, L, hlen, _, ok => by
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hlen
      have hi := ok i (by simp)
      have hf := hi.f_nonneg
      have hsz : szL [i] = sz i.D := by simp [szL]
      have hE : EL [i] = i.e := by
        unfold EL Leaf.e; rw [hsz]; simp [Fm, max_eq_left hf, ls]
      refine ⟨i.D, by simp [graft], hi.1, hsz.symm, ?_⟩
      have h1 : st [i] i.D ≤ om i.f i.x i.D := by
        unfold st om
        rw [hE]
        apply max_le_max le_rfl
        apply sub_le_sub_right
        apply Real.sqrt_le_sqrt
        exact max_le (hi.2.1.trans (le_max_right _ _)) (le_max_left _ _)
      have h2 : sumA [i] = Psi i.D + C1 * √i.e + C2 * om i.f i.x i.D := by simp [sumA, Leaf.A]
      have h3 : sumX ([i] : List Leaf).tail = 0 := by simp [sumX]
      rw [h2, h3, hE]
      simp only [numNodes, height, pow_zero, Nat.cast_zero]
      unfold C2
      linarith
  | node a B₁ B₂, hB, L, hlen, good, ok => by
      obtain ⟨c₁, c₂, b₁, b₂⟩ := hB.node
      have hpow := numLeaves_le_pow (node a B₁ B₂)
      rw [← hlen] at hpow
      simp only [numLeaves] at hlen
      obtain ⟨L₁, L₂, rfl, l₁⟩ : ∃ L₁ L₂, L = L₁ ++ L₂ ∧ L₁.length = B₁.numLeaves :=
        ⟨L.take B₁.numLeaves, L.drop B₁.numLeaves, (List.take_append_drop _ _).symm, by
          rw [List.length_take]; omega⟩
      have l₂ : L₂.length = B₂.numLeaves := by rw [List.length_append] at hlen; omega
      have ne₁ : L₁ ≠ [] := by
        have := B₁.numLeaves_pos
        rw [← List.length_pos_iff]; omega
      obtain ⟨T₁, g₁, v₁, s₁, i₁⟩ := after B₁ c₁ L₁ l₁ (good.sub (List.sublist_append_left _ _))
        (fun i hi => ok i (List.mem_append_left _ hi))
      obtain ⟨T₂, g₂, v₂, s₂, i₂⟩ := after B₂ c₂ L₂ l₂ (good.sub (List.sublist_append_right _ _))
        (fun i hi => ok i (List.mem_append_right _ hi))
      obtain ⟨i, L₃, rfl⟩ : ∃ i L₃, L₂ = i :: L₃ := by
        cases L₂ with
        | nil => have := B₂.numLeaves_pos; simp at l₂; omega
        | cons i L₃ => exact ⟨i, L₃, rfl⟩
      obtain ⟨y, vy, hy⟩ := node_step a ne₁ (List.mem_cons_self (a := i) (l := L₃)) good ok
        (node a B₁ B₂).height hpow v₁ v₂ s₁ s₂
      refine ⟨node (a, y) T₁ T₂, ?_, vy, ?_, ?_⟩
      · rw [erase_node, g₁, g₂, List.map_append, graft]
        congr 2
        · rw [← l₁, ← List.length_map (f := fun i => erase i.D), List.take_left]
        · rw [← l₁, ← List.length_map (f := fun i => erase i.D), List.drop_left]
      · rw [sz_node, szL_append, s₁, s₂]
      · have hfn : ∀ j ∈ L₁ ++ i :: L₃, 0 ≤ j.f := fun j hj => (ok j hj).f_nonneg
        obtain ⟨j₁, m₁, f₁⟩ := Fm_mem ne₁ (fun j hj => hfn j (List.mem_append_left _ hj))
        obtain ⟨j₂, m₂, f₂⟩ := Fm_mem (L := i :: L₃) (by simp)
          (fun j hj => hfn j (List.mem_append_right _ hj))
        have hJ : |Fm L₁ - Fm (i :: L₃)| ≤ tvf (L₁ ++ i :: L₃) := by
          rw [f₁, f₂]
          exact TV_mem _ _ (List.mem_map_of_mem (List.mem_append_left _ m₁)) _
            (List.mem_map_of_mem (List.mem_append_right _ m₂))
        have key := arith_step b₁ b₂ (abs_nonneg (Fm L₁ - Fm (i :: L₃))) hJ
          (tvf_nonneg L₁) (tvf_nonneg (i :: L₃)) (tvf_append _ _)
          (VL_nonneg L₁) (VL_nonneg (i :: L₃)) (VL_append _ _)
        have a₁ : sumA (L₁ ++ i :: L₃) = sumA L₁ + sumA (i :: L₃) := by simp [sumA]
        have a₂ : sumX (L₁ ++ i :: L₃).tail = sumX L₁.tail + lg i.x + sumX (i :: L₃).tail := by
          obtain ⟨j, L₄, rfl⟩ : ∃ j L₄, L₁ = j :: L₄ := List.exists_cons_of_ne_nil ne₁
          simp [sumX]; ring
        rw [a₁, a₂]
        simp only [numNodes, height] at hy ⊢
        push_cast at hy key ⊢
        linarith

end

end PathBalance
