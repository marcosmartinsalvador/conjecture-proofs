import conjectures.path_balanced_bst.Statement
import conjectures.path_balanced_bst.Reals
import conjectures.path_balanced_bst.Lists

/-! Trees whose nodes carry a real label, the potential, and the subtrees off a search path. -/

namespace PathBalance

open BinaryTree

noncomputable section

/-! ### Sizes -/

/-- `s - min a b ≥ 1`: the lighter child has at most half of the leaves. -/
lemma light_child {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 ≤ lg (p + q) - min (lg p) (lg q) := by
  have key : ∀ {p q : ℝ}, 0 < p → p ≤ q → 1 + lg p ≤ lg (p + q) := by
    intro p q hp h
    rw [← lg_two, ← lg_mul (by norm_num) hp]
    exact lg_mono (by linarith) (by linarith)
  rcases le_total p q with h | h
  · linarith [key hp h, min_le_left (lg p) (lg q)]
  · have := key hq h
    rw [add_comm q p] at this
    linarith [min_le_right (lg p) (lg q)]

/-- The heavier child has at least half of the leaves. -/
lemma heavy_child {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    lg (p + q) - max (lg p) (lg q) ≤ 1 := by
  have key : ∀ {p q : ℝ}, 0 < p → p ≤ q → lg (p + q) ≤ 1 + lg q := by
    intro p q hp h
    rw [← lg_two, ← lg_mul (by norm_num) (by linarith)]
    exact lg_mono (by linarith) (by linarith)
  rcases le_total p q with h | h
  · linarith [key hp h, le_max_right (lg p) (lg q)]
  · have := key hq h
    rw [add_comm q p] at this
    linarith [le_max_left (lg p) (lg q)]

/-- If the other child `q` is not too light, the child `p` is a definite step smaller. -/
lemma step_down {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : lg (p + q) - lg q ≤ 16) :
    1 ≤ 2 ^ 16 * (lg (p + q) - lg p) := by
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hs : 0 < p + q := by linarith
  have h1 : p + q ≤ 2 ^ 16 * q := by
    by_contra hc
    push Not at hc
    have : Real.log (2 ^ 16 * q) < Real.log (p + q) := Real.log_lt_log (by positivity) hc
    rw [Real.log_mul (by positivity) hq.ne', Real.log_pow] at this
    unfold lg Real.logb at h
    rw [← sub_div, div_le_iff₀ (by linarith)] at h
    push_cast at this
    linarith
  have h4 : Real.log (p / (p + q)) ≤ p / (p + q) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hp.ne' hs.ne'] at h4
  have h5 : p / (p + q) - 1 = - (q / (p + q)) := by field_simp; ring
  have h6 : 1 / 2 ^ 16 ≤ q / (p + q) := by
    rw [div_le_div_iff₀ (by positivity) hs]; linarith
  have h7 : 1 / 2 ^ 16 ≤ Real.log (p + q) - Real.log p := by linarith
  have h8 : Real.log (p + q) - Real.log p ≤ lg (p + q) - lg p := by
    unfold lg Real.logb
    rw [← sub_div, le_div_iff₀ (by linarith)]
    nlinarith
  have : (1 : ℝ) / 2 ^ 16 ≤ lg (p + q) - lg p := by linarith
  rw [div_le_iff₀ (by positivity)] at this
  linarith

/-! ### Labelled trees -/

/-- Trees whose nodes carry a key and a real label. -/
abbrev LT := BinaryTree (ℕ × ℝ)

/-- Forget the labels. -/
def erase (T : LT) : BinaryTree ℕ := T.map Prod.fst

@[simp] lemma erase_nil : erase nil = nil := rfl
@[simp] lemma erase_node (v : ℕ × ℝ) (l r : LT) :
    erase (node v l r) = node v.1 (erase l) (erase r) := rfl

@[simp] lemma numLeaves_erase (T : LT) : (erase T).numLeaves = T.numLeaves := by
  induction T with
  | nil => rfl
  | node v l r hl hr => simp [hl, hr]

/-- Number of leaves, as a real number. -/
def sz (T : LT) : ℝ := T.numLeaves

@[simp] lemma sz_nil : sz nil = 1 := by simp [sz]
@[simp] lemma sz_node (v : ℕ × ℝ) (l r : LT) : sz (node v l r) = sz l + sz r := by simp [sz]

lemma sz_ge_one (T : LT) : 1 ≤ sz T := by
  unfold sz
  exact_mod_cast T.numLeaves_pos

lemma sz_pos (T : LT) : 0 < sz T := by linarith [sz_ge_one T]

/-- Logarithm of the number of leaves. -/
def ls (T : LT) : ℝ := lg (sz T)

@[simp] lemma ls_nil : ls nil = 0 := by simp [ls, lg_one]
lemma ls_nonneg (T : LT) : 0 ≤ ls T := lg_nonneg (sz_ge_one T)

lemma ls_left (v : ℕ × ℝ) (l r : LT) : ls l ≤ ls (node v l r) := by
  unfold ls; rw [sz_node]; exact lg_mono (sz_pos l) (by linarith [sz_pos r])

lemma ls_right (v : ℕ × ℝ) (l r : LT) : ls r ≤ ls (node v l r) := by
  unfold ls; rw [sz_node]; exact lg_mono (sz_pos r) (by linarith [sz_pos l])

/-- The label at the root, `1` for the empty tree. -/
def lab : LT → ℝ
  | nil => 1
  | node v _ _ => v.2

@[simp] lemma lab_nil : lab nil = 1 := rfl
@[simp] lemma lab_node (v : ℕ × ℝ) (l r : LT) : lab (node v l r) = v.2 := rfl

/-- How much smaller the lighter child is, on the logarithmic scale. -/
def nu (l r : LT) : ℝ := lg (sz l + sz r) - min (ls l) (ls r)

lemma nu_ge_one (l r : LT) : 1 ≤ nu l r := light_child (sz_pos l) (sz_pos r)

lemma nu_eq (v : ℕ × ℝ) (l r : LT) : nu l r = ls (node v l r) - min (ls l) (ls r) := by
  simp [nu, ls]

lemma nu_le (v : ℕ × ℝ) (l r : LT) : nu l r ≤ ls (node v l r) := by
  rw [nu_eq v]
  linarith [le_min (ls_nonneg l) (ls_nonneg r)]

lemma ls_node_ge_one (v : ℕ × ℝ) (l r : LT) : 1 ≤ ls (node v l r) :=
  (nu_ge_one l r).trans (nu_le v l r)

/-- The labels are at least `1` and not too large. -/
def Valid : LT → Prop
  | nil => True
  | node v l r => 1 ≤ v.2 ∧ v.2 ≤ max 1 (nu l r / 16) ∧ Valid l ∧ Valid r

lemma Valid.lab_ge_one : ∀ {T : LT}, Valid T → 1 ≤ lab T
  | nil, _ => le_rfl
  | node _ _ _, h => h.1

lemma Valid.lab_le_nu {v : ℕ × ℝ} {l r : LT} (h : Valid (node v l r)) : v.2 ≤ nu l r := by
  have := nu_ge_one l r
  exact h.2.1.trans (max_le this (by linarith))

/-- The term of the edge from a node with `f = ls` and label `ζ` down to `T`. -/
def om (f ζ : ℝ) (T : LT) : ℝ := max 0 (√(max (f - ls T) ζ) - √(lab T))

lemma om_nonneg (f ζ : ℝ) (T : LT) : 0 ≤ om f ζ T := le_max_left _ _

lemma om_ge (f ζ : ℝ) (T : LT) : √ζ - √(lab T) ≤ om f ζ T :=
  le_trans (by linarith [Real.sqrt_le_sqrt (le_max_right (f - ls T) ζ)]) (le_max_right _ _)

/-- Weights of the potential. -/
def C1 : ℝ := 36027
def C2 : ℝ := 4000

/-- The potential. -/
def Psi : LT → ℝ
  | nil => 0
  | node v l r => Psi l + Psi r + C1 * √(nu l r)
      + C2 * (om (ls (node v l r)) v.2 l + om (ls (node v l r)) v.2 r) - lg v.2

lemma Psi_node (a : ℕ) (y : ℝ) (l r : LT) :
    Psi (node (a, y) l r) = Psi l + Psi r + C1 * √(nu l r)
      + C2 * (om (ls (node (a, y) l r)) y l + om (ls (node (a, y) l r)) y r) - lg y := rfl

lemma Psi_nonneg : ∀ {T : LT}, Valid T → 0 ≤ Psi T
  | nil, _ => le_rfl
  | node v l r, h => by
      have hl := Psi_nonneg h.2.2.1
      have hr := Psi_nonneg h.2.2.2
      have o1 := om_nonneg (ls (node v l r)) v.2 l
      have o2 := om_nonneg (ls (node v l r)) v.2 r
      have h1 := lg_le_sqrt h.1
      have h2 := Real.sqrt_le_sqrt h.lab_le_nu
      have h3 := Real.sqrt_nonneg (nu l r)
      unfold Psi C1 C2
      linarith

/-! ### The subtrees off a search path -/

/-- A subtree off the path, with `ls` and the label of its parent. -/
structure Leaf where
  D : LT
  f : ℝ
  x : ℝ

/-- The subtrees off the search path of `x`, from left to right. The tree is a child of a node with
`ls = f` and label `ζ`. -/
def dec (x : ℕ) : ℝ → ℝ → LT → List Leaf
  | f, ζ, nil => [⟨nil, f, ζ⟩]
  | _, _, node v l r =>
      if x < v.1 then dec x (ls (node v l r)) v.2 l ++ [⟨r, ls (node v l r), v.2⟩]
      else if v.1 < x then ⟨l, ls (node v l r), v.2⟩ :: dec x (ls (node v l r)) v.2 r
      else [⟨l, ls (node v l r), v.2⟩, ⟨r, ls (node v l r), v.2⟩]

lemma dec_erase (x : ℕ) (T : LT) : ∀ f ζ,
    (dec x f ζ T).map (fun i => erase i.D) = (search x (erase T)).2 := by
  induction T with
  | nil => intro f ζ; simp [dec, search]
  | node v l r hl hr =>
    intro f ζ
    simp only [dec, search, erase_node]
    split_ifs <;> simp [hl, hr]

lemma dec_length (x : ℕ) (T : LT) : ∀ f ζ,
    (dec x f ζ T).length = cost x (erase T) + 1 := by
  induction T with
  | nil => intro f ζ; simp [dec, search, cost]
  | node v l r hl hr =>
    intro f ζ
    simp only [cost] at hl hr
    simp only [dec, search, erase_node, cost]
    split_ifs <;> simp [hl, hr]

/-- Total number of leaves. -/
def szL (L : List Leaf) : ℝ := (L.map fun i => sz i.D).sum

/-- The largest `f` in the list. -/
def Fm : List Leaf → ℝ
  | [] => 0
  | i :: L => max i.f (Fm L)

/-- The excess of a leaf, and of a list. -/
def Leaf.e (i : Leaf) : ℝ := i.f - ls i.D
def EL (L : List Leaf) : ℝ := Fm L - lg (szL L)

def tvf (L : List Leaf) : ℝ := TV (L.map Leaf.f)
def tvy (L : List Leaf) : ℝ := TV (L.map fun i => √i.x)

/-- The cost of a deficient leaf. -/
def Leaf.df (i : Leaf) : ℝ := if i.e < 16 * i.x then √i.x else 0
def DfL (L : List Leaf) : ℝ := (L.map Leaf.df).sum
def VL (L : List Leaf) : ℝ := tvy L + DfL L

lemma Leaf.df_nonneg (i : Leaf) : 0 ≤ i.df := by
  unfold Leaf.df; split_ifs <;> positivity

lemma DfL_nonneg (L : List Leaf) : 0 ≤ DfL L := sum_nonneg_of _ _ fun i _ => i.df_nonneg

lemma VL_nonneg (L : List Leaf) : 0 ≤ VL L := add_nonneg (TV_nonneg _) (DfL_nonneg L)

lemma tvf_nonneg (L : List Leaf) : 0 ≤ tvf L := TV_nonneg _

lemma szL_append (L₁ L₂ : List Leaf) : szL (L₁ ++ L₂) = szL L₁ + szL L₂ := by simp [szL]

lemma szL_ge_one : ∀ {L : List Leaf}, L ≠ [] → 1 ≤ szL L
  | [], h => (h rfl).elim
  | i :: L, _ => by
      have h1 : 0 ≤ szL L := sum_nonneg_of _ _ fun i _ => (sz_pos i.D).le
      have h2 : szL (i :: L) = sz i.D + szL L := by simp [szL]
      linarith [sz_ge_one i.D]

lemma Fm_nonneg : ∀ L, 0 ≤ Fm L
  | [] => le_rfl
  | _ :: L => (Fm_nonneg L).trans (le_max_right _ _)

lemma Fm_append : ∀ L₁ L₂, Fm (L₁ ++ L₂) = max (Fm L₁) (Fm L₂)
  | [], L₂ => by simp [Fm, Fm_nonneg]
  | i :: L₁, L₂ => by simp [Fm, Fm_append L₁ L₂, max_assoc]

lemma le_Fm : ∀ {L : List Leaf} {i}, i ∈ L → i.f ≤ Fm L
  | [], _, h => by simp at h
  | j :: L, i, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact (le_Fm h).trans (le_max_right _ _)

lemma Fm_mem : ∀ {L : List Leaf}, L ≠ [] → (∀ i ∈ L, 0 ≤ i.f) → ∃ i ∈ L, Fm L = i.f
  | [], h, _ => (h rfl).elim
  | [i], _, h => ⟨i, by simp, by simpa [Fm] using h i (by simp)⟩
  | i :: j :: L, _, h => by
      obtain ⟨m, hm, e⟩ := Fm_mem (L := j :: L) (by simp)
        (fun k hk => h k (List.mem_cons_of_mem _ hk))
      rcases le_total i.f (Fm (j :: L)) with hc | hc
      · exact ⟨m, List.mem_cons_of_mem _ hm, by rw [Fm, max_eq_right hc, e]⟩
      · exact ⟨i, by simp, by rw [Fm, max_eq_left hc]⟩

lemma tvf_append (L₁ L₂ : List Leaf) : tvf L₁ + tvf L₂ ≤ tvf (L₁ ++ L₂) := by
  unfold tvf; rw [List.map_append]; exact TV_append _ _

lemma VL_append (L₁ L₂ : List Leaf) : VL L₁ + VL L₂ ≤ VL (L₁ ++ L₂) := by
  have h1 : tvy L₁ + tvy L₂ ≤ tvy (L₁ ++ L₂) := by
    unfold tvy; rw [List.map_append]; exact TV_append _ _
  have h2 : DfL (L₁ ++ L₂) = DfL L₁ + DfL L₂ := by simp [DfL]
  unfold VL; linarith

/-- Every part of the list fits below its highest parent. -/
def Good (L : List Leaf) : Prop := ∀ L', L'.Sublist L → L' ≠ [] → lg (szL L') ≤ Fm L'

lemma Good.sub {L L' : List Leaf} (h : Good L) (hs : L'.Sublist L) : Good L' :=
  fun L'' h1 h2 => h L'' (h1.trans hs) h2

/-- What is needed of each leaf. -/
def Leaf.OK (i : Leaf) : Prop := Valid i.D ∧ 1 ≤ i.x ∧ 0 ≤ i.e

lemma Leaf.OK.f_nonneg {i : Leaf} (h : i.OK) : 0 ≤ i.f := by
  have h1 := h.2.2
  have := ls_nonneg i.D
  unfold Leaf.e at h1; linarith

end

end PathBalance
