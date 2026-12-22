import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Total variation of a list of real numbers. -/

namespace PathBalance

/-- Sum of the absolute differences of neighbours. -/
def TV : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => |a - b| + TV (b :: l)

@[simp] lemma TV_nil : TV [] = 0 := rfl
@[simp] lemma TV_one (a : ℝ) : TV [a] = 0 := rfl
@[simp] lemma TV_cons (a b : ℝ) (l : List ℝ) : TV (a :: b :: l) = |a - b| + TV (b :: l) := rfl

lemma TV_nonneg : ∀ l, 0 ≤ TV l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
      have := TV_nonneg (b :: l)
      have := abs_nonneg (a - b)
      simp only [TV_cons]; linarith

lemma TV_le_cons (a : ℝ) : ∀ l, TV l ≤ TV (a :: l)
  | [] => le_rfl
  | b :: l => by
      have := abs_nonneg (a - b)
      simp only [TV_cons]; linarith

lemma TV_append (l₂ : List ℝ) : ∀ l₁, TV l₁ + TV l₂ ≤ TV (l₁ ++ l₂)
  | [] => by simp
  | [a] => by simpa using TV_le_cons a l₂
  | a :: b :: l => by
      have := TV_append l₂ (b :: l)
      simp only [List.cons_append, TV_cons] at this ⊢; linarith

lemma TV_head (a : ℝ) : ∀ l, ∀ b ∈ l, |a - b| ≤ TV (a :: l)
  | [], b, h => by simp at h
  | c :: l, b, h => by
      have h0 := abs_nonneg (a - c)
      simp only [TV_cons]
      rcases List.mem_cons.1 h with rfl | h
      · linarith [TV_nonneg (b :: l)]
      · have := TV_head c l b h
        have := abs_sub_le a c b
        linarith

lemma TV_mem : ∀ l : List ℝ, ∀ a ∈ l, ∀ b ∈ l, |a - b| ≤ TV l
  | [], _, h, _, _ => by simp at h
  | c :: l, a, ha, b, hb => by
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · simpa using TV_nonneg _
      · exact TV_head _ l b hb'
      · rw [abs_sub_comm]; exact TV_head _ l a ha'
      · exact (TV_mem l a ha' b hb').trans (TV_le_cons c l)

lemma TV_swap (a b : ℝ) : ∀ l, TV (a :: l) ≤ |a - b| + TV (b :: l)
  | [] => by simp
  | c :: l => by
      have := abs_sub_le a b c
      simp only [TV_cons]; linarith

lemma TV_snoc (s f : ℝ) : ∀ l, TV (l ++ [s, f]) = TV (l ++ [s]) + |s - f|
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
      have := TV_snoc s f (b :: l)
      simp only [List.cons_append, TV_cons] at this ⊢; linarith

/-- Going round through one more value costs twice the step to it. -/
lemma TV_round_right (η s : ℝ) (l : List ℝ) :
    TV (η :: (l ++ [s]) ++ [η]) ≤ 2 * |η - s| + TV (s :: l ++ [s]) := by
  have h1 := TV_snoc s η (η :: l)
  have h2 := TV_swap η s (l ++ [s])
  have h3 := abs_sub_comm s η
  simp only [List.cons_append, List.append_assoc, List.nil_append] at *
  linarith

lemma TV_round_left (η s : ℝ) (l : List ℝ) :
    TV (η :: (s :: l) ++ [η]) ≤ 2 * |η - s| + TV (s :: l ++ [s]) := by
  have h1 : TV (s :: l ++ [η]) ≤ TV (s :: l ++ [s]) + |s - η| := by
    have a1 := TV_snoc s η (s :: l)
    have a2 : ∀ m, TV (m ++ [η]) ≤ TV (m ++ [s, η]) := by
      intro m
      induction m with
      | nil => simp
      | cons a m ih =>
        cases m with
        | nil =>
          have := abs_sub_le a s η
          simpa using this
        | cons b m => simp only [List.cons_append, TV_cons] at ih ⊢; linarith
    linarith [a2 (s :: l)]
  have h3 := abs_sub_comm s η
  simp only [List.cons_append, TV_cons] at *
  linarith

lemma sum_nonneg_of {α : Type*} (g : α → ℝ) (l : List α) (h : ∀ a ∈ l, 0 ≤ g a) :
    0 ≤ (l.map g).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact h a ha

lemma le_sum_of_mem {α : Type*} (g : α → ℝ) : ∀ (l : List α), (∀ a ∈ l, 0 ≤ g a) →
    ∀ a ∈ l, g a ≤ (l.map g).sum
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
      have h1 := sum_nonneg_of g l (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 ha with rfl | ha
      · linarith
      · have := le_sum_of_mem g l (fun c hc => h c (List.mem_cons_of_mem _ hc)) a ha
        linarith [h b List.mem_cons_self]

end PathBalance
