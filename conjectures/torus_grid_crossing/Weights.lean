import conjectures.torus_grid_crossing.Count
import Mathlib.Tactic.Linarith

/-!
# The bound on the weights

Averaged over the four reflections, every pair of edges is used at most `m (n - 2)` times
(here: `4 m (n - 2)` for the sum over the reflections; `2 m (n - 2)` for ordered pairs of edges
of the same colour).
-/

namespace TorusGridCrossing

section ops

variable {N : ℕ} [NeZero N]

lemma U_zero : U (0 : ZMod N) = 0 := by simp [U]
lemma V_zero : V (0 : ZMod N) = 0 := by simp [V]

lemma U_neg (d : ZMod N) : U (-d) = V d := by
  by_cases h : d = 0
  · simp [h, U, V]
  · have hd := ZMod.val_lt d
    have h' : d.val ≠ 0 := by simpa using h
    have : NeZero d := ⟨h⟩
    have e : (-d).val = N - d.val := ZMod.val_neg_of_ne_zero d
    unfold U V
    rw [e]
    split_ifs <;> omega

lemma V_neg (d : ZMod N) : V (-d) = U d := by rw [← U_neg, neg_neg]

lemma U_add_V {d : ZMod N} (h : d ≠ 0) : U d + V d = N - 2 := by
  have h' : d.val ≠ 0 := by simpa using h
  simp only [U, V, h', ite_false]; ring

lemma U_nonneg (d : ZMod N) : 0 ≤ U d := by
  have := ZMod.val_lt d
  unfold U; split_ifs <;> omega

lemma V_nonneg (d : ZMod N) : 0 ≤ V d := by
  unfold V; split_ifs <;> omega

lemma val_one' (hN : 3 ≤ N) : (1 : ZMod N).val = 1 := by
  have : Fact (1 < N) := ⟨by omega⟩
  exact ZMod.val_one N

lemma V_one (hN : 3 ≤ N) : V (1 : ZMod N) = 0 := by simp [V, val_one' hN]
lemma U_one (hN : 3 ≤ N) : U (1 : ZMod N) = N - 2 := by
  simp only [U, val_one' hN]; norm_num; ring

lemma one_ne (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  intro h; have := val_one' hN; rw [h, ZMod.val_zero] at this; omega

lemma neg_one_ne (hN : 3 ≤ N) : (-1 : ZMod N) ≠ 1 := by
  intro h
  have : NeZero (1 : ZMod N) := ⟨one_ne hN⟩
  have e : (-1 : ZMod N).val = N - (1 : ZMod N).val := ZMod.val_neg_of_ne_zero 1
  rw [h, val_one' hN] at e; omega

lemma val_sub_one (hN : 3 ≤ N) {d : ZMod N} (h0 : d ≠ 0) : (d - 1).val = d.val - 1 := by
  have h' : d.val ≠ 0 := by simpa using h0
  rw [ZMod.val_sub (by rw [val_one' hN]; omega), val_one' hN]

lemma U_sub_one (hN : 3 ≤ N) {d : ZMod N} (h0 : d ≠ 0) (h1 : d ≠ 1) : U (d - 1) = U d + 1 := by
  have h' : d.val ≠ 0 := by simpa using h0
  have h2 : (d - 1).val ≠ 0 := by simpa [sub_eq_zero] using h1
  have := val_sub_one hN h0
  simp only [U, h', h2, ite_false]; omega

lemma V_sub_one (hN : 3 ≤ N) {d : ZMod N} (h0 : d ≠ 0) (h1 : d ≠ 1) : V (d - 1) = V d - 1 := by
  have h' : d.val ≠ 0 := by simpa using h0
  have h2 : (d - 1).val ≠ 0 := by simpa [sub_eq_zero] using h1
  have := val_sub_one hN h0
  simp only [V, h', h2, ite_false]; omega

lemma W_eq (hN : 3 ≤ N) (d : ZMod N) : W d = if d = 0 ∨ d = -1 then 0 else 1 := by
  have e : (-1 : ZMod N).val = N - 1 := by
    have : NeZero (1 : ZMod N) := ⟨one_ne hN⟩
    have e : (-1 : ZMod N).val = N - (1 : ZMod N).val := ZMod.val_neg_of_ne_zero 1
    rw [e, val_one' hN]
  have h1 : d.val = 0 ↔ d = 0 := by simp
  have h2 : d.val = N - 1 ↔ d = -1 := by
    rw [← e]; exact ⟨fun h => ZMod.val_injective N h, fun h => by rw [h]⟩
  simp only [W, h1, h2]

lemma W_neg (hN : 3 ≤ N) (d : ZMod N) : W (-d) = W (d - 1) := by
  rw [W_eq hN, W_eq hN]
  have h1 : -d = 0 ↔ d - 1 = -1 := by
    constructor <;> intro h
    · rw [neg_eq_zero.1 h]; ring
    · linear_combination -h
  have h2 : -d = -1 ↔ d - 1 = 0 := by rw [neg_inj, sub_eq_zero]
  have h3 : (-d = 0 ∨ -d = -1) ↔ (d - 1 = 0 ∨ d - 1 = -1) := by rw [h1, h2, or_comm]
  simp only [h3]

lemma W_neg_one_sub (hN : 3 ≤ N) (d : ZMod N) : W (-1 - d) = W d := by
  rw [show -1 - d = (-d) - 1 by ring, ← W_neg hN, neg_neg]

lemma E_neg (e d : ZMod N) : E e (-d) = E (-e) d := by
  unfold E; simp only [neg_eq_iff_eq_neg]

lemma E_one_sub (e d : ZMod N) : E e (1 - d) = E (1 - e) d := by
  unfold E
  have : 1 - d = e ↔ d = 1 - e := by
    constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring
  simp only [this]

end ops

variable {m n : ℕ} [NeZero m] [NeZero n]

lemma KC_bound (hm : 3 ≤ m) (hmn : m ≤ n) (d : ZMod m) (h : ZMod n) :
    KC d h + KC (1 - d) h + KC d (1 - h) + KC (1 - d) (1 - h) ≤ 4 * (m * (n - 2)) := by
  have hn : 3 ≤ n := hm.trans hmn
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
  have e1 : ∀ {N : ℕ} (d : ZMod N), 1 - d - 1 = -d := fun d => by ring
  have e2 : ∀ {N : ℕ} (d : ZMod N), -(1 - d) = d - 1 := fun d => by ring
  have e3 : ∀ {N : ℕ} (d : ZMod N), 1 - (1 - d) = d := fun d => by ring
  have u1 : ∀ {N : ℕ} [NeZero N] (d : ZMod N), U (1 - d) = V (d - 1) := fun d => by
    rw [← U_neg]; congr 1; ring
  have v1 : ∀ {N : ℕ} [NeZero N] (d : ZMod N), V (1 - d) = U (d - 1) := fun d => by
    rw [← V_neg]; congr 1; ring
  simp only [KC, e1, e2, e3, E_one_sub, sub_self, sub_zero, u1, v1, U_neg, V_neg, W_neg hm,
    W_neg hn]
  have key : ∀ {N : ℕ} [NeZero N] (hN : 3 ≤ N) (d : ZMod N),
      (d = 0 ∧ U d = 0 ∧ V d = 0 ∧ U (d - 1) = 0 ∧ V (d - 1) = N - 2 ∧ W (d - 1) = 0 ∧
        E 0 d = N - 2 ∧ E 1 d = 0) ∨
      (d = 1 ∧ U d = N - 2 ∧ V d = 0 ∧ U (d - 1) = 0 ∧ V (d - 1) = 0 ∧ W (d - 1) = 0 ∧
        E 0 d = 0 ∧ E 1 d = N - 2) ∨
      (0 ≤ U d ∧ U d ≤ N - 3 ∧ V d = N - 2 - U d ∧ U (d - 1) = U d + 1 ∧ V (d - 1) = V d - 1 ∧
        W (d - 1) = 1 ∧ E 0 d = 0 ∧ E 1 d = 0) := by
    intro N _ hN d
    by_cases h0 : d = 0
    · left
      subst h0
      refine ⟨rfl, U_zero, V_zero, ?_, ?_, ?_, ?_, ?_⟩
      · rw [zero_sub, U_neg, V_one hN]
      · rw [zero_sub, V_neg, U_one hN]
      · rw [W_eq hN]; simp
      · simp [E]
      · simp [E, (one_ne hN).symm]
    by_cases h1 : d = 1
    · right; left
      subst h1
      refine ⟨rfl, U_one hN, V_one hN, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sub_self, U_zero]
      · rw [sub_self, V_zero]
      · rw [W_eq hN]; simp
      · simp [E, one_ne hN]
      · simp [E]
    · right; right
      have a := U_add_V h0
      have b := V_sub_one hN h0 h1
      have c := V_nonneg (d - 1)
      refine ⟨U_nonneg d, by linarith, by linarith, U_sub_one hN h0 h1, b, ?_, ?_, ?_⟩
      · rw [W_eq hN]
        have : ¬ (d - 1 = 0 ∨ d - 1 = -1) := by
          rintro (h | h)
          · exact h1 (sub_eq_zero.1 h)
          · exact h0 (by linear_combination h)
        simp only [this, ite_false]
      · simp only [E, h0, ite_false]
      · simp only [E, h1, ite_false]
  rcases key hm d with ⟨-, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨-, a1, a2, a3, a4, a5, a6, a7⟩ |
      ⟨-, -, a2, a3, a4, a5, a6, a7⟩ <;>
    rcases key hn h with ⟨-, b1, b2, b3, b4, b5, b6, b7⟩ | ⟨-, b1, b2, b3, b4, b5, b6, b7⟩ |
      ⟨-, -, b2, b3, b4, b5, b6, b7⟩ <;>
    simp only [a3, a4, a5, a6, a7, b3, b4, b5, b6, b7] <;>
    simp only [a2, b2] <;> try simp only [a1] <;> try simp only [b1]
  all_goals nlinarith

/-- The values of the weights at `d`, in the three cases that matter for same-colour pairs. -/
lemma cases_pm {N : ℕ} [NeZero N] (hN : 3 ≤ N) (d : ZMod N) :
    (W d = 0 ∧ W (d - 1) = 0 ∧ E 1 d = 0 ∧ E (-1) d = 0) ∨
    (W d = 1 ∧ W (d - 1) = 0 ∧ E 1 d = N - 2 ∧ E (-1) d = 0) ∨
    (W d = 0 ∧ W (d - 1) = 1 ∧ E 1 d = 0 ∧ E (-1) d = N - 2) ∨
    (W d = 1 ∧ W (d - 1) = 1 ∧ E 1 d = 0 ∧ E (-1) d = 0 ∧ 4 ≤ N) := by
  have n1 := one_ne hN
  have n2 := neg_one_ne hN
  have n3 : (-1 : ZMod N) ≠ 0 := by simpa using n1
  rw [← W_neg hN, W_eq hN, W_eq hN]
  simp only [neg_inj, neg_eq_zero, E]
  by_cases h0 : d = 0
  · left; subst h0; simp [n1.symm, n3.symm]
  by_cases h1 : d = 1
  · right; left; subst h1; simp [n1, n2.symm]
  by_cases h2 : d = -1
  · right; right; left; subst h2; simp [n2, n1]
  · right; right; right
    simp only [h0, h1, h2, or_self, ite_false, true_and]
    by_contra h
    have : N = 3 := by omega
    subst this
    revert d; decide

lemma KB_bound (hm : 3 ≤ m) (hn : 3 ≤ n) (d : ZMod m) (h : ZMod n) :
    KB d h + KB (-d) h + KB d (-h) + KB (-d) (-h) ≤ 2 * (m * (n - 2)) := by
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have e2 : -1 - -d = d - 1 := by ring
  have e3 : W (-d - 1) = W d := by rw [← W_neg hm, neg_neg]
  simp only [KB, U_neg, V_neg, E_neg, neg_neg, neg_zero, e2, e3, W_neg hm, W_neg_one_sub hm]
  have key : (U h = 0 ∧ V h = 0 ∧ E 0 h = n - 2) ∨ (0 ≤ U h ∧ V h = n - 2 - U h ∧ E 0 h = 0) := by
    by_cases h0 : h = 0
    · left; subst h0; simp [U_zero, V_zero, E]
    · right
      have := U_add_V h0
      exact ⟨U_nonneg h, by linarith, by simp only [E, h0, ite_false]⟩
  rcases key with ⟨b1, b2, b3⟩ | ⟨-, b2, b3⟩ <;>
    rcases cases_pm hm d with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a1, a2, a3, a4, a5⟩ <;>
    simp only [a1, a2, a3, a4, b2, b3] <;> try simp only [b1]
  all_goals try have a5' : (4 : ℤ) ≤ m := by exact_mod_cast a5
  all_goals nlinarith

lemma KR_bound (hm : 3 ≤ m) (hmn : m ≤ n) (d : ZMod m) (h : ZMod n) :
    KR d h + KR (-d) h + KR d (-h) + KR (-d) (-h) ≤ 2 * (m * (n - 2)) := by
  have hn : 3 ≤ n := hm.trans hmn
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
  have e3 : W (-h - 1) = W h := by rw [← W_neg hn, neg_neg]
  simp only [KR, U_neg, V_neg, E_neg, neg_neg, neg_zero, e3, W_neg hn]
  have key : (U d = 0 ∧ V d = 0 ∧ E 0 d = m - 2) ∨ (0 ≤ U d ∧ V d = m - 2 - U d ∧ E 0 d = 0) := by
    by_cases h0 : d = 0
    · left; subst h0; simp [U_zero, V_zero, E]
    · right
      have := U_add_V h0
      exact ⟨U_nonneg d, by linarith, by simp only [E, h0, ite_false]⟩
  rcases key with ⟨b1, b2, b3⟩ | ⟨-, b2, b3⟩ <;>
    rcases cases_pm hn h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a1, a2, a3, a4, a5⟩ <;>
    simp only [a1, a2, a3, a4, b2, b3] <;> try simp only [b1]
  all_goals try
    have a5' : (0 : ℤ) ≤ (m - 3) * (n - 4) := by
      have : (4 : ℤ) ≤ n := by exact_mod_cast a5
      exact mul_nonneg (by linarith) (by linarith)
  all_goals nlinarith

end TorusGridCrossing
