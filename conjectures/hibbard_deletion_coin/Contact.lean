import conjectures.hibbard_deletion_coin.First

/-! The first contact comes with little knowledge. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

lemma Cl.shift {ι : Type*} [Fintype ι] [DecidableEq ι] {tr : Bool} {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (h : Cl tr out u v e P) (k : ℕ) :
    Cl tr (out.at k) u v e P := by
  rw [Way.at_out]; exact h

/-- The expected value of `B` right after the first contact, if it comes within `w` updates. -/
noncomputable def fc (out : Way) (e : Bool) (w : ℕ)
    (B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  ∑ k ∈ range w, (itr (fun o => TT 1 0 true o 0 1 e) out k (TT 0 1 true (out.at k) 0 1 e B)) A s

lemma pow_split {f y : ℝ} (hf : 0 < f) (hy : 0 < y) : f ≤ y + 1 / y ^ 16 * f ^ 17 := by
  by_cases h : f ≤ y
  · have : 0 ≤ 1 / y ^ 16 * f ^ 17 := by positivity
    linarith
  · push Not at h
    have h1 : 1 ≤ 1 / y ^ 16 * f ^ 16 := by
      rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
      gcongr
    have h2 : 1 / y ^ 16 * f ^ 17 = 1 / y ^ 16 * f ^ 16 * f := by ring
    rw [h2]
    nlinarith

lemma fx_pow (θ : ℝ) (k : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) :
    fx θ A s ^ k = fx (k * θ) A s := by
  unfold fx
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- The part of the first contacts that is counted by `yy`. -/
lemma fc_yy (hn : 3 ≤ n) (out : Way) {e : Bool} {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    let a := fun k => (itr (fun o => TT 1 0 true o 0 1 e) out k fun _ s => nm n s) A s
    let b := fun k => (itr (fun o => TT 1 0 true o 0 1 e) out k
      (TT 0 1 true (out.at k) 0 1 e fun _ _ => 1)) A s
    (∀ k, b k ≤ a k - a (k + 1)) ∧ (∀ k, 0 ≤ b k) ∧ (∀ k, 0 ≤ a k) ∧ ∀ k, a k ≤ 1 := by
  intro a b
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have h1 := TT_iter_class hn2 zero_le_one le_rfl hcl k (fun A s hs => contact_le hn (out.at k) hs) A s h
    rw [TT_iter_add, ← itr_last (fun o => TT 1 0 true o 0 1 e)] at h1
    simp only [a, b]
    linarith
  · exact TT_iter_nonneg hn2 zero_le_one le_rfl hcl (fun A s hs =>
      TT_nonneg hn2 le_rfl zero_le_one (out := out.at k) (hcl.shift k) (fun _ _ _ => zero_le_one) hs) k A s h
  · exact TT_iter_nonneg hn2 zero_le_one le_rfl hcl (fun A s hs => nm_nonneg s) k A s h
  · refine (kill_le_true hn out 0 1 e hcl (fun A s _ => nm_nonneg s) k h).trans ?_
    refine (TT_iter_class hn2 zero_le_one zero_le_one hcl k (fun A s _ => nm_le s) A s h).trans ?_
    rw [TT_iter_const]

/-- **What is known at the first contact.** -/
theorem first_contact {θ : ℝ} (h0 : 0 < θ) (h1 : 17 * θ ≤ 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], N0 ≤ n → n ≤ M →
      ∀ (out : Way) (e : Bool) (w : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker),
        PC 0 1 e A s →
        fc out e w (fx θ) A s ≤ fx θ A s / 4 + C * √(gq M e s + 1 + DD A s) ∧
        fc out e w (fx θ) A s ≤ fx θ A s / 4 + C * tt n w := by
  set c := Real.exp (36 * 2 * 8 : ℝ) * 144 with hc
  have hc0 : 0 < c := by positivity
  have hKq := Kq_ge 2
  have hKd := Kd_nonneg 2 (R := 576) (by norm_num)
  have hCm := Cm_pos
  refine ⟨72 * (Kd 2 576 / 576 * 8) + (2 * c ^ 2 + c * Kq 2) + 1 + √Cm, ?_, ?_⟩
  · have : 0 ≤ √Cm := Real.sqrt_nonneg _
    have h2 : 0 ≤ c * Kq 2 := by positivity
    have h3 : 0 ≤ 72 * (Kd 2 576 / 576 * 8) := by positivity
    nlinarith [sq_nonneg c]
  intro n M _ _ hn hnM out e w A s h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (M := M) hn3 out (u := (0 : Fin 2)) (v := 1) (by decide) e
  have hok := cl_ok (M := M) hn3 true out (0 : Fin 2) 1 e
  have hf := fx_pos θ A s
  have h17 : 0 ≤ 17 * θ := by linarith
  have hθ : θ ≤ 1 / 2 := by linarith
  obtain ⟨y1, y2, y3, y4⟩ := fc_yy hn3 out h
  set b := fun k => (itr (fun o => TT 1 0 true o 0 1 e) out k
      (TT 0 1 true (out.at k) 0 1 e fun _ _ => 1)) A s with hb
  -- the early contacts
  set p := fun k => 72 * ((itr (fun o => TT 1 1 true o 0 1 e) out k (fx θ)) A s / n) with hp
  have hp0 : ∀ k, 0 ≤ p k := fun k => by
    have := TT_iter_nonneg hn2 zero_le_one zero_le_one hcl (fun A s _ => (fx_pos θ A s).le) k A s h
    simp only [hp]; positivity
  have early : ∀ k, (itr (fun o => TT 1 0 true o 0 1 e) out k
      (TT 0 1 true (out.at k) 0 1 e (fx θ))) A s ≤ p k := by
    intro k
    refine (TT_iter_class hn2 zero_le_one le_rfl hcl k (B' := fun A s => 72 / n * fx θ A s)
      (fun A s hs => (TC_fx hn2 (out.at k) 0 1 e h0.le hθ hs.ok).trans (le_of_eq ?_)) A s h).trans ?_
    · simp only [Fintype.card_fin]; push_cast; ring
    · rw [TT_iter_mul]
      have := kill_le_true hn3 out 0 1 e hcl (fun A s _ => (fx_pos θ A s).le) k h
      simp only [hp]
      calc _ ≤ 72 / n * (itr (fun o => TT 1 1 true o 0 1 e) out k (fx θ)) A s := by gcongr
        _ = _ := by ring
  have psum : ∑ k ∈ range (n * 8), p k ≤ fx θ A s / 8 + 72 * (Kd 2 576 / 576 * 8) := by
    have h2 := sum_fx hn3 (tr := true) out (0 : Fin 2) 1 e h0.le hθ (R := 576) (by norm_num)
      (n * 8) h.ok h.wf
    simp only [hp]
    rw [← mul_sum]
    have h3 : (((n * 8 : ℕ) : ℝ) / n) = 8 := by push_cast; field_simp
    rw [h3, Fintype.card_fin] at h2
    linarith
  -- the late contacts
  set q := fun k => yy n k * b k + c / 2 * (√(fx θ A s) + Kq 2) * (1 / n / ((k : ℝ) / n + 1) ^ 2)
    with hq
  have hq0 : ∀ k, 0 ≤ q k := fun k => by
    have := y2 k
    have := one_le_yy n k
    simp only [hq]; positivity
  have late : ∀ k, n * 8 ≤ k →
      (itr (fun o => TT 1 0 true o 0 1 e) out k
        (TT 0 1 true (out.at k) 0 1 e (fx θ))) A s ≤ q k := by
    intro k hk
    have hy := one_le_yy n k
    have hy16 : yy n k ^ 16 = ((k : ℝ) / n + 1) ^ 2 := by
      rw [show 16 = 4 * 4 by norm_num, pow_mul, yy_four, show 4 = 2 * 2 by norm_num, pow_mul, tt_sq]
    have h2 : ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
        TT 0 1 true (out.at k) 0 1 e (fx θ) A s ≤ yy n k * TT 0 1 true (out.at k) 0 1 e (fun _ _ => 1) A s +
          1 / yy n k ^ 16 * (72 / n) * fx (17 * θ) A s := by
      intro A s hs
      have h3 := TT_class hn2 le_rfl zero_le_one (out := out.at k) (hcl.shift k) (B := fx θ)
        (B' := fun A s => yy n k * 1 + 1 / yy n k ^ 16 * fx (17 * θ) A s) (fun A s _ => by
          have := pow_split (fx_pos θ A s) (by linarith : 0 < yy n k)
          rw [fx_pow] at this; push_cast at this; linarith) hs
      rw [TT_add, TT_mul, TT_mul] at h3
      have h4 := TC_fx hn2 (tr := true) (out.at k) (0 : Fin 2) 1 e h17 h1 hs.ok
      refine h3.trans (add_le_add le_rfl ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h4.trans (le_of_eq ?_)) (by positivity)
      simp only [Fintype.card_fin]; push_cast; ring
    refine (TT_iter_class hn2 zero_le_one le_rfl hcl k h2 A s h).trans ?_
    rw [TT_iter_add, TT_iter_mul, TT_iter_mul]
    simp only [hq, hb]
    refine add_le_add le_rfl ?_
    have h5 := kill_le_true hn3 out 0 1 e hcl (fun A s _ => (fx_pos (17 * θ) A s).le) k h
    have h6 := TT_late hn3 (tr := true) out (0 : Fin 2) 1 e h17 h1 (θ' := θ / 2) (by linarith)
      (by linarith) (S := 8) (by
        have h7 : Real.exp (-(((8 : ℕ) : ℝ) / 2)) ≤ 1 / 34 := by
          have h8 := Real.exp_one_gt_d9
          have h9 : Real.exp (((8 : ℕ) : ℝ) / 2) = Real.exp 1 ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [Real.exp_neg, h9, inv_eq_one_div]
          have h10 : (34 : ℝ) ≤ Real.exp 1 ^ 4 := by
            calc (34 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
              _ ≤ _ := by gcongr
          exact one_div_le_one_div_of_le (by norm_num) h10
        nlinarith) hk h.ok h.wf
    have h7 : fx (θ / 2) A s = √(fx θ A s) := by
      unfold fx; rw [← Real.exp_half]; congr 1; ring
    rw [h7, Fintype.card_fin] at h6
    push_cast at h6
    have h8 := h5.trans h6
    rw [hy16]
    calc _ ≤ 1 / ((k : ℝ) / n + 1) ^ 2 * (72 / n) *
          (Real.exp (36 * 2 * 8) * (√(fx θ A s) + Kq 2)) := by gcongr
      _ = _ := by rw [hc]; ring
  have qsum : ∀ Y, ∑ k ∈ range w, yy n k * b k ≤ Y →
      ∑ k ∈ range w, q k ≤ Y + fx θ A s / 8 + (2 * c ^ 2 + c * Kq 2) := by
    intro Y hY
    simp only [hq]
    rw [sum_add_distrib, ← mul_sum]
    have h2 := sum_x n w
    have h3 : 0 ≤ √(fx θ A s) := Real.sqrt_nonneg _
    have h4 : √(fx θ A s) ^ 2 = fx θ A s := Real.sq_sqrt hf.le
    have h5 : c / 2 * (√(fx θ A s) + Kq 2) * ∑ k ∈ range w, 1 / (n : ℝ) / ((k : ℝ) / n + 1) ^ 2 ≤
        c / 2 * (√(fx θ A s) + Kq 2) * 2 := by gcongr
    nlinarith [sq_nonneg (√(fx θ A s) - 4 * c)]
  have key : ∀ Y, ∑ k ∈ range w, yy n k * b k ≤ Y → fc out e w (fx θ) A s ≤
      fx θ A s / 4 + 72 * (Kd 2 576 / 576 * 8) + (2 * c ^ 2 + c * Kq 2) + Y := by
    intro Y hY
    have h2 : fc out e w (fx θ) A s ≤
        ∑ k ∈ range w, ((if k < n * 8 then p k else 0) + q k) := by
      unfold fc
      refine sum_le_sum fun k _ => ?_
      split_ifs with hk
      · linarith [early k, hq0 k]
      · rw [zero_add]; exact late k (by omega)
    have h3 : ∑ k ∈ range w, (if k < n * 8 then p k else 0) ≤ ∑ k ∈ range (n * 8), p k := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hp0 k
      exact mem_range.2 (mem_filter.1 hk).2
    rw [sum_add_distrib] at h2
    linarith [qsum Y hY]
  have hD := DD_nonneg A s
  have hg := h.gq_pos
  constructor
  · have hG : 0 ≤ Cm * (gq M e s + 1 + DD A s) := by positivity
    have h2 := key _ (sum_y hG y1 y3 y4 (fun k => alive_le hn hnM out k h) w)
    rw [Real.sqrt_mul hCm.le] at h2
    have h3 : 1 ≤ √(gq M e s + 1 + DD A s) := by rw [Real.one_le_sqrt]; linarith
    have h4 : 0 ≤ 72 * (Kd 2 576 / 576 * 8) + (2 * c ^ 2 + c * Kq 2) + 1 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    linarith
  · have h2 := key _ (sum_y' y1 y2 y3 y4 w)
    have h3 := one_le_tt n w
    have h4 : 0 ≤ 72 * (Kd 2 576 / 576 * 8) + (2 * c ^ 2 + c * Kq 2) + √Cm := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : 0 ≤ √Cm := Real.sqrt_nonneg _
    linarith

end Coin
