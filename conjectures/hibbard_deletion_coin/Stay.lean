import conjectures.hibbard_deletion_coin.Chain3

/-! `V` stays near its start: the second moment of its way, stopped at the ends of the line,
alone and weighted with what is known. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- A walker that has left the line does not come back. -/
lemma dead_stt (tr : Bool) (out : ℤ → Bool) (e : Bool) {j : Fin n} (b : Bool)
    {zp zm zv : ℕ} {s : Fin 2 → Walker} {i : Fin 2} (h : (s i).live = false) :
    (stt tr out 0 1 e j b zp zm zv s i).live = false ∧
      (stt tr out 0 1 e j b zp zm zv s i).rest = (s i).rest := by
  rcases stt_cases tr out 0 1 e j b zp zm zv s i with
    ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, -, -, -, -, h1⟩ <;> rw [h1] <;> simp [Walker.go, h]

/-- The potential with a margin. -/
noncomputable def Ps (out : ℤ → Bool) (e : Bool) (z : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  2 * Ph out e (1 / 68) aV z r A s + (10 ^ 17 * fx qV A s + 10 ^ 17 * Kd 2 1 * (r / n))

lemma Ps_step (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (z : ℝ) (r : ℕ) {e : Bool}
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    TT 1 1 true out 0 1 e (Ps out e z r) A s ≤ Ps out e z (r + 1) A s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h1 := Ph_step hn hnM (θ := 1 / 68) (by norm_num) (by norm_num) out (a := aV) rfl z r h
  have h2 := TT_fx_rate (tr := true) (by omega) out 0 1 e (θ := qV) (R := 1) (by unfold qV; norm_num)
    (by unfold qV; norm_num) le_rfl h.ok
  simp only [Fintype.card_fin, one_mul] at h2
  have e1 : TT 1 1 true out 0 1 e (Ps out e z r) A s =
      2 * TT 1 1 true out 0 1 e (Ph out e (1 / 68) aV z r) A s +
      (10 ^ 17 * TT 1 1 true out 0 1 e (fx qV) A s + 10 ^ 17 * Kd 2 1 * (r / n)) := by
    rw [← TT_mul, ← TT_mul, ← TT_const (n := n) (M := M) (10 ^ 17 * Kd 2 1 * (r / n)) true out 0 1 e A s,
      ← TT_add, ← TT_add]; rfl
  rw [e1]
  unfold Ps
  have h3 := fx_pos qV A s
  have h4 : (Kd 2 1 - fx qV A s) / n ≤ Kd 2 1 / n := by gcongr; linarith
  have h5 : 10 ^ 17 * Kd 2 1 * (((r + 1 : ℕ) : ℝ) / n) =
      10 ^ 17 * Kd 2 1 * (r / n) + 10 ^ 17 * (Kd 2 1 / n) := by push_cast; ring
  rw [h5]
  push_cast at h2
  linarith

/-- The bound with a stop at the end of the line. -/
lemma stay_aux (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (z : ℝ) {e : Bool} (w : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
      ((TT 1 1 true out 0 1 e)^[w] fun _ s => (((s 1).rest : ℝ) / M - z) ^ 2) A s ≤
        if (s 1).live then Ps out e z w A s else (((s 1).rest : ℝ) / M - z) ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  have hcl := cl_pc (n := n) (M := M) (ι := Fin 2) (by omega) out (u := (0 : Fin 2)) (v := 1) (by decide) e
  have hKd : 0 ≤ Kd 2 1 := Kd_nonneg 2 zero_le_one
  have low : ∀ r (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
      (((s 1).loc : ℝ) / M - z) ^ 2 ≤ Ps out e z r A s := by
    intro r A s h
    have h1 := Ph_ge hn hnM out r z h
    unfold Ps
    have : 0 ≤ 10 ^ 17 * Kd 2 1 * ((r : ℝ) / n) := by positivity
    linarith
  have start : ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
      (((s 1).rest : ℝ) / M - z) ^ 2 ≤
        if (s 1).live then Ps out e z 0 A s else (((s 1).rest : ℝ) / M - z) ^ 2 := by
    intro A s h
    split_ifs with hl
    · rw [h.wf 1 hl]; exact low 0 A s h
    · exact le_rfl
  intro A s h
  refine le_trans (TT_iter_class hn2 zero_le_one zero_le_one hcl w start A s h) ?_
  refine TT_iter_le hn2 zero_le_one zero_le_one hcl
    (B := fun r A s => if (s 1).live then Ps out e z r A s else (((s 1).rest : ℝ) / M - z) ^ 2)
    ?_ w A s h
  intro r A s h
  by_cases hl : (s 1).live = true
  · simp only [hl, if_true]
    refine le_trans ?_ (Ps_step hn hnM out z r h)
    refine TT_mono hn2 zero_le_one zero_le_one h.ok (fun j _ => by simp only [hl, if_true]; exact le_rfl) ?_
    intro a b A3 zp zm zv hL
    split_ifs with h1
    · exact le_rfl
    · have h2 := (way_g (u := 0) (by simp; omega) hnM true out e h.wf a b hL 1).2
      rw [if_pos hl] at h2
      rw [h2]
      exact low r _ _ (hcl.hop h a b _ _ _ _ hL)
  · have hl' : (s 1).live = false := by simpa using hl
    simp only [hl', Bool.false_eq_true, if_false]
    refine le_trans (TT_mono hn2 zero_le_one zero_le_one h.ok (B' := fun _ _ =>
      (((s 1).rest : ℝ) / M - z) ^ 2) (fun j _ => by simp only [hl', Bool.false_eq_true, if_false]; exact le_rfl) ?_)
      (TT_const _ true out 0 1 e A s).le
    intro a b A3 zp zm zv hL
    obtain ⟨h1, h2⟩ := dead_stt (n := n) true out e (j := slot n (s a).loc) b (zp := zp) (zm := zm)
      (zv := zv) hl'
    rw [h1, h2]; simp

/-- **`V` stays near its start.** -/
theorem stay : ∃ N : ℕ, ∃ C : ℝ, 4 * L0 + 4 ≤ N ∧ 1 ≤ C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n ≤ M → ∀ (out : ℤ → Bool) (e : Bool) (w : ℕ) (z : ℝ) (A : Fin n → Finset (Fin M))
      (s : Fin 2 → Walker), PC 0 1 e A s →
        ((TT 1 1 true out 0 1 e)^[w] fun _ s => (((s 1).rest : ℝ) / M - z) ^ 2) A s ≤
          C * ((((s 1).rest : ℝ) / M - z) ^ 2 + (w / n + fx qV A s)) := by
  obtain ⟨N, C, hN, hC, hP⟩ := Ph_le
  have hKd : 0 ≤ Kd 2 1 := Kd_nonneg 2 zero_le_one
  refine ⟨N, 8 + 2 * C + 10 ^ 17 * (1 + Kd 2 1), hN, by linarith, ?_⟩
  intro n M _ _ hNn hnM out e w z A s h
  have hn : 16 ≤ n := by have : 10 ^ 7 = L0 := rfl; omega
  refine (stay_aux hn hnM out z w A s h).trans ?_
  have hf := fx_pos qV A s
  have hu : (0 : ℝ) ≤ w / n := by positivity
  split_ifs with hl
  · rw [h.wf 1 hl]
    have h1 := hP n M hNn hnM out e w z A s h
    unfold Ps
    have hx := sq_nonneg (((s 1).loc : ℝ) / M - z)
    generalize (((s 1).loc : ℝ) / M - z) ^ 2 = x at *
    generalize fx qV A s = f at *
    generalize (w : ℝ) / n = u at *
    have k1 : 0 ≤ Kd 2 1 * f := by positivity
    have k2 : 0 ≤ Kd 2 1 * u := by positivity
    have k3 : 0 ≤ Kd 2 1 * x := by positivity
    have k4 : 0 ≤ C * x := by positivity
    linarith
  · have hx := sq_nonneg (((s 1).rest : ℝ) / M - z)
    generalize (((s 1).rest : ℝ) / M - z) ^ 2 = x at *
    have k3 : 0 ≤ (8 + 2 * C + 10 ^ 17 * (1 + Kd 2 1) - 1) * x := by
      apply mul_nonneg _ hx; linarith
    have k4 : 0 ≤ (8 + 2 * C + 10 ^ 17 * (1 + Kd 2 1)) * (w / n + fx qV A s) := by positivity
    linarith

end Coin
