import conjectures.hibbard_deletion_coin.Stay2
import conjectures.hibbard_deletion_coin.Comp

/-! Four walkers: the pair `U, V` and the walkers of a key and of the next key. The way of `V` as
long as the last two have not met. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The last two walkers, for the functions of three walkers. -/
def g23 : Fin 3 → Fin 4 := ![2, 2, 3]

lemma g23_ne : ∀ k, g23 k ≠ 0 ∧ g23 k ≠ 1 := by decide

/-- The last two have not met. -/
noncomputable def u4 (n : ℕ) [NeZero n] (s : Fin 4 → Walker) : ℝ := uu n (s ∘ g23)

lemma u4_nonneg (s : Fin 4 → Walker) : 0 ≤ u4 n s := uu_nonneg _

lemma u4_le (s : Fin 4 → Walker) : u4 n s ≤ 1 := uu_le _

lemma PC.two {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} {e : Bool} (h : PC 0 1 e A s) :
    PC 0 1 e A (s ∘ ![(0 : Fin 4), 1]) :=
  ⟨h.ok.comp _, fun a => h.wf _, h.pos, h.le⟩

lemma cl_met4 (hn : 3 ≤ n) (out : Way) (e : Bool) :
    Cl (n := n) (M := M) true out (0 : Fin 4) 1 e
      fun A s => PC 0 1 e A s ∧ slot n (s 2).loc = slot n (s 3).loc := by
  have hcl := cl_pc (n := n) (M := M) (ι := Fin 4) hn out (u := 0) (v := 1) (by decide) e
  refine ⟨fun h => h.1.ok, fun h j hj => ⟨hcl.fresh h.1 j hj, h.2⟩, ?_⟩
  rintro A s ⟨h1, h2⟩ a b A3 zp zm zv hl
  refine ⟨hcl.hop h1 a b _ _ _ _ hl, ?_⟩
  have h3 := stt_other (n := n) true out (u := (0 : Fin 4)) (v := 1) e (slot n (s a).loc) b zp zm zv s
    (g := g23) g23_ne
  have h4 := congrFun h3 1
  have h5 := congrFun h3 2
  simp only [comp_apply] at h4 h5
  change stt true out 0 1 e (slot n (s a).loc) b zp zm zv s 2 = _ at h4
  change stt true out 0 1 e (slot n (s a).loc) b zp zm zv s 3 = _ at h5
  rw [h4, h5, mvf_loc, mvf_loc]
  change slot n ((s 2).loc + _) = slot n ((s 3).loc + _)
  have e1 : ((s ∘ g23) 1).loc = (s 2).loc := rfl
  have e2 : ((s ∘ g23) 2).loc = (s 3).loc := rfl
  rw [e1, e2, h2]
  rw [slot_eq_iff] at h2 ⊢
  rwa [add_sub_add_right_eq_sub]

/-- Once the last two have met, nothing counts any more. -/
lemma TT_iter_u4 (hn : 3 ≤ n) (out : Way) {e : Bool} (k : ℕ)
    {Y : (Fin n → Finset (Fin M)) → (Fin 4 → Walker) → ℝ} (hY : ∀ A s, PC 0 1 e A s → 0 ≤ Y A s)
    {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} (h : PC 0 1 e A s) :
    (itr (fun o => TT 1 1 true o 0 1 e) out k fun A s => u4 n s * Y A s) A s ≤
      u4 n s * (itr (fun o => TT 1 1 true o 0 1 e) out k Y) A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  by_cases hs : slot n (s 2).loc = slot n (s 3).loc
  · have h1 := TT_iter_class (κ0 := 1) (κ1 := 1) hn2 zero_le_one zero_le_one (cl_met4 (M := M) hn out e) k
      (B := fun A s => u4 n s * Y A s) (B' := fun _ _ => 0)
      (fun A s h => by simp [u4, uu, g23, h.2]) A s ⟨h, hs⟩
    rw [TT_iter_const] at h1
    have h2 : u4 n s = 0 := by simp [u4, uu, g23, hs]
    rw [h2, zero_mul]; exact h1
  · have h1 := TT_iter_class (κ0 := 1) (κ1 := 1) hn2 zero_le_one zero_le_one
      (cl_pc (n := n) (M := M) (ι := Fin 4) hn out (u := 0) (v := 1) (by decide) e) k
      (B := fun A s => u4 n s * Y A s) (B' := Y)
      (fun A s h => by
        have := hY A s h
        have h2 := u4_le (n := n) s
        nlinarith) A s h
    have h2 : u4 n s = 1 := by simp [u4, uu, g23, hs]
    rw [h2, one_mul]; exact h1

lemma DD_g23 (A : Fin n → Finset (Fin M)) (s : Fin 4 → Walker) : DD A s ≤ DD A (s ∘ g23) := by
  unfold DD
  refine D_anti ?_ A
  intro j hj; obtain ⟨a, ha⟩ := mem_slots.1 hj; exact mem_slots.2 ⟨g23 a, ha⟩

lemma DD_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (A : Fin n → Finset (Fin M))
    (s : ι → Walker) (g : κ → ι) : DD A (s ∘ g) ≤ DD A s + Fintype.card ι := by
  unfold DD
  have h4 : slots n (s ∘ g) ⊆ slots n s := by
    intro j hj; obtain ⟨a, ha⟩ := mem_slots.1 hj; exact mem_slots.2 ⟨g a, ha⟩
  have h5 := D_split _ _ h4 A
  have h6 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  have h7 : (0 : ℝ) ≤ (slots n (s ∘ g)).card := Nat.cast_nonneg _
  linarith

/-- The chance that the last two have not met. -/
lemma meet4 (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) {e : Bool} (m : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} (h : PC 0 1 e A s)
    (hs : (s 2).loc ≤ (s 3).loc) :
    (itr (fun o => TT 1 1 true o 0 1 e) out m fun _ s => u4 n s) A s ≤ 128 * Cm * G0 A (s ∘ g23) / tt n m := by
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have h1 := TT_iter_other hn3 out (u := (0 : Fin 4)) (v := 1) e g23_ne m (fun s => uu n s) h.ok h.wf
  have h2 := meet3 hn hnM out m (h.ok.comp g23) (fun a => h.wf _) hs
  have h3 := (G0_ge (A := A) (M := M) (s := s ∘ g23) hs).2
  have hC := Cm_pos
  have ht := tt_pos n m
  change (itr (fun o => TT 1 1 true o 0 1 e) out m fun _ s => uu n (s ∘ g23)) A s ≤ _
  rw [h1]
  refine h2.trans ?_
  rw [show 128 * Cm * G0 A (s ∘ g23) = Cm * (128 * G0 A (s ∘ g23)) by ring]
  gcongr

lemma u4_iter_nonneg (hn : 3 ≤ n) (out : Way) {e : Bool} (m : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} (h : PC 0 1 e A s) :
    0 ≤ (itr (fun o => TT 1 1 true o 0 1 e) out m fun _ s => u4 n s) A s :=
  TT_iter_nonneg (by omega) zero_le_one zero_le_one
    (cl_pc (n := n) (M := M) (ι := Fin 4) hn out (u := 0) (v := 1) (by decide) e)
    (fun _ s _ => u4_nonneg s) m A s h

/-- **The way of `V` as long as the last two have not met.** -/
theorem four_v : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 1 ≤ C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n ≤ M → ∀ (out : Way) (e : Bool) (A : Fin n → Finset (Fin M))
      (s : Fin 4 → Walker), PC 0 1 e A s → (s 2).loc ≤ (s 3).loc → ∀ w : ℕ,
        (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' =>
          u4 n s' * (((s' 1).rest : ℝ) / M - (s 1).rest / M) ^ 2) A s ≤
          C * tt n w * G0 A (s ∘ g23) := by
  obtain ⟨N, C, hN, hC, hS⟩ := stay
  have hCm := Cm_pos
  have hK := Kq_ge 4
  have hC0 : 0 < C := by linarith
  refine ⟨N, 200 * C * (128 * Cm + 1 + Kq 4), hN, by nlinarith, ?_⟩
  intro n M _ _ hNn hnM out e A s h hs w
  have hn := hN.trans hNn
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hcl := cl_pc (n := n) (M := M) (ι := Fin 4) hn3 out (u := 0) (v := 1) (by decide) e
  have hG1 := (G0_ge (A := A) (M := M) (s := s ∘ g23) hs).1
  have hG3 : ex (DD A s) ≤ G0 A (s ∘ g23) := by
    have h1 := gp_nonneg (M := M) (s := s ∘ g23) hs
    have h2 := ex_mono (DD_g23 A s)
    unfold G0; linarith
  set r : ℝ := (s 1).rest / M with hr
  set G := G0 A (s ∘ g23) with hG
  -- the bound for `V` alone, from any state
  have one : ∀ (out : Way) (m : ℕ) (q : ℝ) (A' : Fin n → Finset (Fin M)) (s' : Fin 4 → Walker), PC 0 1 e A' s' →
      q = (s' 1).rest / M →
      (itr (fun o => TT 1 1 true o 0 1 e) out m fun _ s'' => (((s'' 1).rest : ℝ) / M - q) ^ 2) A' s' ≤
        C * (m / n + 2 * ex (DD A' s')) := by
    intro out m q A' s' h' hq
    have h1 := TT_iter_pair hn3 out (u := (0 : Fin 4)) (v := 1) (by decide) e m
      (fun s : Fin 2 → Walker => (((s 1).rest : ℝ) / M - q) ^ 2) h'.ok h'.wf
    have h2 := hS n M hNn hnM out e m q A' _ h'.two
    have h3 : ((s' ∘ ![(0 : Fin 4), 1]) 1).rest = (s' 1).rest := rfl
    rw [h3, hq, sub_self] at h2
    rw [← hq] at h2
    have h4 : fx qV A' (s' ∘ ![(0 : Fin 4), 1]) ≤ 2 * ex (DD A' s') := by
      have h5 := DD_sub A' s' ![(0 : Fin 4), 1]
      simp only [Fintype.card_fin] at h5
      push_cast at h5
      have h6 := DD_nonneg A' s'
      unfold fx ex qV
      have h7 : Real.exp (1 / 34 * DD A' (s' ∘ ![(0 : Fin 4), 1])) ≤
          Real.exp (1 / 2 + 1 / 8 * DD A' s') := Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_add] at h7
      have k4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have k5 := Real.exp_one_lt_d9
      have k6 := Real.exp_pos (1 / 2)
      have k7 : Real.exp (1 / 2) ≤ 2 := by nlinarith
      exact h7.trans (by gcongr)
    refine le_trans (le_of_eq h1) (h2.trans ?_)
    have : (0 : ℝ) ^ 2 + (m / n + fx qV A' (s' ∘ ![(0 : Fin 4), 1])) ≤ m / n + 2 * ex (DD A' s') := by
      linarith
    gcongr
  have hCh : 200 * C ≤ 200 * C * (128 * Cm + 1 + Kq 4) := by nlinarith
  have hCh0 : 0 ≤ 200 * C * (128 * Cm + 1 + Kq 4) := by linarith
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    have ht1 := one_le_tt n w
    by_cases hwn : w ≤ 10 * n
    · have h1 := TT_iter_class (κ0 := 1) (κ1 := 1) hn2 zero_le_one zero_le_one hcl w
        (B := fun _ s' => u4 n s' * (((s' 1).rest : ℝ) / M - r) ^ 2)
        (B' := fun _ s' => (((s' 1).rest : ℝ) / M - r) ^ 2) (fun A s _ => by
          have h2 := u4_le (n := n) s
          have h3 := sq_nonneg (((s 1).rest : ℝ) / M - r)
          nlinarith) A s h
      have h2 := one out w r A s h hr
      have h3 : (w : ℝ) / n ≤ 10 := by rw [div_le_iff₀ hnp]; exact_mod_cast hwn
      have h4 : C * (w / n + 2 * ex (DD A s)) ≤ C * (12 * G) := by
        gcongr; linarith
      have h5 : C * (12 * G) ≤ 200 * C * (128 * Cm + 1 + Kq 4) * G := by
        have := mul_le_mul_of_nonneg_right hCh (by linarith : 0 ≤ G)
        nlinarith
      have h6 : 200 * C * (128 * Cm + 1 + Kq 4) * G ≤ 200 * C * (128 * Cm + 1 + Kq 4) * tt n w * G := by
        have := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hCh0 (by linarith : 0 ≤ G))
        linarith
      linarith
    · push Not at hwn
      obtain ⟨m, m', hmm, hm1, hm2⟩ : ∃ m m' : ℕ, w = m + m' ∧ 2 * m ≤ w ∧ m' ≤ m + 1 :=
        ⟨w / 2, w - w / 2, by omega, by omega, by omega⟩
      have ihm := ih m (by omega)
      have htm := tt_pos n m
      have h1 : ∀ (A' : Fin n → Finset (Fin M)) (s' : Fin 4 → Walker), PC 0 1 e A' s' →
          (itr (fun o => TT 1 1 true o 0 1 e) (out.at m) m' fun _ s' => u4 n s' * (((s' 1).rest : ℝ) / M - r) ^ 2) A' s' ≤
          5 / 4 * (u4 n s' * (((s' 1).rest : ℝ) / M - r) ^ 2) + (10 * C * (m' / n) * u4 n s' +
            10 * C * ex (DD A' s')) := by
        intro A' s' h'
        have h2 := TT_iter_u4 hn3 (out.at m) m' (Y := fun _ s' => (((s' 1).rest : ℝ) / M - r) ^ 2)
          (fun _ _ _ => sq_nonneg _) h'
        set q : ℝ := (s' 1).rest / M with hq
        have h3 := TT_iter_class (κ0 := 1) (κ1 := 1) hn2 zero_le_one zero_le_one (hcl.shift m) m'
          (B := fun _ s'' => (((s'' 1).rest : ℝ) / M - r) ^ 2)
          (B' := fun A s'' => (fun _ _ => 5 / 4 * (q - r) ^ 2) A s'' +
            (fun _ s'' => 5 * (fun _ s'' => (((s'' 1).rest : ℝ) / M - q) ^ 2) A s'') A s'')
          (fun A s'' _ => by
              beta_reduce
              nlinarith [sq_nonneg ((q - r) / 2 - 2 * (((s'' 1).rest : ℝ) / M - q))]) A' s' h'
        rw [TT_iter_add, TT_iter_const, TT_iter_mul] at h3
        have h4 := one (out.at m) m' q A' s' h' hq
        have h5 : (itr (fun o => TT 1 1 true o 0 1 e) (out.at m) m' fun _ s'' => (((s'' 1).rest : ℝ) / M - r) ^ 2) A' s' ≤
            5 / 4 * (q - r) ^ 2 + 10 * C * (m' / n + ex (DD A' s')) := by
          have : 0 ≤ C * ((m' : ℝ) / n) := by positivity
          change _ ≤ 5 / 4 * (q - r) ^ 2 + 5 * _ at h3
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (u4_nonneg (n := n) s')
        have h7 := u4_le (n := n) s'
        have h8 := (ex_pos (DD A' s')).le
        have h9 : u4 n s' * (10 * C * ex (DD A' s')) ≤ 1 * (10 * C * ex (DD A' s')) := by
          gcongr
        linarith
      rw [hmm, itr_add]
      have h2 := TT_iter_class (κ0 := 1) (κ1 := 1) hn2 zero_le_one zero_le_one hcl m h1 A s h
      rw [TT_iter_add, TT_iter_add, TT_iter_mul, TT_iter_mul, TT_iter_mul] at h2
      rw [← hmm]
      refine h2.trans ?_
      have h3 := meet4 hn hnM out m h hs
      have h4 := TT_iter_exp (θ := 1 / 8) hn3 (tr := true) out (0 : Fin 4) 1 e (by norm_num) (by norm_num) m h.ok h.wf
      simp only [Fintype.card_fin] at h4
      change (itr (fun o => TT 1 1 true o 0 1 e) out m fun A' s' => ex (DD A' s')) A s ≤ _ * ex (DD A s) + Kq 4 at h4
      have h4' : (itr (fun o => TT 1 1 true o 0 1 e) out m fun A' s' => ex (DD A' s')) A s ≤ G + Kq 4 := by
        have k1 := one_sub_inv' n
        have k2 := pow_le_one₀ k1.1 k1.2 (n := m)
        have k3 := ex_pos (DD A s)
        nlinarith
      have h5 : (m' : ℝ) / n ≤ tt n m ^ 2 := by
        rw [tt_sq, div_add_one hnp.ne']
        have : (m' : ℝ) ≤ m + n := by
          have : m' ≤ m + n := by omega
          exact_mod_cast this
        gcongr
      have h6 : (m' : ℝ) / n * (itr (fun o => TT 1 1 true o 0 1 e) out m fun _ s' => u4 n s') A s ≤
          128 * Cm * tt n m * G := by
        calc (m' : ℝ) / n * (itr (fun o => TT 1 1 true o 0 1 e) out m fun _ s' => u4 n s') A s
            ≤ tt n m ^ 2 * (128 * Cm * G / tt n m) :=
              mul_le_mul h5 h3 (u4_iter_nonneg hn3 out m h) (by positivity)
          _ = _ := by field_simp
      have h7 : tt n m ≤ 3 / 4 * tt n w := by
        have e1 := tt_sq n m
        have e2 := tt_sq n w
        have e3 : (2 : ℝ) * (m / n) ≤ w / n := by
          rw [← mul_div_assoc]; gcongr; exact_mod_cast hm1
        have e4 : (10 : ℝ) ≤ w / n := by
          rw [le_div_iff₀ hnp]; exact_mod_cast hwn.le
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, e1, e2]; linarith
      have h8 := way_alg hC0.le hCm hK hG1 ht1 htm h7 ihm h6 h4'
      linarith

end Coin
