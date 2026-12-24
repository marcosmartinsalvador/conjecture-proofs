import conjectures.hibbard_deletion_coin.Var

/-! The square of the way of `V` in `w` updates of the true rule. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The true rule and the fair rule move the expected later place apart only at contacts. -/
lemma XX_true (hn : 16 ≤ n) (hnM : n ≤ M) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) (out : Way)
    (r : ℕ) {e : Bool} {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    |TT 1 1 true out 0 1 e (XX out.sw r) A s - XX out (r + 1) A s| ≤
      10 ^ 9 * (1 + 1 / θ) * TT 0 1 true out 0 1 e (fx θ) A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have e1 : XX out (r + 1) A s = TT 1 1 false out 0 1 e (XX out.sw r) A s :=
    (TT_fair hn2 out 0 1 e r _ h.ok).symm
  rw [e1, TT_split 1 1 true, TT_split 1 1 false, TT_kill, add_sub_add_left_eq_sub]
  set K : ℝ := 10 ^ 9 * (1 + 1 / θ) with hK
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ (tr : Bool) (a : Fin 2) (b : Bool) (A3 : Fin n → Finset (Fin M)) (zp zm zv : ℕ),
      L3 (s a).loc (s 1).loc e A A3 zp zm zv →
      |XX out.sw r (update A3 (slot n (s a).loc) univ)
        (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) -
      XX out.sw r (update A3 (slot n (s a).loc) univ)
        (stt false out 0 1 e (slot n (s a).loc) b zp zm zv s)| ≤
      K * fx θ (update A3 (slot n (s a).loc) univ)
        (stt tr out 0 1 e (slot n (s a).loc) b zp zm zv s) := by
    intro tr a b A3 zp zm zv hl
    refine (XX_step hn hnM out out.sw r true false h a b hl).2.trans ?_
    have h2 := D3_nonneg A3 s (s a).loc (s 1).loc e zp zm zv
    have h3 := (DD_stt (A3 := A3) h.ok tr out 0 1 a e b zp zm zv).1
    have h4 := one_add_le_fx h0 h2
    have h5 : Real.exp (θ * D3 A3 s (s a).loc (s 1).loc e zp zm zv) ≤
        fx θ (update A3 (slot n (s a).loc) univ)
          (stt tr out 0 1 e (slot n (s a).loc) b zp zm zv s) := by
      unfold fx; gcongr
    have h6 : (0 : ℝ) ≤ 1 + 1 / θ := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    have h8 := (one_le_fx h0.le (update A3 (slot n (s a).loc) univ)
          (stt tr out 0 1 e (slot n (s a).loc) b zp zm zv s))
    have h9 := mul_nonneg h6 (zero_le_one.trans h8)
    rw [hK]; nlinarith
  have hs : ∀ (tr : Bool) (B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ),
      TT 0 1 tr out 0 1 e (fun A s => B A s + K * fx θ A s) A s =
      TT 0 1 tr out 0 1 e B A s + K * TT 0 1 tr out 0 1 e (fx θ) A s := by
    intro tr B; rw [TT_add, TT_mul]
  rw [abs_le]
  constructor
  · have h2 : TT 0 1 false out 0 1 e (XX out.sw r) A s ≤
        TT 0 1 true out 0 1 e (fun A s => XX out.sw r A s + K * fx θ A s) A s :=
      TC_mono hn2 h.ok fun a b A3 zp zm zv hl _ => by
        have := (abs_le.1 (key true a b A3 zp zm zv hl)).1; linarith
    rw [hs] at h2; linarith
  · have h2 : TT 0 1 true out 0 1 e (fun A s => XX out.sw r A s + (-K) * fx θ A s) A s ≤
        TT 0 1 false out 0 1 e (XX out.sw r) A s :=
      TC_mono hn2 h.ok fun a b A3 zp zm zv hl _ => by
        have := (abs_le.1 (key true a b A3 zp zm zv hl)).2; linarith
    rw [TT_add, TT_mul] at h2; linarith

/-- The square of the positive part, in one update. -/
lemma pos_part (hn : 3 ≤ n) (out : Way) {e : Bool}
    (F : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (z : ℝ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) {m : ℝ} (hm : TT 1 1 true out 0 1 e F A s ≤ m) :
    TT 1 1 true out 0 1 e (fun A s => max (F A s - z) 0 ^ 2) A s ≤
      max (m - z) 0 ^ 2 + vr out e F A s := by
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  obtain ⟨q, hq⟩ : ∃ q, q = TT 1 1 true out 0 1 e F A s := ⟨_, rfl⟩
  have h1 := vr_eq out e F A s q
  rw [← hq, sub_self] at h1
  have h2 : TT 1 1 true out 0 1 e (fun A s => max (F A s - z) 0 ^ 2) A s ≤
      TT 1 1 true out 0 1 e (fun A s => (max (q - z) 0 ^ 2 - 2 * max (q - z) 0 * q) +
        ((2 * max (q - z) 0) * F A s + (F A s - q) ^ 2)) A s :=
    TT_class (by omega) zero_le_one zero_le_one hcl (fun A s _ => by
      rcases le_total (F A s - z) 0 with h3 | h3 <;> rcases le_total (q - z) 0 with h4 | h4 <;>
      simp only [max_eq_left h3, max_eq_right h3, max_eq_left h4, max_eq_right h4] <;>
      nlinarith [sq_nonneg (F A s - z), sq_nonneg (F A s - q), sq_nonneg (q - z)]) h
  rw [TT_add, TT_add, TT_mul, TT_const, h1, ← hq] at h2
  have h3 : max (q - z) 0 ^ 2 ≤ max (m - z) 0 ^ 2 := by
    have : q ≤ m := hq ▸ hm
    gcongr
  linarith

lemma neg_part (hn : 3 ≤ n) (out : Way) {e : Bool}
    (F : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (z : ℝ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) {m : ℝ} (hm : m ≤ TT 1 1 true out 0 1 e F A s) :
    TT 1 1 true out 0 1 e (fun A s => max (z - F A s) 0 ^ 2) A s ≤
      max (z - m) 0 ^ 2 + vr out e F A s := by
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  obtain ⟨q, hq⟩ : ∃ q, q = TT 1 1 true out 0 1 e F A s := ⟨_, rfl⟩
  have h1 := vr_eq out e F A s q
  rw [← hq, sub_self] at h1
  have h2 : TT 1 1 true out 0 1 e (fun A s => max (z - F A s) 0 ^ 2) A s ≤
      TT 1 1 true out 0 1 e (fun A s => (max (z - q) 0 ^ 2 - (-(2 * max (z - q) 0)) * q) +
        ((-(2 * max (z - q) 0)) * F A s + (F A s - q) ^ 2)) A s :=
    TT_class (by omega) zero_le_one zero_le_one hcl (fun A s _ => by
      rcases le_total (z - F A s) 0 with h3 | h3 <;> rcases le_total (z - q) 0 with h4 | h4 <;>
      simp only [max_eq_left h3, max_eq_right h3, max_eq_left h4, max_eq_right h4] <;>
      nlinarith [sq_nonneg (F A s - z), sq_nonneg (F A s - q), sq_nonneg (q - z)]) h
  rw [TT_add, TT_add, TT_mul, TT_const, h1, ← hq] at h2
  have h3 : max (z - q) 0 ^ 2 ≤ max (z - m) 0 ^ 2 := by
    have : m ≤ q := hq ▸ hm
    gcongr
  linarith

/-- The variance of a sum. -/
lemma vr_add_le (hn : 3 ≤ n) (out : Way) {e : Bool}
    (F G : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (a : ℝ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    vr out e (fun A s => F A s + a * G A s) A s ≤ 2 * vr out e F A s + 2 * a ^ 2 * vr out e G A s := by
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  obtain ⟨p, hp⟩ : ∃ q, q = TT 1 1 true out 0 1 e F A s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = TT 1 1 true out 0 1 e G A s := ⟨_, rfl⟩
  have h1 := vr_eq out e F A s p
  have h2 := vr_eq out e G A s q
  have h3 := vr_eq out e (fun A s => F A s + a * G A s) A s (p + a * q)
  have h4 : TT 1 1 true out 0 1 e (fun A s => F A s + a * G A s) A s = p + a * q := by
    rw [TT_add, TT_mul, ← hp, ← hq]
  rw [← hp, sub_self] at h1
  rw [← hq, sub_self] at h2
  rw [h4, sub_self] at h3
  have h5 : TT 1 1 true out 0 1 e (fun A s => (F A s + a * G A s - (p + a * q)) ^ 2) A s ≤
      TT 1 1 true out 0 1 e (fun A s => 2 * (F A s - p) ^ 2 + 2 * a ^ 2 * (G A s - q) ^ 2) A s :=
    TT_class (by omega) zero_le_one zero_le_one hcl (fun A s _ => by
      nlinarith [sq_nonneg ((F A s - p) - a * (G A s - q))]) h
  rw [TT_add, TT_mul, TT_mul, h1, h2, h3] at h5
  linarith

/-- The two compensated places. -/
noncomputable def YY (out : Way) (e : Bool) (θ a : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ := XX out r A s + a * occ out e r (fx θ) A s

/-- The sum of the variances. -/
noncomputable def RA (e : Bool) (θ a : ℝ) :
    ℕ → Way → (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ
  | 0, _ => fun _ _ => 0
  | r + 1, out => fun A s => TT 1 1 true out 0 1 e (RA e θ a r out.sw) A s +
      (vr out e (YY out.sw e θ a r) A s + vr out e (YY out.sw e θ (-a) r) A s)

/-- The sum of the variances, seen from the first update. -/
noncomputable def RR (out : Way) (e : Bool) (θ a : ℝ) (r : ℕ) :
    (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ := RA e θ a r out

lemma RR_succ (out : Way) (e : Bool) (θ a : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : RR out e θ a (r + 1) A s =
      TT 1 1 true out 0 1 e (RR out.sw e θ a r) A s +
        (vr out e (YY out.sw e θ a r) A s + vr out e (YY out.sw e θ (-a) r) A s) := rfl

lemma RR_nonneg (hn : 3 ≤ n) (out : Way) {e : Bool} (θ a : ℝ) (r : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s → 0 ≤ RR out e θ a r A s := by
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  induction r generalizing out with
  | zero => intro A s _; exact le_rfl
  | succ r ih =>
    intro A s h
    exact add_nonneg (TT_nonneg (by omega) zero_le_one zero_le_one hcl (ih out.sw hcl) h)
      (add_nonneg (vr_nonneg hn out _ h) (vr_nonneg hn out _ h))

/-- The potential. -/
noncomputable def Ph (out : Way) (e : Bool) (θ a z : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  max (YY out e θ a r A s - z) 0 ^ 2 + (max (z - YY out e θ (-a) r A s) 0 ^ 2 + RR out e θ a r A s)

lemma Ph_step (hn : 16 ≤ n) (hnM : n ≤ M) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) (out : Way)
    {a : ℝ} (ha : a = 10 ^ 9 * (1 + 1 / θ)) (z : ℝ) (r : ℕ) {e : Bool}
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    TT 1 1 true out 0 1 e (Ph out.sw e θ a z r) A s ≤ Ph out e θ a z (r + 1) A s := by
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have h2 := XX_true hn hnM h0 h1 out r h
  rw [← ha, abs_le] at h2
  have e1 : ∀ a', TT 1 1 true out 0 1 e (YY out.sw e θ a' r) A s =
      TT 1 1 true out 0 1 e (XX out.sw r) A s +
        a' * TT 1 1 true out 0 1 e (occ out.sw e r (fx θ)) A s := by
    intro a'
    rw [← TT_mul, ← TT_add]; rfl
  have e2 : occ out e (r + 1) (fx θ) A s = TT 0 1 true out 0 1 e (fx θ) A s +
      TT 1 1 true out 0 1 e (occ out.sw e r (fx θ)) A s := by rw [occ_succ]
  have h3 := pos_part hn3 out (YY out.sw e θ a r) z h (m := YY out e θ a (r + 1) A s) (by
    rw [e1]; unfold YY; rw [e2]; linarith [h2.2])
  have h4 := neg_part hn3 out (YY out.sw e θ (-a) r) z h (m := YY out e θ (-a) (r + 1) A s) (by
    rw [e1]; unfold YY; rw [e2]; linarith [h2.1])
  have e3 : TT 1 1 true out 0 1 e (Ph out.sw e θ a z r) A s =
      TT 1 1 true out 0 1 e (fun A s => max (YY out.sw e θ a r A s - z) 0 ^ 2) A s +
      (TT 1 1 true out 0 1 e (fun A s => max (z - YY out.sw e θ (-a) r A s) 0 ^ 2) A s +
        TT 1 1 true out 0 1 e (RR out.sw e θ a r) A s) := by
    rw [← TT_add, ← TT_add]; rfl
  rw [e3]
  unfold Ph
  have e4 : RR out e θ a (r + 1) A s = TT 1 1 true out 0 1 e (RR out.sw e θ a r) A s +
      (vr out e (YY out.sw e θ a r) A s + vr out e (YY out.sw e θ (-a) r) A s) := rfl
  rw [e4]
  linarith

end Coin
