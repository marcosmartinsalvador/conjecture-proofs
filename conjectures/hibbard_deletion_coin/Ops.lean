import conjectures.hibbard_deletion_coin.After
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Working with updates of the textbook rule. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- To compare two averages after an update, compare them wherever the update can lead. -/
lemma TT_mono (hn : 2 ≤ n) {κ0 κ1 : ℝ} (h0 : 0 ≤ κ0) (h1 : 0 ≤ κ1) {tr : Bool} {out : Way}
    {u v : ι} {e : Bool} {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s)
    (hf : ∀ j ∉ slots n s, B (update A j univ) s ≤ B' (update A j univ) s)
    (hh : ∀ a b A3 zp zm zv, L3 (s a).loc (s v).loc e A A3 zp zm zv →
      B (update A3 (slot n (s a).loc) univ) (stt tr out u v e (slot n (s a).loc) b zp zm zv s) ≤
      B' (update A3 (slot n (s a).loc) univ) (stt tr out u v e (slot n (s a).loc) b zp zm zv s)) :
    TT κ0 κ1 tr out u v e B A s ≤ TT κ0 κ1 tr out u v e B' A s := by
  unfold TT
  gcongr with j _
  split_ifs with hj
  · have h3 := hj.choose_spec
    refine rv_mono hn h.ne (h.occ _) (h.occ v) fun A3 zp zm zv hl => ?_
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (out.wt_nonneg _)
    gcongr
    have := hh _ b _ _ _ _ hl
    rwa [h3] at this
  · exact mul_le_mul_of_nonneg_left (hf j fun hh => hj (mem_slots.1 hh)) h0

/-- A bound for the average after an update, slot by slot. -/
lemma TT_le {κ0 κ1 : ℝ} {tr : Bool} {out : Way} {u v : ι} {e : Bool}
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} {w : Fin n → ℝ} {x : ℝ}
    (hf : ∀ j ∉ slots n s, κ0 * B (update A j univ) s ≤ w j)
    (hh : ∀ a, rv (s a).loc (s v).loc e A (fun A3 zp zm zv =>
      ∑ b, out.wt (b == e) * ((if isC u v e (slot n (s a).loc) b zp zm s then κ1 else κ0) *
        B (update A3 (slot n (s a).loc) univ)
          (stt tr out u v e (slot n (s a).loc) b zp zm zv s))) ≤ x) :
    TT κ0 κ1 tr out u v e B A s ≤ (∑ j ∈ (slots n s)ᶜ, w j + (slots n s).card * x) / n := by
  unfold TT
  gcongr
  rw [← sum_compl_add_sum (slots n s), ← nsmul_eq_mul, ← sum_const]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
  · rw [mem_compl] at hj
    rw [dif_neg (fun h => hj (mem_slots.2 h))]
    exact hf j hj
  · rw [dif_pos (mem_slots.1 hj)]
    have h3 := (mem_slots.1 hj).choose_spec
    have h4 := hh (mem_slots.1 hj).choose
    rw [h3] at h4
    exact h4

/-- The same from below. -/
lemma le_TT {κ0 κ1 : ℝ} {tr : Bool} {out : Way} {u v : ι} {e : Bool}
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} {w : Fin n → ℝ}
    (hf : ∀ j ∉ slots n s, w j ≤ κ0 * B (update A j univ) s)
    (hh : ∀ a, w (slot n (s a).loc) ≤ rv (s a).loc (s v).loc e A (fun A3 zp zm zv =>
      ∑ b, out.wt (b == e) * ((if isC u v e (slot n (s a).loc) b zp zm s then κ1 else κ0) *
        B (update A3 (slot n (s a).loc) univ)
          (stt tr out u v e (slot n (s a).loc) b zp zm zv s)))) :
    (∑ j, w j) / n ≤ TT κ0 κ1 tr out u v e B A s := by
  unfold TT
  gcongr with j _
  split_ifs with hj
  · have h3 := hj.choose_spec
    have h4 := hh hj.choose
    rw [h3] at h4
    exact h4
  · exact hf j fun h => hj (mem_slots.1 h)

/-- A class of states that the updates do not leave. -/
structure Cl (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop) : Prop where
  ok : ∀ {A s}, P A s → Ok A s
  fresh : ∀ {A s}, P A s → ∀ j ∉ slots n s, P (update A j univ) s
  hop : ∀ {A s}, P A s → ∀ a b A3 zp zm zv, L3 (s a).loc (s v).loc e A A3 zp zm zv →
    P (update A3 (slot n (s a).loc) univ) (stt tr out u v e (slot n (s a).loc) b zp zm zv s)

lemma TT_class (hn : 2 ≤ n) {κ0 κ1 : ℝ} (h0 : 0 ≤ κ0) (h1 : 0 ≤ κ1) {tr : Bool}
    {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl tr out u v e P)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} (hB : ∀ A s, P A s → B A s ≤ B' A s)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : P A s) :
    TT κ0 κ1 tr out u v e B A s ≤ TT κ0 κ1 tr out u v e B' A s :=
  TT_mono hn h0 h1 (hP.ok h) (fun j hj => hB _ _ (hP.fresh h j hj))
    fun a b A3 zp zm zv hl => hB _ _ (hP.hop h a b A3 zp zm zv hl)

lemma TT_iter_class (hn : 2 ≤ n) {κ0 κ1 : ℝ} (h0 : 0 ≤ κ0) (h1 : 0 ≤ κ1) {tr : Bool}
    {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl tr out u v e P) (k : ℕ)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} (hB : ∀ A s, P A s → B A s ≤ B' A s) :
    ∀ A s, P A s → (itr (fun o => TT κ0 κ1 tr o u v e) out k B) A s ≤ (itr (fun o => TT κ0 κ1 tr o u v e) out k B') A s := by
  induction k generalizing out with
  | zero => exact hB
  | succ k ih =>
    intro A s h
    rw [itr_succ, itr_succ]
    exact TT_class hn h0 h1 hP (ih (out := out.sw) hP) h

/-- A bound that one update keeps. -/
lemma TT_iter_le (hn : 2 ≤ n) {κ0 κ1 : ℝ} (h0 : 0 ≤ κ0) (h1 : 0 ≤ κ1) {tr : Bool}
    {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl tr out u v e P)
    {B : ℕ → (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (hB : ∀ o : Way, o.out = out.out → ∀ r A s, P A s →
      TT κ0 κ1 tr o u v e (B r) A s ≤ B (r + 1) A s) (k : ℕ) :
    ∀ A s, P A s → (itr (fun o => TT κ0 κ1 tr o u v e) out k (B 0)) A s ≤ B k A s := by
  induction k generalizing out with
  | zero => intro A s _; exact le_rfl
  | succ k ih =>
    intro A s h
    rw [itr_succ]
    exact (TT_class hn h0 h1 hP (ih (out := out.sw) hP hB) h).trans (hB out rfl k A s h)

lemma cl_ok (hn : 3 ≤ n) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool) :
    Cl (n := n) (M := M) tr out u v e fun A s => Ok A s ∧ Wf s where
  ok h := h.1
  fresh h j hj := ⟨h.1.fresh fun hh => hj (mem_slots.2 hh), h.2⟩
  hop h a b _ _ _ _ hl := ⟨h.1.stt hn tr out b hl, h.2.stt tr out u v e _ b _ _ _⟩

lemma TT_iter_add (κ0 κ1 : ℝ) (tr : Bool) (out : Way) (u v : ι) (e : Bool) (k : ℕ)
    (B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) :
    itr (fun o => TT κ0 κ1 tr o u v e) out k (fun A s => B A s + B' A s) = fun A s =>
      (itr (fun o => TT κ0 κ1 tr o u v e) out k B) A s + (itr (fun o => TT κ0 κ1 tr o u v e) out k B') A s := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih =>
    funext A s
    rw [itr_succ, ih, TT_add, itr_succ, itr_succ]

lemma TT_iter_mul (κ0 κ1 : ℝ) (tr : Bool) (out : Way) (u v : ι) (e : Bool) (k : ℕ) (r : ℝ)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) :
    itr (fun o => TT κ0 κ1 tr o u v e) out k (fun A s => r * B A s) = fun A s =>
      r * (itr (fun o => TT κ0 κ1 tr o u v e) out k B) A s := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih =>
    funext A s
    rw [itr_succ, ih, TT_mul, itr_succ]

lemma TT_iter_const (r : ℝ) (tr : Bool) (out : Way) (u v : ι) (e : Bool) (k : ℕ) :
    itr (fun o => TT (n := n) (M := M) 1 1 tr o u v e) out k (fun _ _ => r) = fun _ _ => r := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih =>
    funext A s
    rw [itr_succ, ih, TT_const]

lemma TT_nonneg (hn : 2 ≤ n) {κ0 κ1 : ℝ} (h0 : 0 ≤ κ0) (h1 : 0 ≤ κ1) {tr : Bool}
    {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl tr out u v e P)
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} (hB : ∀ A s, P A s → 0 ≤ B A s)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : P A s) :
    0 ≤ TT κ0 κ1 tr out u v e B A s := by
  have h2 := TT_class hn h0 h1 hP (B := fun _ _ => 0 * 0) (B' := B) (by simpa using hB) h
  rw [TT_mul κ0 κ1 tr out u v e 0 (fun _ _ => 0)] at h2
  simpa using h2

lemma TT_iter_nonneg (hn : 2 ≤ n) {κ0 κ1 : ℝ} (h0 : 0 ≤ κ0) (h1 : 0 ≤ κ1) {tr : Bool}
    {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl tr out u v e P)
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} (hB : ∀ A s, P A s → 0 ≤ B A s) (k : ℕ) :
    ∀ A s, P A s → 0 ≤ (itr (fun o => TT κ0 κ1 tr o u v e) out k B) A s := by
  induction k generalizing out with
  | zero => exact hB
  | succ k ih =>
    intro A s h
    rw [itr_succ]
    exact TT_nonneg hn h0 h1 hP (ih (out := out.sw) hP) h

/-- Smaller weights give less, for functions that are not negative. -/
lemma TT_weight (hn : 2 ≤ n) {κ0 κ1 κ1' : ℝ} (h1 : κ1 ≤ κ1') {tr : Bool}
    {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl tr out u v e P)
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} (hB : ∀ A s, P A s → 0 ≤ B A s)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : P A s) :
    TT κ0 κ1 tr out u v e B A s ≤ TT κ0 κ1' tr out u v e B A s := by
  unfold TT
  gcongr with j _
  split_ifs with hj
  · have h3 := hj.choose_spec
    refine rv_mono hn (hP.ok h).ne ((hP.ok h).occ _) ((hP.ok h).occ v) fun A3 zp zm zv hl => ?_
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (out.wt_nonneg _)
    gcongr
    · have := hB _ _ (hP.hop h _ b _ _ _ _ hl)
      rwa [h3] at this
    · split_ifs
      · exact h1
      · exact le_rfl
  · exact le_rfl

/-! ### Averages of functions of all keys -/

/-- The average of `F` over the unknown keys and over `w` updates. -/
noncomputable def EE (κ1 : ℝ) (out : Way) (u v : ι) (e : Bool) (w : ℕ)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) : ℝ :=
  cav A fun c => (itr (fun o => QQ 1 κ1 true o u v e) out w F) c s

lemma EE_succ (hn : 2 ≤ n) (κ1 : ℝ) (out : Way) (u v : ι) (e : Bool) (w : ℕ)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) : EE κ1 out u v e (w + 1) F A s =
      TT 1 κ1 true out u v e (EE κ1 out.sw u v e w F) A s := by
  unfold EE
  simp only [itr_succ]
  exact cav_QQ hn 1 κ1 true out u v e _ h

lemma EE_le (hn : 2 ≤ n) {κ1 : ℝ} (h1 : 0 ≤ κ1) {out : Way} {u v : ι} {e : Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl true out u v e P)
    {F : (Fin n → Fin M) → (ι → Walker) → ℝ}
    {H : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (hF : ∀ A s, P A s → cav A (fun c => F c s) ≤ H A s) (k : ℕ) :
    ∀ A s, P A s → EE κ1 out u v e k F A s ≤ (itr (fun o => TT 1 κ1 true o u v e) out k H) A s := by
  induction k generalizing out with
  | zero => exact hF
  | succ k ih =>
    intro A s h
    rw [itr_succ, EE_succ hn κ1 out u v e k F (hP.ok h)]
    exact TT_class hn zero_le_one h1 hP (ih (out := out.sw) hP) h

omit [Fintype ι] in
/-- The fair move is the move of the first version. -/
lemma QQ_fair (out : Way) (u v : ι) (e : Bool) (F : (Fin n → Fin M) → (ι → Walker) → ℝ) :
    QQ 1 1 false out u v e F = Q out F := by
  funext c s
  unfold QQ Q
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [stt, Bool.false_eq_true, false_and, if_false, ite_self, one_mul, mvf,
    Fintype.sum_bool, if_true]
  cases e
  · simp only [sg, Bool.not_false, if_true, Bool.false_eq_true, if_false, neg_mul, one_mul, neg_neg,
      Bool.true_beq, Bool.false_beq]
    rw [add_comm]
  · simp only [sg, Bool.not_true, if_true, Bool.false_eq_true, if_false, neg_mul, one_mul,
      Bool.true_beq, Bool.false_beq]

lemma TT_fair (hn : 2 ≤ n) (out : Way) (u v : ι) (e : Bool) (w : ℕ)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) : TT 1 1 false out u v e (E out.sw w F) A s = E out (w + 1) F A s := by
  have h1 := cav_QQ hn 1 1 false out u v e (itr Q out.sw w F) h
  rw [QQ_fair] at h1
  unfold E
  rw [← h1]
  simp only [itr_succ]

/-! ### What is known stays bounded -/

lemma exp_top {x t ρ : ℝ} (ht : 0 ≤ t) (hx : x = Real.exp t) (hρ : 0 ≤ ρ) :
    x * (ρ + 1 - t / 2) ≤ (ρ + 1) * Real.exp (2 * (ρ + 1)) := by
  subst hx
  by_cases h2 : 2 * (ρ + 1) ≤ t
  · have h3 : Real.exp t * (ρ + 1 - t / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have : 0 ≤ (ρ + 1) * Real.exp (2 * (ρ + 1)) := by positivity
    linarith
  · push Not at h2
    have h3 : Real.exp t ≤ Real.exp (2 * (ρ + 1)) := by gcongr
    calc Real.exp t * (ρ + 1 - t / 2) ≤ Real.exp t * (ρ + 1) := by gcongr; linarith
      _ ≤ Real.exp (2 * (ρ + 1)) * (ρ + 1) := by gcongr
      _ = _ := by ring

/-- Refreshing the free slots. -/
lemma sum_free_exp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : ∑ j ∈ (slots n s)ᶜ, Real.exp (θ * (DD A s - cj A j)) ≤
      Real.exp (θ * DD A s) * (n - (slots n s).card - θ * DD A s / 2) := by
  have hE := Real.exp_pos (θ * DD A s)
  have h3 : ∑ j ∈ (slots n s)ᶜ, Real.exp (θ * (DD A s - cj A j)) ≤
      ∑ j ∈ (slots n s)ᶜ, Real.exp (θ * DD A s) * (1 - θ * cj A j / 2) := by
    refine sum_le_sum fun j _ => ?_
    have h4 := cj_nonneg A j
    have h5 := cj_le_one A j
    have h6 := exp_neg_le (mul_nonneg h0 h4) (by nlinarith)
    have h7 : θ * (DD A s - cj A j) = θ * DD A s + -(θ * cj A j) := by ring
    rw [h7, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h6 hE.le
  refine h3.trans (le_of_eq ?_)
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl_slots, ← sum_div,
    ← mul_sum, mul_one]
  rfl

/-- The three searches, seen from the new places. -/
lemma rv_exp' {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hn : 2 ≤ n) {tr : Bool} {out : Way}
    {u v : ι} {e : Bool} {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (a : ι) :
    rv (s a).loc (s v).loc e A (fun A3 zp zm zv => ∑ b, out.wt (b == e) *
      Real.exp (θ * DD (update A3 (slot n (s a).loc) univ)
        (stt tr out u v e (slot n (s a).loc) b zp zm zv s))) ≤ 36 * Real.exp (θ * DD A s) := by
  have h2 := rv_exp h0 h1 hn (s := s) (y := (s v).loc) (e := e) h.ne (h.occ a)
  have h3 : Real.exp (θ * 3) ≤ 4.5 := by
    have h4 : Real.exp (θ * 3) ≤ Real.exp (3 / 2) := by gcongr; linarith
    have h5 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h6 := Real.exp_one_lt_d9
    have h7 := Real.exp_pos (3 / 2)
    have h8 : Real.exp 1 ^ 3 < 2.72 ^ 3 := by gcongr; linarith
    nlinarith
  calc _ ≤ rv (s a).loc (s v).loc e A (fun A3 zp zm zv =>
        4.5 * Real.exp (θ * D3 A3 s (s a).loc (s v).loc e zp zm zv)) := by
        refine rv_mono hn h.ne (h.occ a) (h.occ v) fun A3 zp zm zv _ => ?_
        have h4 : ∀ b, Real.exp (θ * DD (update A3 (slot n (s a).loc) univ)
            (stt tr out u v e (slot n (s a).loc) b zp zm zv s)) ≤
            4.5 * Real.exp (θ * D3 A3 s (s a).loc (s v).loc e zp zm zv) := by
          intro b
          have h5 := (DD_stt (A3 := A3) h tr out u v a e b zp zm zv).2
          calc _ ≤ Real.exp (θ * 3 + θ * D3 A3 s (s a).loc (s v).loc e zp zm zv) := by
                rw [← mul_add, add_comm]; gcongr
            _ ≤ _ := by rw [Real.exp_add]; gcongr
        exact out.sum_le' e h4
    _ ≤ _ := by rw [rv_mul]; linarith

/-- The constant of the next lemma, for `r` walkers. -/
noncomputable def Kq (r : ℕ) : ℝ := (36 * r + 1) * Real.exp (2 * (36 * r + 1))

lemma Kq_ge (r : ℕ) : 1 ≤ Kq r := by
  unfold Kq
  have h1 : (1 : ℝ) ≤ 36 * r + 1 := by have : (0 : ℝ) ≤ r := by positivity
                                       linarith
  have h2 : 1 ≤ Real.exp (2 * (36 * (r : ℝ) + 1)) := Real.one_le_exp (by positivity)
  nlinarith

lemma TT_exp (hn : 2 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1 / 2) {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    TT 1 1 tr out u v e (fun A s => Real.exp (θ * DD A s)) A s ≤
      Real.exp (θ * DD A s) + (Kq (Fintype.card ι) - Real.exp (θ * DD A s)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := TT_le (κ0 := 1) (κ1 := 1) (tr := tr) (out := out) (u := u) (v := v) (e := e)
    (B := fun A s => Real.exp (θ * DD A s)) (A := A) (s := s)
    (w := fun j => Real.exp (θ * (DD A s - cj A j))) (x := 36 * Real.exp (θ * DD A s))
    (fun j hj => by rw [one_mul, DD_fresh hj])
    (fun a => by simp only [ite_self, one_mul]; exact rv_exp' h0 h1 hn h a)
  refine h2.trans ?_
  have h3 := sum_free_exp h0 h1 A s
  have hE := Real.exp_pos (θ * DD A s)
  have h9 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  have h10 := exp_top (x := Real.exp (θ * DD A s)) (mul_nonneg h0 (DD_nonneg A s)) rfl
    (ρ := 36 * (Fintype.card ι : ℝ)) (by positivity)
  have h11 : (∑ j ∈ (slots n s)ᶜ, Real.exp (θ * (DD A s - cj A j)) +
      (slots n s).card * (36 * Real.exp (θ * DD A s))) ≤
      n * Real.exp (θ * DD A s) + (Kq (Fintype.card ι) - Real.exp (θ * DD A s)) := by
    unfold Kq
    have := mul_le_mul_of_nonneg_left h9 hE.le
    have h12 : 0 ≤ ((slots n s).card : ℝ) * Real.exp (θ * DD A s) := by positivity
    nlinarith
  calc _ ≤ (n * Real.exp (θ * DD A s) + (Kq (Fintype.card ι) - Real.exp (θ * DD A s))) / n := by
        gcongr
    _ = _ := by field_simp

lemma one_sub_inv' (n : ℕ) [NeZero n] : (0 : ℝ) ≤ 1 - 1 / n ∧ 1 - 1 / (n : ℝ) ≤ 1 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  refine ⟨by rw [sub_nonneg, div_le_one h0]; exact h1, ?_⟩
  have : (0 : ℝ) ≤ 1 / n := by positivity
  linarith

lemma TT_iter_exp (hn : 3 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (k : ℕ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) (hw : Wf s) :
    (itr (fun o => TT 1 1 tr o u v e) out k fun A s => Real.exp (θ * DD A s)) A s ≤
      (1 - 1 / (n : ℝ)) ^ k * Real.exp (θ * DD A s) + Kq (Fintype.card ι) := by
  have hq := one_sub_inv' n
  have hK := Kq_ge (Fintype.card ι)
  have := TT_iter_le (by omega) zero_le_one zero_le_one (cl_ok hn tr out u v e)
    (B := fun k A s => (1 - 1 / (n : ℝ)) ^ k * Real.exp (θ * DD A s) +
      Kq (Fintype.card ι) * (1 - (1 - 1 / (n : ℝ)) ^ k)) (fun o _ r A s hs => ?_) k A s ⟨h, hw⟩
  · simp only [pow_zero, one_mul, sub_self, mul_zero, add_zero] at this
    refine this.trans ?_
    have := pow_nonneg hq.1 k
    nlinarith
  · have h3 := TT_exp (tr := tr) (by omega : 2 ≤ n) o u v e h0 h1 hs.1
    rw [TT_add, TT_const, TT_mul]
    have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hq.1 r)
    refine (add_le_add_left h4 _).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

end Coin
