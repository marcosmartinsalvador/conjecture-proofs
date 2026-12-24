import conjectures.hibbard_deletion_coin.Two

/-! What is known fades: exponential moments after many updates. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponential of what is known. -/
noncomputable def fx (θ : ℝ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) : ℝ :=
  Real.exp (θ * DD A s)

omit [DecidableEq ι] in
lemma fx_pos (θ : ℝ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) : 0 < fx θ A s :=
  Real.exp_pos _

omit [DecidableEq ι] in
lemma one_le_fx {θ : ℝ} (h : 0 ≤ θ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    1 ≤ fx θ A s := Real.one_le_exp (mul_nonneg h (DD_nonneg A s))

lemma TT_fx_sum (hn : 2 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    TT 1 1 tr out u v e (fx θ) A s ≤
      fx θ A s * (1 + (36 * Fintype.card ι - θ * DD A s / 2) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := TT_le (κ0 := 1) (κ1 := 1) (tr := tr) (out := out) (u := u) (v := v) (e := e)
    (B := fx θ) (A := A) (s := s)
    (w := fun j => Real.exp (θ * (DD A s - cj A j))) (x := 36 * Real.exp (θ * DD A s))
    (fun j hj => by unfold fx; rw [one_mul, DD_fresh hj])
    (fun a => by simp only [ite_self, one_mul]; exact rv_exp' h0 h1 hn h a)
  refine h2.trans ?_
  have h3 := sum_free_exp h0 h1 A s
  have hE := fx_pos θ A s
  have h9 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  have h11 : (∑ j ∈ (slots n s)ᶜ, Real.exp (θ * (DD A s - cj A j)) +
      (slots n s).card * (36 * Real.exp (θ * DD A s))) ≤
      fx θ A s * (n + (36 * Fintype.card ι - θ * DD A s / 2)) := by
    unfold fx at hE ⊢
    have := mul_le_mul_of_nonneg_left h9 hE.le
    have h12 : 0 ≤ ((slots n s).card : ℝ) * Real.exp (θ * DD A s) := by positivity
    nlinarith
  calc _ ≤ (fx θ A s * (n + (36 * Fintype.card ι - θ * DD A s / 2))) / n := by gcongr
    _ = _ := by field_simp

/-- One update: a constant factor, but a smaller exponent. -/
lemma TT_decay (hn : 2 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    TT 1 1 tr out u v e (fx θ) A s ≤
      Real.exp (36 * Fintype.card ι / n) * fx (θ * (1 - 1 / (2 * n))) A s := by
  refine (TT_fx_sum hn out u v e h0 h1 h).trans ?_
  have h3 := Real.add_one_le_exp ((36 * Fintype.card ι - θ * DD A s / 2) / (n : ℝ))
  calc _ ≤ fx θ A s * Real.exp ((36 * Fintype.card ι - θ * DD A s / 2) / (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (fx_pos _ _ _).le
    _ = _ := by
        unfold fx
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring

lemma q_mem (n : ℕ) [NeZero n] : (0 : ℝ) ≤ 1 - 1 / (2 * n) ∧ 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  constructor <;> linarith

lemma TT_iter_decay (hn : 3 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (k : ℕ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) (hw : Wf s) :
    (itr (fun o => TT 1 1 tr o u v e) out k (fx θ)) A s ≤
      Real.exp (36 * Fintype.card ι / n) ^ k * fx (θ * (1 - 1 / (2 * n)) ^ k) A s := by
  have hq := q_mem n
  have := TT_iter_le (by omega) zero_le_one zero_le_one (cl_ok hn tr out u v e)
    (B := fun k A s => Real.exp (36 * Fintype.card ι / n) ^ k * fx (θ * (1 - 1 / (2 * n)) ^ k) A s)
    (fun o _ r A s hs => ?_) k A s ⟨h, hw⟩
  · simpa using this
  · have h2 : θ * (1 - 1 / (2 * (n : ℝ))) ^ r ≤ θ := mul_le_of_le_one_right h0 (pow_le_one₀ hq.1 hq.2)
    have h3 := TT_decay (tr := tr) (by omega : 2 ≤ n) o u v e
      (mul_nonneg h0 (pow_nonneg hq.1 r)) (h2.trans h1) hs.1
    rw [TT_mul]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ, pow_succ]
    simp only [mul_assoc]

/-- After `S n` updates only a small power of the first exponential is left. -/
lemma TT_late (hn : 3 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ θ' : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (h0' : 0 ≤ θ') (h1' : θ' ≤ 1 / 2) {S : ℕ}
    (hS : θ * Real.exp (-(S / 2)) ≤ θ') {k : ℕ} (hk : n * S ≤ k) {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s) (hw : Wf s) :
    (itr (fun o => TT 1 1 tr o u v e) out k (fx θ)) A s ≤
      Real.exp (36 * Fintype.card ι * S) * (fx θ' A s + Kq (Fintype.card ι)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hq := q_mem n
  have hq' := one_sub_inv' n
  have h2 : ∀ (out : Way) (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s ∧ Wf s →
      (itr (fun o => TT 1 1 tr o u v e) out (n * S) (fx θ)) A s ≤
      Real.exp (36 * Fintype.card ι * S) * fx θ' A s := by
    intro out A s hs
    refine (TT_iter_decay hn out u v e h0 h1 _ hs.1 hs.2).trans ?_
    have h3 : Real.exp (36 * Fintype.card ι / n) ^ (n * S) = Real.exp (36 * Fintype.card ι * S) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold fx
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (DD_nonneg A s))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h0) hS
    have h4 : 1 - 1 / (2 * (n : ℝ)) ≤ Real.exp (-(1 / (2 * n))) := by
      have := Real.add_one_le_exp (-(1 / (2 * (n : ℝ)))); linarith
    calc (1 - 1 / (2 * (n : ℝ))) ^ (n * S) ≤ Real.exp (-(1 / (2 * n))) ^ (n * S) :=
          pow_le_pow_left₀ hq.1 h4 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, itr_add]
  refine (TT_iter_class (by omega) zero_le_one zero_le_one (cl_ok hn tr out u v e) m
    (h2 (out.at m)) A s ⟨h, hw⟩).trans ?_
  rw [TT_iter_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (TT_iter_exp hn out u v e h0' h1' m h hw).trans ?_
  have h5 := pow_le_one₀ (n := m) hq'.1 hq'.2
  have h6 := fx_pos θ' A s
  unfold fx at h6 ⊢
  nlinarith

/-- The constant that pays for a decay of rate `R`. -/
noncomputable def Kd (r : ℕ) (R : ℝ) : ℝ := (36 * r + R) * Real.exp (2 * (36 * r + R))

lemma Kd_nonneg (r : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ Kd r R := by unfold Kd; positivity

lemma TT_fx_rate (hn : 2 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ R : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hR : 1 ≤ R) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) : TT 1 1 tr out u v e (fx θ) A s ≤
      fx θ A s + (Kd (Fintype.card ι) R - R * fx θ A s) / n := by
  refine (TT_fx_sum hn out u v e h0 h1 h).trans ?_
  have h2 := exp_top (x := fx θ A s) (mul_nonneg h0 (DD_nonneg A s)) rfl
    (ρ := 36 * (Fintype.card ι : ℝ) + R - 1)
    (by have : (0 : ℝ) ≤ Fintype.card ι := by positivity
        linarith)
  have h3 : fx θ A s * (36 * Fintype.card ι - θ * DD A s / 2) ≤
      Kd (Fintype.card ι) R - R * fx θ A s := by
    unfold Kd
    simp only [sub_add_cancel] at h2
    linarith
  calc _ = fx θ A s + fx θ A s * (36 * Fintype.card ι - θ * DD A s / 2) / n := by ring
    _ ≤ _ := by gcongr

/-- The time average of the exponential. -/
lemma sum_fx (hn : 3 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ R : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hR : 1 ≤ R) (m : ℕ) {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s) (hw : Wf s) :
    ∑ k ∈ range m, (itr (fun o => TT 1 1 tr o u v e) out k (fx θ)) A s / n ≤
      fx θ A s / R + Kd (Fintype.card ι) R / R * (m / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hR0 : 0 < R := by linarith
  have h2 : ∀ m : ℕ, (itr (fun o => TT 1 1 tr o u v e) out m (fx θ)) A s +
      R * ∑ k ∈ range m, (itr (fun o => TT 1 1 tr o u v e) out k (fx θ)) A s / n ≤
      fx θ A s + Kd (Fintype.card ι) R * (m / n) := by
    intro m
    induction m with
    | zero => simp [itr_zero]
    | succ m ih =>
      have h3 := TT_iter_class (by omega) zero_le_one zero_le_one (cl_ok hn tr out u v e) m
        (B := TT 1 1 tr (out.at m) u v e (fx θ))
        (B' := fun A s => (1 - R / n) * fx θ A s + Kd (Fintype.card ι) R / n) (fun A s hs => by
          refine (TT_fx_rate (by omega) (out.at m) u v e h0 h1 hR hs.1).trans (le_of_eq ?_)
          ring) A s ⟨h, hw⟩
      rw [TT_iter_add, TT_iter_mul, TT_iter_const,
        ← itr_last (fun o => TT 1 1 tr o u v e)] at h3
      rw [sum_range_succ]
      push_cast
      have h4 : Kd (Fintype.card ι) R * ((m + 1) / n) =
        Kd (Fintype.card ι) R * (m / n) + Kd (Fintype.card ι) R / n := by ring
      have h5 : R * ((itr (fun o => TT 1 1 tr o u v e) out m (fx θ)) A s / n) =
        R / n * (itr (fun o => TT 1 1 tr o u v e) out m (fx θ)) A s := by ring
      rw [h4, mul_add, h5]
      linarith
  have h6 : 0 ≤ (itr (fun o => TT 1 1 tr o u v e) out m (fx θ)) A s :=
    TT_iter_nonneg (by omega) zero_le_one zero_le_one (cl_ok hn tr out u v e)
      (fun A s _ => (fx_pos θ A s).le) m A s ⟨h, hw⟩
  have h7 : ∑ k ∈ range m, (itr (fun o => TT 1 1 tr o u v e) out k (fx θ)) A s / n ≤
      (fx θ A s + Kd (Fintype.card ι) R * (m / n)) / R := by
    rw [le_div_iff₀ hR0]; linarith [h2 m]
  refine h7.trans (le_of_eq ?_)
  ring

/-- A contact is rare, whatever is known then. -/
lemma TC_fx (hn : 2 ≤ n) {tr : Bool} (out : Way) (u v : ι) (e : Bool) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1 / 2) {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    TT 0 1 tr out u v e (fx θ) A s ≤ 36 * Fintype.card ι * fx θ A s / n := by
  have h2 := TT_le (κ0 := 0) (κ1 := 1) (tr := tr) (out := out) (u := u) (v := v) (e := e)
    (B := fx θ) (A := A) (s := s) (w := fun _ => 0) (x := 36 * Real.exp (θ * DD A s))
    (fun j hj => by rw [zero_mul])
    (fun a => by
      refine le_trans (rv_mono hn h.ne (h.occ a) (h.occ v) fun A3 zp zm zv _ => ?_)
        (rv_exp' h0 h1 hn h a (tr := tr) (out := out) (u := u) (v := v) (e := e))
      refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (out.wt_nonneg _)
      have := fx_pos θ (update A3 (slot n (s a).loc) univ)
        (stt tr out u v e (slot n (s a).loc) b zp zm zv s)
      unfold fx at this ⊢
      split_ifs <;> linarith)
  refine h2.trans ?_
  rw [sum_const_zero, zero_add]
  have h9 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  have hE := fx_pos θ A s
  unfold fx at hE ⊢
  gcongr ?_ / _
  nlinarith

omit [NeZero n] [NeZero M] [Fintype ι] [DecidableEq ι] in
lemma D_split (S S' : Finset (Fin n)) (h : S ⊆ S') (A : Fin n → Finset (Fin M)) :
    D S A ≤ D S' A + (S'.card - S.card) := by
  unfold D
  have h1 : Sᶜ = S'ᶜ ∪ (S' \ S) := by
    ext i; simp only [mem_compl, mem_union, mem_sdiff]
    constructor
    · intro hi; by_cases h2 : i ∈ S' <;> tauto
    · rintro (hi | hi)
      · exact fun h2 => hi (h h2)
      · exact hi.2
  have h2 : Disjoint S'ᶜ (S' \ S) := by
    rw [disjoint_left]; intro i hi hi'; exact (mem_compl.1 hi) (mem_sdiff.1 hi').1
  rw [h1, sum_union h2]
  have h3 : ∑ i ∈ S' \ S, cj A i ≤ ((S' \ S).card : ℝ) := by
    calc _ ≤ ∑ i ∈ S' \ S, (1 : ℝ) := sum_le_sum fun i _ => cj_le_one A i
      _ = _ := by simp
  have h4 : ((S' \ S).card : ℝ) = S'.card - S.card := by
    rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  linarith

/-- An update forgets at most a constant when a known key is deleted. -/
lemma DD_le_after {A A3 : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (tr : Bool)
    (out : Way) (u v a : ι) (e b : Bool) (zp zm zv : ℕ)
    (hl : L3 (s a).loc (s v).loc e A A3 zp zm zv) :
    DD A s ≤ DD (update A3 (slot n (s a).loc) univ)
      (stt tr out u v e (slot n (s a).loc) b zp zm zv s) + 3 := by
  have h1 := (DD_stt (A3 := A3) h tr out u v a e b zp zm zv).1
  have h2 : D (S3 s (s a).loc (s v).loc e zp zm zv) A ≤ D3 A3 s (s a).loc (s v).loc e zp zm zv := by
    obtain ⟨A1, A2, hp, hm, hv⟩ := hl.ex
    exact D_mono_sub (fun i => ((hv.sub i).trans (hm.sub i)).trans (hp.sub i)) _
  have h3 := D_split _ _ (slots_sub_S3 (n := n) s (s a).loc (s v).loc e zp zm zv) A
  have h4 : ((S3 (n := n) s (s a).loc (s v).loc e zp zm zv).card : ℝ) ≤ (slots n s).card + 3 := by
    unfold S3
    have := (card_insert_le (slot n ((s v).loc + sg e * zv)) (insert (slot n ((s a).loc + sg (!e) * zm))
      (insert (slot n ((s a).loc + sg e * zp)) (slots n s))))
    have h5 := (card_insert_le (slot n ((s a).loc + sg (!e) * zm))
      (insert (slot n ((s a).loc + sg e * zp)) (slots n s)))
    have h6 := card_insert_le (slot n ((s a).loc + sg e * zp)) (slots n s)
    exact_mod_cast (by omega : _ ≤ (slots n s).card + 3)
  unfold DD at *
  linarith

end Coin
