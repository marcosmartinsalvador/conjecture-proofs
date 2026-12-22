import conjectures.stanley_lmn_scd.Cover

/-!
# An explicit flow upwards when there is no ceiling
-/

namespace StanleyLmn

open Finset

variable {r : ℕ}

/-- top row -/
def tp (y : Fin (r + 2) → ℕ) : ℕ := y (Fin.last _)
/-- second row from the top -/
def sc (y : Fin (r + 2) → ℕ) : ℕ := y (Fin.last r).castSucc

/-- number of steps among the rows below the top row -/
def G (y : Fin (r + 2) → ℕ) : ℕ :=
  #(univ.filter fun i : Fin r => y i.castSucc.castSucc < y i.succ.castSucc)

/-- the unit weight -/
noncomputable def cw (r : ℕ) : ℝ := 1 / (2 * (r + 2))

theorem cw_pos (r : ℕ) : 0 < cw r := by unfold cw; positivity
theorem cw_mul (r : ℕ) : cw r * (2 * (r + 2)) = 1 := by unfold cw; field_simp

/-- some box is moved from the top row to a lower row -/
def Mvp (y : Fin (r + 2) → ℕ) (b : Fin (r + 1)) : Prop :=
  sc y = tp y ∧ ∃ h : ∃ i : Fin r, y i.castSucc.castSucc < y i.succ.castSucc,
    b = (Classical.choose h).castSucc

open Classical in
/-- weights -/
noncomputable def φ (y : Fin (r + 2) → ℕ) (a : Fin (r + 2)) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ)
    (1 - cw r * G y - if sc y < tp y ∨ 1 ≤ G y then cw r else 0)
    (fun b => (if y b.castSucc < y b.succ then cw r else 0) + if Mvp y b then cw r else 0) a

open Classical in
theorem φ_last (y : Fin (r + 2) → ℕ) : φ y (Fin.last _)
    = 1 - cw r * G y - if sc y < tp y ∨ 1 ≤ G y then cw r else 0 := by
  unfold φ; rw [Fin.lastCases_last]

open Classical in
theorem φ_cast (y : Fin (r + 2) → ℕ) (b : Fin (r + 1)) : φ y b.castSucc
    = (if y b.castSucc < y b.succ then cw r else 0) + if Mvp y b then cw r else 0 := by
  unfold φ; rw [Fin.lastCases_castSucc]

theorem G_le (y : Fin (r + 2) → ℕ) : G y ≤ r := by
  unfold G
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, Fintype.card_fin]

theorem φ_last_ge (y : Fin (r + 2) → ℕ) : 1 / 2 ≤ φ y (Fin.last _) := by
  rw [φ_last]
  have h1 := cw_pos r
  have h2 := cw_mul r
  have h3 : (G y : ℝ) ≤ r := by exact_mod_cast G_le y
  have h4 : cw r * G y ≤ cw r * r := mul_le_mul_of_nonneg_left h3 h1.le
  split_ifs <;> linarith

theorem can_last (y : Fin (r + 2) → ℕ) : can y (Fin.last _) := fun b hb =>
  absurd hb (not_lt.2 (Fin.le_last b))

theorem can_cast {y : Fin (r + 2) → ℕ} (hy : Monotone y) (b : Fin (r + 1)) :
    can y b.castSucc ↔ y b.castSucc < y b.succ := by
  constructor
  · intro h; exact h _ Fin.castSucc_lt_succ
  · intro h c hc
    exact h.trans_le (hy (Fin.castSucc_lt_iff_succ_le.1 hc))

theorem φ_pos {y : Fin (r + 2) → ℕ} (hy : Monotone y) {a : Fin (r + 2)} (h : can y a) :
    cw r ≤ φ y a := by
  classical
  induction a using Fin.lastCases with
  | last =>
    have h1 := φ_last_ge y
    have h2 := cw_mul r
    have h3 := cw_pos r
    have h4 : 0 ≤ cw r * r := by positivity
    linarith
  | cast b =>
    rw [φ_cast, ite_eq_left ((can_cast hy b).1 h)]
    have := cw_pos r
    split_ifs <;> linarith

theorem φ_zero {y : Fin (r + 2) → ℕ} (hy : Monotone y) {a : Fin (r + 2)} (h : ¬ can y a) :
    φ y a = 0 := by
  classical
  induction a using Fin.lastCases with
  | last => exact absurd (can_last y) h
  | cast b =>
    rw [can_cast hy] at h
    rw [φ_cast, ite_eq_right h, ite_eq_right, add_zero]
    rintro ⟨-, h1, rfl⟩
    exact h (Classical.choose_spec h1)

theorem sc_le {y : Fin (r + 2) → ℕ} (hy : Monotone y) : sc y ≤ tp y := hy (Fin.le_last _)

theorem φ_out {y : Fin (r + 2) → ℕ} (hy : Monotone y) : ∑ a, φ y a = 1 := by
  classical
  rw [Fin.sum_univ_castSucc, φ_last]
  simp only [φ_cast, sum_add_distrib]
  have h1 : ∑ b : Fin (r + 1), (if y b.castSucc < y b.succ then cw r else 0)
      = cw r * G y + if sc y < tp y then cw r else 0 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have h2 : ∑ b : Fin (r + 1), (if Mvp y b then cw r else 0)
      = if sc y = tp y ∧ 1 ≤ G y then cw r else 0 := by
    by_cases h : sc y = tp y ∧ 1 ≤ G y
    · rw [ite_eq_left h]
      have h3 : ∃ i : Fin r, y i.castSucc.castSucc < y i.succ.castSucc := by
        obtain ⟨i, hi⟩ := card_pos.1 h.2
        exact ⟨i, (mem_filter.1 hi).2⟩
      rw [sum_eq_single (Classical.choose h3).castSucc]
      · rw [ite_eq_left ⟨h.1, h3, rfl⟩]
      · intro b _ hb
        rw [ite_eq_right]
        rintro ⟨-, h4, h5⟩
        exact hb h5
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right h]
      refine sum_eq_zero fun b _ => ite_eq_right ?_
      rintro ⟨h3, ⟨i, hi⟩, -⟩
      exact h ⟨h3, card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩⟩
  rw [h1, h2]
  by_cases h3 : sc y < tp y
  · rw [ite_eq_left h3, ite_eq_left (Or.inl h3), ite_eq_right (fun h => absurd h.1 h3.ne)]; ring
  · by_cases h4 : 1 ≤ G y
    · by_cases h5 : sc y = tp y
      · rw [ite_eq_right h3, ite_eq_left (Or.inr h4), ite_eq_left ⟨h5, h4⟩]; ring
      · exact absurd (lt_of_le_of_ne (sc_le hy) h5) h3
    · rw [ite_eq_right h3, ite_eq_right (by tauto), ite_eq_right (by tauto)]; ring

/-- what flows into `x` -/
noncomputable def inflow (x : Fin (r + 2) → ℕ) : ℝ :=
  ∑ a ∈ univ.filter (fun a => rem x a), φ (dn x a) a

theorem rem_last {x : Fin (r + 2) → ℕ} (hx : Monotone x) :
    rem x (Fin.last _) ↔ sc x < tp x := by
  constructor
  · intro h; exact h.2 _ (Fin.castSucc_lt_last _)
  · intro h
    refine ⟨lt_of_le_of_lt (Nat.zero_le _) h, fun b hb => ?_⟩
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hb.ne
    exact (hx (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last c))).trans_lt h

theorem inflow_eq (x : Fin (r + 2) → ℕ) :
    inflow x = (∑ b : Fin (r + 1), if rem x b.castSucc then φ (dn x b.castSucc) b.castSucc else 0)
      + if rem x (Fin.last _) then φ (dn x (Fin.last _)) (Fin.last _) else 0 := by
  unfold inflow
  rw [sum_filter, Fin.sum_univ_castSucc]

theorem mvp_top {x : Fin (r + 2) → ℕ} {b : Fin (r + 1)} (h : Mvp (dn x b.castSucc) b) : sc x = tp x ∧ b ≠ Fin.last r := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : b ≠ Fin.last r := by
    intro h; exact (Fin.castSucc_lt_last _).ne (h3.symm.trans h)
  refine ⟨?_, hb⟩
  unfold sc tp at h1 ⊢
  rwa [dn_ne _ (Fin.castSucc_lt_last _).ne', dn_ne _ (fun h => hb (Fin.castSucc_injective _ h).symm)]
    at h1

theorem φ_dn_le (x : Fin (r + 2) → ℕ) (b : Fin (r + 1)) :
    φ (dn x b.castSucc) b.castSucc ≤ cw r + if sc x = tp x ∧ b ≠ Fin.last r then cw r else 0 := by
  classical
  have hc := cw_pos r
  rw [φ_cast]
  refine add_le_add (by split_ifs <;> linarith) ?_
  by_cases h : Mvp (dn x b.castSucc) b
  · rw [ite_eq_left h, ite_eq_left (mvp_top h)]
  · rw [ite_eq_right h]; split_ifs <;> linarith

/-- equal top rows: little flows in -/
theorem inflow_eq_top {x : Fin (r + 2) → ℕ} (hx : Monotone x) (h : sc x = tp x) :
    inflow x ≤ 1 - 3 * cw r := by
  have hc := cw_pos r
  rw [inflow_eq, ite_eq_right (fun h' => ((rem_last hx).1 h').ne h), add_zero]
  have h1 : ∀ b : Fin (r + 1), (if rem x b.castSucc then φ (dn x b.castSucc) b.castSucc else 0)
      ≤ if b = Fin.last r then cw r else 2 * cw r := by
    intro b
    by_cases h2 : rem x b.castSucc
    · rw [ite_eq_left h2]
      refine (φ_dn_le x _).trans ?_
      by_cases h3 : b = Fin.last r
      · rw [ite_eq_left h3, ite_eq_right (fun h' => h'.2 h3), add_zero]
      · rw [ite_eq_right h3, ite_eq_left ⟨h, h3⟩]; linarith
    · rw [ite_eq_right h2]; split_ifs <;> linarith
  refine (sum_le_sum fun b _ => h1 b).trans ?_
  rw [Fin.sum_univ_castSucc, ite_eq_left rfl]
  have h2 : ∀ i : Fin r, (if i.castSucc = Fin.last r then cw r else 2 * cw r) = 2 * cw r :=
    fun i => ite_eq_right (Fin.castSucc_lt_last i).ne
  rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := cw_mul r
  linarith

/-- `x` is the only upper neighbour of a constant tuple -/
def Xe (x : Fin (r + 2) → ℕ) : Prop := ∃ b : ℕ, x = ad (fun _ => b) (Fin.last _)

theorem const_of_G {x : Fin (r + 2) → ℕ} (hx : Monotone x) (h : G x = 0) :
    ∀ b : Fin (r + 1), x b.castSucc = x 0 := by
  have h1 : ∀ i : Fin r, x i.succ.castSucc = x i.castSucc.castSucc := by
    intro i
    have h2 := card_eq_zero.1 h
    have h3 : i ∉ (univ.filter fun i : Fin r => x i.castSucc.castSucc < x i.succ.castSucc) := by
      rw [h2]; exact notMem_empty _
    rw [mem_filter, not_and, not_lt] at h3
    exact le_antisymm (h3 (mem_univ _)) (hx (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_lt_succ).le))
  intro b
  induction b using Fin.induction with
  | zero => rfl
  | succ i ih => rw [h1, ih]

theorem inflow_le {x : Fin (r + 2) → ℕ} (hx : Monotone x) :
    inflow x ≤ 1 ∨ (Xe x ∧ inflow x ≤ 1 + cw r) := by
  classical
  have hc := cw_pos r
  rcases (sc_le hx).eq_or_lt with h | h
  · left; have := inflow_eq_top hx h; linarith
  have hl := (rem_last hx).2 h
  -- the lower rows
  have h1 : ∑ b : Fin (r + 1), (if rem x b.castSucc then φ (dn x b.castSucc) b.castSucc else 0)
      ≤ cw r + cw r * G x := by
    rw [Fin.sum_univ_succ]
    refine add_le_add ?_ ?_
    · by_cases h2 : rem x (Fin.castSucc 0)
      · rw [ite_eq_left h2]
        refine (φ_dn_le x _).trans ?_
        rw [ite_eq_right (fun h' => h.ne h'.1), add_zero]
      · rw [ite_eq_right h2]; exact hc.le
    · have h3 : ∀ i : Fin r, (if rem x i.succ.castSucc then φ (dn x i.succ.castSucc) i.succ.castSucc
          else 0) ≤ if x i.castSucc.castSucc < x i.succ.castSucc then cw r else 0 := by
        intro i
        by_cases h2 : rem x i.succ.castSucc
        · rw [ite_eq_left h2, ite_eq_left (h2.2 _ (Fin.castSucc_lt_castSucc_iff.2
            Fin.castSucc_lt_succ))]
          refine (φ_dn_le x _).trans ?_
          rw [ite_eq_right (fun h' => h.ne h'.1), add_zero]
        · rw [ite_eq_right h2]; split_ifs <;> linarith
      refine (sum_le_sum fun i _ => h3 i).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl
  have hG : G (dn x (Fin.last _)) = G x := by
    unfold G
    congr 1
    refine filter_congr fun i _ => ?_
    rw [dn_ne _ (Fin.castSucc_lt_last _).ne, dn_ne _ (Fin.castSucc_lt_last _).ne]
  have hsc : sc (dn x (Fin.last _)) = sc x := dn_ne _ (Fin.castSucc_lt_last _).ne
  have htp : tp (dn x (Fin.last _)) = tp x - 1 := dn_self _ _
  rw [inflow_eq, ite_eq_left hl, φ_last, hG, hsc, htp]
  by_cases h2 : sc x < tp x - 1 ∨ 1 ≤ G x
  · left; rw [ite_eq_left h2]; linarith
  · right
    rw [ite_eq_right h2]
    refine ⟨?_, by linarith⟩
    push Not at h2
    have h3 := const_of_G hx (by omega)
    refine ⟨x 0, ?_⟩
    have h4 : tp x = x 0 + 1 := by
      have := h3 (Fin.last r)
      unfold sc at h h2
      omega
    funext a
    induction a using Fin.lastCases with
    | last => rw [ad_self]; exact h4
    | cast b => rw [ad_ne _ (Fin.castSucc_lt_last _).ne]; exact h3 b

theorem φ_const (b : ℕ) : φ (fun _ : Fin (r + 2) => b) (Fin.last _) = 1 := by
  classical
  have h : G (fun _ : Fin (r + 2) => b) = 0 := by
    unfold G; rw [card_eq_zero, filter_eq_empty_iff]; intro i _; exact lt_irrefl _
  rw [φ_last, h, ite_eq_right]
  · simp
  · simp [sc, tp]

open Classical in
/-- `|N⁺(A)| ≥ |A| + c Per(A) - c [constant tuple in A]` when there is no ceiling, with an extra
gain for the upper neighbours with equal top rows. -/
theorem flow_bound' {v : ℕ} {k : ℤ} (hkv : k < v) {A : Finset (Fin (r + 2) → ℕ)}
    (hA : A ⊆ srt v (r + 2) k) :
    (#A : ℝ) + cw r * Per v k A + 2 * cw r * #((upS v (r + 2) k A).filter fun x => sc x = tp x)
      ≤ #(upS v (r + 2) k A)
      + if ∃ b : ℕ, (fun _ => b) ∈ A then cw r else 0 := by
  classical
  have hc := cw_pos r
  have hc2 : 2 * cw r ≤ 1 := by
    have := cw_mul r
    have h3 : 0 ≤ cw r * r := by positivity
    linarith
  have h1 : (#A : ℝ) = ∑ x ∈ upS v (r + 2) k A,
      ∑ a ∈ univ.filter (fun a => rem x a ∧ dn x a ∈ A), φ (dn x a) a := by
    rw [← flow_count hA φ, card_eq_sum_ones]
    push_cast
    refine sum_congr rfl fun y hy => ?_
    have hy' := mem_srt.1 (hA hy)
    rw [← φ_out hy'.2.2, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : can y a
    · rw [ite_eq_left]
      refine ⟨h, ?_⟩
      have h2 : y a ≤ ∑ a, y a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      have h3 := hy'.2.1
      omega
    · rw [ite_eq_right (fun h' => h h'.1), φ_zero hy'.2.2 h]
  set P : (Fin (r + 2) → ℕ) → Prop := fun x => ∃ b : ℕ, x = ad (fun _ => b) (Fin.last _) ∧
    (fun _ => b) ∈ A with hP
  have h2 : ∀ x ∈ upS v (r + 2) k A,
      ∑ a ∈ univ.filter (fun a => rem x a ∧ dn x a ∈ A), φ (dn x a) a
        ≤ 1 + (if P x then cw r else 0) - (if sc x = tp x then 2 * cw r else 0)
          - cw r * #(univ.filter fun a => rem x a ∧ dn x a ∉ A) := by
    intro x hx
    have hxm := ((mem_upS hA).1 hx).2.1
    have e : inflow x = ∑ a ∈ univ.filter (fun a => rem x a ∧ dn x a ∈ A), φ (dn x a) a
        + ∑ a ∈ univ.filter (fun a => rem x a ∧ dn x a ∉ A), φ (dn x a) a := by
      unfold inflow
      rw [← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]
    have h3 : ∀ a ∈ univ.filter (fun a => rem x a ∧ dn x a ∉ A), cw r ≤ φ (dn x a) a := by
      intro a ha
      have ha' := (mem_filter.1 ha).2.1
      exact φ_pos ((dn_mono hxm ha'.1).2 ha') (al_dn hxm ha')
    have h4 : cw r * #(univ.filter fun a => rem x a ∧ dn x a ∉ A)
        ≤ ∑ a ∈ univ.filter (fun a => rem x a ∧ dn x a ∉ A), φ (dn x a) a := by
      have := sum_le_sum h3
      rwa [sum_const, nsmul_eq_mul, mul_comm] at this
    have h0 : (0 : ℝ) ≤ if P x then cw r else 0 := by split_ifs <;> linarith
    by_cases h9 : sc x = tp x
    · have := inflow_eq_top hxm h9
      rw [ite_eq_left h9]
      linarith
    rw [ite_eq_right h9]
    rcases inflow_le hxm with h5 | ⟨⟨b, hb⟩, h5⟩
    · linarith
    · by_cases h6 : (fun _ => b) ∈ A
      · rw [ite_eq_left (show P x from ⟨b, hb, h6⟩)]; linarith
      · have hd : dn x (Fin.last _) = fun _ => b := by rw [hb, dn_ad]
        have hm : (Fin.last (r + 1)) ∈ univ.filter (fun a => rem x a ∧ dn x a ∉ A) := by
          rw [mem_filter, hd]
          refine ⟨mem_univ _, ?_, h6⟩
          rw [hb]; exact rem_ad (fun _ _ _ => le_rfl) _
        have h7 := add_sum_erase _ (fun a => φ (dn x a) a) hm
        rw [hd, φ_const] at h7
        have h8 := sum_le_sum (s := (univ.filter fun a => rem x a ∧ dn x a ∉ A).erase (Fin.last (r + 1)))
          fun a ha => h3 a (mem_of_mem_erase ha)
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hm, Nat.cast_sub (card_pos.2 ⟨_, hm⟩)] at h8
        push_cast at h8
        linarith
  have h3 := sum_le_sum h2
  rw [← h1, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← mul_sum] at h3
  have h10 : ∑ x ∈ upS v (r + 2) k A, (if sc x = tp x then 2 * cw r else 0)
      = 2 * cw r * #((upS v (r + 2) k A).filter fun x => sc x = tp x) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h10] at h3
  have h4 : ∑ x ∈ upS v (r + 2) k A, (if P x then cw r else 0)
      ≤ if ∃ b : ℕ, (fun _ => b) ∈ A then cw r else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases h5 : ∃ b : ℕ, (fun _ => b) ∈ A
    · rw [ite_eq_left h5]
      have h6 : #((upS v (r + 2) k A).filter P) ≤ 1 := by
        rw [card_le_one]
        intro x hx x' hx'
        obtain ⟨b, rfl, hb⟩ := (mem_filter.1 hx).2
        obtain ⟨b', rfl, hb'⟩ := (mem_filter.1 hx').2
        have e1 := (mem_srt.1 (hA hb)).2.1
        have e2 := (mem_srt.1 (hA hb')).2.1
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1 e2
        have e3 : ((r + 2) * b : ℕ) = (r + 2) * b' := by exact_mod_cast e1.trans e2.symm
        rw [Nat.eq_of_mul_eq_mul_left (by omega) e3]
      have : (#((upS v (r + 2) k A).filter P) : ℝ) ≤ 1 := by exact_mod_cast h6
      nlinarith
    · rw [ite_eq_right h5]
      have : (upS v (r + 2) k A).filter P = ∅ := by
        rw [filter_eq_empty_iff]
        rintro x _ ⟨b, _, hb⟩; exact h5 ⟨b, hb⟩
      rw [this]; simp
  have h5 : (Per v k A : ℝ) = ∑ x ∈ upS v (r + 2) k A,
      (#(univ.filter fun a => rem x a ∧ dn x a ∉ A) : ℝ) := by
    unfold Per; push_cast; rfl
  rw [h5]
  linarith

open Classical in
theorem flow_bound {v : ℕ} {k : ℤ} (hkv : k < v) {A : Finset (Fin (r + 2) → ℕ)}
    (hA : A ⊆ srt v (r + 2) k) :
    (#A : ℝ) + cw r * Per v k A ≤ #(upS v (r + 2) k A)
      + if ∃ b : ℕ, (fun _ => b) ∈ A then cw r else 0 := by
  have h1 := flow_bound' hkv hA
  have h2 : 0 ≤ 2 * cw r * #((upS v (r + 2) k A).filter fun x => sc x = tp x) :=
    mul_nonneg (by linarith [cw_pos r]) (Nat.cast_nonneg _)
  linarith

theorem flow_bound1 {v : ℕ} {k : ℤ} (hkv : k < v) {A : Finset (Fin (r + 2) → ℕ)}
    (hA : A ⊆ srt v (r + 2) k) :
    (#A : ℝ) + cw r * Per v k A ≤ #(upS v (r + 2) k A) + cw r := by
  classical
  refine (flow_bound hkv hA).trans ?_
  have := cw_pos r
  split_ifs <;> linarith

theorem cw_le_one (r : ℕ) : cw r ≤ 1 := by
  have h1 := cw_mul r
  have h2 := cw_pos r
  have h3 : 0 ≤ cw r * r := by positivity
  linarith

end StanleyLmn
