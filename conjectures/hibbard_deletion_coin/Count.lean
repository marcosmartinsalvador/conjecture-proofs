import conjectures.hibbard_deletion_coin.Ready

/-! How many keys there are in a window, and what the last configuration contributes. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The number of keys in the window of length `h` that ends at `v`. -/
noncomputable def num (c : Fin n → Fin M) (v : ℤ) (h : ℝ) : ℝ :=
  ∑ i, if 0 ≤ v - pos i (c i) ∧ ((v - pos i (c i) : ℤ) : ℝ) ≤ h then 1 else 0

lemma num_nonneg (c : Fin n → Fin M) (v : ℤ) (h : ℝ) : 0 ≤ num c v h :=
  sum_nonneg fun i _ => by split_ifs <;> norm_num

omit [NeZero n] [NeZero M] in
/-- The average over the keys, one of them first. -/
lemma cav_reveal {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) (i : Fin n)
    (G : (Fin n → Fin M) → ℝ) :
    cav A G = (∑ a ∈ A i, cav (update A i {a}) G) / (A i).card := by
  have hc : ((A i).card : ℝ) ≠ 0 := by exact_mod_cast (hA i).card_pos.ne'
  have h1 : ∀ a, cav (update A i {a}) G = cav A (fun c => G (update c i a)) := by
    intro a
    have := cav_update_sum (B := {a}) (hA i) G
    simpa using this.symm
  have h2 := cav_update_sum (B := A i) (hA i) G
  rw [update_eq_self] at h2
  simp only [h1]
  rw [← cav_sum, h2]
  field_simp

omit [NeZero n] [NeZero M] in
lemma cav_one {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) (i : Fin n)
    (f : Fin M → ℝ) : cav A (fun c => f (c i)) = (∑ a ∈ A i, f a) / (A i).card := by
  rw [cav_reveal hA i]
  have h1 : ∀ a ∈ A i, cav (update A i {a}) (fun c => f (c i)) = f a := by
    intro a _
    have h2 : ∀ k, (update A i {a} k).Nonempty := by
      intro k
      by_cases hk : k = i
      · subst hk; simp
      · simpa [hk] using hA k
    rw [← cav_const h2 (f a)]
    refine cav_congr fun c hc => ?_
    have := hc i
    rw [update_self, mem_singleton] at this
    rw [this]
  rw [sum_congr rfl h1]

omit [NeZero M] in
/-- In a window of length `h` there are at most `h / n + 1` places of one slot. -/
lemma card_places (i : Fin n) (v : ℤ) {h : ℝ} (hh : 0 ≤ h) :
    (((univ : Finset (Fin M)).filter fun a => 0 ≤ v - pos i a ∧
      ((v - pos i a : ℤ) : ℝ) ≤ h).card : ℝ) ≤ h / n + 1 := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set S := (univ : Finset (Fin M)).filter fun a => 0 ≤ v - pos i a ∧
      ((v - pos i a : ℤ) : ℝ) ≤ h with hS
  rcases S.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp; positivity
  · set a1 := S.min' h0
    set a2 := S.max' h0
    have h1 : a1 ∈ S := S.min'_mem h0
    have h2 : a2 ∈ S := S.max'_mem h0
    have h3 : S ⊆ Icc a1 a2 := fun a ha => mem_Icc.2 ⟨S.min'_le a ha, S.le_max' a ha⟩
    have h4 := card_le_card h3
    rw [Fin.card_Icc] at h4
    have h5 : (a1 : ℕ) ≤ a2 := S.min'_le a2 h2
    rw [hS, mem_filter] at h1 h2
    have h6 : (S.card : ℝ) ≤ a2 - a1 + 1 := by
      have : S.card ≤ (a2 : ℕ) - a1 + 1 := by omega
      calc (S.card : ℝ) ≤ (((a2 : ℕ) - a1 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast [Nat.cast_sub h5]; ring
    have h7 : ((n : ℝ) * a2 - n * a1) ≤ h := by
      have h8 := h1.2.2
      have h9 : (0 : ℝ) ≤ ((v - pos i a2 : ℤ) : ℝ) := by exact_mod_cast h2.2.1
      unfold pos at h8 h9
      push_cast at h8 h9
      linarith
    have h8 : (a2 : ℝ) - a1 ≤ h / n := by rw [le_div_iff₀ hnp]; linarith
    linarith

lemma cav_num (hnM : n ≤ M) {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) (v : ℤ)
    {h : ℝ} (hh : 0 ≤ h) :
    cav A (fun c => num c v h) ≤ 2 * h / M + 2 + 2 * ∑ i, cj A i := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  unfold num
  rw [cav_sum]
  have h1 : ∀ i, cav A (fun c => if 0 ≤ v - pos i (c i) ∧ ((v - pos i (c i) : ℤ) : ℝ) ≤ h
      then (1 : ℝ) else 0) ≤ (h / n + 1) * (2 / M) + 2 * cj A i := by
    intro i
    rw [cav_one hA i (fun a => if 0 ≤ v - pos i a ∧ ((v - pos i a : ℤ) : ℝ) ≤ h
      then (1 : ℝ) else 0)]
    have hc : (0 : ℝ) < (A i).card := by exact_mod_cast (hA i).card_pos
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h2 : (((A i).filter fun a => 0 ≤ v - pos i a ∧
        ((v - pos i a : ℤ) : ℝ) ≤ h).card : ℝ) ≤ h / n + 1 := by
      refine le_trans ?_ (card_places (M := M) i v hh)
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
    have h3 := cj_nonneg A i
    by_cases h4 : cj A i ≤ 1 / 2
    · have h5 : (M : ℝ) / 2 ≤ (A i).card := by
        unfold cj at h4
        have : (1 : ℝ) / 2 ≤ (A i).card / M := by linarith
        rw [le_div_iff₀ hM] at this; linarith
      have h6 : (h / n + 1) / (A i).card ≤ (h / n + 1) * (2 / M) := by
        rw [div_le_iff₀ hc]
        have : 1 ≤ 2 / (M : ℝ) * (A i).card := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hM]; linarith
        have h7 : 0 ≤ h / n + 1 := by positivity
        nlinarith
      have h8 : (((A i).filter fun a => 0 ≤ v - pos i a ∧
        ((v - pos i a : ℤ) : ℝ) ≤ h).card : ℝ) / (A i).card ≤ (h / n + 1) / (A i).card := by
        gcongr
      linarith
    · push Not at h4
      have h5 : (((A i).filter fun a => 0 ≤ v - pos i a ∧
        ((v - pos i a : ℤ) : ℝ) ≤ h).card : ℝ) / (A i).card ≤ 1 := by
        rw [div_le_one hc]; exact_mod_cast card_filter_le _ _
      have : 0 ≤ (h / n + 1) * (2 / M) := by positivity
      linarith
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have h2 : (n : ℝ) * ((h / n + 1) * (2 / M)) = 2 * h / M + 2 * (n / M) := by field_simp
  have h3 : (n : ℝ) / M ≤ 1 := by rw [div_le_one hM]; exact_mod_cast hnM
  rw [h2]; linarith

lemma sum_cj_le {ι : Type*} [Fintype ι] (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    ∑ i, cj A i ≤ DD A s + Fintype.card ι := by
  have h1 := D_le_add (slots n s) ∅ A
  have h2 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
  unfold D at h1
  rw [compl_empty] at h1
  unfold DD D; linarith

/-- What a pair of an old key `v` and a cell `z` contributes. -/
noncomputable def farF (l : ℝ) (z : ℤ) (c : Fin n → Fin M) (s : Fin 3 → Walker) : ℝ :=
  uu n s * if l * M ≤ ((s 1).rest - z : ℝ) ∧
      ((s 1).rest - z : ℝ) / 3 ≤ |((s 0).rest - z : ℝ)| then
    3 * M / ((s 1).rest - z : ℝ) * num c (s 1).rest (4 * ((s 1).rest - z : ℝ)) else 0

/-- What the keys near an old key contribute. -/
noncomputable def nearF (l : ℝ) (c : Fin n → Fin M) (s : Fin 3 → Walker) : ℝ :=
  uu n s * num c (s 1).rest (4 * (l * M))

lemma cav_far (hnM : n ≤ M) {t : ℝ} (ht : 1 ≤ t) (z : ℤ) (k0 : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) :
    cav A (fun c => farF t z c s) ≤ 13824 / ((k0 - z / M) ^ 2 + t ^ 2) *
      (uu n s * ((way (M := M) 0 (z / M) s + way (M := M) 1 k0 s + t ^ 2) * e16 (DD A s))) := by
  have hM := M_pos' (M := M)
  have hD := DD_nonneg A s
  have hu := uu_nonneg (n := n) s
  have he := e16_pos (DD A s)
  have w0 := way_nonneg (M := M) 0 (z / M) s
  have w1 := way_nonneg (M := M) 1 k0 s
  have hden : 0 < (k0 - z / M) ^ 2 + t ^ 2 := by positivity
  unfold farF
  rw [cav_const_mul]
  rw [show ∀ a b c : ℝ, a * (b * c) = b * (a * c) by intros; ring]
  refine mul_le_mul_of_nonneg_left ?_ hu
  split_ifs with hc
  swap
  · rw [cav_const h.ne]; positivity
  obtain ⟨h1, h2⟩ := hc
  set v : ℝ := ((s 1).rest : ℝ) with hv
  set y : ℝ := (v - z) / M with hy
  have hy1 : t ≤ y := by rw [hy, le_div_iff₀ hM]; exact h1
  have hy0 : 0 < y := by linarith
  have e1 : v - z = y * M := by rw [hy]; field_simp
  rw [cav_const_mul]
  have h3 := cav_num hnM h.ne (s 1).rest (h := 4 * (v - z)) (by rw [e1]; positivity)
  have h4 := sum_cj_le A s
  simp only [Fintype.card_fin] at h4
  push_cast at h4
  have h5 : cav A (fun c => num c (s 1).rest (4 * (v - z))) ≤ 8 * y + 8 + 2 * DD A s := by
    refine h3.trans ?_
    have : 2 * (4 * (v - z)) / M = 8 * y := by rw [e1]; field_simp; norm_num
    rw [this]; linarith
  have h6 : 3 * M / (v - z) = 3 / y := by rw [e1]; field_simp
  rw [h6]
  have h7 : 3 / y * cav A (fun c => num c (s 1).rest (4 * (v - z))) ≤ 768 * e16 (DD A s) := by
    calc _ ≤ 3 / y * (8 * y + 8 + 2 * DD A s) := by gcongr
      _ = 24 + (24 + 6 * DD A s) / y := by field_simp; ring
      _ ≤ 24 + (24 + 6 * DD A s) := by
        gcongr; exact div_le_self (by positivity) (by linarith)
      _ ≤ _ := by have := one_add_le_e16 hD; linarith
  refine h7.trans ?_
  have h8 : (k0 - z / M) ^ 2 + t ^ 2 ≤ 18 * (way (M := M) 0 (z / M) s + way (M := M) 1 k0 s + t ^ 2) := by
    have e2 : way (M := M) 1 k0 s = (v / M - k0) ^ 2 := rfl
    have e3 : way (M := M) 0 (z / M) s = ((s 0).rest / M - z / M) ^ 2 := rfl
    have h9 : y ^ 2 ≤ 9 * way (M := M) 0 (z / M) s := by
      have h10 : y / 3 ≤ |((s 0).rest : ℝ) / M - z / M| := by
        rw [← sub_div, abs_div, abs_of_pos hM, le_div_iff₀ hM]
        calc y / 3 * M = (v - z) / 3 := by rw [e1]; ring
          _ ≤ _ := h2
      have h11 : (y / 3) ^ 2 ≤ |((s 0).rest : ℝ) / M - z / M| ^ 2 := by gcongr
      rw [sq_abs, ← e3] at h11
      linarith
    have h12 : k0 - z / M = -(v / M - k0) + y := by rw [hy]; ring
    have h13 : (k0 - z / M) ^ 2 ≤ 2 * way (M := M) 1 k0 s + 2 * y ^ 2 := by
      rw [h12, e2]; nlinarith [sq_nonneg (v / M - k0 + y)]
    nlinarith [sq_nonneg t]
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 768 * e16 (DD A s))
  linarith

lemma cav_near (hnM : n ≤ M) {t : ℝ} (ht : 1 ≤ t)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) :
    cav A (fun c => nearF t c s) ≤ 256 * t * (uu n s * e16 (DD A s)) := by
  have hM := M_pos' (M := M)
  have hD := DD_nonneg A s
  have hu := uu_nonneg (n := n) s
  unfold nearF
  rw [cav_const_mul]
  have h3 := cav_num hnM h.ne (s 1).rest (h := 4 * (t * M)) (by positivity)
  have h4 := sum_cj_le A s
  simp only [Fintype.card_fin] at h4
  push_cast at h4
  have h5 : cav A (fun c => num c (s 1).rest (4 * (t * M))) ≤ 256 * t * e16 (DD A s) := by
    refine h3.trans ?_
    have e : 2 * (4 * (t * M)) / M = 8 * t := by field_simp; norm_num
    rw [e]
    have h6 := one_add_le_e16 hD
    have h7 : 16 * t * (1 + DD A s) ≤ 16 * t * (16 * e16 (DD A s)) := by gcongr
    nlinarith
  have := mul_le_mul_of_nonneg_left h5 hu
  linarith

/-- The mean contribution of a cell. -/
lemma E_far (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) (z : ℤ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    E out w (farF (tt n w) z) A s ≤
      13824 / (((s 1).rest / M - z / M) ^ 2 + tt n w ^ 2) *
        (Cz16 * (tt n w * G1 A s + way (M := M) 0 (z / M) s * Ge A s / tt n w)) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have h1 := E_le_T_iter hn2 out w (F := farF (tt n w) z)
    (H := fun A s' => 13824 / (((s 1).rest / M - z / M) ^ 2 + tt n w ^ 2) *
      (fun A s' => uu n s' * ((way (M := M) 0 (z / M) s' +
        way (M := M) 1 ((s 1).rest / M) s' + tt n w ^ 2) * e16 (DD A s'))) A s')
    (fun A s h _ => cav_far hnM (one_le_tt n w) z _ h) A s h hw
  rw [T_iter_mul] at h1
  refine h1.trans ?_
  have := tt_pos n w
  exact mul_le_mul_of_nonneg_left (all16 hn hnM out w (z / M) h hw hs) (by positivity)

/-- The mean contribution of the keys nearby. -/
lemma E_near (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    E out w (nearF (tt n w)) A s ≤ 256 * Cv16 * Ge A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have h1 := E_le_T_iter hn2 out w (F := nearF (tt n w))
    (H := fun A s' => 256 * tt n w * (fun A s' => uu n s' * e16 (DD A s')) A s')
    (fun A s h _ => cav_near hnM (one_le_tt n w) h) A s h hw
  rw [T_iter_mul] at h1
  refine h1.trans ?_
  have ht := tt_pos n w
  refine (mul_le_mul_of_nonneg_left (e16_uu hn hnM out w h hw hs) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

end Coin
