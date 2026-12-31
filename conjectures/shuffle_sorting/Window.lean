import conjectures.shuffle_sorting.Real

/-! From a nearly sorted order to a sorted one: blocks, neighbouring blocks, and the rest. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- `2 ^ d` items are sorted by `T` passes. -/
def Srt (d T : ℕ) : Prop := ∃ L, Real d T L ∧ ∀ x, Monotone (L x)

lemma mono_zero {n : ℕ} {f : Fin n → Bool} (hf : Monotone f) (u : Fin n) (h : (u : ℕ) < zr f) : f u = false := by
  by_contra hcon
  have h1 : ({w | f w = false} : Finset (Fin n)) ⊆ Finset.Iio u := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [Finset.mem_Iio]
    by_contra h3
    have := hf (not_lt.1 h3)
    rw [hj] at this
    exact hcon (Bool.eq_false_of_le_false this)
  have h2 := Finset.card_le_card h1
  rw [Fin.card_Iio] at h2
  unfold zr at h
  omega

lemma mono_one {n : ℕ} {f : Fin n → Bool} (hf : Monotone f) (u : Fin n) (h : zr f ≤ (u : ℕ)) : f u = true := by
  by_contra hcon
  have h0 : f u = false := by simpa using hcon
  have h1 : Finset.Iic u ⊆ ({w | f w = false} : Finset (Fin n)) := by
    intro j hj
    rw [Finset.mem_Iic] at hj
    simp only [mem_filter, mem_univ, true_and]
    have := hf hj
    rw [h0] at this
    exact Bool.eq_false_of_le_false this
  have h2 := Finset.card_le_card h1
  rw [Fin.card_Iic] at h2
  unfold zr at h
  omega

/-- Sorted on the places from `a` to `b`. -/
def SOn {n : ℕ} (y : Fin n → Bool) (a b : ℕ) : Prop := ∀ i j : Fin n, a ≤ (i : ℕ) → i ≤ j → (j : ℕ) < b → y i ≤ y j

/-- Small items below `lo`, large ones from `hi` to `E`. -/
def Win {n : ℕ} (y : Fin n → Bool) (lo hi E : ℕ) : Prop :=
  (∀ i : Fin n, (i : ℕ) < lo → y i = false) ∧ ∀ i : Fin n, hi ≤ (i : ℕ) → (i : ℕ) < E → y i = true

lemma SOn.sub {n : ℕ} {y : Fin n → Bool} {a b a' b' : ℕ} (h : SOn y a b) (ha : a ≤ a') (hb : b' ≤ b) : SOn y a' b' :=
  fun i j h1 h2 h3 => h i j (ha.trans h1) h2 (h3.trans_le hb)

lemma Win.sorted {n : ℕ} {y : Fin n → Bool} {lo hi E a b : ℕ} (h : Win y lo hi E) (hs : SOn y a b) (ha : a ≤ lo) (hb : hi ≤ b) : SOn y 0 E := by
  intro i j _ hij hj
  by_cases h1 : (i : ℕ) < lo
  · rw [h.1 i h1]; exact Bool.false_le _
  · by_cases h2 : hi ≤ (j : ℕ)
    · rw [h.2 j h2 hj]; exact Bool.le_true _
    · exact hs i j (by omega) hij (by omega)

section
variable {n k : ℕ} {C : Type} (θ : Fin n ≃ C × Fin (2 ^ k)) (act : C → Prop) [DecidablePred act] (st : C → ℕ)
  (hst : ∀ c u, act c → ((θ.symm (c, u) : Fin n) : ℕ) = st c + u) (L0 : (Fin (2 ^ k) → Bool) → Fin (2 ^ k) → Bool)

/-- Work inside the active blocks. -/
def blocks (y : Fin n → Bool) : Fin n → Bool :=
  fun i => (if act (θ i).1 then L0 else id) (fun u => y (θ.symm ((θ i).1, u))) (θ i).2

lemma blocks_idle (y : Fin n → Bool) (i : Fin n) (h : ¬ act (θ i).1) : blocks θ act L0 y i = y i := by
  unfold blocks
  rw [ite_eq_right h]; simp

lemma blocks_act (y : Fin n → Bool) (i : Fin n) (h : act (θ i).1) :
    blocks θ act L0 y i = L0 (fun u => y (θ.symm ((θ i).1, u))) (θ i).2 := by
  unfold blocks
  rw [ite_eq_left h]

include hst

lemma place (i : Fin n) (h : act (θ i).1) : (i : ℕ) = st (θ i).1 + (θ i).2 := by
  have := hst (θ i).1 (θ i).2 h
  simpa using this

lemma place_eq (c : C) (h : act c) (i : Fin n) (h1 : st c ≤ i) (h2 : (i : ℕ) < st c + 2 ^ k) : θ i = (c, ⟨i - st c, by omega⟩) := by
  rw [← Equiv.eq_symm_apply]
  ext
  rw [hst _ _ h]
  simp only; omega

lemma blocks_above (y : Fin n → Bool) (e : ℕ) (he : ∀ c, act c → st c + 2 ^ k ≤ e) (i : Fin n) (hi : e ≤ i) : blocks θ act L0 y i = y i := by
  refine blocks_idle θ act L0 y i fun h => ?_
  have h1 := place θ act st hst i h
  have h2 := he _ h
  have h3 := (θ i).2.2
  omega

lemma blocks_sorted (y : Fin n → Bool) (hm : ∀ c, act c → Monotone (L0 fun u => y (θ.symm (c, u)))) (c : C) (hc : act c) :
    SOn (blocks θ act L0 y) (st c) (st c + 2 ^ k) := by
  intro i j h1 h2 h3
  have h4 : (i : ℕ) ≤ j := h2
  have e1 := place_eq θ act st hst c hc i h1 (by omega)
  have e2 := place_eq θ act st hst c hc j (by omega) h3
  rw [blocks_act θ act L0 y i (by rw [e1]; exact hc), blocks_act θ act L0 y j (by rw [e2]; exact hc), e1, e2]
  refine hm c hc ?_
  simp only [Fin.mk_le_mk]; omega

lemma blocks_same (y : Fin n → Bool) (hz : ∀ x, zr (L0 x) = zr x) (hm : ∀ c, act c → Monotone (L0 fun u => y (θ.symm (c, u))))
    (hs : ∀ c, act c → SOn y (st c) (st c + 2 ^ k)) : blocks θ act L0 y = y := by
  funext i
  by_cases h : act (θ i).1
  · rw [blocks_act θ act L0 y i h]
    have h1 : L0 (fun u => y (θ.symm ((θ i).1, u))) = fun u => y (θ.symm ((θ i).1, u)) := by
      refine mono_eq (hm _ h) (fun u v huv => hs _ h _ _ ?_ ?_ ?_) (hz _)
      · rw [hst _ _ h]; omega
      · rw [Fin.le_def, hst _ _ h, hst _ _ h]; have : (u : ℕ) ≤ v := huv; omega
      · rw [hst _ _ h]; omega
    rw [h1]; simp
  · exact blocks_idle θ act L0 y i h

lemma blocks_win (y : Fin n → Bool) (hz : ∀ x, zr (L0 x) = zr x) (hm : ∀ c, act c → Monotone (L0 fun u => y (θ.symm (c, u))))
    (lo hi E : ℕ) (hE : ∀ c, act c → st c + 2 ^ k ≤ E ∨ E ≤ st c) (hlo : lo ≤ E) (hw : Win y lo hi E) : Win (blocks θ act L0 y) lo hi E := by
  constructor
  · intro i hi'
    by_cases h : act (θ i).1
    · rw [blocks_act θ act L0 y i h]
      have h1 := place θ act st hst i h
      refine mono_zero (hm _ h) _ ?_
      rw [hz]
      have h2 : Finset.Iic (θ i).2 ⊆ ({w | y (θ.symm ((θ i).1, w)) = false} : Finset (Fin (2 ^ k))) := by
        intro v hv
        rw [Finset.mem_Iic] at hv
        have hv' : (v : ℕ) ≤ (θ i).2 := hv
        simp only [mem_filter, mem_univ, true_and]
        refine hw.1 _ ?_
        rw [hst _ _ h]; omega
      have h3 := Finset.card_le_card h2
      rw [Fin.card_Iic] at h3
      exact lt_of_lt_of_le (Nat.lt_succ_self _) h3
    · rw [blocks_idle θ act L0 y i h]; exact hw.1 i hi'
  · intro i hi' hiE
    by_cases h : act (θ i).1
    · rw [blocks_act θ act L0 y i h]
      have h1 := place θ act st hst i h
      refine mono_one (hm _ h) _ ?_
      rw [hz]
      have h2 : ({w | y (θ.symm ((θ i).1, w)) = false} : Finset (Fin (2 ^ k))) ⊆ Finset.Iio (θ i).2 := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        rw [Finset.mem_Iio]
        by_contra hcon
        have hv' : ((θ i).2 : ℕ) ≤ v := not_lt.1 hcon
        have h4 := hE _ h
        have h5 := hw.2 (θ.symm ((θ i).1, v)) (by rw [hst _ _ h]; omega) (by rw [hst _ _ h]; omega)
        rw [hv] at h5; exact absurd h5 (by simp)
      have h3 := Finset.card_le_card h2
      rw [Fin.card_Iio] at h3
      exact h3
    · rw [blocks_idle θ act L0 y i h]; exact hw.2 i hi' hiE

end

lemma blocks_real {d k T : ℕ} {C : Type} [Fintype C] (θ : Fin (2 ^ d) ≃ C × Fin (2 ^ k)) (act : C → Prop) [DecidablePred act]
    {L0 : (Fin (2 ^ k) → Bool) → Fin (2 ^ k) → Bool} (h : Real k T L0) : Real d (T + 16) (blocks θ act L0) := by
  refine Real.par θ θ (L := fun c => if act c then L0 else id) (fun c => ?_)
  by_cases hc : act c
  · simp only [hc, ite_true]; exact h
  · simp only [hc, ite_false]; exact Real.keep k T

/-- The places in blocks of `2 ^ k`. -/
lemma exists_blocks (d k r : ℕ) (hd : d = k + r) : ∃ θ : Fin (2 ^ d) ≃ Fin (2 ^ r) × Fin (2 ^ k),
    ∀ (c : Fin (2 ^ r)) u, ((θ.symm (c, u) : Fin (2 ^ d)) : ℕ) = 2 ^ k * c + u := by
  subst hd
  refine ⟨((finProdFinEquiv (m := 2 ^ r) (n := 2 ^ k)).trans (finCongr (by rw [pow_add, mul_comm]))).symm, fun c u => ?_⟩
  simp [finProdFinEquiv]; ring

/-- The places in blocks of `2 ^ (k + 1)`, moved by half a block. -/
lemma exists_shifted (d k r : ℕ) (hd : d = k + 1 + r) : ∃ θ : Fin (2 ^ d) ≃ Fin (2 ^ r) × Fin (2 ^ (k + 1)),
    ∀ (c : Fin (2 ^ r)) u, 0 < (c : ℕ) → ((θ.symm (c, u) : Fin (2 ^ d)) : ℕ) = 2 ^ (k + 1) * c - 2 ^ k + u := by
  obtain ⟨θ, h⟩ := exists_blocks d (k + 1) r hd
  have hk : 2 ^ k < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : NeZero (2 ^ d) := ⟨by positivity⟩
  let a : Fin (2 ^ d) := ⟨2 ^ k, hk⟩
  refine ⟨(θ.symm.trans (Equiv.subRight a)).symm, fun c u hc => ?_⟩
  have h1 := h c u
  have h2 : 2 ^ k * 2 * 1 ≤ 2 ^ (k + 1) * (c : ℕ) := by rw [← pow_succ]; exact Nat.mul_le_mul_left _ hc
  have h3 : a ≤ θ.symm (c, u) := by rw [Fin.le_def, h1]; simp only [a]; omega
  simp only [Equiv.symm_symm, Equiv.trans_apply, Equiv.subRight_apply]
  rw [Fin.sub_val_of_le h3, h1]
  simp only [a]; omega

/-- **From a small window to a sorted order.** The uncertain places are at most one block, and the last block is not used. -/
theorem window_sort {d k r T : ℕ} (hd : d = k + 1 + r) (hS : Srt k T) : ∃ L, Real d (T + 75) L ∧
    ∀ (y : Fin (2 ^ d) → Bool) (lo hi : ℕ), Win y lo hi (2 ^ d - 2 ^ k) → hi ≤ 2 ^ d - 2 ^ k → lo ≤ hi →
      hi ≤ lo + 2 ^ k → Monotone (L y) := by
  obtain ⟨L1, hL1, hm1⟩ := hS
  obtain ⟨L2, hL2, hm2⟩ := merge_real (k + 1) (2 ^ k) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨L3, hL3, hm3⟩ := merge_real d (2 ^ d - 2 ^ k) (Nat.sub_le _ _)
  obtain ⟨θ0, h0⟩ := exists_blocks d k (1 + r) (by omega)
  obtain ⟨θ1, h1⟩ := exists_blocks d (k + 1) r hd
  obtain ⟨θ2, h2⟩ := exists_shifted d k r hd
  have R0 := blocks_real θ0 (fun _ => True) hL1
  have R1 := blocks_real θ1 (fun c => (c : ℕ) + 1 < 2 ^ r) hL2
  have R2 := blocks_real θ2 (fun c => 0 < (c : ℕ)) hL2
  refine ⟨_, ((R0.comp (R1.comp R2)).comp hL3).pad (by omega), fun y lo hi hw hhi hlo hlen => ?_⟩
  simp only [Function.comp]
  have hN : 2 ^ d = 2 ^ (k + 1) * 2 ^ r := by rw [hd, pow_add]
  have hQ' : 2 ^ (1 + r) = 2 * 2 ^ r := by rw [pow_add, pow_one]
  have hM : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hM0 : 0 < 2 ^ k := by positivity
  have hQ0 : 0 < 2 ^ r := by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ d - 2 ^ k := ⟨_, rfl⟩
  rw [← hE] at hw hhi hm3
  have hEQ : E = 2 * 2 ^ k * (2 ^ r - 1) + 2 ^ k := by
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ r = q + 1 := ⟨2 ^ r - 1, by omega⟩
    rw [hE, hN, hM, hq, Nat.add_sub_cancel]
    have : 2 * 2 ^ k * (q + 1) = 2 * 2 ^ k * q + 2 * 2 ^ k := by ring
    omega
  have hNE : 2 ^ d = E + 2 ^ k := by
    rw [hE]; have : 2 ^ k ≤ 2 ^ d := by exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- after sorting the blocks
  set y1 := blocks θ0 (fun _ => True) L1 y with hy1
  have m1 : ∀ c, True → Monotone (L1 fun u => y (θ0.symm (c, u))) := fun c _ => hm1 _
  have S1 : ∀ j, j < 2 * 2 ^ r → SOn y1 (2 ^ k * j) (2 ^ k * j + 2 ^ k) := fun j hj =>
    blocks_sorted θ0 (fun _ => True) (fun c => 2 ^ k * (c : ℕ)) (fun c u _ => h0 c u) L1 y m1 ⟨j, by omega⟩ trivial
  have mul_succ' : ∀ a b : ℕ, a < b → 2 ^ k * a + 2 ^ k ≤ 2 ^ k * b := fun a b hab => by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hab
  have W1 : Win y1 lo hi E := by
    refine blocks_win θ0 (fun _ => True) (fun c => 2 ^ k * (c : ℕ)) (fun c u _ => h0 c u) L1 y hL1.zr m1 lo hi E (fun c _ => ?_) (by omega) hw
    have hc : (c : ℕ) < 2 * 2 ^ r := by have := c.2; omega
    have e1 : E = 2 ^ k * (2 * 2 ^ r - 1) := by
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ r = q + 1 := ⟨2 ^ r - 1, by omega⟩
      rw [hEQ, hq, Nat.add_sub_cancel, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]; ring
    rcases Nat.lt_or_ge (c : ℕ) (2 * 2 ^ r - 1) with h3 | h3
    · left; have := mul_succ' _ _ h3; omega
    · right; rw [e1]; exact Nat.mul_le_mul_left _ h3
  -- after merging neighbouring blocks
  set y2 := blocks θ1 (fun c => (c : ℕ) + 1 < 2 ^ r) L2 y1 with hy2
  have m2 : ∀ c : Fin (2 ^ r), (c : ℕ) + 1 < 2 ^ r → Monotone (L2 fun u => y1 (θ1.symm (c, u))) := by
    intro c hc
    have e1 : 2 ^ (k + 1) * (c : ℕ) = 2 ^ k * (2 * c) := by rw [hM]; ring
    have e2 : 2 ^ k * (2 * (c : ℕ) + 1) = 2 ^ k * (2 * c) + 2 ^ k := by ring
    refine hm2 _ (fun i j hij hj => ?_) (fun i j hij hi => ?_)
    · have hij' : (i : ℕ) ≤ j := hij
      exact S1 (2 * c) (by omega) _ _ (by rw [h1, e1]; omega) (by rw [Fin.le_def, h1, h1]; omega) (by rw [h1, e1]; omega)
    · have hij' : (i : ℕ) ≤ j := hij
      have hj := j.2
      exact S1 (2 * c + 1) (by omega) _ _ (by rw [h1, e1]; omega) (by rw [Fin.le_def, h1, h1]; omega) (by rw [h1, e1]; omega)
  have S2 : ∀ c, c + 1 < 2 ^ r → SOn y2 (2 ^ (k + 1) * c) (2 ^ (k + 1) * c + 2 ^ (k + 1)) := fun c hc =>
    blocks_sorted θ1 (fun c => (c : ℕ) + 1 < 2 ^ r) (fun c => 2 ^ (k + 1) * (c : ℕ)) (fun c u _ => h1 c u) L2 y1 m2 ⟨c, by omega⟩ hc
  have a1 : ∀ c : Fin (2 ^ r), (c : ℕ) + 1 < 2 ^ r → 2 ^ (k + 1) * (c : ℕ) + 2 ^ (k + 1) ≤ 2 * 2 ^ k * (2 ^ r - 1) := fun c hc => by
    rw [← Nat.mul_succ, hM]; exact Nat.mul_le_mul_left _ (by omega)
  have U2 : ∀ i : Fin (2 ^ d), 2 * 2 ^ k * (2 ^ r - 1) ≤ (i : ℕ) → y2 i = y1 i :=
    blocks_above θ1 (fun c => (c : ℕ) + 1 < 2 ^ r) (fun c => 2 ^ (k + 1) * (c : ℕ)) (fun c u _ => h1 c u) L2 y1 _ a1
  have W2 : Win y2 lo hi E :=
    blocks_win θ1 (fun c => (c : ℕ) + 1 < 2 ^ r) (fun c => 2 ^ (k + 1) * (c : ℕ)) (fun c u _ => h1 c u) L2 y1 hL2.zr m2 lo hi E
      (fun c hc => Or.inl ((a1 c hc).trans (by omega))) (by omega) W1
  have S2' : ∀ j, j < 2 * 2 ^ r → SOn y2 (2 ^ k * j) (2 ^ k * j + 2 ^ k) := by
    intro j hj
    have e1 : 2 ^ (k + 1) * (j / 2) = 2 ^ k * (2 * (j / 2)) := by rw [hM]; ring
    rcases Nat.lt_or_ge (j / 2 + 1) (2 ^ r) with h3 | h3
    · refine (S2 (j / 2) h3).sub ?_ ?_
      · rw [e1]; exact Nat.mul_le_mul_left _ (by omega)
      · have : 2 ^ k * j ≤ 2 ^ k * (2 * (j / 2) + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one] at this
        omega
    · have e2 : 2 * 2 ^ k * (2 ^ r - 1) ≤ 2 ^ k * j := by
        rw [show 2 * 2 ^ k * (2 ^ r - 1) = 2 ^ k * (2 * (2 ^ r - 1)) by ring]; exact Nat.mul_le_mul_left _ (by omega)
      intro i i' hi hii hi'
      have hii' : (i : ℕ) ≤ i' := hii
      rw [U2 i (by omega), U2 i' (by omega)]
      exact S1 j hj i i' hi hii hi'
  -- after merging the other neighbouring blocks
  set y3 := blocks θ2 (fun c => 0 < (c : ℕ)) L2 y2 with hy3
  have hst : ∀ (c : Fin (2 ^ r)) (u : Fin (2 ^ (k + 1))), 0 < (c : ℕ) → ((θ2.symm (c, u) : Fin (2 ^ d)) : ℕ) = (2 ^ (k + 1) * c - 2 ^ k) + u := h2
  have a2 : ∀ c : ℕ, 0 < c → 2 ^ (k + 1) * c - 2 ^ k = 2 ^ k * (2 * c - 1) := fun c hc => by
    obtain ⟨c, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
    rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega, hM]
    have : 2 * 2 ^ k * (c + 1) = 2 ^ k * (2 * c + 1) + 2 ^ k := by ring
    omega
  have a3 : ∀ c : ℕ, 0 < c → 2 ^ k * (2 * c - 1) + 2 ^ k = 2 ^ k * (2 * c) := fun c hc => by
    obtain ⟨c, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
    rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega]; ring
  have m3 : ∀ c : Fin (2 ^ r), 0 < (c : ℕ) → Monotone (L2 fun u => y2 (θ2.symm (c, u))) := by
    intro c hc
    have hc2 := c.2
    have e1 := a2 c hc
    have e2 := a3 c hc
    refine hm2 _ (fun i j hij hj => ?_) (fun i j hij hi => ?_)
    · have hij' : (i : ℕ) ≤ j := hij
      exact S2' (2 * c - 1) (by omega) _ _ (by rw [hst _ _ hc, e1]; omega) (by rw [Fin.le_def, hst _ _ hc, hst _ _ hc]; omega)
        (by rw [hst _ _ hc, e1]; omega)
    · have hij' : (i : ℕ) ≤ j := hij
      have hj := j.2
      exact S2' (2 * c) (by omega) _ _ (by rw [hst _ _ hc, e1]; omega) (by rw [Fin.le_def, hst _ _ hc, hst _ _ hc]; omega)
        (by rw [hst _ _ hc, e1]; omega)
  have a4 : ∀ c : Fin (2 ^ r), 0 < (c : ℕ) → 2 ^ (k + 1) * (c : ℕ) - 2 ^ k + 2 ^ (k + 1) ≤ E := fun c hc => by
    have h3 : 2 ^ (k + 1) * (c : ℕ) ≤ 2 * 2 ^ k * (2 ^ r - 1) := by rw [hM]; exact Nat.mul_le_mul_left _ (by have := c.2; omega)
    have h4 : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * (c : ℕ) := Nat.mul_le_mul_left _ hc
    omega
  have U3 : ∀ i : Fin (2 ^ d), E ≤ i → y3 i = y2 i :=
    blocks_above θ2 (fun c => 0 < (c : ℕ)) (fun c => 2 ^ (k + 1) * (c : ℕ) - 2 ^ k) hst L2 y2 _ a4
  have W3 : Win y3 lo hi E :=
    blocks_win θ2 (fun c => 0 < (c : ℕ)) (fun c => 2 ^ (k + 1) * (c : ℕ) - 2 ^ k) hst L2 y2 hL2.zr m3 lo hi E
      (fun c hc => Or.inl (a4 c hc)) (by omega) W2
  -- the used places are sorted
  have same3 : SOn y2 0 E → y3 = y2 := fun h =>
    blocks_same θ2 (fun c => 0 < (c : ℕ)) (fun c => 2 ^ (k + 1) * (c : ℕ) - 2 ^ k) hst L2 y2 hL2.zr m3 fun c hc => h.sub (Nat.zero_le _) (a4 c hc)
  have same2 : SOn y1 0 E → y2 = y1 := fun h =>
    blocks_same θ1 (fun c => (c : ℕ) + 1 < 2 ^ r) (fun c => 2 ^ (k + 1) * (c : ℕ)) (fun c u _ => h1 c u) L2 y1 hL2.zr m2
      fun c hc => h.sub (Nat.zero_le _) ((a1 c hc).trans (by omega))
  have key : SOn y3 0 E := by
    rcases Nat.lt_or_ge lo (2 * 2 ^ k * (2 ^ r - 1)) with h3 | h3
    · have hq : lo / (2 * 2 ^ k) < 2 ^ r - 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact h3)
      have e1 := Nat.div_add_mod lo (2 * 2 ^ k)
      have e2 := Nat.mod_lt lo (show 0 < 2 * 2 ^ k by omega)
      set q := lo / (2 * 2 ^ k) with hqd
      rcases Nat.lt_or_ge (2 * 2 ^ k * q + 2 * 2 ^ k) hi with h4 | h4
      · have h5 := blocks_sorted θ2 (fun c => 0 < (c : ℕ)) (fun c => 2 ^ (k + 1) * (c : ℕ) - 2 ^ k) hst L2 y2 m3 ⟨q + 1, by omega⟩ (Nat.succ_pos q)
        have e3 : 2 ^ (k + 1) * (q + 1) = 2 * 2 ^ k * q + 2 * 2 ^ k := by rw [hM]; ring
        refine W3.sorted h5 ?_ ?_
        · simp only; rw [e3]; omega
        · simp only; rw [e3]; omega
      · have h5 := W2.sorted (S2 q (by omega)) (by rw [hM]; omega) (by rw [hM]; omega)
        rw [same3 h5]; exact h5
    · have h5 := W1.sorted (S1 (2 * (2 ^ r - 1)) (by omega)) (by rw [show 2 ^ k * (2 * (2 ^ r - 1)) = 2 * 2 ^ k * (2 ^ r - 1) by ring]; exact h3)
        (by rw [show 2 ^ k * (2 * (2 ^ r - 1)) = 2 * 2 ^ k * (2 ^ r - 1) by ring]; omega)
      have h6 := same2 h5
      have h7 : SOn y2 0 E := by rw [h6]; exact h5
      rw [same3 h7]; exact h7
  refine hm3 y3 (fun i j hij hj => key i j (Nat.zero_le _) hij hj) (fun i j hij hi => ?_)
  have hij' : (i : ℕ) ≤ j := hij
  have hj := j.2
  rw [U3 i hi, U3 j (by omega)]
  have e1 : 2 ^ k * (2 * 2 ^ r - 1) = E := by
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ r = q + 1 := ⟨2 ^ r - 1, by omega⟩
    rw [hEQ, hq, Nat.add_sub_cancel, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]; ring
  exact S2' (2 * 2 ^ r - 1) (by omega) i j (by omega) hij (by omega)

end ShuffleSort
