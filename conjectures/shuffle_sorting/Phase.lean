import conjectures.shuffle_sorting.Window
import conjectures.shuffle_sorting.Grow

/-! One phase: the tree puts almost every item near its place, and smaller sorters do the rest. -/

namespace ShuffleSort

open Finset ShuffleNet

lemma mono_count {n : ℕ} (h : Fin n → ℕ) (hm : Monotone h) (a : ℕ) (i : Fin n) : h i < a ↔ (i : ℕ) < #{j | h j < a} := by
  constructor
  · intro hi
    have h1 : Finset.Iic i ⊆ ({j | h j < a} : Finset (Fin n)) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [mem_filter, mem_univ, true_and]
      exact (hm hj).trans_lt hi
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iic] at h2
    omega
  · intro hi
    by_contra hcon
    have h1 : ({j | h j < a} : Finset (Fin n)) ⊆ Finset.Iio i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra h3
      have := hm (not_lt.1 h3)
      omega
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iio] at h2
    omega

/-- A key that tells, for almost every wire, whether its item is small or large. -/
theorem phase_sort {d k r T T1 m : ℕ} (hd : d = k + 1 + r) (hS : Srt k T) {F : (Fin (2 ^ d) → Bool) → Fin (2 ^ d) → Bool} (hF : Real d T1 F)
    (g : Fin (2 ^ d) → ℕ) (hm : 0 < m) (hN : 2 ^ d = m * 2 ^ k) (hg : #{w | g w < m} = 2 ^ d - 2 ^ k) (hcard : ∀ j < m, #{w | g w = j} ≤ 2 ^ k)
    (h0 : ∀ x w, g w < m → (g w + 1) * 2 ^ k ≤ zr x → F x w = false) (h1 : ∀ x w, g w < m → zr x ≤ g w * 2 ^ k → F x w = true) :
    Srt d (T1 + T + 83) := by
  obtain ⟨L, hL, hs⟩ := window_sort hd hS
  let σ : Equiv.Perm (Fin (2 ^ d)) := Tuple.sort g
  have hσ : Monotone (g ∘ σ) := Tuple.monotone_sort g
  refine ⟨_, ((hF.comp (Real.perm σ)).comp hL).pad (by omega), fun x => ?_⟩
  have hM : 0 < 2 ^ k := by positivity
  have hcnt : ∀ a, #{j | (g ∘ σ) j < a} = #{w | g w < a} := fun a => Finset.card_equiv σ (by simp)
  have key : ∀ a (i : Fin (2 ^ d)), g (σ i) < a ↔ (i : ℕ) < #{w | g w < a} := fun a i => by
    rw [← hcnt]; exact mono_count _ hσ a i
  have hj : min (zr x / 2 ^ k) (m - 1) < m := by omega
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = min (zr x / 2 ^ k) (m - 1) := ⟨_, rfl⟩
  have hsplit : #{w | g w < j0 + 1} ≤ #{w | g w < j0} + #{w | g w = j0} := by
    rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro w _ h h'; omega)]
    refine card_le_card fun w hw => ?_
    simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
    omega
  have hdm := Nat.div_mul_le_self (zr x) (2 ^ k)
  refine hs _ #{w | g w < j0} #{w | g w < j0 + 1} ⟨fun i hi => ?_, fun i hi hiE => ?_⟩ ?_ ?_ ?_
  · have h2 := (key _ i).2 hi
    refine h0 x (σ i) (by omega) ((Nat.mul_le_mul_right _ ?_).trans hdm)
    omega
  · have h2 : ¬ g (σ i) < j0 + 1 := fun h => by have := (key _ i).1 h; omega
    have h3 : g (σ i) < m := (key _ i).2 (by rw [hg]; exact hiE)
    refine h1 x (σ i) h3 ?_
    have h4 : zr x / 2 ^ k < g (σ i) := by omega
    exact ((Nat.div_lt_iff_lt_mul hM).1 h4).le
  · rw [← hg]
    refine card_le_card fun w hw => ?_
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    omega
  · refine card_le_card fun w hw => ?_
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    omega
  · exact hsplit.trans (Nat.add_le_add_left (hcard j0 (by omega)) _)

section
variable {W : Type} [Fintype W] {B N t : ℕ} {lev idx : W → ℕ} {size : ℕ → ℕ}

/-- The wires below one bag. -/
lemma Geo.card_anc (h : Geo B N t lev idx size) (hB : 0 < B) (hN : Fintype.card W = N) (J i0 j : ℕ) (hJ : J ≤ i0) :
    #{w | i0 ≤ lev w ∧ idx w / B ^ (lev w - J) = j} * B ^ J ≤ N := by
  classical
  have h1 : #{w | i0 ≤ lev w ∧ idx w / B ^ (lev w - J) = j} ≤ ∑ i ∈ (range (t + 1)).filter (i0 ≤ ·), B ^ (i - J) * size i := by
    rw [card_eq_sum_card_fiberwise (f := lev) (t := (range (t + 1)).filter (i0 ≤ ·)) (fun w hw => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
      have := h.lev_le w
      simp; omega)]
    refine sum_le_sum fun i hi => ?_
    rw [filter_filter, card_eq_sum_card_fiberwise (f := idx) (t := Finset.Ico (j * B ^ (i - J)) (j * B ^ (i - J) + B ^ (i - J))) (fun w hw => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
      obtain ⟨⟨_, h2⟩, h3⟩ := hw
      rw [h3] at h2
      have h4 := Nat.div_mul_le_self (idx w) (B ^ (i - J))
      have h5 := Nat.lt_div_mul_add (a := idx w) (b := B ^ (i - J)) (by positivity)
      rw [h2] at h4 h5
      simp only [coe_Ico, Set.mem_Ico]; omega)]
    refine (sum_le_card_nsmul _ _ (size i) fun a _ => ?_).trans (by simp)
    by_cases ha : a < B ^ i
    · rw [← h.card i a ha, filter_filter]
      refine card_le_card fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw.1.2, hw.2⟩
    · rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [filter_eq_empty_iff]
        intro w hw h3
        simp only [mem_filter, mem_univ, true_and] at hw
        have := h.idx_lt w
        rw [hw.2, h3] at this
        exact ha this
  calc _ ≤ (∑ i ∈ (range (t + 1)).filter (i0 ≤ ·), B ^ (i - J) * size i) * B ^ J := Nat.mul_le_mul_right _ h1
    _ = ∑ i ∈ (range (t + 1)).filter (i0 ≤ ·), B ^ i * size i := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_filter] at hi
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ ∑ i ∈ range (t + 1), B ^ i * size i := sum_le_sum_of_subset (filter_subset _ _)
    _ = N := h.sum_size hN

/-- The wires near the root. -/
lemma Geo.card_shallow (h : Geo B N t lev idx size) (hB : 2 ≤ B) (X : ℕ) (hN : N = X * B ^ (t + 3)) (i0 : ℕ) :
    #{w | lev w < i0} ≤ X * B ^ (6 * i0) := by
  classical
  induction i0 with
  | zero => simp
  | succ i ih =>
    have h1 : #{w | lev w < i + 1} ≤ #{w | lev w < i} + #{w | lev w = i} := by
      rw [← card_union_of_disjoint (by rw [disjoint_filter]; intro w _ h h'; omega)]
      refine card_le_card fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
      omega
    rw [h.card_level] at h1
    have h2 : size i ≤ X * B ^ (5 * i + 3) := by
      refine Nat.le_of_mul_le_mul_right ((h.size_le i).trans (le_of_eq ?_)) (show 0 < B ^ t by positivity)
      rw [hN]; ring
    have h3 : B ^ i * size i ≤ X * B ^ (6 * i) * B ^ 3 := by
      calc _ ≤ B ^ i * (X * B ^ (5 * i + 3)) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    have h4 : 1 + B ^ 3 ≤ B ^ 6 := by
      have h5 : 8 ≤ B ^ 3 := by calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left hB 3
      have h6 : B ^ 6 = B ^ 3 * B ^ 3 := by ring
      nlinarith
    calc _ ≤ X * B ^ (6 * i) + X * B ^ (6 * i) * B ^ 3 := by omega
      _ = X * B ^ (6 * i) * (1 + B ^ 3) := by ring
      _ ≤ X * B ^ (6 * i) * B ^ 6 := Nat.mul_le_mul_left _ h4
      _ = _ := by ring

end

/-- **One phase.** -/
theorem phase {β K T0 J κ i0 d T : ℕ} (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K) (hd : d = K + β * T0) (hn : d ≤ 1000 * K) (hJ : 1 ≤ J) (hJi : J ≤ i0)
    (hκ : K ≤ β * κ) (h9 : 9 * J + κ < 4 * i0 + 7) (h6 : 6 * i0 + J ≤ T0) (hS : Srt (d - β * J) T) : Srt d (T + 68 * T0 + 83) := by
  classical
  have hT3 : 3 ≤ T0 := by omega
  have hcardW : Fintype.card (Fin (2 ^ d)) = 2 ^ K * (2 ^ β) ^ T0 := by rw [Fintype.card_fin, hd, pow_add, pow_mul]
  obtain ⟨F, lev, idx, size, tr⟩ := tree_exists hβ hK hcardW (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by norm_num) hn) (T0 - 3) (by omega)
  obtain ⟨B, hBdef⟩ : ∃ B, B = 2 ^ β := ⟨_, rfl⟩
  have hB2 : 2 ≤ B := by
    rw [hBdef]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB0 : 0 < B := by omega
  have hg := tr.geo
  have hsl := tr.sl
  have hsr := tr.sr
  rw [← hBdef] at hg hsl hsr hcardW
  rw [hcardW] at hg hsl hsr
  have hJT : J ≤ T0 := by omega
  have hbJ : β * J ≤ β * T0 := Nat.mul_le_mul_left _ hJT
  have hMe : 2 ^ (d - β * J) = 2 ^ K * B ^ (T0 - J) := by
    rw [hBdef, ← pow_mul, ← pow_add, Nat.mul_sub, hd]; congr 1; omega
  have hNe : 2 ^ d = 2 ^ K * B ^ T0 := by rw [← hcardW, Fintype.card_fin]
  have hNM : 2 ^ d = B ^ J * 2 ^ (d - β * J) := by
    rw [hMe, hNe, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hJT]
  have hNM' : 2 ^ K * B ^ T0 = B ^ J * 2 ^ (d - β * J) := by rw [← hNe, hNM]
  have hbj1 : 50 ≤ β * J := by calc 50 = 50 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul hβ hJ
  -- the unused wires
  have hsh : #{w | lev w < i0} ≤ 2 ^ (d - β * J) := by
    refine (hg.card_shallow hB2 (2 ^ K) (by rw [show T0 - 3 + 3 = T0 by omega]) i0).trans ?_
    rw [hMe]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB0 (by omega))
  obtain ⟨Sp, hSp, hSpc⟩ := Finset.exists_superset_card_eq hsh (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hdeep : ∀ w, w ∉ Sp → i0 ≤ lev w := fun w hw => by
    by_contra hcon
    exact hw (hSp (by simp; omega))
  let g : Fin (2 ^ d) → ℕ := fun w => if w ∈ Sp then B ^ J else idx w / B ^ (lev w - J)
  have hgn : ∀ w, w ∉ Sp → g w = idx w / B ^ (lev w - J) := fun w hw => by simp [g, hw]
  have hgy : ∀ w, w ∈ Sp → g w = B ^ J := fun w hw => by simp [g, hw]
  have hanc : ∀ w, w ∉ Sp → g w < B ^ J := fun w hw => by
    rw [hgn w hw, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (hJi.trans (hdeep w hw))]
    exact hg.idx_lt w
  have hnot : ∀ w, g w < B ^ J → w ∉ Sp := fun w hw h => by rw [hgy w h] at hw; exact lt_irrefl _ hw
  -- the exponents do not allow a mistake
  have hexp : ∀ i, i0 ≤ i → ∀ c : ℕ, c * B ^ (T0 - 3 + 10 + 9 * (i - J)) ≤ 2 ^ K * B ^ T0 * B ^ (5 * i) → c = 0 := by
    intro i hi c hc
    by_contra hcon
    have h2 : B ^ (T0 - 3 + 10 + 9 * (i - J)) ≤ B ^ (κ + T0 + 5 * i) := by
      calc _ ≤ c * B ^ (T0 - 3 + 10 + 9 * (i - J)) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hcon)
        _ ≤ _ := hc
        _ ≤ B ^ κ * B ^ T0 * B ^ (5 * i) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          rw [hBdef, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hκ
        _ = _ := by rw [← pow_add, ← pow_add]
    have h3 := (Nat.pow_le_pow_iff_right (by omega : 1 < B)).1 h2
    omega
  have hS' : Srt d (17 * (4 * (T0 - 3)) + T + 83) := by
    refine phase_sort (k := d - β * J) (r := β * J - 1) (m := B ^ J) (by omega) hS tr.net.real g (by positivity) hNM ?_ ?_ ?_ ?_
    · have h2 : ({w | g w < B ^ J} : Finset (Fin (2 ^ d))) = Spᶜ := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_compl]; exact ⟨hnot w, hanc w⟩
      rw [h2, card_compl, hSpc, Fintype.card_fin]
    · intro j hj
      have h2 := hg.card_anc hB0 hcardW J i0 j hJi
      rw [hNM', mul_comm] at h2
      refine le_trans (card_le_card fun w hw => ?_) (Nat.le_of_mul_le_mul_left h2 (by positivity))
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have h3 := hnot w (by rw [hw]; exact hj)
      exact ⟨hdeep w h3, by rw [← hgn w h3, hw]⟩
    · intro x w hw hz
      have h3 := hnot w hw
      have h4 := hdeep w h3
      by_contra hcon
      have h5 := hexp (lev w) h4 _ (hsl x (lev w) (lev w - J) (Nat.sub_le _ _))
      rw [card_eq_zero, filter_eq_empty_iff] at h5
      refine h5 (mem_univ w) ⟨rfl, by simpa using hcon, ?_⟩
      rw [← hgn w h3, hNM']
      calc (g w + 1) * B ^ (lev w - J) * (B ^ J * 2 ^ (d - β * J)) = (g w + 1) * 2 ^ (d - β * J) * (B ^ (lev w - J) * B ^ J) := by ring
        _ = (g w + 1) * 2 ^ (d - β * J) * B ^ lev w := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ _ := Nat.mul_le_mul_right _ hz
    · intro x w hw hz
      have h3 := hnot w hw
      have h4 := hdeep w h3
      by_contra hcon
      have h5 := hexp (lev w) h4 _ (hsr x (lev w) (lev w - J) (Nat.sub_le _ _))
      rw [card_eq_zero, filter_eq_empty_iff] at h5
      refine h5 (mem_univ w) ⟨rfl, by simpa using hcon, ?_⟩
      rw [← hgn w h3, hNM']
      calc zr x * B ^ lev w ≤ g w * 2 ^ (d - β * J) * B ^ lev w := Nat.mul_le_mul_right _ hz
        _ = g w * 2 ^ (d - β * J) * (B ^ (lev w - J) * B ^ J) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = _ := by ring
  obtain ⟨L, hL, hm⟩ := hS'
  exact ⟨L, hL.pad (by omega), hm⟩

end ShuffleSort
