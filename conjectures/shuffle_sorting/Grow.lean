import conjectures.shuffle_sorting.Local

/-! The tree of bags exists at every time. -/

namespace ShuffleSort

open Finset

variable {W : Type} [Fintype W]

structure Tree (β K T0 t : ℕ) (F : (W → Bool) → W → Bool) (lev idx : W → ℕ) (size : ℕ → ℕ) : Prop where
  net : Net K (4 * t) F
  geo : Geo (2 ^ β) (Fintype.card W) t lev idx size
  sl : SL (2 ^ β) (Fintype.card W) t F lev idx
  sr : SR (2 ^ β) (Fintype.card W) t F lev idx
  dvd : ∀ i, 2 ^ K * (2 ^ β) ^ (T0 - t - 3) ∣ size i

lemma tree_zero {β K T0 : ℕ} (hW : Fintype.card W = 2 ^ K * (2 ^ β) ^ T0) :
    Tree β K T0 0 (id : (W → Bool) → W → Bool) (fun _ => 0) (fun _ => 0) (fun i => if i = 0 then Fintype.card W else 0) where
  net := Net.nil
  geo :=
    { idx_lt := fun w => by simp
      card := fun i a ha => by
        by_cases hi : i = 0
        · subst hi
          obtain rfl : a = 0 := by simpa using ha
          simp
        · have hi' : ¬ 0 = i := fun h => hi h.symm
          simp [hi, hi']
      size_le := fun i => by
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      odd := fun i hi => by
        have : i ≠ 0 := by rintro rfl; simp at hi
        simp [this]
      lev_le := fun w => le_rfl }
  sl := fun x i k hk => by
    have : #{w : W | 0 = i ∧ id x w = true ∧ (0 / (2 ^ β) ^ k + 1) * (2 ^ β) ^ k * Fintype.card W ≤ zr x * (2 ^ β) ^ i} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro w - ⟨rfl, h1, h2⟩
      obtain rfl : k = 0 := by omega
      simp at h2
      have h3 := zr_add_on x
      have h4 : on x = 0 := by omega
      rw [on, card_eq_zero, filter_eq_empty_iff] at h4
      exact h4 (mem_univ w) h1
    rw [this]; simp
  sr := fun x i k hk => by
    have : #{w : W | 0 = i ∧ id x w = false ∧ zr x * (2 ^ β) ^ i ≤ 0 / (2 ^ β) ^ k * (2 ^ β) ^ k * Fintype.card W} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro w - ⟨rfl, h1, h2⟩
      simp at h2
      rw [zr, card_eq_zero, filter_eq_empty_iff] at h2
      exact h2 (mem_univ w) h1
    rw [this]; simp
  dvd := fun i => by
    by_cases hi : i = 0
    · subst hi; simp only [ite_true]; rw [hW]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
    · simp [hi]

section
variable {β K T0 t : ℕ} {F : (W → Bool) → W → Bool} {lev idx : W → ℕ} {size : ℕ → ℕ}

/-- The part of a bag that goes up, in cubes from each end. -/
def Lam (B T0 t i : ℕ) : ℕ := B ^ (T0 + 5 * i - t - 8)

def upS (B K T0 t : ℕ) (size : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if size i ≤ 2 * Lam B T0 t i * 2 ^ K then size i else 2 * Lam B T0 t i * 2 ^ K

def endS (B K T0 t : ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else Lam B T0 t i * 2 ^ K

lemma Lam_eq (B : ℕ) {N i : ℕ} (hN : N = 2 ^ K * B ^ T0) (ht : t + 4 ≤ T0) (hi : i ≠ 0) :
    Lam B T0 t i * 2 ^ K * B ^ (t + 8) = N * B ^ (5 * i) := by
  unfold Lam
  have h : B ^ (T0 + 5 * i - t - 8) * B ^ (t + 8) = B ^ T0 * B ^ (5 * i) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hN]
  calc _ = 2 ^ K * (B ^ (T0 + 5 * i - t - 8) * B ^ (t + 8)) := by ring
    _ = _ := by rw [h]; ring

lemma upS_le (B : ℕ) (i : ℕ) : upS B K T0 t size i ≤ size i := by
  unfold upS; split_ifs <;> omega

lemma upS_dvd {B : ℕ} (hd : ∀ i, 2 ^ K * B ^ (T0 - t - 3) ∣ size i) (ht : t + 4 ≤ T0) (i : ℕ) :
    2 ^ K * B ^ (T0 - t - 3) ∣ upS B K T0 t size i := by
  unfold upS
  split_ifs with h1 h2
  · simp
  · exact hd i
  · unfold Lam
    rw [mul_right_comm, mul_comm (2 * 2 ^ K), mul_comm 2, ← mul_assoc, mul_comm _ (2 ^ K)]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))) _

lemma node_exists (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K) (hW : Fintype.card W = 2 ^ K * (2 ^ β) ^ T0) (hn : Fintype.card W ≤ 2 ^ (1000 * K))
    (ht : t + 4 ≤ T0) (hg : Geo (2 ^ β) (Fintype.card W) t lev idx size) (hd : ∀ i, 2 ^ K * (2 ^ β) ^ (T0 - t - 3) ∣ size i)
    (s : ℕ → ℕ) (hs : ∀ i, 2 ^ β * s i = size i - upS (2 ^ β) K T0 t size i) (hsize : ∀ i, size i ≤ Fintype.card W)
    (i : ℕ) (P : Type) [Fintype P] (hP : Fintype.card P = size i) (hP0 : 0 < Fintype.card P) :
    ∃ G dest, BagStep K (2 ^ β) (upS (2 ^ β) K T0 t size i) (s i) (endS (2 ^ β) K T0 t i) (P := P) G dest := by
  have hKd : 2 ^ K ∣ Fintype.card P := by rw [hP]; exact (dvd_mul_right _ _).trans (hd i)
  by_cases hi : i = 0
  · have h1 : upS (2 ^ β) K T0 t size i = 0 := by simp [upS, hi]
    have h2 : endS (2 ^ β) K T0 t i = 0 := by simp [endS, hi]
    rw [h1, h2]
    exact bag_root hβ hK hKd hP0 (by rw [hs, h1, hP, Nat.sub_zero])
  by_cases h : size i ≤ 2 * Lam (2 ^ β) T0 t i * 2 ^ K
  · have h1 : upS (2 ^ β) K T0 t size i = Fintype.card P := by simp [upS, hi, h, hP]
    have h2 : s i = 0 := by
      have := hs i
      rw [h1, hP, Nat.sub_self] at this
      rcases Nat.mul_eq_zero.1 this with h3 | h3
      · exact absurd h3 (by positivity)
      · exact h3
    rw [h1, h2]
    exact ⟨_, _, bag_small hKd⟩
  · have h1 : upS (2 ^ β) K T0 t size i = 2 * Lam (2 ^ β) T0 t i * 2 ^ K := by simp [upS, hi, h]
    have h2 : endS (2 ^ β) K T0 t i = Lam (2 ^ β) T0 t i * 2 ^ K := by simp [endS, hi]
    obtain ⟨M, hM⟩ := hKd
    rw [mul_comm] at hM
    have h3 : 2 * Lam (2 ^ β) T0 t i < M := by
      rw [← hP, hM] at h
      by_contra hcon
      exact h (Nat.mul_le_mul_right _ (not_lt.1 hcon))
    rw [h1, h2]
    refine bag_big hβ hK hM ?_ (by unfold Lam; positivity) h3 ?_ ?_
    · rw [← hM, hP]; exact (hsize i).trans hn
    · refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 ^ K * (2 ^ β) ^ t by positivity)
      calc M * (2 ^ K * (2 ^ β) ^ t) = size i * (2 ^ β) ^ t := by rw [← hP, hM]; ring
        _ ≤ Fintype.card W * (2 ^ β) ^ (5 * i) := hg.size_le i
        _ = Lam (2 ^ β) T0 t i * 2 ^ K * (2 ^ β) ^ (t + 8) := (Lam_eq (2 ^ β) hW ht hi).symm
        _ = _ := by ring
    · rw [hs, h1, ← hP, hM, Nat.sub_mul]

theorem tree_step (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K) (hW : Fintype.card W = 2 ^ K * (2 ^ β) ^ T0) (hn : Fintype.card W ≤ 2 ^ (1000 * K))
    (ht : t + 4 ≤ T0) (h : Tree β K T0 t F lev idx size) :
    ∃ (F' : (W → Bool) → W → Bool) (lev' idx' : W → ℕ) (size' : ℕ → ℕ), Tree β K T0 (t + 1) F' lev' idx' size' := by
  classical
  set B := 2 ^ β with hBdef
  have hB : 1000 ≤ B := by
    calc 1000 ≤ 2 ^ 50 := by norm_num
      _ ≤ B := Nat.pow_le_pow_right (by norm_num) hβ
  have hB0 : 0 < B := by omega
  set N := Fintype.card W with hN
  have hN0 : 0 < N := by rw [hW]; positivity
  have hg := h.geo
  set U := upS B K T0 t size with hU
  have hUle : ∀ i, U i ≤ size i := upS_le B
  have hUd := upS_dvd (B := B) h.dvd ht
  have hu : 2 ^ K * B ^ (T0 - t - 3) = B * (2 ^ K * B ^ (T0 - (t + 1) - 3)) := by
    rw [show T0 - t - 3 = (T0 - (t + 1) - 3) + 1 by omega, pow_succ]; ring
  set u := 2 ^ K * B ^ (T0 - (t + 1) - 3) with hudef
  let s : ℕ → ℕ := fun i => (size i - U i) / B
  have hs : ∀ i, B * s i = size i - U i := by
    intro i
    refine Nat.mul_div_cancel' ?_
    have := Nat.dvd_sub (h.dvd i) (hUd i)
    rw [hu] at this
    exact (dvd_mul_right _ _).trans this
  have hsd : ∀ i, u ∣ s i := by
    intro i
    have := Nat.dvd_sub (h.dvd i) (hUd i)
    rw [hu, ← hs] at this
    exact Nat.dvd_of_mul_dvd_mul_left hB0 this
  have hsize : ∀ i, size i ≤ N := by
    intro i
    by_cases h0 : size i = 0
    · omega
    · have h1 := hg.card i 0 (by positivity)
      rw [← h1]; exact card_le_univ _
  obtain ⟨F', dest, hF', L⟩ := local_exists h.net hg hB0 U s (endS B K T0 t) hUle hs
    (fun i P _ hP hP0 => node_exists hβ hK hW hn ht hg h.dvd s hs hsize i P hP hP0)
  have hUb : ∀ i, U i * B ^ (t + 8) ≤ 2 * N * B ^ (5 * i) := by
    intro i
    by_cases hi : i = 0
    · have : U i = 0 := by simp [hU, upS, hi]
      rw [this]; simp
    · have h1 : U i ≤ 2 * Lam B T0 t i * 2 ^ K := by
        simp only [hU, upS, hi, ite_false]; split_ifs with h2
        · exact h2
        · exact le_rfl
      calc U i * B ^ (t + 8) ≤ 2 * Lam B T0 t i * 2 ^ K * B ^ (t + 8) := Nat.mul_le_mul_right _ h1
        _ = 2 * (Lam B T0 t i * 2 ^ K * B ^ (t + 8)) := by ring
        _ = _ := by rw [Lam_eq B hW ht hi]; ring
  -- the new bags
  let lev' : W → ℕ := fun w => if dest w = none then lev w - 1 else lev w + 1
  let idx' : W → ℕ := fun w => match dest w with | none => idx w / B | some e => idx w * B + e
  have hpos : ∀ w, dest w = none → 0 < lev w := by
    intro w hw
    by_contra hcon
    have h0 : lev w = 0 := by omega
    have h1 := hg.idx_lt w
    rw [h0, pow_zero] at h1
    have h2 := L.up 0 0 (by simp)
    have h3 : U 0 = 0 := by simp [hU, upS]
    rw [h3, card_eq_zero, filter_eq_empty_iff] at h2
    exact h2 (mem_univ w) ⟨h0, by omega, hw⟩
  have hmove : ∀ w, (lev' w + 1 = lev w ∧ idx' w = idx w / B) ∨ (lev' w = lev w + 1 ∧ ∃ e < B, idx' w = idx w * B + e) := by
    intro w
    rcases hd : dest w with _ | e
    · refine Or.inl ⟨?_, ?_⟩
      · simp only [lev', hd, ite_true]; have := hpos w hd; omega
      · simp only [idx', hd]
    · refine Or.inr ⟨?_, e, L.lt w e hd, ?_⟩
      · simp [lev', hd]
      · simp only [idx', hd]
  have hdown : ∀ w, lev' w = lev w + 1 ↔ dest w ≠ none := by
    intro w
    by_cases hd : dest w = none
    · simp only [lev', hd, ite_true]; have := hpos w hd; constructor
      · intro h; omega
      · intro h; exact absurd rfl h
    · simp [lev', hd]
  have hidx_some : ∀ w e, dest w = some e → idx' w = idx w * B + e := by intro w e hd; simp only [idx', hd]
  have hidx_none : ∀ w, dest w = none → idx' w = idx w / B := by intro w hd; simp only [idx', hd]
  have hidx' : ∀ w, idx' w < B ^ lev' w := by
    intro w
    have h1 := hg.idx_lt w
    rcases hmove w with ⟨h2, h3⟩ | ⟨h2, e, he, h3⟩
    · rw [h3, Nat.div_lt_iff_lt_mul hB0, ← pow_succ, h2]; exact h1
    · rw [h2, h3, pow_succ]
      calc idx w * B + e < idx w * B + B := by omega
        _ = (idx w + 1) * B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h1
  -- the step for ones and for zeros
  have hSL : StepL B N t F F' lev idx lev' idx' size :=
    { move := hmove
      ones := L.ones
      few := fun x i a hi hx => by
        have h1 := L.fewOnes x i a (by
          simp only [endS, Nat.pos_iff_ne_zero.1 hi, ite_false]
          refine Nat.le_of_mul_le_mul_right ?_ (show 0 < B ^ (t + 8) by positivity)
          rw [Lam_eq B hW ht (by omega)]
          refine le_trans (le_of_eq ?_) hx
          rw [mul_assoc, ← pow_add]; congr 2; omega)
        refine le_trans (le_of_eq ?_) h1
        congr 2; ext w; simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun h2 => and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [← h2]; exact hdown w
      split := fun i a => by
        obtain ⟨err, h1, h2⟩ := L.split i a
        refine ⟨err + U i, ?_, fun x c hc => ?_⟩
        · have h3 : err * B ^ (t + 8) ≤ 3 * N * B ^ (5 * i) := by
            calc err * B ^ (t + 8) = err * B ^ 7 * (B * B ^ t) := by ring
              _ ≤ 3 * s i * (B * B ^ t) := Nat.mul_le_mul_right _ h1
              _ = 3 * (B * s i) * B ^ t := by ring
              _ ≤ 3 * size i * B ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by rw [hs]; omega))
              _ = 3 * (size i * B ^ t) := by ring
              _ ≤ 3 * (N * B ^ (5 * i)) := Nat.mul_le_mul_left _ (hg.size_le i)
              _ = _ := by ring
          have h4 := hUb i
          calc _ = err * B ^ (t + 8) + U i * B ^ (t + 8) := by ring
            _ ≤ 3 * N * B ^ (5 * i) + 2 * N * B ^ (5 * i) := Nat.add_le_add h3 h4
            _ = _ := by ring
        · have h3 := (h2 x c hc).1
          have h4 : #{w | lev w = i ∧ idx w = a ∧ F' x w = true ∧ lev' w = i + 1 ∧ idx' w < a * B + c} =
              #{w | lev w = i ∧ idx w = a ∧ F' x w = true ∧ (dest w).any (fun e => decide (e < c)) = true} := by
            congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
            refine and_congr_right fun h5 => and_congr_right fun h6 => and_congr_right fun _ => ?_
            rw [← h5, hdown w]
            rcases hd : dest w with _ | e
            · simp
            · rw [hidx_some w e hd, h6]; simp
          have h5 : #{w | lev w = i ∧ F x w = false ∧ idx w = a} = #{w | lev w = i ∧ idx w = a ∧ F x w = false} := by
            congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; tauto
          rw [h4, h5]
          refine (Nat.mul_le_mul_left B h3).trans ?_
          rw [mul_add, Nat.mul_sub]
          refine Nat.add_le_add_left (Nat.sub_le_sub_right ?_ _) _
          calc B * (c * s i) = c * (B * s i) := by ring
            _ ≤ c * size i := Nat.mul_le_mul_left _ (by rw [hs]; omega) }
  have hSR : StepR B N t F F' lev idx lev' idx' size :=
    { zeros := L.zeros
      few := fun x i a hi hx => by
        have h1 := L.fewZeros x i a (by
          simp only [endS, Nat.pos_iff_ne_zero.1 hi, ite_false]
          refine Nat.le_of_mul_le_mul_right ?_ (show 0 < B ^ (t + 8) by positivity)
          rw [Lam_eq B hW ht (by omega)]
          refine le_trans (le_of_eq ?_) hx
          rw [mul_assoc, ← pow_add]; congr 2; omega)
        refine le_trans (le_of_eq ?_) h1
        congr 2; ext w; simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun h2 => and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [← h2]; exact hdown w
      split := fun i a => by
        obtain ⟨err, h1, h2⟩ := L.split i a
        refine ⟨err + U i, ?_, fun x c hc => ?_⟩
        · have h3 : err * B ^ (t + 8) ≤ 3 * N * B ^ (5 * i) := by
            calc err * B ^ (t + 8) = err * B ^ 7 * (B * B ^ t) := by ring
              _ ≤ 3 * s i * (B * B ^ t) := Nat.mul_le_mul_right _ h1
              _ = 3 * (B * s i) * B ^ t := by ring
              _ ≤ 3 * size i * B ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by rw [hs]; omega))
              _ = 3 * (size i * B ^ t) := by ring
              _ ≤ 3 * (N * B ^ (5 * i)) := Nat.mul_le_mul_left _ (hg.size_le i)
              _ = _ := by ring
          have h4 := hUb i
          calc _ = err * B ^ (t + 8) + U i * B ^ (t + 8) := by ring
            _ ≤ 3 * N * B ^ (5 * i) + 2 * N * B ^ (5 * i) := Nat.add_le_add h3 h4
            _ = _ := by ring
        · have h3 := (h2 x c hc).2
          have h4 : #{w | lev w = i ∧ idx w = a ∧ F' x w = false ∧ lev' w = i + 1 ∧ a * B + c ≤ idx' w} =
              #{w | lev w = i ∧ idx w = a ∧ F' x w = false ∧ (dest w).any (fun e => decide (c ≤ e)) = true} := by
            congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
            refine and_congr_right fun h5 => and_congr_right fun h6 => and_congr_right fun _ => ?_
            rw [← h5, hdown w]
            rcases hd : dest w with _ | e
            · simp
            · rw [hidx_some w e hd, h6]; simp
          have h5 : #{w | lev w = i ∧ F x w = false ∧ idx w = a} = #{w | lev w = i ∧ idx w = a ∧ F x w = false} := by
            congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; tauto
          rw [h4, h5]
          set z := #{w | lev w = i ∧ idx w = a ∧ F x w = false} with hz
          refine (Nat.mul_le_mul_left B h3).trans ?_
          have h6 : c * size i ≤ B * (c * s i) + B * U i := by
            have h7 : size i = B * s i + U i := by have := hs i; have := hUle i; omega
            calc c * size i = B * (c * s i) + c * U i := by rw [h7]; ring
              _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
          rw [mul_add, mul_add, Nat.mul_sub]
          omega }
  have hdvdN : B ^ (t + 1) ∣ N := by rw [hW]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  let size' : ℕ → ℕ := fun i => (if i = 0 then 0 else s (i - 1)) + B * U (i + 1)
  refine ⟨F', lev', idx', size', ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 4 * (t + 1) = 4 * t + 4 by ring]; exact hF'
  · refine ⟨hidx', fun i a ha => ?_, fun i => ?_, fun i hi => ?_, fun w => ?_⟩
    · -- the sizes
      have e1 : ({w | lev' w = i ∧ idx' w = a} : Finset W) = ({w | (lev w = i + 1 ∧ dest w = none) ∧ idx w / B = a} : Finset W) ∪
          ({w | lev w + 1 = i ∧ idx w = a / B ∧ dest w = some (a % B)} : Finset W) := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_union]
        rcases hd : dest w with _ | e
        · have := hpos w hd
          rw [hidx_none w hd]
          simp only [lev', hd, ite_true]
          constructor
          · rintro ⟨h1, h2⟩; exact Or.inl ⟨⟨by omega, trivial⟩, h2⟩
          · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨_, _, h3⟩)
            · exact ⟨by omega, h2⟩
            · simp at h3
        · have he := L.lt w e hd
          rw [hidx_some w e hd]
          simp only [lev', hd, reduceCtorEq, ite_false, and_false, false_and, false_or, Option.some.injEq]
          refine and_congr_right fun _ => ?_
          constructor
          · rintro rfl
            rw [mul_comm, Nat.mul_add_div hB0, Nat.div_eq_of_lt he, Nat.mul_add_mod, Nat.mod_eq_of_lt he]; simp
          · rintro ⟨h1, h2⟩; rw [h1, h2, mul_comm]; exact Nat.div_add_mod a B
      have e2 : Disjoint ({w | (lev w = i + 1 ∧ dest w = none) ∧ idx w / B = a} : Finset W)
          ({w | lev w + 1 = i ∧ idx w = a / B ∧ dest w = some (a % B)} : Finset W) := by
        rw [disjoint_filter]; rintro w - ⟨⟨h1, _⟩, _⟩ ⟨h2, _⟩; omega
      have e3 : #({w | (lev w = i + 1 ∧ dest w = none) ∧ idx w / B = a} : Finset W) = B * U (i + 1) := by
        rw [card_eq_sum_card_fiberwise (f := fun w => idx w % B) (t := range B) (fun w _ => by simpa using Nat.mod_lt _ hB0)]
        rw [sum_congr rfl (g := fun _ => U (i + 1))]
        · simp
        · intro e he
          rw [mem_range] at he
          rw [← L.up (i + 1) (a * B + e) (by
            rw [pow_succ]
            calc a * B + e < (a + 1) * B := by rw [add_mul, one_mul]; omega
              _ ≤ _ := Nat.mul_le_mul_right _ ha), filter_filter]
          congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            refine ⟨h1, ?_, h2⟩
            rw [← h3, ← h4, mul_comm]; exact (Nat.div_add_mod _ _).symm
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨⟨h1, h3⟩, ?_⟩, ?_⟩
            · rw [h2, mul_comm, Nat.mul_add_div hB0, Nat.div_eq_of_lt he, add_zero]
            · rw [h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      rw [e1, card_union_of_disjoint e2, e3, add_comm]
      simp only [size']
      congr 1
      by_cases hi : i = 0
      · subst hi <;> simp
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp only [hi, ite_false, Nat.add_sub_cancel]
        rw [← L.down j (a / B) (a % B) (by rw [Nat.div_lt_iff_lt_mul hB0, ← pow_succ]; exact ha) (Nat.mod_lt _ hB0)]
        congr 1
    · -- size bound
      have h1 : B * U (i + 1) * B ^ (t + 1) * 2 ≤ N * B ^ (5 * i) := by
        have h2 := hUb (i + 1)
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < B ^ 5 by positivity)
        calc B * U (i + 1) * B ^ (t + 1) * 2 * B ^ 5 ≤ B * U (i + 1) * B ^ (t + 1) * 2 * B ^ 5 := le_rfl
          _ = 2 * (U (i + 1) * B ^ (t + 7)) := by ring
          _ ≤ N * B ^ (5 * i) * B ^ 5 := by
              have h3 : U (i + 1) * B ^ (t + 7) * 1000 ≤ 2 * (N * B ^ (5 * i) * B ^ 5) := by
                calc _ ≤ U (i + 1) * B ^ (t + 7) * B := Nat.mul_le_mul_left _ hB
                  _ = U (i + 1) * B ^ (t + 8) := by ring
                  _ ≤ _ := h2
                  _ = _ := by ring
              omega
      have h4 : (if i = 0 then 0 else s (i - 1)) * B ^ (t + 1) * 2 ≤ N * B ^ (5 * i) := by
        by_cases hi : i = 0
        · simp [hi]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [hi, ite_false, Nat.add_sub_cancel]
          calc s j * B ^ (t + 1) * 2 = 2 * ((B * s j) * B ^ t) := by ring
            _ ≤ 2 * (size j * B ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by rw [hs]; omega))
            _ ≤ 2 * (N * B ^ (5 * j)) := Nat.mul_le_mul_left _ (hg.size_le j)
            _ ≤ B ^ 5 * (N * B ^ (5 * j)) := Nat.mul_le_mul_right _ (by
                calc 2 ≤ B ^ 1 := by rw [pow_one]; omega
                  _ ≤ _ := Nat.pow_le_pow_right hB0 (by norm_num))
            _ = _ := by ring
      simp only [size']
      rw [add_mul]
      have h5 : ∀ a b c : ℕ, a * 2 ≤ c → b * 2 ≤ c → a + b ≤ c := by omega
      exact h5 _ _ _ h4 h1
    · -- parity
      have h1 : U (i + 1) = 0 := by have := hUle (i + 1); rw [hg.odd (i + 1) (by omega)] at this; omega
      simp only [size']
      rw [h1]
      by_cases h0 : i = 0
      · simp [h0]
      · simp only [h0, ite_false, mul_zero, add_zero]
        have h2 := hs (i - 1)
        rw [hg.odd (i - 1) (by omega), Nat.zero_sub] at h2
        rcases Nat.mul_eq_zero.1 h2 with h3 | h3
        · omega
        · exact h3
    · have := hg.lev_le w
      rcases hmove w with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
  · exact step_left hg hB rfl hN0 hdvdN (fun x y hxy => h.net.mono hxy) h.net.zr hSL h.sl h.sr
  · exact step_right hg hB rfl hN0 hdvdN (fun x y hxy => h.net.mono hxy) h.net.zr hidx' hmove hSR h.sl h.sr
  · intro i
    refine Nat.dvd_add ?_ ?_
    · by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ite_false]; exact hsd _
    · have := hUd (i + 1)
      rw [hu] at this
      refine Dvd.dvd.mul_left ?_ _
      exact (dvd_mul_left _ _).trans this

theorem tree_exists (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K) (hW : Fintype.card W = 2 ^ K * (2 ^ β) ^ T0) (hn : Fintype.card W ≤ 2 ^ (1000 * K))
    (t : ℕ) (ht : t + 3 ≤ T0) :
    ∃ (F : (W → Bool) → W → Bool) (lev idx : W → ℕ) (size : ℕ → ℕ), Tree β K T0 t F lev idx size := by
  induction t with
  | zero => exact ⟨_, _, _, _, tree_zero hW⟩
  | succ t ih =>
    obtain ⟨F, lev, idx, size, h⟩ := ih (by omega)
    exact tree_step hβ hK hW hn (by omega) h

end

end ShuffleSort
