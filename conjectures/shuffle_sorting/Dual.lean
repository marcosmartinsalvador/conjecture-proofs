import conjectures.shuffle_sorting.Step

/-! Zeros and ones change places: the same step for zeros. -/

namespace ShuffleSort

open Finset

variable {W : Type} [Fintype W]

def nt (x : W → Bool) : W → Bool := fun w => !x w

@[simp] lemma nt_nt (x : W → Bool) : nt (nt x) = x := by funext w; simp [nt]

def dualF (F : (W → Bool) → W → Bool) : (W → Bool) → W → Bool := fun x => nt (F (nt x))

/-- What the zeros do in one step. -/
structure StepR (B N t : ℕ) (F F' : (W → Bool) → W → Bool) (lev idx lev' idx' : W → ℕ) (size : ℕ → ℕ) : Prop where
  zeros : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F' x w = false} = #{w | lev w = i ∧ idx w = a ∧ F x w = false}
  few : ∀ x i a, 0 < i → #{w | lev w = i ∧ idx w = a ∧ F x w = false} * B ^ (t + 10) ≤ N * B ^ (5 * i) →
    #{w | lev w = i ∧ idx w = a ∧ F' x w = false ∧ lev' w = i + 1} * B ^ 6 ≤ #{w | lev w = i ∧ idx w = a ∧ F x w = false}
  split : ∀ i a, ∃ extra, extra * B ^ (t + 8) ≤ 5 * N * B ^ (5 * i) ∧ ∀ x c, c ≤ B →
    B * #{w | lev w = i ∧ idx w = a ∧ F' x w = false ∧ lev' w = i + 1 ∧ a * B + c ≤ idx' w} ≤
      B * extra + (B * #{w | lev w = i ∧ F x w = false ∧ idx w = a} - c * size i)

variable {B N t : ℕ} {F F' : (W → Bool) → W → Bool} {lev idx lev' idx' : W → ℕ} {size : ℕ → ℕ}

/-- The index counted from the other end. -/
def ridx (B : ℕ) (lev idx : W → ℕ) (w : W) : ℕ := B ^ lev w - 1 - idx w

lemma ridx_eq {w : W} (h : idx w < B ^ lev w) (a : ℕ) : ridx B lev idx w = a ↔ (a < B ^ lev w ∧ idx w = B ^ lev w - 1 - a) := by
  unfold ridx; omega

lemma Geo.dual (h : Geo B N t lev idx size) (hB : 0 < B) : Geo B N t lev (ridx B lev idx) size where
  idx_lt := fun w => by have := h.idx_lt w; unfold ridx; omega
  card := fun i a ha => by
    rw [← h.card i (B ^ i - 1 - a) (by omega)]
    congr 1; ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rw [ridx_eq (h.idx_lt w), h1] at h2
      exact ⟨h1, h2.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [ridx_eq (h.idx_lt w), h1]
      exact ⟨ha, h2⟩
  size_le := h.size_le
  odd := h.odd
  lev_le := h.lev_le

lemma zr_nt (x : W → Bool) : zr (nt x) = on x := zr_not x

lemma flip_div {b B k a : ℕ} (hB : 0 < B) (ha : a < B ^ k * b) : (B ^ k * b - 1 - a) / B ^ k = b - 1 - a / B ^ k := by
  have hp : 0 < B ^ k := by positivity
  have h1 := Nat.div_add_mod a (B ^ k)
  have h2 := Nat.mod_lt a hp
  have h3 : a / B ^ k < b := by rw [Nat.div_lt_iff_lt_mul hp, mul_comm]; exact ha
  set q := a / B ^ k with hq
  set r := a % B ^ k with hr
  obtain ⟨c, hc⟩ : ∃ c, b = q + 1 + c := ⟨b - q - 1, by omega⟩
  rw [Nat.div_eq_iff hp, hc]
  have h4 : B ^ k * (q + 1 + c) = B ^ k * q + B ^ k + c * B ^ k := by ring
  have h5 : q + 1 + c - 1 - q = c := by omega
  have h6 : ∀ X Y P r a : ℕ, X + r = a → r < P → Y ≤ X + P + Y - 1 - a ∧ X + P + Y - 1 - a ≤ Y + P - 1 := by omega
  rw [h4, h5]
  exact h6 _ _ _ _ _ h1 h2

/-- The two conditions on the border are the same from both ends. -/
lemma border_flip {i k a ρ ρ' : ℕ} (hB : 0 < B) (hk : k ≤ i) (ha : a < B ^ i) (hρ : ρ + ρ' = N) :
    ((B ^ i - 1 - a) / B ^ k + 1) * B ^ k * N ≤ ρ * B ^ i ↔ ρ' * B ^ i ≤ a / B ^ k * B ^ k * N := by
  obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
  rw [pow_add] at ha ⊢
  rw [flip_div hB ha]
  have hp : 0 < B ^ k := by positivity
  have h3 : a / B ^ k < B ^ j := by rw [Nat.div_lt_iff_lt_mul hp, mul_comm]; exact ha
  obtain ⟨c, hc⟩ : ∃ c, B ^ j = a / B ^ k + 1 + c := ⟨B ^ j - a / B ^ k - 1, by omega⟩
  set q := a / B ^ k with hq
  rw [hc, show q + 1 + c - 1 - q + 1 = c + 1 by omega, ← hρ]
  have e1 : (c + 1) * B ^ k * (ρ + ρ') + q * B ^ k * (ρ + ρ') = ρ * (B ^ k * (q + 1 + c)) + ρ' * (B ^ k * (q + 1 + c)) := by ring
  omega

lemma SR.dual (h : SR B N t F lev idx) (hg : Geo B N t lev idx size) (hB : 0 < B) (hN : Fintype.card W = N) :
    SL B N t (dualF F) lev (ridx B lev idx) := by
  intro x i k hk
  refine le_trans (le_of_eq ?_) (h (nt x) i k hk)
  congr 2; ext w
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun h1 => and_congr (by simp [dualF, nt]) ?_
  have h2 := hg.idx_lt w
  unfold ridx
  rw [h1] at h2 ⊢
  exact border_flip hB hk h2 (by rw [zr_nt, zr_add_on, hN])

lemma SL.dual (h : SL B N t F lev idx) (hg : Geo B N t lev idx size) (hB : 0 < B) (hN : Fintype.card W = N) :
    SR B N t (dualF F) lev (ridx B lev idx) := by
  intro x i k hk
  refine le_trans (le_of_eq ?_) (h (nt x) i k hk)
  congr 2; ext w
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun h1 => and_congr (by simp [dualF, nt]) ?_
  have h2 := hg.idx_lt w
  unfold ridx
  rw [h1] at h2 ⊢
  have h3 := border_flip (N := N) (k := k) (a := B ^ i - 1 - idx w) (ρ := zr (nt x)) (ρ' := zr x) hB hk (by omega)
    (by rw [zr_nt, add_comm, zr_add_on, hN])
  rw [show B ^ i - 1 - (B ^ i - 1 - idx w) = idx w by omega] at h3
  exact h3.symm

lemma SR.of_dual (h : SL B N t (dualF F) lev (ridx B lev idx)) (hg : ∀ w, idx w < B ^ lev w) (hB : 0 < B) (hN : Fintype.card W = N) :
    SR B N t F lev idx := by
  intro x i k hk
  refine le_trans (le_of_eq ?_) (h (nt x) i k hk)
  congr 2; ext w
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun h1 => and_congr (by simp [dualF, nt]) ?_
  have h2 := hg w
  unfold ridx
  rw [h1] at h2 ⊢
  exact (border_flip hB hk h2 (by rw [zr_nt, add_comm, zr_add_on, hN])).symm

lemma StepR.dual (h : StepR B N t F F' lev idx lev' idx' size) (hg : Geo B N t lev idx size) (hB : 0 < B)
    (hmove : ∀ w, (lev' w + 1 = lev w ∧ idx' w = idx w / B) ∨ (lev' w = lev w + 1 ∧ ∃ e < B, idx' w = idx w * B + e)) :
    StepL B N t (dualF F) (dualF F') lev (ridx B lev idx) lev' (ridx B lev' idx') size where
  move := fun w => by
    have h1 := hg.idx_lt w
    rcases hmove w with ⟨h2, h3⟩ | ⟨h2, e, he, h3⟩
    · refine Or.inl ⟨h2, ?_⟩
      unfold ridx
      rw [← h2] at h1 ⊢
      have := flip_div (k := 1) (b := B ^ lev' w) hB (a := idx w) (by rw [pow_one, ← pow_succ']; exact h1)
      rw [pow_one, ← pow_succ'] at this
      rw [this, h3]
    · refine Or.inr ⟨h2, B - 1 - e, by omega, ?_⟩
      unfold ridx
      rw [h2, h3]
      obtain ⟨c, hc⟩ : ∃ c, B ^ lev w = idx w + 1 + c := ⟨B ^ lev w - idx w - 1, by omega⟩
      obtain ⟨f, hf⟩ : ∃ f, B = e + 1 + f := ⟨B - e - 1, by omega⟩
      rw [pow_succ, hc, show idx w + 1 + c - 1 - idx w = c by omega]
      have e1 : (idx w + 1 + c) * B = idx w * B + B + c * B := by ring
      rw [e1]; omega
  ones := fun x i a => by
    by_cases ha : a < B ^ i
    · have := h.zeros (nt x) i (B ^ i - 1 - a)
      refine Eq.trans ?_ (this.trans ?_)
      · congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun h1 => and_congr ?_ (by simp [dualF, nt])
        rw [ridx_eq (hg.idx_lt w), h1]; simp [ha]
      · congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun h1 => and_congr ?_ (by simp [dualF, nt])
        rw [ridx_eq (hg.idx_lt w), h1]; simp [ha]
    · have : ∀ (r : W → Prop) [DecidablePred r], #{w | lev w = i ∧ ridx B lev idx w = a ∧ r w} = 0 := by
        intro r _
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro w - ⟨h1, h2, _⟩
        rw [ridx_eq (hg.idx_lt w), h1] at h2
        exact ha h2.1
      rw [this, this]
  few := fun x i a hi hx => by
    by_cases ha : a < B ^ i
    · have e1 : ∀ (r : W → Prop) [DecidablePred r], #{w | lev w = i ∧ ridx B lev idx w = a ∧ r w} = #{w | lev w = i ∧ idx w = B ^ i - 1 - a ∧ r w} := by
        intro r _
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun h1 => and_congr ?_ Iff.rfl
        rw [ridx_eq (hg.idx_lt w), h1]; simp [ha]
      rw [e1] at hx ⊢
      rw [e1]
      have := h.few (nt x) i (B ^ i - 1 - a) hi
      simp only [dualF, nt, Bool.not_eq_true'] at hx ⊢
      exact this hx
    · have : ∀ (r : W → Prop) [DecidablePred r], #{w | lev w = i ∧ ridx B lev idx w = a ∧ r w} = 0 := by
        intro r _
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro w - ⟨h1, h2, _⟩
        rw [ridx_eq (hg.idx_lt w), h1] at h2
        exact ha h2.1
      rw [this]; simp
  split := fun i a => by
    by_cases ha : a < B ^ i
    · obtain ⟨extra, h1, h2⟩ := h.split i (B ^ i - 1 - a)
      refine ⟨extra, h1, fun x c hc => ?_⟩
      have h3 := h2 (nt x) (B - c) (by omega)
      have e2 : #{w | lev w = i ∧ dualF F x w = false ∧ ridx B lev idx w = a} + #{w | lev w = i ∧ F (nt x) w = false ∧ idx w = B ^ i - 1 - a} = size i := by
        rw [← hg.card i (B ^ i - 1 - a) (by omega), ← card_filter_add_card_filter_not (s := ({w | lev w = i ∧ idx w = B ^ i - 1 - a} : Finset W)) (fun w => F (nt x) w = true),
          filter_filter, filter_filter]
        congr 2
        · ext w; simp only [mem_filter, mem_univ, true_and, dualF, nt, Bool.not_eq_false']
          constructor
          · rintro ⟨h4, h5, h6⟩
            rw [ridx_eq (hg.idx_lt w), h4] at h6
            exact ⟨⟨h4, h6.2⟩, h5⟩
          · rintro ⟨⟨h4, h5⟩, h6⟩
            refine ⟨h4, h6, ?_⟩
            rw [ridx_eq (hg.idx_lt w), h4]
            exact ⟨ha, h5⟩
        · ext w; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]; tauto
      have e3 : #{w | lev w = i ∧ ridx B lev idx w = a ∧ dualF F' x w = true ∧ lev' w = i + 1 ∧ ridx B lev' idx' w < a * B + c} ≤
          #{w | lev w = i ∧ idx w = B ^ i - 1 - a ∧ F' (nt x) w = false ∧ lev' w = i + 1 ∧ (B ^ i - 1 - a) * B + (B - c) ≤ idx' w} := by
        refine card_le_card fun w hw => ?_
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        obtain ⟨h4, h5, h6, h7, h8⟩ := hw
        rw [ridx_eq (hg.idx_lt w), h4] at h5
        refine ⟨h4, h5.2, by simpa [dualF, nt] using h6, h7, ?_⟩
        rcases hmove w with ⟨h9, _⟩ | ⟨_, e, he, h10⟩
        · omega
        · unfold ridx at h8
          rw [h10, h5.2] at h8 ⊢
          rw [h7] at h8
          obtain ⟨b, hb⟩ : ∃ b, B ^ i = a + 1 + b := ⟨B ^ i - a - 1, by omega⟩
          rw [pow_succ, hb, show a + 1 + b - 1 - a = b by omega] at h8
          rw [hb, show a + 1 + b - 1 - a = b by omega]
          have e4 : (a + 1 + b) * B = a * B + B + b * B := by ring
          rw [e4] at h8
          omega
      refine (Nat.mul_le_mul_left B e3).trans (h3.trans (Nat.add_le_add_left ?_ _))
      set z := #{w | lev w = i ∧ F (nt x) w = false ∧ idx w = B ^ i - 1 - a} with hz
      set z' := #{w | lev w = i ∧ dualF F x w = false ∧ ridx B lev idx w = a} with hz'
      obtain ⟨c', hc'⟩ : ∃ c', B = c + c' := ⟨B - c, by omega⟩
      rw [show B - c = c' by omega]
      have e5 : B * z' + B * z = c * size i + c' * size i := by rw [← mul_add, e2, ← add_mul, ← hc']
      omega
    · refine ⟨0, by simp, fun x c _ => ?_⟩
      have : #{w | lev w = i ∧ ridx B lev idx w = a ∧ dualF F' x w = true ∧ lev' w = i + 1 ∧ ridx B lev' idx' w < a * B + c} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro w - ⟨h1, h2, _⟩
        rw [ridx_eq (hg.idx_lt w), h1] at h2
        exact ha h2.1
      rw [this]; simp

theorem step_right (hg : Geo B N t lev idx size) (hB : 1000 ≤ B) (hN : Fintype.card W = N) (hN0 : 0 < N) (hdvd : B ^ (t + 1) ∣ N)
    (hmono : ∀ x y, x ≤ y → F x ≤ F y) (hz : ∀ x, zr (F x) = zr x) (hidx' : ∀ w, idx' w < B ^ lev' w)
    (hmove : ∀ w, (lev' w + 1 = lev w ∧ idx' w = idx w / B) ∨ (lev' w = lev w + 1 ∧ ∃ e < B, idx' w = idx w * B + e))
    (hs : StepR B N t F F' lev idx lev' idx' size) (hL : SL B N t F lev idx) (hR : SR B N t F lev idx) :
    SR B N (t + 1) F' lev' idx' := by
  have hB0 : 0 < B := by omega
  refine SR.of_dual ?_ hidx' hB0 hN
  refine step_left (hg.dual hB0) hB hN hN0 hdvd (fun x y hxy w => ?_) (fun x => ?_) (hs.dual hg hB0 hmove) (hR.dual hg hB0 hN) (hL.dual hg hB0 hN)
  · have h1 : nt y ≤ nt x := fun u => by
      have := hxy u
      simp only [nt]
      cases hx : x u <;> cases hy : y u <;> simp_all
    have h2 := hmono _ _ h1 w
    simp only [dualF, nt] at h2 ⊢
    revert h2
    generalize F (nt y) w = p
    generalize F (nt x) w = q
    cases p <;> cases q <;> simp
  · have h1 := zr_add_on (F (nt x))
    have h2 := zr_add_on x
    rw [hz, zr_nt] at h1
    simp only [dualF]
    rw [zr_nt]; omega

end ShuffleSort
