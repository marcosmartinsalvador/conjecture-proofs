import conjectures.hales_jewett_pairing.Local

/-! The weights on the lines with two or more running coordinates: spread evenly over the times whose
value, up to mirror image, does not occur among the constants of the line. -/

namespace HJ

open Finset

variable {n d : ℕ}

/-- The values that, up to mirror image, are not constants of `w`. -/
def freeW (w : Word n d) : Finset (Fin n) :=
  univ.filter fun v => v ≠ Fin.rev v ∧ ∀ i, w i ≠ .inl v ∧ w i ≠ .inl (Fin.rev v)

def bdiag (w : Word n d) (v : Fin n) : ℚ := if v ∈ freeW w then 1 / (freeW w).card else 0

lemma freeW_pos (hn : 2 * d ≤ n) {w : Word n d} (hw : 2 ≤ (act w).card) : 0 < (freeW w).card := by
  let U : Fin d → Finset (Fin n) := fun i => univ.filter fun v => w i = .inl v ∨ w i = .inl (Fin.rev v)
  have hU : ∀ i, (U i).card ≤ 2 := by
    intro i
    rcases h : w i with c | b
    · refine (card_le_card (t := {c, Fin.rev c}) ?_).trans card_le_two
      intro v hv
      simp only [U, h, mem_filter, mem_univ, true_and, Sum.inl.injEq] at hv
      rcases hv with hv | hv
      · simp [hv]
      · simp [hv]
    · simp [U, h]
  have hcov : (univ : Finset (Fin n)) ⊆
      freeW w ∪ ((univ.filter fun u : Fin n => u = Fin.rev u) ∪ (act w)ᶜ.biUnion U) := by
    intro v _
    by_cases h1 : v = Fin.rev v
    · exact mem_union_right _ (mem_union_left _ (by simpa using h1))
    · by_cases h2 : ∀ i, w i ≠ .inl v ∧ w i ≠ .inl (Fin.rev v)
      · exact mem_union_left _ (by simp only [freeW, mem_filter, mem_univ, true_and]; exact ⟨h1, h2⟩)
      · refine mem_union_right _ (mem_union_right _ ?_)
        push Not at h2
        obtain ⟨i, hi⟩ := h2
        have hi' : w i = .inl v ∨ w i = .inl (Fin.rev v) := by
          by_cases h : w i = .inl v
          · exact .inl h
          · exact .inr (hi h)
        refine mem_biUnion.2 ⟨i, ?_, by simp only [U, mem_filter, mem_univ, true_and]; exact hi'⟩
        rw [mem_compl, mem_act]
        rintro ⟨b, hb⟩
        rcases hi' with h | h <;> simp [hb] at h
  have h1 := card_le_card hcov
  have h2 := card_union_le (freeW w) ((univ.filter fun u : Fin n => u = Fin.rev u) ∪ (act w)ᶜ.biUnion U)
  have h3 := card_union_le (univ.filter fun u : Fin n => u = Fin.rev u) ((act w)ᶜ.biUnion U)
  have h4 := card_biUnion_le_card_mul (act w)ᶜ U 2 (fun i _ => hU i)
  have h5 := card_centre (n := n)
  have h6 : (act w).card ≤ d := by simpa using card_le_univ (act w)
  rw [card_compl, Fintype.card_fin] at h4
  rw [card_univ, Fintype.card_fin] at h1
  omega

lemma bdiag_nonneg (w : Word n d) (v : Fin n) : 0 ≤ bdiag w v := by
  unfold bdiag; split_ifs <;> positivity

lemma sum_bdiag {w : Word n d} (h : 0 < (freeW w).card) : ∑ v, bdiag w v = 1 := by
  have : ((freeW w).card : ℚ) ≠ 0 := by positivity
  simp only [bdiag, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

/-- The word through `p` in which exactly the coordinates of `p` equal to `v` or its mirror image run. -/
def lift (v : Fin n) (p : Cell n d) : Word n d := fun i =>
  if p i = v then .inr true else if p i = Fin.rev v then .inr false else .inl (p i)

lemma lift_iff {v : Fin n} (hv : v ≠ Fin.rev v) {w : Word n d} {p : Cell n d} :
    (pt w v = p ∧ v ∈ freeW w) ↔ w = lift v p := by
  simp only [freeW, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨rfl, _, h⟩
    funext i
    have hi := h i
    rcases hw : w i with c | b
    · rw [hw] at hi
      have h1 : c ≠ v := fun e => hi.1 (by rw [e])
      have h2 : c ≠ Fin.rev v := fun e => hi.2 (by rw [e])
      simp [lift, pt, hw, ev, h1, h2]
    · cases b
      · simp [lift, pt, hw, ev, hv.symm]
      · simp [lift, pt, hw, ev]
  · rintro rfl
    refine ⟨?_, hv, ?_⟩
    · funext i
      simp only [pt, lift]
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · rfl
    · intro i
      simp only [lift]
      split_ifs with h1 h2
      · simp
      · simp
      · simp [h1, h2]

lemma card_act_lift (v : Fin n) (p : Cell n d) : (act (lift v p)).card = cJ univ p v := by
  unfold cJ
  congr 1
  ext i
  simp only [mem_act, lift, mem_filter, mem_univ, true_and]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

lemma card_freeW_lift {v : Fin n} (hv : v ≠ Fin.rev v) {p : Cell n d} (h : 1 ≤ cJ univ p v) :
    (freeW (lift v p)).card = (free p).card + 2 := by
  have e : freeW (lift v p) = free p ∪ {v, Fin.rev v} := by
    ext u
    simp only [freeW, free, mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
    have h0 : cJ univ p u = 0 ↔ ∀ i, p i ≠ u ∧ p i ≠ Fin.rev u := by
      simp [cJ, filter_eq_empty_iff, not_or]
    rw [h0]
    by_cases hu : u = v ∨ u = Fin.rev v
    · refine iff_of_true ⟨?_, ?_⟩ (.inr hu)
      · rcases hu with hu | hu
        · rw [hu]; exact hv
        · rw [hu, Fin.rev_rev]; exact hv.symm
      · intro i
        simp only [lift]
        split_ifs with h1 h2
        · simp
        · simp
        · rcases hu with hu | hu
          · subst hu; simp [h1, h2]
          · subst hu; simp [h1, h2]
    · push Not at hu
      have hu2 : Fin.rev u ≠ v := fun e => hu.2 (by rw [← e, Fin.rev_rev])
      have hu3 : Fin.rev u ≠ Fin.rev v := fun e => hu.1 (Fin.rev_injective e)
      constructor
      · rintro ⟨h1, h2⟩
        refine .inl ⟨h1, fun i => ?_⟩
        have := h2 i
        simp only [lift] at this
        split_ifs at this with h3 h4
        · rw [h3]; exact ⟨hu.1.symm, hu2.symm⟩
        · rw [h4]; exact ⟨hu.2.symm, hu3.symm⟩
        · simpa using this
      · rintro (⟨h1, h2⟩ | h1)
        · refine ⟨h1, fun i => ?_⟩
          simp only [lift]
          split_ifs with h3 h4
          · simp
          · simp
          · simpa using h2 i
        · rcases h1 with h1 | h1
          · exact absurd h1 hu.1
          · exact absurd h1 hu.2
  rw [e, card_union_of_disjoint, card_pair hv]
  rw [disjoint_left]
  intro u hu hu'
  simp only [free, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hu hu'
  rcases hu' with hu' | hu'
  · subst hu'; omega
  · subst hu'; rw [cJ_rev] at hu; omega

/-- The load of a cell from the lines with two or more running coordinates is `G`. -/
lemma load_diag (p : Cell n d) :
    ∑ w ∈ univ.filter (fun w : Word n d => 2 ≤ (act w).card),
      ∑ v, (if pt w v = p then bdiag w v else 0) = G p := by
  rw [sum_filter, G, div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const, heavy, sum_filter]
  have : ∀ w : Word n d, (if 2 ≤ (act w).card then ∑ v, (if pt w v = p then bdiag w v else 0) else 0)
      = ∑ v, (if 2 ≤ (act w).card then (if pt w v = p then bdiag w v else 0) else 0) := by
    intro w; split_ifs <;> simp
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v = Fin.rev v
  · have h0 : ∀ w : Word n d, bdiag w v = 0 := by
      intro w
      unfold bdiag
      refine ite_eq_right fun h => ?_
      simp only [freeW, mem_filter] at h
      exact h.2.1 hv
    simp [h0, ← hv]
  · have h1 : ∀ w : Word n d,
        (if 2 ≤ (act w).card then (if pt w v = p then bdiag w v else 0) else 0)
          = if w = lift v p then (if 2 ≤ cJ univ p v then 1 / (((free p).card : ℚ) + 2) else 0) else 0 := by
      intro w
      by_cases hw : w = lift v p
      · subst hw
        have h2 := (lift_iff hv (w := lift v p) (p := p)).2 rfl
        rw [card_act_lift, ite_eq_left h2.1, ite_eq_left rfl]
        by_cases h3 : 2 ≤ cJ univ p v
        · rw [ite_eq_left h3, ite_eq_left h3, bdiag, ite_eq_left h2.2, card_freeW_lift hv (by omega)]
          push_cast; rfl
        · rw [ite_eq_right h3, ite_eq_right h3]
      · rw [ite_eq_right hw]
        by_cases h4 : pt w v = p
        · have h5 : v ∉ freeW w := fun h => hw ((lift_iff hv).1 ⟨h4, h⟩)
          simp [bdiag, h5]
        · simp [h4]
    simp only [h1, sum_ite_eq', mem_univ, ite_true]
    simp [hv]

end HJ
