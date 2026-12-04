import Mathlib
import conjectures.tree_product_linear_growth.LadderBall

/-!
`PROOF.md` Lemma 1 ((G4), (G5)): the growth bound `|B(v, r)| ≤ 45 r` for the graph
`ladder L 𝒜`, from two counting properties of the family `𝒜` ((G2) and (G3)).
-/

namespace TPLG

/-! ### Auxiliary counting lemmas -/

/-- Number of internal vertices of the rung of `(a, l)` with `hb x0 ≤ r`. -/
lemma growth_nA_le (x0 r a l : ℕ) :
    ((Finset.Ioo 0 l).filter (fun i => hb x0 (LV.rung a l i) ≤ r)).card ≤
      (if l < r ∧ x0 - 2 * r ≤ a ∧ a + l ≤ x0 + 2 * r then l else 0) +
      r * (if r ≤ l ∧ x0 - (r - 1) ≤ a ∧ a ≤ x0 - (r - 1) + 2 * r then 1 else 0) +
      r * (if r ≤ l ∧ x0 - (r - 1) ≤ a + l ∧ a + l ≤ x0 - (r - 1) + 2 * r then 1 else 0) := by
  by_cases hl : l < r
  · by_cases hne : ∃ i ∈ Finset.Ioo 0 l, hb x0 (LV.rung a l i) ≤ r
    · obtain ⟨i, hi, hP⟩ := hne
      rw [Finset.mem_Ioo] at hi
      simp only [hb, absd, min_le_iff] at hP
      have hw : l < r ∧ x0 - 2 * r ≤ a ∧ a + l ≤ x0 + 2 * r := by omega
      rw [ite_eq_left hw]
      have h1 := Finset.card_filter_le (Finset.Ioo 0 l) (fun i => hb x0 (LV.rung a l i) ≤ r)
      rw [Nat.card_Ioo] at h1
      omega
    · push Not at hne
      have : ((Finset.Ioo 0 l).filter (fun i => hb x0 (LV.rung a l i) ≤ r)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi
        exact not_le.mpr (hne i hi)
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
  · push Not at hl
    have hsub : ((Finset.Ioo 0 l).filter (fun i => hb x0 (LV.rung a l i) ≤ r)) ⊆
        ((Finset.Ioo 0 l).filter (fun i => i + absd a x0 ≤ r)) ∪
        ((Finset.Ioo 0 l).filter (fun i => (l - i) + absd (a + l) x0 ≤ r)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_union, hb, min_le_iff] at hi ⊢
      tauto
    have h1 : ((Finset.Ioo 0 l).filter (fun i => i + absd a x0 ≤ r)).card ≤
        r * (if r ≤ l ∧ x0 - (r - 1) ≤ a ∧ a ≤ x0 - (r - 1) + 2 * r then 1 else 0) := by
      by_cases hne : ∃ i ∈ Finset.Ioo 0 l, i + absd a x0 ≤ r
      · obtain ⟨i, hi, hP⟩ := hne
        rw [Finset.mem_Ioo] at hi
        simp only [absd] at hP
        have hw : r ≤ l ∧ x0 - (r - 1) ≤ a ∧ a ≤ x0 - (r - 1) + 2 * r := by omega
        rw [ite_eq_left hw, mul_one]
        have hs : ((Finset.Ioo 0 l).filter (fun i => i + absd a x0 ≤ r)) ⊆ Finset.Icc 1 r := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hj ⊢
          omega
        have := Finset.card_le_card hs
        rw [Nat.card_Icc] at this
        omega
      · push Not at hne
        have : ((Finset.Ioo 0 l).filter (fun i => i + absd a x0 ≤ r)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          exact not_le.mpr (hne i hi)
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    have h2 : ((Finset.Ioo 0 l).filter (fun i => (l - i) + absd (a + l) x0 ≤ r)).card ≤
        r * (if r ≤ l ∧ x0 - (r - 1) ≤ a + l ∧ a + l ≤ x0 - (r - 1) + 2 * r then 1 else 0) := by
      by_cases hne : ∃ i ∈ Finset.Ioo 0 l, (l - i) + absd (a + l) x0 ≤ r
      · obtain ⟨i, hi, hP⟩ := hne
        rw [Finset.mem_Ioo] at hi
        simp only [absd] at hP
        have hw : r ≤ l ∧ x0 - (r - 1) ≤ a + l ∧ a + l ≤ x0 - (r - 1) + 2 * r := by omega
        rw [ite_eq_left hw, mul_one]
        have hs : ((Finset.Ioo 0 l).filter (fun i => (l - i) + absd (a + l) x0 ≤ r)) ⊆
            Finset.Ico (l - r) l := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico] at hj ⊢
          omega
        have := Finset.card_le_card hs
        rw [Nat.card_Ico] at this
        omega
      · push Not at hne
        have : ((Finset.Ioo 0 l).filter (fun i => (l - i) + absd (a + l) x0 ≤ r)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          exact not_le.mpr (hne i hi)
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hz : (if l < r ∧ x0 - 2 * r ≤ a ∧ a + l ≤ x0 + 2 * r then l else 0) = 0 :=
      ite_eq_right (by omega)
    rw [hz]
    omega

/-- The candidate finset of vertices with `hb x0 ≤ r`. -/
def growthSB (𝒜 : Finset (ℕ × ℕ)) (x0 r : ℕ) : Finset LV :=
  (Finset.Icc (x0 - r) (x0 + r)).image LV.base ∪
  𝒜.biUnion (fun A => ((Finset.Ioo 0 A.2).filter (fun i => hb x0 (LV.rung A.1 A.2 i) ≤ r)).image
    (fun i => LV.rung A.1 A.2 i))

lemma mem_growthSB (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) (x0 r : ℕ) (u : LV) (hu : u.Valid L 𝒜)
    (h : hb x0 u ≤ r) : u ∈ growthSB 𝒜 x0 r := by
  unfold growthSB
  rw [Finset.mem_union]
  cases u with
  | base y =>
    left
    simp only [hb, absd] at h
    exact Finset.mem_image.mpr ⟨y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  | rung a l i =>
    right
    obtain ⟨hA, hi0, hil⟩ := hu
    rw [Finset.mem_biUnion]
    refine ⟨(a, l), hA, ?_⟩
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hi0, hil⟩, h⟩, rfl⟩

lemma card_growthSB (𝒜 : Finset (ℕ × ℕ))
    (hG2 : ∀ u w : ℕ, u ≤ w →
      ∑ A ∈ 𝒜.filter (fun A => u ≤ A.1 ∧ A.1 + A.2 ≤ w), A.2 ≤ 3 * (w - u))
    (hG3 : ∀ r u : ℕ, 1 ≤ r →
      (𝒜.filter (fun A => r ≤ A.2 ∧ u ≤ A.1 ∧ A.1 ≤ u + 2 * r)).card +
      (𝒜.filter (fun A => r ≤ A.2 ∧ u ≤ A.1 + A.2 ∧ A.1 + A.2 ≤ u + 2 * r)).card ≤ 6)
    (x0 r : ℕ) : (growthSB 𝒜 x0 r).card ≤ 20 * r + 1 := by
  unfold growthSB
  refine (Finset.card_union_le _ _).trans ?_
  have hbase : ((Finset.Icc (x0 - r) (x0 + r)).image LV.base).card ≤ 2 * r + 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc]
    omega
  have hrung : (𝒜.biUnion (fun A => ((Finset.Ioo 0 A.2).filter
      (fun i => hb x0 (LV.rung A.1 A.2 i) ≤ r)).image (fun i => LV.rung A.1 A.2 i))).card ≤
      18 * r := by
    refine Finset.card_biUnion_le.trans ?_
    have hstep : ∀ A ∈ 𝒜, (((Finset.Ioo 0 A.2).filter
        (fun i => hb x0 (LV.rung A.1 A.2 i) ≤ r)).image (fun i => LV.rung A.1 A.2 i)).card ≤
        (if A.2 < r ∧ x0 - 2 * r ≤ A.1 ∧ A.1 + A.2 ≤ x0 + 2 * r then A.2 else 0) +
        r * (if r ≤ A.2 ∧ x0 - (r - 1) ≤ A.1 ∧ A.1 ≤ x0 - (r - 1) + 2 * r then 1 else 0) +
        r * (if r ≤ A.2 ∧ x0 - (r - 1) ≤ A.1 + A.2 ∧ A.1 + A.2 ≤ x0 - (r - 1) + 2 * r
          then 1 else 0) :=
      fun A _ => Finset.card_image_le.trans (growth_nA_le x0 r A.1 A.2)
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.card_filter, ← Finset.card_filter, ← Finset.sum_filter]
    have hS1 : ∑ A ∈ 𝒜.filter (fun A => A.2 < r ∧ x0 - 2 * r ≤ A.1 ∧ A.1 + A.2 ≤ x0 + 2 * r),
        A.2 ≤ 12 * r := by
      have hsub : 𝒜.filter (fun A => A.2 < r ∧ x0 - 2 * r ≤ A.1 ∧ A.1 + A.2 ≤ x0 + 2 * r) ⊆
          𝒜.filter (fun A => x0 - 2 * r ≤ A.1 ∧ A.1 + A.2 ≤ x0 + 2 * r) := by
        intro A hA
        simp only [Finset.mem_filter] at hA ⊢
        exact ⟨hA.1, hA.2.2⟩
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      refine (hG2 (x0 - 2 * r) (x0 + 2 * r) (by omega)).trans ?_
      omega
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      omega
    · have h6 := hG3 r (x0 - (r - 1)) hr0
      have : r * (𝒜.filter (fun A => r ≤ A.2 ∧ x0 - (r - 1) ≤ A.1 ∧
            A.1 ≤ x0 - (r - 1) + 2 * r)).card +
          r * (𝒜.filter (fun A => r ≤ A.2 ∧ x0 - (r - 1) ≤ A.1 + A.2 ∧
            A.1 + A.2 ≤ x0 - (r - 1) + 2 * r)).card ≤ r * 6 := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left r h6
      omega
  omega

lemma ncard_le_of_val_mem {L : ℕ} {𝒜 : Finset (ℕ × ℕ)} (s : Set (LVert L 𝒜)) (S : Finset LV)
    (h : ∀ u ∈ s, u.1 ∈ S) : s.ncard ≤ S.card := by
  rw [← Set.ncard_image_of_injective s Subtype.val_injective, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ S.finite_toSet
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Lemma 1. `hG2` is (G2): the intervals of `𝒜` inside a window have total length at most 3
times the window. `hG3` is (G3): a window of length `2 r` contains at most 6 ends of intervals
of length at least `r` (left ends and right ends counted separately). -/
theorem ladder_growth (L : ℕ) (𝒜 : Finset (ℕ × ℕ))
    (hG2 : ∀ u w : ℕ, u ≤ w →
      ∑ A ∈ 𝒜.filter (fun A => u ≤ A.1 ∧ A.1 + A.2 ≤ w), A.2 ≤ 3 * (w - u))
    (hG3 : ∀ r u : ℕ, 1 ≤ r →
      (𝒜.filter (fun A => r ≤ A.2 ∧ u ≤ A.1 ∧ A.1 ≤ u + 2 * r)).card +
      (𝒜.filter (fun A => r ≤ A.2 ∧ u ≤ A.1 + A.2 ∧ A.1 + A.2 ≤ u + 2 * r)).card ≤ 6)
    (v : LVert L 𝒜) (r : ℕ) (hr : 1 ≤ r) :
    (closedBall (ladder L 𝒜) v r).ncard ≤ 45 * r := by
  obtain ⟨v1, hv⟩ := v
  cases v1 with
  | base x0 =>
    have hx : x0 ≤ L := hv
    refine (ncard_le_of_val_mem _ (growthSB 𝒜 x0 r) ?_).trans ?_
    · intro u hu
      exact mem_growthSB L 𝒜 x0 r u.1 u.2 (hb_ball L 𝒜 x0 hx r u hu)
    · have := card_growthSB 𝒜 hG2 hG3 x0 r
      omega
  | rung a0 l0 i0 =>
    have hv' := hv
    obtain ⟨hA0, hi0, hil0⟩ := hv'
    refine (ncard_le_of_val_mem _ ((Finset.Icc (i0 - r) (i0 + r)).image (LV.rung a0 l0) ∪
      growthSB 𝒜 a0 (r - i0) ∪ growthSB 𝒜 (a0 + l0) (r - (l0 - i0))) ?_).trans ?_
    · intro u hu
      have h := hr_ball L 𝒜 a0 l0 i0 hv r u hu
      obtain ⟨u1, hu1⟩ := u
      simp only [Finset.mem_union]
      cases u1 with
      | base y =>
        simp only [TPLG.hr, min_le_iff] at h
        rcases h with h | h
        · left; right
          refine mem_growthSB L 𝒜 a0 (r - i0) _ hu1 ?_
          simp only [hb, absd] at h ⊢
          omega
        · right
          refine mem_growthSB L 𝒜 (a0 + l0) (r - (l0 - i0)) _ hu1 ?_
          simp only [hb, absd] at h ⊢
          omega
      | rung a l i =>
        by_cases hal : a = a0 ∧ l = l0
        · obtain ⟨rfl, rfl⟩ := hal
          left; left
          simp only [TPLG.hr, and_self, ite_true, absd] at h
          exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        · simp only [TPLG.hr, hal, ite_false, min_le_iff] at h
          rcases h with h | h
          · left; right
            exact mem_growthSB L 𝒜 a0 (r - i0) _ hu1 (by omega)
          · right
            exact mem_growthSB L 𝒜 (a0 + l0) (r - (l0 - i0)) _ hu1 (by omega)
    · refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add_right (Finset.card_union_le _ _) _ |>.trans ?_
      have h1 : ((Finset.Icc (i0 - r) (i0 + r)).image (LV.rung a0 l0)).card ≤ 2 * r + 1 := by
        refine Finset.card_image_le.trans ?_
        rw [Nat.card_Icc]
        omega
      have h2 := card_growthSB 𝒜 hG2 hG3 a0 (r - i0)
      have h3 := card_growthSB 𝒜 hG2 hG3 (a0 + l0) (r - (l0 - i0))
      omega

end TPLG
