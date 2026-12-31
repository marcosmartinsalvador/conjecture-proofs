import conjectures.robot_wall_lower_bound.Walk2

/-! Counting: changes of side between neighbouring slots, and abandoned small copies. -/

namespace WallLower

open Finset

section Count

variable {T : ℕ} {q : ℤ} {n : ℕ} {p : ℕ → ℤ × Str} {c : Str × ℤ}

/-- slot `t` is opened first at time `i` -/
def fstT (q : ℤ) (n : ℕ) (p : ℕ → ℤ × Str) (c : Str × ℤ) (t : Fin T) (i : ℕ) : Prop :=
  i ≤ n ∧ (∃ σ, opd q p c t σ i) ∧ ∀ j < i, ¬ ∃ σ, opd q p c t σ j

lemma exists_fst {t : Fin T} {i : ℕ} (hi : i ≤ n) (h : ∃ σ, opd q p c t σ i) :
    ∃ j ≤ i, fstT q n p c t j := by
  classical
  have hex : ∃ i, ∃ σ, opd q p c t σ i := ⟨i, h⟩
  have h1 := Nat.find_min' hex h
  exact ⟨Nat.find hex, h1, h1.trans hi, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

lemma sdf_of_fst {t : Fin T} {i : ℕ} (h : fstT q n p c t i) : sdf q n p c t = (p i).2 0 := by
  classical
  have hex : ∃ i, i ≤ n ∧ ∃ σ, opd q p c t σ i := ⟨i, h.1, h.2.1⟩
  unfold sdf
  rw [dif_pos hex]
  have h1 : Nat.find hex = i := by
    refine le_antisymm (Nat.find_min' hex ⟨h.1, h.2.1⟩) ?_
    by_contra h2
    exact h.2.2 _ (not_le.1 h2) (Nat.find_spec hex).2
  rw [h1]

lemma sdf_of_not {t : Fin T} (h : ¬ ∃ i ≤ n, ∃ σ, opd q p c t σ i) : sdf q n p c t = false := by
  classical
  unfold sdf
  exact dif_neg fun ⟨i, h1, h2⟩ => h ⟨i, h1, h2⟩

lemma chg_le (gu : Good (q * T) (tl p)) (hq : 0 < q) (ι : Fin T → Fin T) (hι : InOrder q p c ι) :
    chg (fun u => sdf q n p c (ι u)) ≤ sch q n p c T + 1 := by
  classical
  set s : Fin T → Bool := fun u => sdf q n p c (ι u) with hs
  let Op : ℕ → Prop := fun j => ∃ h : j < T, ∃ i ≤ n, ∃ σ, opd q p c (ι ⟨j, h⟩) σ i
  have hOp : ∀ j j', j ≤ j' → Op j' → Op j := by
    rintro j j' hj ⟨h, i, hi, σ, h1⟩
    obtain ⟨i', h2, h3⟩ := hι ⟨j, by omega⟩ ⟨j', h⟩ hj σ i (h1.ent hq)
    exact ⟨by omega, i', h2.trans hi, h3⟩
  have hf : ∀ j, sdN s j = false ∨ Op j := by
    intro j
    by_cases h : Op j
    · exact Or.inr h
    · left
      unfold sdN
      split_ifs with h1
      · exact sdf_of_not fun h2 => h ⟨h1, h2⟩
      · rfl
  let D : Finset ℕ := {j ∈ range T | j + 1 < T ∧ sdN s j ≠ sdN s (j + 1)}
  have hB : #{j ∈ D | ¬ Op (j + 1)} ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [D, mem_filter] at ha hb
    have h1 : ∀ a, sdN s a ≠ sdN s (a + 1) → ¬ Op (a + 1) → Op a := by
      intro a h2 h3
      have h4 := (hf (a + 1)).resolve_right h3
      rcases hf a with h5 | h5
      · exact absurd (h5.trans h4.symm) h2
      · exact h5
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (hOp (a + 1) b h (h1 b hb.1.2.2 hb.2)) ha.2
    · exact h
    · exact absurd (hOp (b + 1) a h (h1 a ha.1.2.2 ha.2)) hb.2
  -- first times
  have hft : ∀ j, Op j → ∃ i, ∃ h : j < T, fstT q n p c (ι ⟨j, h⟩) i := by
    rintro j ⟨h, i, hi, h1⟩
    obtain ⟨i', _, h2⟩ := exists_fst hi h1
    exact ⟨i', h, h2⟩
  choose! f hf1 hf2 using hft
  have hmono : ∀ j j', j ≤ j' → Op j' → f j ≤ f j' := by
    intro j j' hj h
    have h1 := hf2 j' h
    obtain ⟨σ, h2⟩ := h1.2.1
    obtain ⟨i, h3, h4⟩ := hι ⟨j, by have := hf1 j' h; omega⟩ ⟨j', hf1 j' h⟩ hj σ _ (h2.ent hq)
    have h5 := hf2 j (hOp j j' hj h)
    by_contra h6
    exact h5.2.2 i (by omega) h4
  have hval : ∀ j, Op j → sdN s j = (p (f j)).2 0 := by
    intro j h
    unfold sdN
    rw [dif_pos (hf1 j h)]
    exact sdf_of_fst (hf2 j h)
  have hch : ∀ j ∈ ({j ∈ D | Op (j + 1)} : Finset ℕ), ∃ i, f j ≤ i ∧ i < f (j + 1) ∧
      (p i).2 0 ≠ (p (i + 1)).2 0 := by
    intro j hj
    simp only [D, mem_filter] at hj
    have h1 := hOp j (j + 1) (by omega) hj.2
    have h2 := hj.1.2.2
    rw [hval _ h1, hval _ hj.2] at h2
    exact exists_change (s := fun i => (p i).2 0) (hmono j (j + 1) (by omega) hj.2) h2.symm
  choose! g hg1 hg2 hg3 using hch
  have hA : #{j ∈ D | Op (j + 1)} ≤ sch q n p c T := by
    unfold sch
    refine card_le_card_of_injOn g ?_ ?_
    · intro j hj
      have hj' : j ∈ ({j ∈ D | Op (j + 1)} : Finset ℕ) := hj
      have h1 := hg1 j hj'
      have h2 := hg2 j hj'
      have h3 := hg3 j hj'
      simp only [D, mem_filter] at hj'
      have h4 := hf2 _ (hOp j (j + 1) (by omega) hj'.2)
      have h5 := hf2 _ hj'.2
      obtain ⟨σ, h6⟩ := h5.2.1
      obtain ⟨σ', h7⟩ := h4.2.1
      obtain ⟨o, ho, h8, _⟩ := h7.2
      simp only [coe_filter, mem_range, Set.mem_setOf_eq]
      exact ⟨lt_of_lt_of_le h2 h5.1, h6.2.mono gu.pos h8 (by omega) (by omega),
        h6.2.mono gu.pos h8 (by omega) (by omega), h3⟩
    · intro a ha b hb hab
      have ha' : a ∈ ({j ∈ D | Op (j + 1)} : Finset ℕ) := ha
      have hb' : b ∈ ({j ∈ D | Op (j + 1)} : Finset ℕ) := hb
      have h1 := hg1 a ha'
      have h2 := hg2 a ha'
      have h3 := hg1 b hb'
      have h4 := hg2 b hb'
      simp only [D, mem_filter] at ha' hb'
      rcases lt_trichotomy a b with h | h | h
      · have := hmono (a + 1) b h (hOp b (b + 1) (by omega) hb'.2); omega
      · exact h
      · have := hmono (b + 1) a h (hOp a (a + 1) (by omega) ha'.2); omega
  have : chg s = #{j ∈ D | Op (j + 1)} + #{j ∈ D | ¬ Op (j + 1)} :=
    (card_filter_add_card_filter_not (s := D) (fun j => Op (j + 1))).symm
  rw [this]; omega

open Classical in
/-- abandoned small copies: at most two for every stay on one side -/
lemma card_ab_le (gu : Good (q * T) (tl p)) (g : Good q p) :
    #{B : Fin T × Bool | (∃ i ≤ n, opd q p c B.1 B.2 i) ∧ ¬ crs q n p (sbc c B.1 B.2)}
      ≤ 2 * (sch q n p c T + 1) := by
  let A : ℕ → Prop := act (q * T) (tl p) c
  let E : Finset ℕ := {i ∈ range (n + 1) | A i ∧ (i = n ∨ ¬ A (i + 1) ∨ (p i).2 0 ≠ (p (i + 1)).2 0)}
  have hE : #E ≤ sch q n p c T + 1 := by
    let S1 : Finset ℕ := {i ∈ range n | A i ∧ A (i + 1) ∧ (p i).2 0 ≠ (p (i + 1)).2 0}
    let S2 : Finset ℕ := {i ∈ range (n + 1) | A i ∧ (i = n ∨ ¬ A (i + 1))}
    have h1 : E ⊆ S1 ∪ S2 := by
      intro i hi
      simp only [E, S1, S2, mem_filter, mem_union, mem_range] at hi ⊢
      by_cases h : i = n ∨ ¬ A (i + 1)
      · exact Or.inr ⟨hi.1, hi.2.1, h⟩
      · push_neg at h
        refine Or.inl ⟨by omega, hi.2.1, h.2, ?_⟩
        rcases hi.2.2 with h2 | h2 | h2
        · exact absurd h2 h.1
        · exact absurd h.2 h2
        · exact h2
    have h2 : #S2 ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      simp only [S2, mem_filter, mem_range] at ha hb
      have key : ∀ a b, a < b → b < n + 1 → A a → A b → ¬ (a = n ∨ ¬ A (a + 1)) := by
        intro a b h1 h2 h3 h4 h5
        obtain ⟨o, ho, h6, _⟩ := h3
        rcases h5 with h5 | h5
        · omega
        · exact h5 (h4.mono gu.pos h6 (by omega) (by omega))
      rcases lt_trichotomy a b with h | h | h
      · exact absurd ha.2.2 (key a b h hb.1 ha.2.1 hb.2.1)
      · exact h
      · exact absurd hb.2.2 (key b a h ha.1 hb.2.1 ha.2.1)
    have h3 : #S1 = sch q n p c T := rfl
    have := (card_le_card h1).trans (card_union_le _ _)
    omega
  have hsub : ({B : Fin T × Bool | (∃ i ≤ n, opd q p c B.1 B.2 i) ∧ ¬ crs q n p (sbc c B.1 B.2)} :
      Finset (Fin T × Bool)) ⊆ E.biUnion fun i => {B | act q p (sbc c B.1 B.2) i} := by
    rintro ⟨t, σ⟩ hB
    simp only [mem_filter, mem_univ, true_and] at hB
    obtain ⟨⟨i, hi, h1, h2⟩, h3⟩ := hB
    obtain ⟨o, ho, h4, _⟩ := id h2
    have hex : ∃ e, i ≤ e ∧ e ∈ E := by
      by_contra hno
      push_neg at hno
      have h5 : ∀ e, i ≤ e → e ≤ n → A e := by
        intro e he
        induction e, he using Nat.le_induction with
        | base => exact fun _ => h2
        | succ e he ih =>
          intro h6
          have h7 := ih (by omega)
          have h8 := hno e he
          simp only [E, mem_filter, mem_range, not_and, not_or, not_not] at h8
          exact (h8 (by omega) h7).2.1
      refine hno n hi ?_
      simp only [E, mem_filter, mem_range]
      exact ⟨by omega, h5 n hi le_rfl, Or.inl trivial⟩
    obtain ⟨hie, heE⟩ := Nat.find_spec hex
    have hmin := fun j => Nat.find_min hex (m := j)
    set e := Nat.find hex
    have heE' := heE
    simp only [E, mem_filter, mem_range] at heE'
    have hcon : ∀ j, i ≤ j → j ≤ e → (p j).2 0 = σ := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => (eq_cns.1 h1.1.1).1
      | succ j hj ih =>
        intro h6
        have h7 := hmin j (by omega)
        have h8 : A j := heE'.2.1.mono gu.pos h4 (by omega) (by omega)
        simp only [E, mem_filter, mem_range, not_and, not_or, not_not] at h7
        rw [← (h7 hj (by omega) h8).2.2]
        exact ih (by omega)
    have hst : ∀ j, i ≤ j → j ≤ e → (p j).2 = (sbc c t σ).1 := by
      intro j h6 h7
      exact eq_cns.2 ⟨hcon j h6 h7, (heE'.2.1.mono gu.pos h4 (by omega) h7).strip⟩
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨e, heE, i, hie, h1, fun j h6 h7 => ⟨hst j h6 h7, fun h8 => ?_⟩⟩
    by_contra h9
    exact h3 ⟨i, j, h6, by omega, h1, fun j' h10 h11 => hst j' h10 (h11.trans h7), h8, h9⟩
  have hinj : Function.Injective fun B : Fin T × Bool => sbc c B.1 B.2 := by
    rintro ⟨t, σ⟩ ⟨t', σ'⟩ h
    simp only [sbc, Prod.mk.injEq] at h
    have h1 := (cns_inj.1 h.1).1
    have h2 : t = t' := by ext; have := h.2; omega
    rw [h1, h2]
  have h2 : ∀ i ∈ E, #{B : Fin T × Bool | act q p (sbc c B.1 B.2) i} ≤ 2 := by
    intro i _
    have h3 := card_act_le g (univ.image fun B : Fin T × Bool => sbc c B.1 B.2) i
    rw [filter_image, card_image_of_injective _ hinj] at h3
    exact h3
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul]; omega

end Count

section Congr

variable {T : ℕ} {q : ℤ} {n : ℕ} {p p' : ℕ → ℤ × Str} {c : Str × ℤ}

lemma tl_congr {i : ℕ} (h : ∀ j ≤ i, p j = p' j) : ∀ j ≤ i, tl p j = tl p' j := by
  intro j hj; unfold tl; rw [h j hj]

lemma opd_congr {t : Fin T} {σ : Bool} {i : ℕ} (h : ∀ j ≤ i, p j = p' j) :
    opd q p c t σ i ↔ opd q p' c t σ i :=
  and_congr (opn1_congr h) (act_congr (tl_congr h))

lemma ent_congr {t : Fin T} {σ : Bool} {i : ℕ} (h : ∀ j ≤ i, p j = p' j) :
    ent q p c t σ i ↔ ent q p' c t σ i :=
  and_congr (inn_congr (h i le_rfl)) (act_congr (tl_congr h))

/-- the two paths are the same as long as the big copy is active in one of them -/
def Same (T : ℕ) (q : ℤ) (n : ℕ) (p p' : ℕ → ℤ × Str) (c : Str × ℤ) : Prop :=
  ∀ i ≤ n, (act (q * T) (tl p) c i ∨ act (q * T) (tl p') c i) → ∀ j ≤ i, p j = p' j

lemma Same.opd (h : Same T q n p p' c) {t : Fin T} {σ : Bool} {i : ℕ} (hi : i ≤ n) :
    opd q p c t σ i ↔ opd q p' c t σ i :=
  ⟨fun h1 => (opd_congr (h i hi (Or.inl h1.2))).1 h1, fun h1 => (opd_congr (h i hi (Or.inr h1.2))).2 h1⟩

lemma Same.ent (h : Same T q n p p' c) {t : Fin T} {σ : Bool} {i : ℕ} (hi : i ≤ n) :
    ent q p c t σ i ↔ ent q p' c t σ i :=
  ⟨fun h1 => (ent_congr (h i hi (Or.inl h1.2))).1 h1, fun h1 => (ent_congr (h i hi (Or.inr h1.2))).2 h1⟩

lemma fst_congr {t : Fin T} {i : ℕ} (h : ∀ j ≤ i, p j = p' j) (hf : fstT q n p c t i) :
    fstT q n p' c t i := by
  refine ⟨hf.1, ?_, fun j hj => ?_⟩
  · obtain ⟨σ, h1⟩ := hf.2.1; exact ⟨σ, (opd_congr h).1 h1⟩
  · rintro ⟨σ, h1⟩
    exact hf.2.2 j hj ⟨σ, (opd_congr fun j' h2 => h j' (by omega)).2 h1⟩

lemma Same.sdf (h : Same T q n p p' c) (t : Fin T) :
    WallLower.sdf q n p c t = WallLower.sdf q n p' c t := by
  by_cases h1 : ∃ i ≤ n, ∃ σ, WallLower.opd q p c t σ i
  · obtain ⟨i, hi, h2⟩ := h1
    obtain ⟨j, hj, h3⟩ := exists_fst hi h2
    obtain ⟨σ, h4⟩ := h3.2.1
    have h5 := h j h3.1 (Or.inl h4.2)
    rw [sdf_of_fst h3, sdf_of_fst (fst_congr h5 h3), h5 j le_rfl]
  · have h2 : ¬ ∃ i ≤ n, ∃ σ, WallLower.opd q p' c t σ i := by
      rintro ⟨i, hi, σ, h3⟩
      exact h1 ⟨i, hi, σ, (h.opd hi).2 h3⟩
    rw [sdf_of_not h1, sdf_of_not h2]

lemma Same.opf (h : Same T q n p p' c) (t : Fin T) :
    WallLower.opf q n p c t = WallLower.opf q n p' c t := by
  classical
  unfold WallLower.opf
  refine decide_eq_decide.2 (forall_congr' fun σ => exists_congr fun i => and_congr_right fun hi => ?_)
  exact h.ent hi

lemma Same.act (h : Same T q n p p' c) {i : ℕ} (hi : i ≤ n) :
    act (q * T) (tl p) c i ↔ WallLower.act (q * T) (tl p') c i :=
  ⟨fun h1 => (act_congr (tl_congr (h i hi (Or.inl h1)))).1 h1,
    fun h1 => (act_congr (tl_congr (h i hi (Or.inr h1)))).2 h1⟩

lemma Same.sch (h : Same T q n p p' c) : WallLower.sch q n p c T = WallLower.sch q n p' c T := by
  classical
  unfold WallLower.sch
  congr 1
  refine filter_congr fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [h.act (by omega : i ≤ n), h.act (by omega : i + 1 ≤ n)]
  refine and_congr_right fun _ => and_congr_right fun h2 => ?_
  have h3 := h (i + 1) (by omega) (Or.inr h2)
  rw [h3 i (by omega), h3 (i + 1) le_rfl]

end Congr

end WallLower
