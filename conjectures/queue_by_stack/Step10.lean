import conjectures.queue_by_stack.Step9

/-!
# Section 4, shared layer 10: nested labellings (pieces are intervals of lists)

`Nested Y W V`: `V` refines `W`, and every class of `V`
is an interval of its `W` list in the order of `Y`. Positions, the difference `J_W - J_V`, boundary strips and jumps.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace Step10

open Step3 Step9

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- `V` refines `W` and its classes are intervals of the `W` lists. -/
structure Nested (Y : Pt m → ℕ) (W : Pt m → ι) (V : Pt m → κ) : Prop where
  refines : ∀ x y, V x = V y → W x = W y
  contig : ∀ x y z, W y = W x → V x = V z → Y x ≤ Y y → Y y ≤ Y z → V y = V x

/-- `lrank_W x` is `lrank_V x` plus the points of other pieces before `x`. -/
private theorem lrank_split (Y : Pt m → ℕ) (W : Pt m → ι) (V : Pt m → κ) (hN : Nested Y W V)
    (x : Pt m) :
    lrank Y W x = lrank Y V x +
      (univ.filter fun z => W z = W x ∧ V z ≠ V x ∧ Y z < Y x).card := by
  unfold lrank
  rw [← card_filter_add_card_filter_not (s := univ.filter fun z => W z = W x ∧ Y z < Y x)
    (fun z => V z = V x)]
  congr 1
  · congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h⟩, hv⟩; exact ⟨hv, h⟩
    · rintro ⟨hv, h⟩; exact ⟨⟨hN.refines _ _ hv, h⟩, hv⟩
  · congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; tauto

private theorem other_eq (Y : Pt m → ℕ) (W : Pt m → ι) (V : Pt m → κ) (hN : Nested Y W V)
    {x y : Pt m} (h : V x = V y) :
    (univ.filter fun z => W z = W x ∧ V z ≠ V x ∧ Y z < Y x) =
      (univ.filter fun z => W z = W y ∧ V z ≠ V y ∧ Y z < Y y) := by
  have hW : W x = W y := hN.refines _ _ h
  ext z; simp only [mem_filter, mem_univ, true_and]
  rw [← hW, ← h]
  constructor
  · rintro ⟨hz, hv, hlt⟩
    refine ⟨hz, hv, ?_⟩
    by_contra hc
    replace hc := not_lt.mp hc
    exact hv ((hN.contig y z x (hz.trans hW) h.symm hc hlt.le).trans h.symm)
  · rintro ⟨hz, hv, hlt⟩
    refine ⟨hz, hv, ?_⟩
    by_contra hc
    replace hc := not_lt.mp hc
    exact hv (hN.contig x z y hz h hc hlt.le)

private theorem lrank_lt_fc (Y : Pt m → ℕ) (V : Pt m → κ) (x : Pt m) :
    lrank Y V x < fibreCard V x := by
  rw [fibreCard_eq_listLen]; exact lrank_lt_listLen Y V x

/-- Inside a piece, positions in the list and in the piece differ by a constant. -/
theorem lrank_sub_eq (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (V : Pt m → κ) (hN : Nested Y W V) {x y : Pt m} (h : V x = V y) :
    (lrank Y W x : ℤ) - lrank Y W y = (lrank Y V x : ℤ) - lrank Y V y := by
  rw [lrank_split Y W V hN x, lrank_split Y W V hN y, other_eq Y W V hN h]
  push_cast; ring

/-- Two points of one piece are closer than the piece size. -/
theorem lrank_sub_lt (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (V : Pt m → κ) (hN : Nested Y W V) {x y : Pt m} (h : V x = V y) :
    |(lrank Y W x : ℤ) - lrank Y W y| < fibreCard V x := by
  rw [lrank_sub_eq Y hY W V hN h]
  have a := lrank_lt_fc Y V x
  have b := lrank_lt_fc Y V y
  have hc : fibreCard V y = fibreCard V x := by unfold fibreCard; rw [h]
  rw [hc] at b
  rw [abs_lt]; constructor <;> omega

/-- A point of the list between two points of a piece is in the piece. -/
theorem between (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (V : Pt m → κ)
    (hN : Nested Y W V) {x y y' : Pt m} (hyx : W y = W x) (hyy' : V y = V y')
    (h1 : lrank Y W y < lrank Y W x) (h2 : lrank Y W x < lrank Y W y') : V x = V y := by
  have hy' : W y' = W y := (hN.refines _ _ hyy').symm
  have a := (lrank_lt_iff Y hY W hyx).1 h1
  have b := (lrank_lt_iff Y hY W (hyx.symm.trans hy'.symm)).1 h2
  exact hN.contig y x y' hyx.symm hyy' a.le b.le

/-- `J_W - J_V` is the part of `J_W` coming from the other pieces of the list. -/
theorem J_sub_eq (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (V : Pt m → κ)
    (hN : Nested Y W V) (g : Pt m → ℂ) (x : Pt m) :
    J Y W g x - J Y V g x =
      ∑ y ∈ univ.filter (fun y => W y = W x ∧ V y ≠ V x),
        ((kappa ((lrank Y W x : ℤ) - lrank Y W y) : ℝ) : ℂ) * g y := by
  unfold J
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hv : V y = V x
  · have hw : W y = W x := hN.refines _ _ hv
    rw [if_pos hw, if_pos hv, if_neg (fun h => h.2 hv), lrank_sub_eq Y hY W V hN hv.symm,
      sub_self]
  · rw [if_neg hv, sub_zero]
    by_cases hw : W y = W x
    · rw [if_pos hw, if_pos ⟨hw, hv⟩]
    · rw [if_neg hw, if_neg (fun h => hw h.1)]

/-- A strip point is near the start or near the end of its piece. -/
private theorem strip_near (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (V : Pt m → κ) (hN : Nested Y W V) (w : ℕ) {x y : Pt m} (hyW : W y = W x)
    (hyV : V y ≠ V x) (hlt : |(lrank Y W y : ℤ) - lrank Y W x| < w) :
    lrank Y V x < w ∨ listLen V (V x) ≤ lrank Y V x + w := by
  have hxl := lrank_lt_listLen Y V x
  have hne : Y y ≠ Y x := fun h => hyV (congrArg V (hY h))
  rw [abs_lt] at hlt
  rcases lt_or_gt_of_ne hne with hyx | hxy
  · left
    obtain ⟨x0, hx0V, hx0r⟩ := exists_lrank Y hY V (V x) 0 (by omega)
    have hx0W : W x0 = W x := hN.refines _ _ hx0V
    have h0 : Y y < Y x0 := by
      by_contra hc
      replace hc := not_lt.mp hc
      exact hyV ((hN.contig x0 y x (hyW.trans hx0W.symm) hx0V hc hyx.le).trans hx0V)
    have h1 := (lrank_lt_iff Y hY W (hyW.trans hx0W.symm)).2 h0
    have h2 := lrank_sub_eq Y hY W V hN hx0V.symm
    rw [hx0r] at h2
    omega
  · right
    obtain ⟨x1, hx1V, hx1r⟩ := exists_lrank Y hY V (V x) (listLen V (V x) - 1) (by omega)
    have hx1W : W x1 = W x := hN.refines _ _ hx1V
    have h0 : Y x1 < Y y := by
      by_contra hc
      replace hc := not_lt.mp hc
      exact hyV (hN.contig x y x1 hyW hx1V.symm hxy.le hc)
    have h1 := (lrank_lt_iff Y hY W (hx1W.trans hyW.symm)).2 h0
    have h2 := lrank_sub_eq Y hY W V hN hx1V.symm
    rw [hx1r] at h2
    omega

/-- The boundary strips: points within distance `< w` of another piece of their list.
At most `2w` per piece. -/
theorem strip_card (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (V : Pt m → κ)
    (hN : Nested Y W V) (w : ℕ) :
    (univ.filter fun x => ∃ y, W y = W x ∧ V y ≠ V x ∧
        |(lrank Y W y : ℤ) - lrank Y W x| < w).card ≤ 2 * w * (univ.image V).card := by
  have hsub : (univ.filter fun x => ∃ y, W y = W x ∧ V y ≠ V x ∧
      |(lrank Y W y : ℤ) - lrank Y W x| < w) ⊆ (univ.image V).biUnion (fun v =>
        (univ.filter fun x => V x = v ∧ lrank Y V x < w) ∪
          (univ.filter fun x => V x = v ∧ listLen V v ≤ lrank Y V x + w)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨y, hyW, hyV, hlt⟩ := hx
    rw [mem_biUnion]
    refine ⟨V x, mem_image_of_mem _ (mem_univ _), ?_⟩
    rw [mem_union, mem_filter, mem_filter]
    rcases strip_near Y hY W V hN w hyW hyV hlt with h | h
    · exact Or.inl ⟨mem_univ _, rfl, h⟩
    · exact Or.inr ⟨mem_univ _, rfl, h⟩
  have hinj : ∀ v : κ, ∀ s : Finset (Pt m), (∀ x ∈ s, V x = v) →
      Set.InjOn (fun x => lrank Y V x) (s : Set (Pt m)) := by
    intro v s hs x hx x' hx' hr
    exact lrank_inj Y hY V ((hs x hx).trans (hs x' hx').symm) hr
  have hA : ∀ v : κ, (univ.filter fun x => V x = v ∧ lrank Y V x < w).card ≤ w := by
    intro v
    calc _ ≤ (range w).card := by
          refine card_le_card_of_injOn (fun x => lrank Y V x) ?_
            (hinj v _ fun x hx => (mem_filter.1 hx).2.1)
          intro x hx
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
          simp only [coe_range, Set.mem_Iio]
          exact hx.2
      _ = w := card_range w
  have hB : ∀ v : κ, (univ.filter fun x => V x = v ∧ listLen V v ≤ lrank Y V x + w).card ≤ w := by
    intro v
    calc _ ≤ (Ico (listLen V v - w) (listLen V v)).card := by
          refine card_le_card_of_injOn (fun x => lrank Y V x) ?_
            (hinj v _ fun x hx => (mem_filter.1 hx).2.1)
          intro x hx
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
          have := lrank_lt_listLen Y V x
          rw [hx.1] at this
          simp only [coe_Ico, Set.mem_Ico]
          omega
      _ ≤ w := by rw [Nat.card_Ico]; omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ v ∈ univ.image V, (w + w) :=
        sum_le_sum fun v _ => (card_union_le _ _).trans (add_le_add (hA v) (hB v))
    _ = 2 * w * (univ.image V).card := by rw [sum_const, smul_eq_mul]; ring

/-- Two piece starts of one list lie in different pieces. -/
private theorem start_aux {ν : Type} [DecidableEq ν] (Y : Pt m → ℕ) (hY : Function.Injective Y)
    (W : Pt m → ι) (V : Pt m → ν) (hN : Nested Y W V) (w0 : ι) {y y' : Pt m}
    (hy : W y = w0) (hy' : W y' = w0) (hV : V y = V y') (hlt : lrank Y W y < lrank Y W y')
    (hT : ∀ z, W z = w0 → lrank Y W z + 1 = lrank Y W y' → V z ≠ V y') : False := by
  have hl := lrank_lt_listLen Y W y'
  rw [hy'] at hl
  obtain ⟨z, hzW, hzr⟩ := exists_lrank Y hY W w0 (lrank Y W y' - 1) (by omega)
  apply hT z hzW (by omega)
  rcases eq_or_lt_of_le (show lrank Y W y ≤ lrank Y W z by omega) with h | h
  · rw [← lrank_inj Y hY W (hy.trans hzW.symm) h, hV]
  · rw [between Y hY W V hN (hy.trans hzW.symm) hV h (by omega), hV]

/-- In one list, the jumps are at most the pieces meeting it, plus one. -/
private theorem jumpCount_list {ν : Type} [DecidableEq ν] (Y : Pt m → ℕ)
    (hY : Function.Injective Y) (W : Pt m → ι) (V : Pt m → ν) (hN : Nested Y W V)
    (g : Pt m → ℂ) (hg : ∀ x y, V x = V y → g x = g y) (w0 : ι) :
    jumpCount (listLen W w0) (seqOf Y W g w0) ≤
      ((univ.filter fun y => W y = w0).image V).card + 1 := by
  set T := univ.filter fun y => W y = w0 ∧
    ∀ z, W z = w0 → lrank Y W z + 1 = lrank Y W y → V z ≠ V y with hTdef
  have h1 : ((Icc (0 : ℤ) (listLen W w0)).filter fun p =>
      cut (listLen W w0) (seqOf Y W g w0) p ≠ cut (listLen W w0) (seqOf Y W g w0) (p - 1)) ⊆
      insert (listLen W w0 : ℤ) (T.image fun y => (lrank Y W y : ℤ)) := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    obtain ⟨⟨hp0, hpN⟩, hj⟩ := hp
    rcases eq_or_lt_of_le hpN with h | h
    · rw [h]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    obtain ⟨y, hyW, hyr⟩ := exists_lrank Y hY W w0 p.toNat (by omega)
    have hpy : p = (lrank Y W y : ℤ) := by rw [hyr]; omega
    rw [mem_image]
    refine ⟨y, ?_, hpy.symm⟩
    rw [hTdef, mem_filter]
    refine ⟨mem_univ _, hyW, fun z hzW hzr hV => hj ?_⟩
    have hgz : g z = g y := hg z y hV
    have e1 := seqOf_lrank Y hY W g y
    have e2 := seqOf_lrank Y hY W g z
    rw [hyW] at e1
    rw [hzW] at e2
    have hpz : p - 1 = (lrank Y W z : ℤ) := by omega
    unfold cut
    rw [if_pos ⟨hp0, h⟩, if_pos ⟨by omega, by omega⟩, hpz, e2, hpy, e1, hgz]
  have h2 : T.card ≤ ((univ.filter fun y => W y = w0).image V).card := by
    refine card_le_card_of_injOn V ?_ ?_
    · intro y hy
      have hy := (mem_filter.1 (mem_coe.1 hy)).2
      exact mem_coe.2 (mem_image_of_mem V (mem_filter.2 ⟨mem_univ _, hy.1⟩))
    · intro y hy y' hy' hV
      have hy := (mem_filter.1 (mem_coe.1 hy)).2
      have hy' := (mem_filter.1 (mem_coe.1 hy')).2
      by_contra hne
      have hr : lrank Y W y ≠ lrank Y W y' :=
        fun hr => hne (lrank_inj Y hY W (hy.1.trans hy'.1.symm) hr)
      rcases lt_or_gt_of_ne hr with hlt | hlt
      · exact start_aux Y hY W V hN w0 hy.1 hy'.1 hV hlt hy'.2
      · exact start_aux Y hY W V hN w0 hy'.1 hy.1 hV.symm hlt hy.2
  unfold jumpCount
  calc _ ≤ _ := card_le_card h1
    _ ≤ (T.image fun y => (lrank Y W y : ℤ)).card + 1 := card_insert_le _ _
    _ ≤ T.card + 1 := by gcongr; exact card_image_le
    _ ≤ _ := by omega

/-- A function constant on the pieces jumps only at piece starts and at list ends. -/
theorem jumpCount_le {ν : Type} [DecidableEq ν] (Y : Pt m → ℕ) (hY : Function.Injective Y)
    (W : Pt m → ι) (V : Pt m → ν) (hN : Nested Y W V) (g : Pt m → ℂ)
    (hg : ∀ x y, V x = V y → g x = g y) :
    ∑ w0 ∈ univ.image W, jumpCount (listLen W w0) (seqOf Y W g w0) ≤
      (univ.image V).card + (univ.image W).card := by
  have hdisj : ((univ.image W : Finset ι) : Set ι).PairwiseDisjoint
      (fun w0 => (univ.filter fun y => W y = w0).image V) := by
    intro a _ c _ hac
    rw [Function.onFun, Finset.disjoint_left]
    intro v hva hvc
    rw [mem_image] at hva hvc
    obtain ⟨y, hy, rfl⟩ := hva
    obtain ⟨y', hy', hyy'⟩ := hvc
    rw [mem_filter] at hy hy'
    exact hac (hy.2.symm.trans ((hN.refines _ _ hyy'.symm).trans hy'.2))
  have hsub : (univ.image W).biUnion (fun w0 => (univ.filter fun y => W y = w0).image V) ⊆
      univ.image V := by
    intro v hv
    rw [mem_biUnion] at hv
    obtain ⟨_, _, hv⟩ := hv
    rw [mem_image] at hv ⊢
    obtain ⟨y, _, hy⟩ := hv
    exact ⟨y, mem_univ _, hy⟩
  calc _ ≤ ∑ w0 ∈ univ.image W, (((univ.filter fun y => W y = w0).image V).card + 1) :=
        sum_le_sum fun w0 _ => jumpCount_list Y hY W V hN g hg w0
    _ = ((univ.image W).biUnion
          (fun w0 => (univ.filter fun y => W y = w0).image V)).card + (univ.image W).card := by
        rw [sum_add_distrib, card_biUnion hdisj, sum_const, smul_eq_mul, mul_one]
    _ ≤ _ := by gcongr

end Step10

end

end QueueByStack.Analysis
