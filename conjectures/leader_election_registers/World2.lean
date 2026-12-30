import conjectures.leader_election_registers.World

/-! Running a block on some of the copies, and pairing copies. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory

variable {P R V C : Type} [Countable C] {μ : PMF C} {a : ℕ} {I : Type}

/-- A block: forget `S`, then run the steps in `B`. -/
noncomputable def Samp.blk (W : Samp P C μ a I) (A : Algorithm P R V C) (S : Set R)
    (B : List (I × Set R)) (st : W.Ω → LS I P R V C) : W.Ω → LS I P R V C :=
  W.trun A S B fun ω => (st ω).forget S

omit [Countable C] in
theorem Samp.Loc.forget {W : Samp P C μ a I} {S : Set R} {st : W.Ω → LS I P R V C}
    (h : W.Loc st) : W.Loc fun ω => (st ω).forget S := by
  intro x s c ω hs
  simp only [h x s c ω hs]

omit [Countable C] in
theorem Samp.Loc.trun {W : Samp P C μ a I} {A : Algorithm P R V C} {S : Set R}
    (B : List (I × Set R)) : ∀ {st : W.Ω → LS I P R V C}, W.Loc st → W.Loc (W.trun A S B st) := by
  induction B with
  | nil => exact fun h => h
  | cons b B ih => exact fun h => ih h.tstep

omit [Countable C] in
theorem LInv.trun {W : Samp P C μ a I} {A : Algorithm P R V C} {S : Set R} {ω : W.Ω}
    (B : List (I × Set R)) : ∀ {st : W.Ω → LS I P R V C}, LInv S (W.nm ω) (st ω) →
      LInv S (W.nm ω) (W.trun A S B st ω) := by
  induction B with
  | nil => exact fun h => h
  | cons b B ih => exact fun h => ih h.tstep

omit [Countable C] in
theorem Samp.trun_lw (W : Samp P C μ a I) (A : Algorithm P R V C) (S : Set R) (ω : W.Ω)
    (B : List (I × Set R)) : ∀ (st : W.Ω → LS I P R V C), (st ω).lw ⊆ (W.trun A S B st ω).lw := by
  induction B with
  | nil => exact fun _ _ h => h
  | cons b B ih => exact fun st => List.Subset.trans (W.tstep_lw A S b.2 b.1 st ω) (ih _)

omit [Countable C] in
theorem Samp.trun_acc (W : Samp P C μ a I) (A : Algorithm P R V C) (S : Set R) (ω : W.Ω)
    (B : List (I × Set R)) : ∀ (st : W.Ω → LS I P R V C), (st ω).acc ⊆ (W.trun A S B st ω).acc := by
  induction B with
  | nil => exact fun _ _ h => h
  | cons b B ih => exact fun st => List.Subset.trans (W.tstep_acc A S b.2 b.1 st ω) (ih _)

open Classical in
theorem Samp.World.run {W : Samp P C μ a I} {A : Algorithm P R V C} {gd : W.Ω → Prop}
    {S : Set R} {κ : Type} [Fintype κ] {MS : κ → Set R} (hgd : W.GdOK gd) (q : κ) (hq : MS q = ∅)
    (ho : ∀ q', q' ≠ q → MS q' = S) (B : List (I × Set R)) :
    ∀ {st : κ → W.Ω → LS I P R V C}, (∀ q, W.Loc (st q)) → (∀ q ω, LInv S (W.nm ω) (st q ω)) →
      W.World A gd S κ st MS → W.World A gd S κ (Function.update st q (W.trun A S B (st q))) MS := by
  induction B with
  | nil => intro st _ _ h; simpa [Samp.trun] using h
  | cons b B ih =>
    intro st hL hI h
    have h1 := h.step hgd hL hI q hq ho b.2 b.1
    have h2 := ih (st := Function.update st q (W.tstep A S b.2 b.1 (st q))) ?_ ?_ h1
    · simpa [Samp.trun] using h2
    · intro q'
      by_cases e : q' = q
      · subst e; simpa using (hL q').tstep
      · simpa [e] using hL q'
    · intro q' ω
      by_cases e : q' = q
      · subst e; simpa using (hI q' ω).tstep
      · simpa [e] using hI q' ω

open Classical in
theorem Samp.World.block {W : Samp P C μ a I} {A : Algorithm P R V C} {gd : W.Ω → Prop}
    {S : Set R} {κ : Type} [Fintype κ] (hgd : W.GdOK gd) (q : κ) (B : List (I × Set R))
    {st : κ → W.Ω → LS I P R V C} (hL : ∀ q, W.Loc (st q)) (hI : ∀ q ω, LInv S (W.nm ω) (st q ω))
    (h : W.World A gd S κ st fun _ => S) :
    W.World A gd S κ (Function.update st q (W.blk A S B (st q))) fun _ => S := by
  -- forget
  let st0 := Function.update st q fun ω => (st q ω).forget S
  have e0 : ∀ q', st0 q' = if q' = q then (fun ω => (st q ω).forget S) else st q' := by
    intro q'; by_cases e : q' = q
    · subst e; simp [st0]
    · simp [st0, e]
  have hL0 : ∀ q', W.Loc (st0 q') := by
    intro q'; rw [e0]; split_ifs
    · exact (hL q).forget
    · exact hL q'
  have hI0 : ∀ q' ω, LInv S (W.nm ω) (st0 q' ω) := by
    intro q' ω; rw [e0]; split_ifs
    · exact (hI q ω).forget
    · exact hI q' ω
  have hview : ∀ q' ω, (st0 q' ω).view = (st q' ω).view := by
    intro q' ω; rw [e0]; split_ifs with e
    · subst e; rfl
    · rfl
  have hlw : ∀ q' ω, (st0 q' ω).lw = (st q' ω).lw := by
    intro q' ω; rw [e0]; split_ifs with e
    · subst e; rfl
    · rfl
  have hacc : ∀ q' ω, (st0 q' ω).acc = (st q' ω).acc := by
    intro q' ω; rw [e0]; split_ifs with e
    · subst e; rfl
    · rfl
  have h0 : W.World A gd S κ st0 (Function.update (fun _ => S) q ∅) := by
    obtain ⟨cfg, hU, hP, hM⟩ := h
    refine ⟨cfg, fun y s c ω hs => hU y s c ω (by rw [← hview]; exact hs), hP, fun ω hG => ?_⟩
    have hG' : W.Good gd st ω := ⟨hG.1, fun q1 q2 hne m hm => by
      have := hG.2 q1 q2 hne m (by rw [hlw]; exact hm)
      rwa [hacc] at this⟩
    have M := hM ω hG'
    refine ⟨fun q' x => by rw [M.view, hview], fun q' r v hr hl => ?_, fun r hr hall => ?_, M.reach⟩
    · rw [e0] at hl
      split_ifs at hl with e
      · subst e
        by_cases hrS : r ∈ S
        · simp [LS.forget, hrS] at hl
        · refine M.own q' r v hrS ?_
          simpa [LS.forget, hrS] using hl
      · exact M.own q' r v (by simpa [e] using hr) hl
    · refine M.init r hr fun q' => ?_
      have := hall q'
      rw [e0] at this
      split_ifs at this with e
      · subst e; simpa [LS.forget, hr] using this
      · exact this
  have h1 := h0.run hgd q (by simp) (fun q' e => by simp [e]) B hL0 hI0
  have e1 : Function.update st0 q (W.trun A S B (st0 q)) =
      Function.update st q (W.blk A S B (st q)) := by
    have : st0 q = fun ω => (st q ω).forget S := by rw [e0, if_pos rfl]
    rw [this]
    simp [st0, Samp.blk]
  rw [e1] at h1
  obtain ⟨cfg, hU, hP, hM⟩ := h1
  refine ⟨cfg, hU, hP, fun ω hG => ?_⟩
  have M := hM ω hG
  refine ⟨M.view, fun q' r v hr hl => M.own q' r v ?_ hl, M.init, M.reach⟩
  by_cases e : q' = q
  · subst e; simp
  · simpa [e] using hr

/-- The property that is kept: any finite number of copies can be scheduled together. -/
def Samp.WorldAll (W : Samp P C μ a I) (A : Algorithm P R V C) (gd : W.Ω → Prop) (S : Set R)
    (st : W.Ω → LS I P R V C) : Prop :=
  ∀ (κ : Type) [Fintype κ], W.World A gd S κ (fun _ => st) fun _ => S

open Classical in
/-- Run the block on the copies in `F`. -/
theorem Samp.WorldAll.many {W : Samp P C μ a I} {A : Algorithm P R V C} {gd : W.Ω → Prop}
    {S : Set R} (hgd : W.GdOK gd) (B : List (I × Set R)) {st : W.Ω → LS I P R V C}
    (hL : W.Loc st) (hI : ∀ ω, LInv S (W.nm ω) (st ω)) (h : W.WorldAll A gd S st)
    (κ : Type) [Fintype κ] (F : Finset κ) :
    W.World A gd S κ (fun q => if q ∈ F then W.blk A S B st else st) fun _ => S := by
  induction F using Finset.induction_on with
  | empty => simpa using h κ
  | insert q F hq ih =>
    have := ih.block hgd q B ?_ ?_
    · convert this using 1
      funext q'
      by_cases e : q' = q
      · subst e; simp [hq]
      · simp [e]
    · intro q'
      split_ifs
      · exact hL.forget.trun B
      · exact hL
    · intro q' ω
      split_ifs
      · exact (hI ω).forget.trun B
      · exact hI ω

theorem Samp.WorldAll.blk {W : Samp P C μ a I} {A : Algorithm P R V C} {gd : W.Ω → Prop}
    {S : Set R} (hgd : W.GdOK gd) (B : List (I × Set R)) {st : W.Ω → LS I P R V C}
    (hL : W.Loc st) (hI : ∀ ω, LInv S (W.nm ω) (st ω)) (h : W.WorldAll A gd S st) :
    W.WorldAll A gd S (W.blk A S B st) := by
  intro κ _
  simpa using h.many hgd B hL hI κ Finset.univ

/-- More registers may be covered, and the good event may be smaller. -/
theorem Samp.WorldAll.mono {W : Samp P C μ a I} {A : Algorithm P R V C} {gd gd' : W.Ω → Prop}
    {S S' : Set R} {st : W.Ω → LS I P R V C} (hS : S ⊆ S') (hg : ∀ ω, gd' ω → gd ω)
    (h : W.WorldAll A gd S st) : W.WorldAll A gd' S' st := by
  intro κ _
  obtain ⟨cfg, hU, hP, hM⟩ := h κ
  refine ⟨cfg, hU, hP, fun ω hG => ?_⟩
  have M := hM ω ⟨fun q => hg _ (hG.1 q), hG.2⟩
  exact ⟨M.view, fun q r v hr => M.own q r v fun h => hr (hS h),
    fun r hr => M.init r fun h => hr (hS h), M.reach⟩

/-- Two states side by side. -/
def LS.merge {J : Type} (l : LS I P R V C) (l' : LS J P R V C) : LS (I ⊕ J) P R V C where
  view := Sum.elim l.view l'.view
  lm := fun r => (l.lm r).or (l'.lm r)
  lw := l.lw ++ l'.lw
  acc := l.acc ++ l'.acc

/-- One copy that has not moved and one that has run the block, taken as one new copy. -/
theorem Samp.WorldAll.pair {W : Samp P C μ a I} {A : Algorithm P R V C} {gd : W.Ω → Prop}
    {S : Set R} (hgd : W.GdOK gd) (B : List (I × Set R)) {st : W.Ω → LS I P R V C}
    (hL : W.Loc st) (hI : ∀ ω, LInv S (W.nm ω) (st ω)) (h : W.WorldAll A gd S st) :
    (W.pair W).WorldAll A
      (fun ω => gd ω.1 ∧ gd ω.2 ∧ NC (st ω.1) (W.blk A S B st ω.2) ∧ NC (W.blk A S B st ω.2) (st ω.1))
      S (fun ω => (st ω.1).merge (W.blk A S B st ω.2)) := by
  classical
  intro κ _
  have h1 := h.many hgd B hL hI (κ ⊕ κ) (Finset.univ.filter fun q => q.isRight = true)
  obtain ⟨cfg, hU, hP, hM⟩ := h1
  let T : (κ → W.Ω × W.Ω) → (κ ⊕ κ → W.Ω) := fun ω => Sum.elim (fun q => (ω q).1) fun q => (ω q).2
  have hT : MeasurePreserving T (Measure.pi fun _ : κ => W.Pr.prod W.Pr)
      (Measure.pi fun _ : κ ⊕ κ => W.Pr) := by
    have m1 := measurePreserving_arrowProdEquivProdArrow W.Ω W.Ω κ (fun _ => W.Pr) (fun _ => W.Pr)
    have m2 := (measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ κ => W.Ω) (fun _ => W.Pr)).symm
    exact m2.comp m1
  refine ⟨fun ω => cfg (T ω), ?_, ?_, ?_⟩
  · rintro ⟨q, x | x⟩ s c ω hs
    · have e : T ((W.pair W).upd (q, Sum.inl x) s c ω) = W.upd (Sum.inl q, x) s c (T ω) := by
        funext q'
        rcases q' with q' | q'
        · by_cases e : q' = q
          · subst e
            refine (congrArg Prod.fst (Function.update_self (β := fun _ => W.Ω × W.Ω) q' _ ω)).trans ?_
            simp [T, Samp.upd, Samp.pair]
          · refine (congrArg Prod.fst (Function.update_of_ne (β := fun _ => W.Ω × W.Ω) e _ ω)).trans ?_
            simp [T, Samp.upd, e]
        · by_cases e : q' = q
          · subst e
            refine (congrArg Prod.snd (Function.update_self (β := fun _ => W.Ω × W.Ω) q' _ ω)).trans ?_
            simp [T, Samp.upd, Samp.pair]
          · refine (congrArg Prod.snd (Function.update_of_ne (β := fun _ => W.Ω × W.Ω) e _ ω)).trans ?_
            simp [T, Samp.upd, e]
      change cfg (T _) = cfg (T ω)
      rw [e]
      exact hU (Sum.inl q, x) s c (T ω) (by simpa [T, LS.merge] using hs)
    · have e : T ((W.pair W).upd (q, Sum.inr x) s c ω) = W.upd (Sum.inr q, x) s c (T ω) := by
        funext q'
        rcases q' with q' | q'
        · by_cases e : q' = q
          · subst e
            refine (congrArg Prod.fst (Function.update_self (β := fun _ => W.Ω × W.Ω) q' _ ω)).trans ?_
            simp [T, Samp.upd, Samp.pair]
          · refine (congrArg Prod.fst (Function.update_of_ne (β := fun _ => W.Ω × W.Ω) e _ ω)).trans ?_
            simp [T, Samp.upd, e]
        · by_cases e : q' = q
          · subst e
            refine (congrArg Prod.snd (Function.update_self (β := fun _ => W.Ω × W.Ω) q' _ ω)).trans ?_
            simp [T, Samp.upd, Samp.pair]
          · refine (congrArg Prod.snd (Function.update_of_ne (β := fun _ => W.Ω × W.Ω) e _ ω)).trans ?_
            simp [T, Samp.upd, e]
      change cfg (T _) = cfg (T ω)
      rw [e]
      exact hU (Sum.inr q, x) s c (T ω) (by simpa [T, LS.merge] using hs)
  · refine le_trans (le_of_eq ?_) hP
    exact hT.lintegral_comp (f := fun ω => Val A μ a (cfg ω)) Measurable.of_discrete
  · intro ω hG
    have hG' : W.Good gd (fun q : κ ⊕ κ => if q ∈ Finset.univ.filter (fun q => q.isRight = true)
        then W.blk A S B st else st) (T ω) := by
      refine ⟨?_, ?_⟩
      · rintro (q | q)
        · exact (hG.1 q).1
        · exact (hG.1 q).2.1
      · rintro (q | q) (q' | q') hne m hm hm'
        · refine hG.2 q q' (fun e => hne (by rw [e])) m ?_ ?_
          · exact List.mem_append_left _ (by simpa [T] using hm)
          · exact List.mem_append_left _ (by simpa [T] using hm')
        · by_cases e : q = q'
          · subst e
            exact (hG.1 q).2.2.1 m (by simpa [T] using hm) (by simpa [T] using hm')
          · refine hG.2 q q' e m ?_ ?_
            · exact List.mem_append_left _ (by simpa [T] using hm)
            · exact List.mem_append_right _ (by simpa [T] using hm')
        · by_cases e : q = q'
          · subst e
            exact (hG.1 q).2.2.2 m (by simpa [T] using hm) (by simpa [T] using hm')
          · refine hG.2 q q' e m ?_ ?_
            · exact List.mem_append_right _ (by simpa [T] using hm)
            · exact List.mem_append_left _ (by simpa [T] using hm')
        · refine hG.2 q q' (fun e => hne (by rw [e])) m ?_ ?_
          · exact List.mem_append_right _ (by simpa [T] using hm)
          · exact List.mem_append_right _ (by simpa [T] using hm')
    have M := hM (T ω) (by convert hG')
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro q (x | x)
      · simpa [T, LS.merge, Samp.pair] using M.view (Sum.inl q) x
      · simpa [T, LS.merge, Samp.pair] using M.view (Sum.inr q) x
    · intro q r v hr hl
      simp only [LS.merge, Option.or_eq_some_iff] at hl
      rcases hl with hl | ⟨-, hl⟩
      · exact M.own (Sum.inl q) r v hr (by simpa [T] using hl)
      · exact M.own (Sum.inr q) r v hr (by simpa [T] using hl)
    · intro r hr hall
      refine M.init r hr ?_
      have hall' : ∀ q, (st (ω q).1).lm r = none ∧ (W.blk A S B st (ω q).2).lm r = none := by
        intro q
        have := hall q
        simpa [LS.merge, Option.or_eq_none_iff] using this
      rintro (q | q)
      · simpa [T] using (hall' q).1
      · simpa [T] using (hall' q).2
    · convert M.reach using 2
      ext p
      constructor
      · rintro ⟨q, x | x, rfl⟩
        · exact ⟨Sum.inl q, x, rfl⟩
        · exact ⟨Sum.inr q, x, rfl⟩
      · rintro ⟨q | q, x, rfl⟩
        · exact ⟨q, Sum.inl x, rfl⟩
        · exact ⟨q, Sum.inr x, rfl⟩

end LeaderElection
