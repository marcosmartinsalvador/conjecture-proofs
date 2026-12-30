import conjectures.leader_election_registers.Local

/-!
Many copies at once. `World` says that there is an adaptive way to schedule all copies so that every copy
looks as if it were alone, whenever no two copies touch the same light register or name.
-/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory

variable {P R V C : Type} [Countable C] {μ : PMF C} {a : ℕ} {I : Type}

/-- No collision: what `l` wrote lightly was not used by `l'`. -/
def NC (l l' : LS I P R V C) : Prop := ∀ m ∈ l.lw, m ∉ l'.acc

/-- `gd` is a good event for one copy: different names and possible coins. -/
def Samp.GdOK (W : Samp P C μ a I) (gd : W.Ω → Prop) : Prop :=
  ∀ ω, gd ω → Function.Injective (W.nm ω) ∧ ∀ x s, W.coin ω x s ∈ μ.support

def Samp.Good (W : Samp P C μ a I) {κ : Type} (gd : W.Ω → Prop) (st : κ → W.Ω → LS I P R V C)
    (ω : κ → W.Ω) : Prop :=
  (∀ q, gd (ω q)) ∧ ∀ q q', q ≠ q' → NC (st q (ω q)) (st q' (ω q'))

/-- The configuration `s` looks to every copy as if it were alone. -/
structure Samp.Match (W : Samp P C μ a I) (A : Algorithm P R V C) (S : Set R) {κ : Type}
    (st : κ → W.Ω → LS I P R V C) (MS : κ → Set R) (ω : κ → W.Ω) (s : Config P R V C) : Prop where
  view : ∀ q x, s.view (W.nm (ω q) x) = (st q (ω q)).view x
  own : ∀ q r v, r ∉ MS q → (st q (ω q)).lm r = some v → s.mem r = v
  init : ∀ r ∉ S, (∀ q, (st q (ω q)).lm r = none) → s.mem r = A.init r
  reach : A.Reach μ {p | ∃ q x, p = W.nm (ω q) x} s

open Classical in
/-- Change one coin of one copy. -/
noncomputable def Samp.upd (W : Samp P C μ a I) {κ : Type} (y : κ × I) (s : Fin a) (c : C)
    (ω : κ → W.Ω) : κ → W.Ω := Function.update ω y.1 (W.set y.2 s c (ω y.1))

theorem Samp.upd_nm (W : Samp P C μ a I) {κ : Type} (y : κ × I) (s : Fin a) (c : C)
    (ω : κ → W.Ω) (q : κ) : W.nm (W.upd y s c ω q) = W.nm (ω q) := by
  classical
  unfold Samp.upd
  by_cases h : q = y.1
  · subst h; simp [W.nm_set]
  · simp [h]

theorem Samp.upd_coin (W : Samp P C μ a I) {κ : Type} (y : κ × I) (s : Fin a) (c : C)
    (ω : κ → W.Ω) (q : κ) (x : I) (s' : Fin a) (h : ¬ (q = y.1 ∧ x = y.2 ∧ s' = s)) :
    W.coin (W.upd y s c ω q) x s' = W.coin (ω q) x s' := by
  classical
  unfold Samp.upd
  by_cases hq : q = y.1
  · subst hq
    rw [Function.update_self]
    refine W.coin_ne _ _ _ _ _ _ fun e => h ?_
    rw [Prod.mk.injEq] at e
    exact ⟨rfl, e⟩
  · rw [Function.update_of_ne hq]

def Samp.World (W : Samp P C μ a I) (A : Algorithm P R V C) (gd : W.Ω → Prop) (S : Set R)
    (κ : Type) [Fintype κ] (st : κ → W.Ω → LS I P R V C) (MS : κ → Set R) : Prop :=
  ∃ cfg : (κ → W.Ω) → Config P R V C,
    (∀ (y : κ × I) (s : Fin a) c ω, ((st y.1 (ω y.1)).view y.2).length ≤ s →
      cfg (W.upd y s c ω) = cfg ω) ∧
    (∫⁻ ω, Val A μ a (cfg ω) ∂(Measure.pi fun _ : κ => W.Pr) ≤ Val A μ a A.start) ∧
    ∀ ω, W.Good gd st ω → W.Match A S st MS ω (cfg ω)

theorem Samp.pi_set_apply (W : Samp P C μ a I) {κ : Type} [Fintype κ]
    {st : κ → W.Ω → LS I P R V C} (hL : ∀ q, W.Loc (st q)) (y : κ × I) (s : Fin a) (c : C)
    (ω : κ → W.Ω) (h : ((st y.1 (ω y.1)).view y.2).length ≤ s) (q : κ) :
    st q (W.upd y s c ω q) = st q (ω q) := by
  classical
  unfold Samp.upd
  by_cases hq : q = y.1
  · subst hq
    rw [Function.update_self]
    exact hL _ _ _ _ _ h
  · rw [Function.update_of_ne hq]

theorem Good.names_inj {W : Samp P C μ a I} {κ : Type} {gd : W.Ω → Prop} (hgd : W.GdOK gd)
    {S : Set R} {st : κ → W.Ω → LS I P R V C} (hI : ∀ q ω, LInv S (W.nm ω) (st q ω))
    {ω : κ → W.Ω} (h : W.Good gd st ω) {q q' : κ} {x x' : I}
    (e : W.nm (ω q) x = W.nm (ω q') x') : q = q' ∧ x = x' := by
  by_cases hq : q = q'
  · subst hq
    exact ⟨rfl, (hgd _ (h.1 q)).1 e⟩
  · exfalso
    refine h.2 q q' hq _ ((hI q (ω q)).2 x).1 ?_
    rw [e]
    exact ((hI q' (ω q')).2 x').2

open Classical in
/-- One step of one copy. -/
theorem Samp.World.step {W : Samp P C μ a I} {A : Algorithm P R V C} {gd : W.Ω → Prop}
    {S : Set R} {κ : Type} [Fintype κ] {st : κ → W.Ω → LS I P R V C} {MS : κ → Set R}
    (hgd : W.GdOK gd) (hL : ∀ q, W.Loc (st q)) (hI : ∀ q ω, LInv S (W.nm ω) (st q ω))
    (q : κ) (hq : MS q = ∅) (ho : ∀ q', q' ≠ q → MS q' = S) (T : Set R) (x : I)
    (h : W.World A gd S κ st MS) :
    W.World A gd S κ (Function.update st q (W.tstep A S T x (st q))) MS := by
  obtain ⟨cfg, hU, hP, hM⟩ := h
  have hU' := fun y s c ω h => W.pi_set_apply hL y s c ω h
  let st' := Function.update st q (W.tstep A S T x (st q))
  have hst' : ∀ q', st' q' = if q' = q then W.tstep A S T x (st q) else st q' := by
    intro q'; by_cases e : q' = q
    · subst e; simp [st']
    · simp [st', e]
  have hlen : ∀ q' y ω, ((st q' ω).view y).length ≤ ((st' q' ω).view y).length := by
    intro q' y ω
    rw [hst']
    split_ifs with e
    · subst e; exact W.tstep_len A S T x y _ ω
    · exact le_rfl
  let len : (κ → W.Ω) → ℕ := fun ω => ((st q (ω q)).view x).length
  let E : (κ → W.Ω) → Prop := fun ω => Ex A S T (W.nm (ω q)) x (st q (ω q))
  let cfg' : (κ → W.Ω) → Config P R V C := fun ω =>
    if h : len ω < a ∧ E ω then
      A.step (W.nm (ω q) x) (W.coin (ω q) x ⟨len ω, h.1⟩) (cfg ω) else cfg ω
  have eL : ∀ y s c ω, ((st y.1 (ω y.1)).view y.2).length ≤ (s : Fin a) →
      len (W.upd y s c ω) = len ω := by
    intro y s c ω h
    simp only [len, hU' y s c ω h]
  have eEx : ∀ y s c ω, ((st y.1 (ω y.1)).view y.2).length ≤ (s : Fin a) →
      (E (W.upd y s c ω) ↔ E ω) := by
    intro y s c ω h
    simp only [E, hU' y s c ω h, W.upd_nm]
  refine ⟨cfg', ?_, ?_, ?_⟩
  · intro y s c ω hs
    have h0 := (hlen y.1 y.2 (ω y.1)).trans hs
    have ec := hU y s c ω h0
    have elen := eL y s c ω h0
    have eE := eEx y s c ω h0
    by_cases hE : len ω < a ∧ E ω
    · have hE' : len (W.upd y s c ω) < a ∧ E (W.upd y s c ω) := by
        rw [elen, eE]; exact hE
      simp only [cfg']
      rw [dif_pos hE, dif_pos hE', ec, W.upd_nm]
      congr 1
      have : (⟨len (W.upd y s c ω), hE'.1⟩ : Fin a) = ⟨len ω, hE.1⟩ := Fin.ext elen
      rw [this]
      refine W.upd_coin y s c ω q x ⟨len ω, hE.1⟩ fun e => ?_
      obtain ⟨h1, h2, h3⟩ := e
      have : ((st' q (ω q)).view x).length ≤ len ω := by
        have h4 : len ω = s := congrArg Fin.val h3
        rw [h1, h2, h4]; exact hs
      rw [hst', if_pos rfl, Samp.tstep, dif_pos hE, mv_len _ hE.2] at this
      simp [len] at this
    · have hE' : ¬ (len (W.upd y s c ω) < a ∧ E (W.upd y s c ω)) := by
        rw [elen, eE]; exact hE
      simp only [cfg']
      rw [dif_neg hE, dif_neg hE', ec]
  · refine le_trans ?_ hP
    refine (W.pi κ).fair_step A cfg len E (q, x) (fun s c ω h => hU (q, x) s c ω h)
      (fun s c ω h => eL (q, x) s c ω h) (fun s c ω h => eEx (q, x) s c ω h) cfg' ?_ ?_
    · intro ω h h2
      simp only [cfg']
      rw [dif_pos ⟨h, h2⟩]
      rfl
    · intro ω h
      simp only [cfg']
      rw [dif_neg h]
  · intro ω hG
    have hI' : ∀ q' ω, LInv S (W.nm ω) (st' q' ω) := by
      intro q' ω
      rw [hst']
      split_ifs with e
      · subst e; exact (hI q' ω).tstep
      · exact hI q' ω
    have lwsub : ∀ q', (st q' (ω q')).lw ⊆ (st' q' (ω q')).lw := by
      intro q'
      rw [hst']
      split_ifs with e
      · subst e; exact W.tstep_lw A S T x _ _
      · exact fun _ h => h
    have accsub : ∀ q', (st q' (ω q')).acc ⊆ (st' q' (ω q')).acc := by
      intro q'
      rw [hst']
      split_ifs with e
      · subst e; exact W.tstep_acc A S T x _ _
      · exact fun _ h => h
    have hG0 : W.Good gd st ω := ⟨hG.1, fun q1 q2 h m hm hm' => hG.2 q1 q2 h m (lwsub _ hm) (accsub _ hm')⟩
    have M := hM ω hG0
    by_cases hE : len ω < a ∧ E ω
    swap
    · have e1 : cfg' ω = cfg ω := dif_neg hE
      have e2 : ∀ q', st' q' (ω q') = st q' (ω q') := by
        intro q'
        rw [hst']
        split_ifs with e
        · subst e; exact dif_neg hE
        · rfl
      rw [e1]
      exact ⟨fun q' y => by rw [M.view]; exact congrArg (fun l => LS.view l y) (e2 q').symm,
        fun q' r v h1 h2 => M.own q' r v h1 (by rw [← e2]; exact h2),
        fun r hr h => M.init r hr (fun q' => by rw [← e2]; exact h q'), M.reach⟩
    · have e1 : cfg' ω = A.step (W.nm (ω q) x) (W.coin (ω q) x ⟨len ω, hE.1⟩) (cfg ω) := dif_pos hE
      set c := W.coin (ω q) x ⟨len ω, hE.1⟩ with hc
      have e2 : st' q (ω q) = mv A S (W.nm (ω q)) x c (st q (ω q)) := by
        rw [hst', if_pos rfl]; exact dif_pos hE
      have e3 : ∀ q', q' ≠ q → st' q' (ω q') = st q' (ω q') := by
        intro q' h; rw [hst', if_neg h]
      have reach : A.Reach μ {p | ∃ q x, p = W.nm (ω q) x} (cfg' ω) := by
        rw [e1]
        exact .step _ _ M.reach ⟨q, x, rfl⟩ ((hgd _ (hG.1 q)).2 x _)
      have hview := M.view q x
      have hEx : Ex A S T (W.nm (ω q)) x (st q (ω q)) := hE.2
      -- a register used now was not written lightly by another copy
      have fresh : ∀ r, Sum.inl r ∈ (st' q (ω q)).acc → r ∉ S → ∀ q', q' ≠ q →
          (st q' (ω q')).lm r = none := by
        intro r hr hrS q' hq'
        by_contra hne
        exact hG.2 q' q hq' _ (lwsub q' ((hI q' (ω q')).1 r hrS hne)) hr
      change W.Match A S st' MS ω (cfg' ω)
      refine ⟨?_, ?_, ?_, reach⟩
      · intro q' y
        rw [e1]
        by_cases hy : q' = q ∧ y = x
        · obtain ⟨rfl, rfl⟩ := hy
          rw [e2]
          unfold Ex at hEx
          unfold Algorithm.step mv
          rw [hview]
          rw [e2] at fresh
          unfold mv at fresh
          split at hEx
          · rename_i r hr
            simp only [hr, Function.update_self]
            simp only [hr] at fresh
            congr 3
            cases hl : (st q' (ω q')).lm r with
            | some v => exact M.own q' r v (by simp [hq]) hl
            | none =>
              have hrS : r ∉ S := fun h => hEx h hl
              refine M.init r hrS fun q'' => ?_
              by_cases h : q'' = q'
              · subst h; exact hl
              · exact fresh r (by simp) hrS q'' h
          · rename_i r v hr
            simp only [hr, Function.update_self]
          · exact hEx.elim
        · have hne : W.nm (ω q') y ≠ W.nm (ω q) x := fun e =>
            hy (Good.names_inj hgd hI hG0 e)
          have e4 : (A.step (W.nm (ω q) x) c (cfg ω)).view (W.nm (ω q') y) =
              (cfg ω).view (W.nm (ω q') y) := by
            unfold Algorithm.step
            split <;> simp [hne]
          rw [e4, M.view]
          by_cases h : q' = q
          · subst h
            rw [e2, mv_view_ne _ (fun e => hy ⟨rfl, e⟩)]
          · rw [e3 q' h]
      · intro q' r v hr hl
        rw [e1]
        unfold Ex at hEx
        unfold Algorithm.step
        rw [hview]
        by_cases h : q' = q
        · subst h
          rw [e2] at hl
          unfold mv at hl
          split at hEx
          · rename_i r' hr'
            simp only [hr'] at hl ⊢
            exact M.own q' r v hr hl
          · rename_i r' v' hr'
            simp only [hr'] at hl ⊢
            by_cases e : r = r'
            · subst e; simpa using hl
            · rw [Function.update_of_ne e] at hl ⊢
              exact M.own q' r v hr hl
          · exact hEx.elim
        · rw [e3 q' h] at hl
          have hrS : r ∉ S := by rw [← ho q' h]; exact hr
          rw [e2] at fresh
          unfold mv at fresh
          split at hEx
          · rename_i r' hr'
            simp only [hr']
            exact M.own q' r v hr hl
          · rename_i r' v' hr'
            simp only [hr'] at fresh ⊢
            have e : r ≠ r' := by
              rintro rfl
              have := fresh r (by simp) hrS q' h
              rw [this] at hl
              cases hl
            rw [Function.update_of_ne e]
            exact M.own q' r v hr hl
          · exact hEx.elim
      · intro r hr hall
        rw [e1]
        have hq0 := hall q
        rw [e2] at hq0
        unfold mv at hq0
        unfold Ex at hEx
        unfold Algorithm.step
        rw [hview]
        have hrest : ∀ q', q' ≠ q → (st q' (ω q')).lm r = none := by
          intro q' h
          have := hall q'
          rwa [e3 q' h] at this
        split at hEx
        · rename_i r' hr'
          simp only [hr'] at hq0 ⊢
          refine M.init r hr fun q' => ?_
          by_cases h : q' = q
          · subst h; exact hq0
          · exact hrest q' h
        · rename_i r' v' hr'
          simp only [hr'] at hq0 ⊢
          have e : r ≠ r' := by
            rintro rfl
            simp at hq0
          rw [Function.update_of_ne e] at hq0 ⊢
          refine M.init r hr fun q' => ?_
          by_cases h : q' = q
          · subst h; exact hq0
          · exact hrest q' h
        · exact hEx.elim

end LeaderElection
