import conjectures.leader_election_registers.Next
import conjectures.leader_election_registers.Rel

/-! The history at the next stage agrees with the old one up to the first place where an uncovered
register has become a covered one. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

variable {E : ℕ → Inst} {a : ℕ}

/-- Every group has a first event for its block. -/
theorem Pre.start_ok (σ : Pre E a) (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2) :
    ∃ G, OK σ (fun _ => []) G := by
  have hd : Diff (fun i => (σ.W i).Pr) fun i ω => (σ.U (fun _ => []) i ω).lw := by
    refine σ.fine.diff.or σ.fine.diff fun i ω m hm => Or.inl ?_
    rw [σ.U_nil] at hm
    exact (σ.W i).trun_covering_lw _ (fun ω => (σ.st i ω).forget (σ.S i)) hm
  have hF := σ.fineU (fun _ => []) ⟨0, fun _ => le_rfl⟩ hd
  have hN : Null (fun i => (σ.W i).Pr) fun i ω => ∃ y ∈ σ.M,
      a ≤ ((σ.U (fun _ => []) i ω).view y).length :=
    Null.exists_mem _ fun y _ => hF.not_old hV y
  refine ⟨_, fun i ω hG => hG.1, σ.pos.sdiff hN, fun i ω hG y hy => ?_, hd⟩
  by_contra hc
  exact hG.2 ⟨y, hy, not_lt.1 hc⟩

/-- The two histories part at place `q₀`, where a step of class `out` or `stop` becomes `inn`. -/
def Parted (σ' : Pre E a) (tr1 : ℕ → Option Cls) (q : ℕ) : Prop :=
  ∃ q₀ < q, ∃ j' p' tr' B' G', Hist σ' j' p' tr' B' G' ∧ q₀ < (a + 1) * j' + p' ∧
    (∀ q < q₀, tr' q = tr1 q ∧ tr1 q ≠ some .stop) ∧
    (tr1 q₀ = some .out ∨ tr1 q₀ = some .stop) ∧ tr' q₀ = some .inn

theorem Parted.mono {σ' : Pre E a} {tr1 tr2 : ℕ → Option Cls} {q q' : ℕ} (h : Parted σ' tr1 q)
    (hq : q ≤ q') (ht : ∀ r < q, tr2 r = tr1 r) : Parted σ' tr2 q' := by
  obtain ⟨q₀, h1, j', p', tr', B', G', h2, h3, h4, h5, h6⟩ := h
  exact ⟨q₀, by omega, j', p', tr', B', G', h2, h3,
    fun r hr => by rw [ht r (by omega)]; exact h4 r hr, by rw [ht q₀ h1]; exact h5, h6⟩

variable {σ : Pre E a} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event} {Z : List σ.I}
  {ρs : ∀ i, σ.I → Option (E i).R}

theorem Thru.S_sub (h : Thru σ tr B G Z ρs) (hcv : σ.cv = σ.M.reverse) (i : ℕ) : σ.S i ⊆ (h.next hcv).S i := by
  intro r hr
  rw [σ.hS] at hr
  obtain ⟨x, hx, e⟩ := hr
  exact ⟨Sum.inl x, List.mem_append_left _ (List.mem_map_of_mem (σ.cvsub x hx)), e⟩

theorem Thru.start_rel (h : Thru σ tr B G Z ρs) (hcv : σ.cv = σ.M.reverse) (i : ℕ) (ω : (σ.W i).Ω × (σ.W i).Ω)
    (hG : σ.G0 i ω.1) : Rel (σ.S i) ((h.next hcv).S i) (σ.U B i ω.2) (σ.U (fun _ => []) i ω.1)
      ((h.next hcv).U (fun _ => []) i ω) := by
  rw [σ.U_nil, hcv]
  let st' : (σ.W i).Ω × (σ.W i).Ω → LS (σ.I ⊕ σ.I) (E i).P (E i).R (E i).V (E i).C :=
    fun ω => ((σ.st i ω.1).merge (σ.U B i ω.2)).forget ((h.next hcv).S i)
  have e : covering (R := (E i).R) (σ.M.map Sum.inl ++ Z.map Sum.inr : List (σ.I ⊕ σ.I)).reverse =
      covering (Z.map Sum.inr).reverse ++ covering (σ.M.reverse.map Sum.inl) := by
    rw [List.reverse_append, covering, List.map_append, List.map_reverse (f := Sum.inl)]
    rfl
  let st1 := ((σ.W i).pair (σ.W i)).trun (E i).A ((h.next hcv).S i) (covering (Z.map Sum.inr).reverse) st'
  have e2 : (h.next hcv).U (fun _ => []) i = ((σ.W i).pair (σ.W i)).trun (E i).A ((h.next hcv).S i)
      (covering (σ.M.reverse.map Sum.inl)) st1 := by
    refine ((h.next hcv).U_nil i).trans ?_
    refine Eq.trans ?_ (Samp.trun_append ((σ.W i).pair (σ.W i)) (E i).A ((h.next hcv).S i) _ _ st')
    exact congrArg (fun B => ((σ.W i).pair (σ.W i)).trun (E i).A ((h.next hcv).S i) B st') e
  rw [e2]
  have h0 : Rel ∅ ((h.next hcv).S i) (σ.U B i ω.2) ((σ.st i ω.1).forget (σ.S i)) (st1 ω) := by
    refine ⟨fun x => ?_, fun r hr => absurd hr (Set.notMem_empty r), fun r hr => ?_⟩
    · refine (Samp.trun_covering_view _ _ _ ?_).trans rfl
      simp
    · refine (Samp.trun_covering_lm _ hr _ _).trans ?_
      have hr' : r ∉ σ.S i := fun h' => hr (h.S_sub hcv i h')
      simp [st', LS.forget, LS.merge, hr, hr']
  have h1 := Rel.cover (σ.W i) (A := (E i).A) (S := σ.S i) (ρ := σ.ρ i) (h.S_sub hcv i) σ.M.reverse ∅
    (fun ω => (σ.st i ω).forget (σ.S i)) st1 h0 (List.nodup_reverse.2 σ.nodup)
    (fun x hx => by
      rw [← hcv] at hx
      obtain ⟨r, v, h1, h2⟩ := σ.cov i ω.1 hG x hx
      exact ⟨r, v, h1, by rw [σ.hS]; exact ⟨x, hx, h1⟩, h2⟩)
    (fun x hx => (σ.len i ω.1 hG x (List.mem_reverse.1 hx)).2)
  refine h1.mono fun r hr => Or.inr ?_
  rw [σ.hS] at hr
  obtain ⟨x, hx, e⟩ := hr
  exact ⟨x, hcv ▸ hx, e⟩

theorem Pre.act_reg_acc (σ : Pre E a) {B : σ.Steps} {x : σ.I} {T : ∀ i, Set (E i).R} {i : ℕ}
    {ω : (σ.W i).Ω} (hl : ((σ.U B i ω).view x).length < a)
    (hE : Ex (E i).A (σ.S i) (T i) ((σ.W i).nm ω) x (σ.U B i ω)) {r : (E i).R}
    (hr : (σ.act B x i ω).reg = some r) :
    .inl r ∈ (σ.U (fun i => B i ++ [(x, T i)]) i ω).acc ∧
      (∀ v, σ.act B x i ω = .write r v → r ∉ σ.S i →
        .inl r ∈ (σ.U (fun i => B i ++ [(x, T i)]) i ω).lw) := by
  classical
  rw [σ.U_snoc, (σ.W i).tstep_pos hl hE]
  unfold mv
  unfold Pre.act at hr ⊢
  cases e : (E i).A.next ((σ.W i).nm ω x) ((σ.U B i ω).view x) with
  | ret b => rw [e] at hr; cases hr
  | read r' => rw [e] at hr; cases hr; exact ⟨by simp, fun v hv => by cases hv⟩
  | write r' v =>
    rw [e] at hr; cases hr
    refine ⟨by simp, fun v' hv hS => ?_⟩
    simp [hS]

theorem Thru.copy (h : Thru σ tr B G Z ρs) (hcv : σ.cv = σ.M.reverse)
    (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2) {j p : ℕ} {tr1 : ℕ → Option Cls}
    {B1 : σ.Steps} {G1 : σ.Event} (H : Hist σ j p tr1 B1 G1) :
    (∀ i ω, G i ω → G1 i ω) → (∀ i ω, (σ.U B1 i ω).acc ⊆ (σ.U B i ω).acc) →
    (∀ j' < j, ∀ x : σ.I, σ.M[j']? = some x → ∀ i ω, (σ.U B1 i ω).view x = (σ.U B i ω).view x) →
    Parted (h.next hcv) tr1 ((a + 1) * j + p) ∨
    ((∀ q, tr1 q ≠ some .stop) ∧ ∃ B' G', Hist (h.next hcv) j p tr1 B' G' ∧
      ∀ i (ω : (σ.W i).Ω × (σ.W i).Ω), G' i ω →
        Rel (σ.S i) ((h.next hcv).S i) (σ.U B i ω.2) (σ.U B1 i ω.1) ((h.next hcv).U B' i ω)) := by
  have g0 : ∀ i (ω : (σ.W i).Ω × (σ.W i).Ω), (h.next hcv).G0 i ω →
      G i ω.1 ∧ G i ω.2 ∧ NC (σ.U B i ω.2) (σ.U B i ω.1) := fun i ω hG => ⟨hG.1.1, hG.1.2, hG.2.2⟩
  have FF := h.hist.facts
  have hM : ∀ (j : ℕ) (x : σ.I), σ.M[j]? = some x → (h.next hcv).M[j]? = some (Sum.inl x) := by
    intro j x hx
    have hj : j < σ.M.length := by
      by_contra hc
      rw [List.getElem?_eq_none (not_lt.1 hc)] at hx
      cases hx
    change (σ.M.map Sum.inl ++ Z.map Sum.inr : List (σ.I ⊕ σ.I))[j]? = _
    rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, hx]
    rfl
  -- the two groups do the same next
  have same : ∀ {B1 : σ.Steps} {B' : (h.next hcv).Steps} {i} {ω : (σ.W i).Ω × (σ.W i).Ω},
      Rel (σ.S i) ((h.next hcv).S i) (σ.U B i ω.2) (σ.U B1 i ω.1) ((h.next hcv).U B' i ω) → ∀ x : σ.I,
      (h.next hcv).act B' (Sum.inl x) i ω = σ.act B1 x i ω.1 := by
    intro B1 B' i ω hR x
    unfold Pre.act
    rw [hR.view]
    rfl
  induction H with
  | @start G1 hok =>
    intro _ _ _
    right
    obtain ⟨G', hG'⟩ := (h.next hcv).start_ok hV
    exact ⟨fun _ => by simp, _, G', Hist.start hG', fun i ω hG =>
      h.start_rel hcv i ω (FF.ok.sub i _ (g0 i ω (hG'.sub i ω hG)).1)⟩
  | @step j p tr1 B1 G1 x c T G1' H hx hs ih =>
    intro s1 s2 s3
    have F1 := H.facts
    have hxM := List.mem_of_getElem? hx
    rcases ih (fun i ω hG => hs.sub i ω (s1 i ω hG))
      (fun i ω => List.Subset.trans (by rw [σ.U_snoc]; exact (σ.W i).tstep_acc _ _ _ _ _ _) (s2 i ω))
      (fun j' hj' x' hx' i ω => by
        rw [← s3 j' hj' x' hx' i ω, σ.U_snoc, (σ.W i).tstep_view_ne (nodup_ne σ.nodup hj' hx hx')])
      with hP | ⟨hns, B', G', H', hR⟩
    · left
      exact hP.mono (by omega) fun r hr => Function.update_of_ne (by omega) _ _
    have F' := H'.facts
    rcases H'.ext_one hV (Sum.inl x) with ⟨c', T', G'', h'⟩ | ⟨ρ', G'', h'⟩ | ⟨G'', h'⟩
    · -- a step at the new stage
      have both : ∀ i (ω : (σ.W i).Ω × (σ.W i).Ω), G'' i ω → ∃ r,
          (σ.act B1 x i ω.1).reg = some r ∧ ((c = .inn ∧ r ∈ σ.S i) ∨ (c = .out ∧ r ∉ σ.S i)) ∧
          ((c' = .inn ∧ r ∈ (h.next hcv).S i) ∨ (c' = .out ∧ r ∉ (h.next hcv).S i)) := by
        intro i ω hG
        have hG1 := h'.sub i ω hG
        obtain ⟨r', e', k'⟩ := h'.cls i ω hG
        rw [same (hR i ω hG1)] at e'
        obtain ⟨r, e, k⟩ := hs.cls i ω.1 (s1 i _ (g0 i ω (F'.ok.sub i ω hG1)).1)
        rw [e] at e'
        obtain rfl := Option.some.inj e'
        exact ⟨_, e, k, k'⟩
      obtain ⟨i0, ω0, hG0⟩ := h'.ok.pos.nonempty
      obtain ⟨r0, -, k0, k0'⟩ := both i0 ω0 hG0
      have hcc : c' = c ∨ (c = .out ∧ c' = .inn) := by
        rcases k0 with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> rcases k0' with ⟨rfl, k'⟩ | ⟨rfl, k'⟩
        · exact Or.inl rfl
        · exact absurd (h.S_sub hcv _ k) k'
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl rfl
      have hcs : c ≠ .stop := by
        rintro rfl
        rcases k0 with ⟨k, -⟩ | ⟨k, -⟩ <;> cases k
      rcases hcc with rfl | ⟨rfl, rfl⟩
      · right
        refine ⟨fun q => ?_, _, G'', Hist.step H' (hM j x hx) h', fun i ω hG => ?_⟩
        · by_cases e : q = (a + 1) * j + p
          · subst e; simpa using hcs
          · rw [Function.update_of_ne e]; exact hns q
        · have hG1 := h'.sub i ω hG
          have hR1 := hR i ω hG1
          obtain ⟨g1, g2, gn⟩ := g0 i ω (F'.ok.sub i ω hG1)
          have gs := s1 i _ g1
          have hl := F1.ok.lt i ω.1 (hs.sub i _ gs) x hxM
          obtain ⟨r, e, k, k'⟩ := both i ω hG
          have hacc := (σ.act_reg_acc hl (hs.ex i ω.1 gs) e).1
          have h2 : r ∉ (h.next hcv).S i → (σ.U B i ω.2).lm r = none := by
            intro hr
            by_contra hc
            have hr' : r ∉ σ.S i := fun h' => hr (h.S_sub hcv i h')
            exact gn (.inl r) (((σ.fineU B FF.bdd FF.ok.diff).inv i ω.2).1 r hr' hc) (s2 i _ hacc)
          have hR2 := hR1.tstep (σ.W i) (A := (E i).A) (T := T i) (T' := T' i) hl (hs.ex i ω.1 gs)
            (h'.ex i ω hG) (fun r' hr' => by
              have e' : (σ.act B1 x i ω.1).reg = some r' := by unfold Pre.act; rw [hr']; rfl
              rw [e] at e'
              cases e'
              rcases k with ⟨hc, k⟩ | ⟨hc, k⟩
              · exact Or.inl k
              · rcases k' with ⟨hc', k'⟩ | ⟨-, k'⟩
                · rw [hc] at hc'; cases hc'
                · exact Or.inr ⟨k', h2 k'⟩)
          rw [σ.U_snoc]
          have e5 := congrFun ((h.next hcv).U_snoc B' (Sum.inl x) T' i) ω
          refine Eq.mpr (congrArg (Rel _ _ _ _) e5) ?_
          exact hR2.mono fun r hr => Or.inl hr
      · left
        refine ⟨(a + 1) * j + p, by omega, j, p + 1, _, _, G'', Hist.step H' (hM j x hx) h',
          by omega, fun q hq => ?_, Or.inl (by simp), by simp⟩
        rw [Function.update_of_ne hq.ne, Function.update_of_ne hq.ne]
        exact ⟨rfl, hns q⟩
    · -- a light write cannot become heavy
      exfalso
      have nl : Null (fun i => ((σ.W i).pair (σ.W i)).Pr) fun i ω => (match ρ' i with
          | some r => (.inl r : (E i).R ⊕ (E i).P) ∈
              (σ.U (fun i => B1 i ++ [(x, T i)]) i ω.1).lw
          | none => False) := by
        intro ε h0
        filter_upwards [hs.ok.diff.fst ε h0] with i hi
        cases ρ' i with
        | none => simpa using h0
        | some r => exact hi _
      refine null_iff.1 nl (h'.pos.mono fun i ω hG => ?_)
      have hG1 := h'.sub i ω hG
      obtain ⟨g1, -, -⟩ := g0 i ω (F'.ok.sub i ω hG1)
      have gs := s1 i _ g1
      obtain ⟨r, v, e1, e2, e3⟩ := h'.hw i ω hG
      rw [same (hR i ω hG1)] at e2
      rw [e1]
      have hl := F1.ok.lt i _ (hs.sub i _ gs) x hxM
      exact (σ.act_reg_acc hl (hs.ex i _ gs) (r := r) (by rw [e2]; rfl)).2 v e2
        fun h' => e3 (h.S_sub hcv i h')
    · exfalso
      obtain ⟨i, ω, hG⟩ := h'.pos.nonempty
      have hG1 := h'.sub i ω hG
      obtain ⟨b, e⟩ := h'.hr i ω hG
      rw [same (hR i ω hG1)] at e
      obtain ⟨r, e', -⟩ := hs.cls i _ (s1 i _ (g0 i ω (F'.ok.sub i ω hG1)).1)
      rw [e] at e'
      cases e'
  | @stop j p tr1 B1 G1 x ρ G1' H hx hs ih =>
    intro s1 s2 s3
    have cd : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
    have F1 := H.facts
    have hp := F1.p_le
    rcases ih (fun i ω hG => hs.sub i ω (s1 i ω hG)) s2 (fun j' hj' => s3 j' (by omega))
      with hP | ⟨hns, B', G', H', hR⟩
    · left
      exact hP.mono (by omega) fun r hr => Function.update_of_ne (by omega) _ _
    have F' := H'.facts
    have key : ∀ i (ω : (σ.W i).Ω × (σ.W i).Ω), G' i ω → ∃ r v, σ.act B1 x i ω.1 = .write r v ∧
        r ∈ (h.next hcv).S i := by
      intro i ω hG
      have g1 := (g0 i ω (F'.ok.sub i ω hG)).1
      obtain ⟨r, v, e1, e2, e3⟩ := hs.hw i ω.1 (s1 i _ g1)
      refine ⟨r, v, e2, ?_⟩
      have e4 : σ.act B x i ω.1 = .write r v := by
        rw [← e2]; unfold Pre.act; rw [s3 j (Nat.lt_succ_self j) x hx]
      have hxZ : x ∈ Z := by
        by_contra hc
        obtain ⟨b, e5⟩ := h.fin x hc i ω.1 g1
        rw [e4] at e5
        cases e5
      obtain ⟨r', v', e5, e6, -⟩ := h.stop x hxZ i ω.1 g1
      rw [e4] at e6
      cases e6
      exact ⟨Sum.inr x, List.mem_append_right _ (List.mem_map_of_mem hxZ), e5⟩
    left
    rcases H'.ext_one hV (Sum.inl x) with ⟨c', T', G'', h'⟩ | ⟨ρ', G'', h'⟩ | ⟨G'', h'⟩
    · obtain ⟨i, ω, hG⟩ := h'.ok.pos.nonempty
      have hG1 := h'.sub i ω hG
      obtain ⟨r, v, e1, e2⟩ := key i ω hG1
      obtain ⟨r', e', k'⟩ := h'.cls i ω hG
      rw [same (hR i ω hG1), e1] at e'
      cases e'
      rcases k' with ⟨rfl, -⟩ | ⟨-, k'⟩
      · refine ⟨(a + 1) * j + p, by omega, j, p + 1, _, _, G'', Hist.step H' (hM j x hx) h',
          by omega, fun q hq => ?_, Or.inr (by simp), by simp⟩
        rw [Function.update_of_ne hq.ne, Function.update_of_ne hq.ne]
        exact ⟨rfl, hns q⟩
      · exact absurd e2 k'
    · exfalso
      obtain ⟨i, ω, hG⟩ := h'.pos.nonempty
      have hG1 := h'.sub i ω hG
      obtain ⟨r, v, e1, e2⟩ := key i ω hG1
      obtain ⟨r', v', -, e4, e5⟩ := h'.hw i ω hG
      rw [same (hR i ω hG1), e1] at e4
      cases e4
      exact e5 e2
    · exfalso
      obtain ⟨i, ω, hG⟩ := h'.pos.nonempty
      have hG1 := h'.sub i ω hG
      obtain ⟨r, v, e1, e2⟩ := key i ω hG1
      obtain ⟨b, e4⟩ := h'.hr i ω hG
      rw [same (hR i ω hG1), e1] at e4
      cases e4
  | @fin j p tr1 B1 G1 x G1' H hx hs ih =>
    intro s1 s2 s3
    have cd : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
    have F1 := H.facts
    have hp := F1.p_le
    rcases ih (fun i ω hG => hs.sub i ω (s1 i ω hG)) s2 (fun j' hj' => s3 j' (by omega))
      with hP | ⟨hns, B', G', H', hR⟩
    · left
      exact hP.mono (by omega) fun r hr => Function.update_of_ne (by omega) _ _
    have F' := H'.facts
    have key : ∀ i (ω : (σ.W i).Ω × (σ.W i).Ω), G' i ω → ∃ b, (h.next hcv).act B' (Sum.inl x) i ω = .ret b := by
      intro i ω hG
      rw [same (hR i ω hG)]
      exact hs.hr i ω.1 (s1 i _ (g0 i ω (F'.ok.sub i ω hG)).1)
    right
    refine ⟨fun q => ?_, B', G', Hist.fin H' (hM j x hx) ⟨fun _ _ h => h, F'.ok.pos, key⟩, hR⟩
    by_cases e : q = (a + 1) * j + p
    · subst e; simp
    · rw [Function.update_of_ne e]; exact hns q

/-- From one stage to the next. -/
theorem Thru.advance (h : Thru σ tr B G Z ρs) (hcv : σ.cv = σ.M.reverse)
    (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2) (hZ : Z ≠ []) :
    ∃ tr' B' G', Hist (h.next hcv) (h.next hcv).M.length 0 tr' B' G' ∧
      ∃ q₀, (∀ q < q₀, tr' q = tr q ∧ tr q ≠ some .stop) ∧
        (tr q₀ = some .out ∨ tr q₀ = some .stop) ∧ tr' q₀ = some .inn := by
  rcases h.copy hcv hV h.hist (fun _ _ h => h) (fun _ _ => List.Subset.refl _) (fun _ _ _ _ _ _ => rfl)
    with ⟨q₀, -, j', p', tr', B', G', H', h1, h2, h3, h4⟩ | ⟨hns, -⟩
  · obtain ⟨tr'', B'', G'', H'', e⟩ := Hist.complete hV _ _ _ _ _ _ H'
      (Nat.le_add_left ((a + 1) * (h.next hcv).M.length) _)
    exact ⟨tr'', B'', G'', H'', q₀, fun q hq => by rw [e q (by omega)]; exact h2 q hq, h3,
      by rw [e q₀ h1]; exact h4⟩
  · exfalso
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Z hZ
    obtain ⟨j, -, p, -, e⟩ := (h.stuck x).1 hx
    exact hns _ e

end LeaderElection
