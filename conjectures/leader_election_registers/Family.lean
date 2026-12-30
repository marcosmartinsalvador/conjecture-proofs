import conjectures.leader_election_registers.Copy

/-! No sequence of leader elections for more and more processes keeps everybody young. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

variable {E : ℕ → Inst} {a : ℕ}

theorem Algorithm.Reach.mono {P R V C : Type} {A : Algorithm P R V C} {μ : PMF C} {S S' : Set P}
    (hS : S ⊆ S') {s : Config P R V C} (h : A.Reach μ S s) : A.Reach μ S' s := by
  induction h with
  | start => exact .start
  | step p c _ hp hc ih => exact .step p c ih (hS hp) hc

/-- A group in which everybody has an answer has a leader, so two such groups have two. -/
theorem Fine.not_all_done {I : Type} [Nonempty I] {W : Tapes E a I} {S : ∀ i, Set (E i).R}
    {gd : ∀ i, (W i).Ω → Prop} {st : States W} (h : Fine W S gd st)
    (hLE : ∀ i, IsLeaderElection (E i).A (E i).μ) {G : ∀ i, (W i).Ω → Prop}
    (hG : Pos (fun i => (W i).Pr) G) (hgd : ∀ i ω, G i ω → gd i ω)
    (hd : ∀ i ω, G i ω → ∀ x, ∃ b, (E i).A.next ((W i).nm ω x) ((st i ω).view x) = .ret b) :
    False := by
  obtain ⟨L, hL⟩ := h.bdd
  have hp := (hG.prod hG).sdiff ((h.diff.collide' L hL).or (h.diff.collide L hL))
  obtain ⟨i, ω, ⟨g1, g2⟩, hc⟩ := hp.nonempty
  simp only [not_or, not_exists, not_and] at hc
  -- each copy alone has a leader
  have one : ∀ ω, G i ω → ∃ x, (E i).A.next ((W i).nm ω x) ((st i ω).view x) = .ret true := by
    intro ω hω
    obtain ⟨cfg, -, -, hM⟩ := h.world i Unit
    have M := hM (fun _ => ω) ⟨fun _ => hgd i ω hω, fun q q' hne => absurd rfl hne⟩
    obtain ⟨x0⟩ := ‹Nonempty I›
    obtain ⟨p, ⟨-, x, rfl⟩, hp⟩ := (hLE i).atLeastOne
      {p | ∃ (_ : Unit) (x : I), p = (W i).nm ω x} ⟨(W i).nm ω x0, (), x0, rfl⟩ _ M.reach (by
      rintro p ⟨-, x, rfl⟩
      rw [M.view () x]
      exact hd i ω hω x)
    rw [M.view () x] at hp
    exact ⟨x, hp⟩
  obtain ⟨x1, h1⟩ := one ω.1 g1
  obtain ⟨x2, h2⟩ := one ω.2 g2
  obtain ⟨cfg, -, -, hM⟩ := h.world i Bool
  have M := hM (fun b => if b then ω.1 else ω.2) (by
    refine ⟨fun b => ?_, fun b b' hne m hm hm' => ?_⟩
    · cases b
      · exact hgd i _ g2
      · exact hgd i _ g1
    · cases b <;> cases b'
      · exact hne rfl
      · exact hc.2 m hm hm'
      · exact hc.1 m hm hm'
      · exact hne rfl)
  have v1 := M.view true x1
  have v2 := M.view false x2
  simp only [if_true] at v1
  simp only [Bool.false_eq_true, if_false] at v2
  have e := (hLE i).atMostOne _ (M.reach.mono (Set.subset_univ _)) ((W i).nm ω.1 x1)
    ((W i).nm ω.2 x2) (by rw [v1]; exact h1) (by rw [v2]; exact h2)
  refine hc.1 (.inr ((W i).nm ω.1 x1)) ((h.inv i ω.1).2 x1).1 ?_
  rw [e]
  exact ((h.inv i ω.2).2 x2).2

theorem Fine.mono {I : Type} {W : Tapes E a I} {S S' : ∀ i, Set (E i).R}
    {gd : ∀ i, (W i).Ω → Prop} {st : States W} (h : Fine W S gd st) (hS : ∀ i, S i ⊆ S' i) :
    Fine W S' gd st :=
  ⟨h.loc, fun i ω => ⟨fun r hr => (h.inv i ω).1 r fun h' => hr (hS i h'), (h.inv i ω).2⟩, h.gdok,
    fun i => (h.world i).mono (hS i) fun _ h => h, h.gdnull, h.diff, h.bdd⟩

/-- A stage: a group and the history of its block. -/
structure Stage (E : ℕ → Inst) (a : ℕ) where
  σ : Pre E a
  ne : Nonempty σ.I
  cv : σ.cv = σ.M.reverse
  tr : ℕ → Option Cls
  B : σ.Steps
  G : σ.Event
  hist : Hist σ σ.M.length 0 tr B G

def Stage.sl (T : Stage E a) : List ℕ := T.σ.M.map T.σ.s

theorem Thru.ne_nil {σ : Pre E a} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event} {Z : List σ.I}
    {ρs : ∀ i, σ.I → Option (E i).R} (h : Thru σ tr B G Z ρs) [Nonempty σ.I]
    (hLE : ∀ i, IsLeaderElection (E i).A (E i).μ) : Z ≠ [] := by
  rintro rfl
  have F := h.hist.facts
  exact (σ.fineU B F.bdd F.ok.diff).not_all_done hLE F.ok.pos
    (fun i ω hG => σ.sub i ω (F.ok.sub i ω hG)) fun i ω hG x => h.fin x (by simp) i ω hG

/-- What is needed of two stages in a row. -/
structure Follows (T T' : Stage E a) : Prop where
  pre : T.sl <+: T'.sl
  grow : T.sl.length < T'.sl.length
  par : ∀ j, T.sl.length ≤ j → j < T'.sl.length →
    ∃ p < T.sl.length, Stuck a T.tr p ∧ T.sl.getD p 0 + 1 ≤ T'.sl.getD j 0
  flip : ∃ q₀, (∀ q < q₀, T'.tr q = T.tr q ∧ T.tr q ≠ some .stop) ∧
    (T.tr q₀ = some .out ∨ T.tr q₀ = some .stop) ∧ T'.tr q₀ = some .inn

theorem Stage.follow (T : Stage E a) (hLE : ∀ i, IsLeaderElection (E i).A (E i).μ)
    (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2) : ∃ T' : Stage E a, Follows T T' := by
  obtain ⟨σ, ne, cv, tr, B, G, hist⟩ := T
  obtain ⟨Z, ρs, h⟩ := hist.thru
  have hZ := h.ne_nil hLE
  obtain ⟨tr', B', G', H', hfl⟩ := h.advance cv hV hZ
  refine ⟨⟨h.next cv, ⟨Sum.inl (Classical.choice ne)⟩, rfl, tr', B', G', H'⟩, ?_⟩
  have e : List.map (h.next cv).s (h.next cv).M = σ.M.map σ.s ++ Z.map fun x => σ.s x + 1 := by
    change List.map (Sum.elim σ.s fun x => σ.s x + 1)
      (σ.M.map Sum.inl ++ Z.map Sum.inr : List (σ.I ⊕ σ.I)) = _
    simp [List.map_append, Function.comp_def]
  refine ⟨?_, ?_, ?_, hfl⟩
  · unfold Stage.sl
    exact ⟨_, e.symm⟩
  · unfold Stage.sl
    dsimp only
    rw [e, List.length_append]
    have : 0 < (Z.map fun x => σ.s x + 1).length := by
      rw [List.length_map]; exact List.length_pos_of_ne_nil hZ
    omega
  · unfold Stage.sl
    dsimp only
    rw [e]
    intro j hj hj'
    rw [List.getD_append_right _ _ _ _ hj]
    rw [List.length_append, List.length_map (as := Z)] at hj'
    have hjZ : j - (σ.M.map σ.s).length < Z.length := by omega
    obtain ⟨p, hp, hs⟩ := (h.stuck (Z[j - (σ.M.map σ.s).length])).1 (List.getElem_mem hjZ)
    have hpl : p < σ.M.length := by
      by_contra hc
      rw [List.getElem?_eq_none (not_lt.1 hc)] at hp
      cases hp
    rw [List.getElem?_eq_getElem hpl, Option.some.injEq] at hp
    refine ⟨p, by simpa using hpl, hs, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hpl), List.getD_eq_getElem _ _ (by simpa using hjZ),
      List.getElem_map, List.getElem_map, hp]

theorem Stage.false (T : Stage E a) (hLE : ∀ i, IsLeaderElection (E i).A (E i).μ)
    (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2) : False := by
  choose f hf using fun T : Stage E a => T.follow hLE hV
  let Q : ℕ → Stage E a := fun k => f^[k] T
  have hQ : ∀ k, Follows (Q k) (Q (k + 1)) := by
    intro k
    simp only [Q, Function.iterate_succ_apply']
    exact hf _
  refine no_endless_stages a (fun k => (Q k).sl) (fun k => (Q k).tr) ?_ (fun k => (hQ k).pre)
    (fun k => (hQ k).grow) (fun k => (hQ k).par) (fun k => (hQ k).flip)
  intro k n hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
  obtain ⟨i, ω, hG⟩ := (Q k).σ.pos.nonempty
  have := (Q k).σ.len i ω hG x hx
  omega

/-- The first run: one member, nothing covered. -/
theorem no_family (W : Tapes E a Unit) (ha : 0 < a)
    (hnm : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), ∀ p, (W i).Pr {ω | (W i).nm ω () = p} < ε)
    (hcoin : ∀ i, (W i).Pr {ω | ¬ ∀ s, (W i).coin ω () s ∈ (E i).μ.support} = 0)
    (hLE : ∀ i, IsLeaderElection (E i).A (E i).μ)
    (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2) : False := by
  classical
  let gd : ∀ i, (W i).Ω → Prop := fun i ω => ∀ s, (W i).coin ω () s ∈ (E i).μ.support
  let st : States W := fun i ω => ⟨fun _ => [], fun _ => none, [.inr ((W i).nm ω ())],
    [.inr ((W i).nm ω ())]⟩
  have hn : Null (fun i => (W i).Pr) fun i ω => ¬ gd i ω := by
    intro ε h0
    exact Eventually.of_forall fun i => by rw [hcoin i]; exact h0
  have fine : Fine W (fun _ => ∅) gd st :=
    { loc := by
        intro i x s c ω _
        simp only [st, (W i).nm_set]
      inv := fun i ω => ⟨fun r _ h => absurd rfl h, fun x => ⟨by simp [st], by simp [st]⟩⟩
      gdok := fun i ω hg => ⟨fun _ _ _ => rfl, fun _ s => hg s⟩
      world := by
        intro i κ _
        refine ⟨fun _ => (E i).A.start, fun _ _ _ _ _ => rfl, ?_, fun ω _ => ?_⟩
        · simp
        · exact ⟨fun _ _ => rfl, fun _ _ _ _ h => (by cases h), fun _ _ _ => rfl, .start⟩
      gdnull := hn
      diff := by
        intro ε h0
        filter_upwards [hnm ε h0] with i hi m
        rcases m with r | p
        · simpa [st] using h0
        · refine lt_of_le_of_lt (measure_mono fun ω hω => ?_) (hi p)
          have : p = (W i).nm ω () := by simpa [st] using hω
          exact this.symm
      bdd := ⟨1, fun i ω => le_rfl⟩ }
  have pos : Pos (fun i => (W i).Pr) gd := by
    have : Pos (fun i => (W i).Pr) fun i ω => True :=
      ⟨1, one_pos, Eventually.of_forall fun i => by simp⟩
    refine (this.sdiff hn).mono fun i ω h => not_not.1 h.2
  let σ : Pre E a :=
    { I := Unit, W := W, S := fun _ => ∅, gd := gd, st := st, M := [()], cv := [],
      ρ := fun _ _ => none, s := fun _ => 0, G0 := gd, fine := fine, nodup := by simp,
      cvnd := by simp, cvsub := by simp, hS := by simp, sub := fun _ _ h => h, pos := pos,
      cov := by simp, done := by simp, len := by simpa [st] using fun _ _ _ => ha }
  obtain ⟨G, hG⟩ := σ.start_ok hV
  obtain ⟨tr, B, G, H, -⟩ := Hist.complete hV _ _ _ _ _ _ (Hist.start hG)
    (Nat.le_add_left ((a + 1) * σ.M.length) _)
  obtain ⟨Z, ρs, h⟩ := H.thru
  haveI : Nonempty σ.I := ⟨()⟩
  have hZ := h.ne_nil hLE
  have F := H.facts
  have fU := σ.fineU B F.bdd F.ok.diff
  let σ1 : Pre E a :=
    { I := Unit, W := W, S := fun i => {r | ∃ x ∈ Z.reverse, ρs i x = some r}, gd := gd,
      st := σ.U B, M := Z, cv := Z.reverse, ρ := ρs, s := fun _ => 0, G0 := G,
      fine := fU.mono fun _ => Set.empty_subset _, nodup := h.nd, cvnd := List.nodup_reverse.2 h.nd,
      cvsub := fun x hx => List.mem_reverse.1 hx, hS := fun _ => rfl, sub := F.ok.sub,
      pos := F.ok.pos
      cov := by
        intro i ω hG x hx
        obtain ⟨r, v, h1, h2, -⟩ := h.stop x (List.mem_reverse.1 hx) i ω hG
        exact ⟨r, v, h1, h2⟩
      done := fun i ω hG x hx => h.fin x hx i ω hG
      len := fun i ω hG x hx => ⟨Nat.zero_le _, F.ok.lt i ω hG x (h.sub x hx)⟩ }
  obtain ⟨G1, hG1⟩ := σ1.start_ok hV
  obtain ⟨tr1, B1, G1, H1, -⟩ := Hist.complete hV _ _ _ _ _ _ (Hist.start hG1)
    (Nat.le_add_left ((a + 1) * σ1.M.length) _)
  exact Stage.false ⟨σ1, ⟨()⟩, rfl, tr1, B1, G1, H1⟩ hLE hV

end LeaderElection
