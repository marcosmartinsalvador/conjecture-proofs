import conjectures.leader_election_registers.Ext

/-! From one stage to the next: an unused copy next to a used one. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

variable {E : ℕ → Inst} {a : ℕ}

section
variable {Ω : ℕ → Type} [∀ i, Countable (Ω i)] [∀ i, MeasurableSpace (Ω i)]
  [∀ i, DiscreteMeasurableSpace (Ω i)] {Pr : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Pr i)]

theorem Diff.fst {X : ℕ → Type} {l : ∀ i, Ω i → List (X i)} (h : Diff Pr l) :
    Diff (fun i => (Pr i).prod (Pr i)) fun i (ω : Ω i × Ω i) => l i ω.1 := by
  intro ε h0
  filter_upwards [h ε h0] with i a m
  have : {ω : Ω i × Ω i | m ∈ l i ω.1} = {ω | m ∈ l i ω} ×ˢ Set.univ := by ext; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]
  exact a m

theorem Diff.snd {X : ℕ → Type} {l : ∀ i, Ω i → List (X i)} (h : Diff Pr l) :
    Diff (fun i => (Pr i).prod (Pr i)) fun i (ω : Ω i × Ω i) => l i ω.2 := by
  intro ε h0
  filter_upwards [h ε h0] with i a m
  have : {ω : Ω i × Ω i | m ∈ l i ω.2} = Set.univ ×ˢ {ω | m ∈ l i ω} := by ext; simp
  rw [this, Measure.prod_prod, measure_univ, one_mul]
  exact a m
end

/-- A block that is over. `Z` are the members that stopped in front of an uncovered write. -/
structure Thru (σ : Pre E a) (tr : ℕ → Option Cls) (B : σ.Steps) (G : σ.Event) (Z : List σ.I)
    (ρs : ∀ i, σ.I → Option (E i).R) : Prop where
  hist : Hist σ σ.M.length 0 tr B G
  sub : ∀ x ∈ Z, x ∈ σ.M
  nd : Z.Nodup
  stop : ∀ x ∈ Z, ∀ i ω, G i ω → ∃ r v, ρs i x = some r ∧ σ.act B x i ω = .write r v ∧ r ∉ σ.S i
  fin : ∀ x ∉ Z, ∀ i ω, G i ω → ∃ b, σ.act B x i ω = .ret b
  stuck : ∀ x, x ∈ Z ↔ ∃ j, σ.M[j]? = some x ∧ Stuck a tr j

theorem Hist.thru {σ : Pre E a} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event}
    (h : Hist σ σ.M.length 0 tr B G) : ∃ Z ρs, Thru σ tr B G Z ρs := by
  classical
  have F := h.facts
  let Q : σ.I → Prop := fun x => ∃ j, σ.M[j]? = some x ∧ Stuck a tr j
  have key : ∀ x, ∃ ρ : ∀ i, Option (E i).R, Q x → ∀ i ω, G i ω → ∃ r v, ρ i = some r ∧
      σ.act B x i ω = .write r v ∧ r ∉ σ.S i := by
    intro x
    by_cases hx : Q x
    · obtain ⟨j, hj, hs⟩ := hx
      have hjl : j < σ.M.length := by
        by_contra hc
        rw [List.getElem?_eq_none (not_lt.1 hc)] at hj
        cases hj
      rcases F.past j hjl x hj with ⟨-, ρ, h⟩ | ⟨h, -⟩
      · exact ⟨ρ, fun _ => h⟩
      · exact absurd hs h
    · exact ⟨fun _ => none, fun h => absurd h hx⟩
  choose ρ hρ using key
  refine ⟨σ.M.filter Q, fun i x => ρ x i, h, fun x hx => (List.mem_filter.1 hx).1,
    σ.nodup.filter _, fun x hx => hρ x (by simpa using (List.mem_filter.1 hx).2), ?_, ?_⟩
  · intro x hx i ω hG
    by_cases hM : x ∈ σ.M
    · have hQ : ¬ Q x := fun h => hx (List.mem_filter.2 ⟨hM, by simpa using h⟩)
      obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hM
      have hj' : σ.M[j]? = some x := by rw [List.getElem?_eq_getElem hjl, hj]
      rcases F.past j hjl x hj' with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd ⟨j, hj', h⟩ hQ
      · exact h i ω hG
    · unfold Pre.act
      rw [F.same i ω hG x hM]
      exact σ.done i ω (F.ok.sub i ω hG) x hM
  · intro x
    rw [List.mem_filter]
    constructor
    · rintro ⟨-, h⟩; simpa using h
    · rintro h
      obtain ⟨j, hj, hs⟩ := h
      exact ⟨List.mem_of_getElem? hj, by simpa using (⟨j, hj, hs⟩ : Q x)⟩

/-- The next group: an unused copy, and the members of a used copy that are about to write. -/
noncomputable def Thru.next {σ : Pre E a} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event}
    {Z : List σ.I} {ρs : ∀ i, σ.I → Option (E i).R} (h : Thru σ tr B G Z ρs) (hcv : σ.cv = σ.M.reverse) : Pre E a :=
  have F := h.hist.facts
  have hS : ∀ i, σ.S i ⊆ {r | ∃ x ∈ (σ.M.map Sum.inl ++ Z.map Sum.inr : List (σ.I ⊕ σ.I)),
      Sum.elim (σ.ρ i) (ρs i) x = some r} := by
    intro i r hr
    rw [σ.hS] at hr
    obtain ⟨x, hx, e⟩ := hr
    have hx := σ.cvsub x hx
    exact ⟨Sum.inl x, by simp [hx], e⟩
  have fU := σ.fineU B F.bdd F.ok.diff
  have hnd : (σ.M.map Sum.inl ++ Z.map Sum.inr : List (σ.I ⊕ σ.I)).Nodup := by
    rw [List.nodup_append]
    refine ⟨σ.nodup.map Sum.inl_injective, h.nd.map Sum.inr_injective, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨x', -, rfl⟩ := hx
    obtain ⟨y', -, rfl⟩ := hy
    cases e
  { I := σ.I ⊕ σ.I
    W := fun i => (σ.W i).pair (σ.W i)
    S := fun i => {r | ∃ x ∈ (σ.M.map Sum.inl ++ Z.map Sum.inr : List (σ.I ⊕ σ.I)),
      Sum.elim (σ.ρ i) (ρs i) x = some r}
    gd := fun i ω => σ.gd i ω.1 ∧ σ.gd i ω.2 ∧ NC (σ.st i ω.1) (σ.U B i ω.2) ∧
      NC (σ.U B i ω.2) (σ.st i ω.1)
    st := fun i ω => (σ.st i ω.1).merge (σ.U B i ω.2)
    M := σ.M.map Sum.inl ++ Z.map Sum.inr
    cv := (σ.M.map Sum.inl ++ Z.map Sum.inr).reverse
    ρ := fun i => Sum.elim (σ.ρ i) (ρs i)
    s := Sum.elim σ.s fun x => σ.s x + 1
    G0 := fun i ω => (G i ω.1 ∧ G i ω.2) ∧ (σ.gd i ω.1 ∧ σ.gd i ω.2 ∧
      NC (σ.st i ω.1) (σ.U B i ω.2) ∧ NC (σ.U B i ω.2) (σ.st i ω.1)) ∧
      NC (σ.U B i ω.2) (σ.U B i ω.1)
    fine :=
      { loc := by
          rintro i (x | x) s c ω hs
          · have : σ.st i ((σ.W i).set x s c ω.1) = σ.st i ω.1 := σ.fine.loc i x s c ω.1 hs
            change (σ.st i ((σ.W i).set x s c ω.1)).merge (σ.U B i ω.2) = _
            rw [this]
          · have : σ.U B i ((σ.W i).set x s c ω.2) = σ.U B i ω.2 := fU.loc i x s c ω.2 hs
            change (σ.st i ω.1).merge (σ.U B i ((σ.W i).set x s c ω.2)) = _
            rw [this]
        inv := by
          intro i ω
          refine ⟨fun r hr hl => ?_, ?_⟩
          · have hr' : r ∉ σ.S i := fun h => hr (hS i h)
            by_cases h1 : (σ.st i ω.1).lm r = none
            · refine List.mem_append_right _ ((fU.inv i ω.2).1 r hr' fun h2 => hl ?_)
              simp [LS.merge, h1, h2]
            · exact List.mem_append_left _ ((σ.fine.inv i ω.1).1 r hr' h1)
          · rintro (x | x)
            · exact ⟨List.mem_append_left _ ((σ.fine.inv i ω.1).2 x).1,
                List.mem_append_left _ ((σ.fine.inv i ω.1).2 x).2⟩
            · exact ⟨List.mem_append_right _ ((fU.inv i ω.2).2 x).1,
                List.mem_append_right _ ((fU.inv i ω.2).2 x).2⟩
        gdok := by
          rintro i ω ⟨g1, g2, n1, n2⟩
          obtain ⟨i1, c1⟩ := σ.fine.gdok i ω.1 g1
          obtain ⟨i2, c2⟩ := σ.fine.gdok i ω.2 g2
          have ne : ∀ x y, (σ.W i).nm ω.1 x ≠ (σ.W i).nm ω.2 y := by
            intro x y e
            refine n1 (.inr ((σ.W i).nm ω.1 x)) ((σ.fine.inv i ω.1).2 x).1 ?_
            rw [e]
            exact ((fU.inv i ω.2).2 y).2
          refine ⟨?_, ?_⟩
          · rintro (x | x) (y | y) e
            · exact congrArg Sum.inl (i1 e)
            · exact absurd e (ne x y)
            · exact absurd e.symm (ne y x)
            · exact congrArg Sum.inr (i2 e)
          · rintro (x | x) s
            · exact c1 x s
            · exact c2 x s
        world := fun i => ((σ.fine.world i).pair (σ.fine.gdok i) _ (σ.fine.loc i)
          (σ.fine.inv i)).mono (hS i) fun _ h => h
        gdnull := by
          obtain ⟨L, hL⟩ := fU.bdd
          obtain ⟨L', hL'⟩ := σ.fine.bdd
          refine ((σ.fine.gdnull.fst.or σ.fine.gdnull.snd).or
            ((σ.fine.diff.collide' L hL).or (fU.diff.collide L' hL'))).mono fun i ω hn => ?_
          by_contra hc
          simp only [not_or, not_not, not_exists, not_and] at hc
          exact hn ⟨hc.1.1, hc.1.2, fun m hm => hc.2.1 m hm, fun m hm => hc.2.2 m hm⟩
        diff := σ.fine.diff.fst.or fU.diff.snd fun i ω m hm => List.mem_append.1 hm
        bdd := by
          obtain ⟨L, hL⟩ := fU.bdd
          obtain ⟨L', hL'⟩ := σ.fine.bdd
          refine ⟨L' + L, fun i ω => ?_⟩
          change ((σ.st i ω.1).acc ++ (σ.U B i ω.2).acc).length ≤ _
          rw [List.length_append]
          exact Nat.add_le_add (hL' i _) (hL i _) }
    nodup := hnd
    cvnd := List.nodup_reverse.2 hnd
    cvsub := fun x hx => List.mem_reverse.1 hx
    hS := fun i => by simp only [List.mem_reverse]
    sub := fun i ω hG => hG.2.1
    pos := by
      obtain ⟨L, hL⟩ := fU.bdd
      obtain ⟨L', hL'⟩ := σ.fine.bdd
      have hp := F.ok.pos.prod F.ok.pos
      refine (hp.sdiff (((σ.fine.gdnull.fst.or σ.fine.gdnull.snd).or
        ((σ.fine.diff.collide' L hL).or (fU.diff.collide L' hL'))).or
          (fU.diff.collide L hL))).mono fun i ω hG => ?_
      obtain ⟨hG, hc⟩ := hG
      simp only [not_or, not_not, not_exists, not_and] at hc
      exact ⟨hG, ⟨hc.1.1.1, hc.1.1.2, fun m hm => hc.1.2.1 m hm, fun m hm => hc.1.2.2 m hm⟩,
        fun m hm => hc.2 m hm⟩
    cov := by
      rintro i ω ⟨⟨g1, g2⟩, -⟩ (x | x) hx
      · exact σ.cov i ω.1 (F.ok.sub i _ g1) x (by rw [hcv]; simpa using hx)
      · obtain ⟨r, v, h1, h2, -⟩ := h.stop x (by simpa using hx) i ω.2 g2
        exact ⟨r, v, h1, h2⟩
    done := by
      rintro i ω ⟨⟨g1, g2⟩, -⟩ (x | x) hx
      · exact σ.done i ω.1 (F.ok.sub i _ g1) x (by simpa using hx)
      · exact h.fin x (by simpa using hx) i ω.2 g2
    len := by
      rintro i ω ⟨⟨g1, g2⟩, -⟩ (x | x) hx
      · exact σ.len i ω.1 (F.ok.sub i _ g1) x (by simpa using hx)
      · have hx' := h.sub x (by simpa using hx)
        exact ⟨F.len1 i ω.2 g2 x (by rw [hcv]; simpa using hx'), F.ok.lt i ω.2 g2 x hx'⟩ }

end LeaderElection
