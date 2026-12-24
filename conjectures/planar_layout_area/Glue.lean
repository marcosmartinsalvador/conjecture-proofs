import conjectures.planar_layout_area.Ring

/-! Embedding a set of nodes in a region, and gluing two embeddings. -/

namespace PlanarLayout

open Reg Classical

/-- A graph whose edges carry labels: edges with the same label may share their points. -/
structure Net (N E : Type*) where
  gr : SimpleGraph N
  lab : Sym2 N → E

/-- adjacent nodes -/
abbrev Net.Adj {N E : Type*} (G : Net N E) (u v : N) : Prop := G.gr.Adj u v

theorem Net.Adj.symm {N E : Type*} {G : Net N E} {u v : N} (h : G.Adj u v) : G.Adj v u := SimpleGraph.Adj.symm h

/-- a graph, with every edge as its own label -/
def Net.plain {N : Type*} (G : SimpleGraph N) : Net N (Sym2 N) := ⟨G, id⟩

variable {N E : Type*} [Fintype N] [Fintype E] (G : Net N E)

/-- edges with exactly one end in `S` -/
noncomputable def cut (S : Finset N) : Finset (Sym2 N) := Finset.univ.filter fun e => ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ u ∈ S ∧ v ∉ S

/-- edges with an end in `S` -/
noncomputable def tch (S : Finset N) : Finset (Sym2 N) := Finset.univ.filter fun e => ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ u ∈ S

/-- Good pins: different, and there is an order in which the `i`-th pin has distance at least `6 i + 10` from the corners. -/
def GoodPins (V : Reg) (B : Finset (Sym2 N)) (π : Sym2 N → Pin) : Prop :=
  (∀ e ∈ B, ∀ e' ∈ B, π e = π e' → e = e') ∧ ∃ r : Sym2 N → ℕ, (∀ e ∈ B, ∀ e' ∈ B, r e = r e' → e = e') ∧ ∀ e ∈ B, r e < B.card ∧ V.Far (π e) (6 * r e + 10)

/-- the bound for the load -/
def Load : ℕ := 40

/-- The nodes of `S` can be put in `V`, and their edges drawn in `V` (`U l`: the points of the edges with label `l`), so that the edges that leave `S` end in their pins. -/
def Emb (S : Finset N) (V : Reg) (π : Sym2 N → Pin) : Prop :=
  ∃ (pos : N → ℤ × ℤ) (U : E → Set (ℤ × ℤ)),
    (∀ l, U l ⊆ V.lat) ∧ (∀ p, {l | p ∈ U l}.ncard ≤ Load) ∧
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → Joined (U (G.lab s(u, v))) (pos u) (pos v)) ∧
    (∀ u ∈ S, ∀ v ∉ S, G.Adj u v → Joined (U (G.lab s(u, v))) (pos u) (V.pt (π s(u, v))))

variable {G}

theorem mem_cut {S : Finset N} {u v : N} : s(u, v) ∈ cut G S ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, b, h, h1, h2, h3⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · exact ⟨h1.symm, Or.inr ⟨h2, h3⟩⟩
  · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨u, v, rfl, h, h1, h2⟩
    · exact ⟨v, u, Sym2.eq_swap, h.symm, h1, h2⟩

theorem mem_tch {S : Finset N} {u v : N} : s(u, v) ∈ tch G S ↔ G.Adj u v ∧ (u ∈ S ∨ v ∈ S) := by
  simp only [tch, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, b, h, h1, h2⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1.symm, Or.inr h2⟩
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨u, v, rfl, h, h1⟩
    · exact ⟨v, u, Sym2.eq_swap, h.symm, h1⟩

theorem cut_sub_tch {S : Finset N} : cut G S ⊆ tch G S := by
  intro e; induction e with
  | _ u v => rw [mem_cut, mem_tch]; tauto

/-- Regions with the same lattice points and the same pins carry the same embeddings. -/
theorem Emb.congr {S : Finset N} {V W : Reg} {π : Sym2 N → Pin} (h : Emb G S W π) (h1 : W.lat = V.lat) (h2 : ∀ e ∈ cut G S, W.pt (π e) = V.pt (π e)) : Emb G S V π := by
  obtain ⟨pos, U, a, b, c, d⟩ := h
  refine ⟨pos, U, by rwa [h1] at a, b, c, fun u hu v hv huv => ?_⟩
  rw [← h2 _ (mem_cut.2 ⟨huv, Or.inl ⟨hu, hv⟩⟩)]; exact d u hu v hv huv

/-- A region `V` cut in two parts `V1`, `V2` inside a ring of width `rho`; `W` is a better description of `V`. -/
structure SplitData (V W V1 V2 : Reg) (rho : ℝ) (o1 i1 o2 i2 : Side) (m : ℤ) (lam x0 x1 y0 y1 η : ℝ) : Prop where
  hB : W.Box lam x0 x1 y0 y1 η
  h0 : 0 ≤ lam
  h1 : lam ≤ 1 / 10
  hw : 2 * η + 2 * rho + 30 ≤ x1 - x0
  hh : 2 * η + 2 * rho + 30 ≤ y1 - y0
  lat : W.lat = V.lat
  far : ∀ q D, 0 ≤ D → V.Far q D → W.Far q D ∧ W.pt q = V.pt q
  sub1 : V1.lat ⊆ (W.shrink rho).lat
  sub2 : V2.lat ⊆ (W.shrink rho).lat
  disj : ∀ p, p ∈ V1.lat → p ∉ V2.lat
  ne1 : o1 ≠ i1
  ne2 : o2 ≠ i2
  neo : o1 ≠ o2
  rows : ∀ y : ℤ, m ≤ y → (y : ℝ) ≤ m + rho → W.Far (o1, y) (2 * rho + 10) ∧ W.Far (o2, y) (2 * rho + 10) ∧
    V1.Far (o1, y) (2 * rho + 10) ∧ V1.Far (i1, y) (2 * rho + 10) ∧ V2.Far (o2, y) (2 * rho + 10) ∧ V2.Far (i2, y) (2 * rho + 10) ∧
    V1.pt (o1, y) = (W.shrink rho).pt (o1, y) ∧ V2.pt (o2, y) = (W.shrink rho).pt (o2, y) ∧ GridStep (V1.pt (i1, y)) (V2.pt (i2, y))

/-- Two embeddings side by side, with a ring around them, give an embedding. -/
theorem glue {V W V1 V2 : Reg} {rho : ℝ} {o1 i1 o2 i2 : Side} {m : ℤ} {lam x0 x1 y0 y1 η : ℝ} (D : SplitData V W V1 V2 rho o1 i1 o2 i2 m lam x0 x1 y0 y1 η)
    {S1 S2 : Finset N} (hS : Disjoint S1 S2) (hrho : 3 * ((cut G S1 ∪ cut G S2).card : ℝ) + 6 ≤ rho)
    (H1 : ∀ π, GoodPins V1 (cut G S1) π → Emb G S1 V1 π) (H2 : ∀ π, GoodPins V2 (cut G S2) π → Emb G S2 V2 π)
    {π : Sym2 N → Pin} (hπ : GoodPins V (cut G (S1 ∪ S2)) π) : Emb G (S1 ∪ S2) V π := by
  have hdis : ∀ u, u ∈ S1 → u ∉ S2 := fun u h h' => Finset.disjoint_left.1 hS h h'
  obtain ⟨B, hB⟩ : ∃ B, B = cut G S1 ∪ cut G S2 := ⟨_, rfl⟩
  rw [← hB] at hrho
  have cutB : cut G (S1 ∪ S2) ⊆ B := by
    intro e; induction e with
    | _ u v => rw [hB, Finset.mem_union, mem_cut, mem_cut, mem_cut, Finset.mem_union, Finset.mem_union]; tauto
  -- rows for the edges
  have numb : ∃ f : Sym2 N → ℕ, (∀ a ∈ B, f a < B.card) ∧ ∀ a ∈ B, ∀ b ∈ B, f a = f b → a = b := by
    refine ⟨fun a => B.toList.idxOf a, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rw [← Finset.length_toList]; exact List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 ha)
    · exact (List.idxOf_inj (Finset.mem_toList.2 ha)).1 hab
  obtain ⟨f, f1, f2⟩ := numb
  have frho : ∀ e ∈ B, 3 * (f e : ℝ) + 3 ≤ rho := by
    intro e he
    have : (f e : ℝ) + 1 ≤ B.card := by exact_mod_cast f1 e he
    linarith
  have rw' : ∀ e ∈ B, _ := fun e he => D.rows (m + f e) (by omega) (by push_cast; have := frho e he; have : (0 : ℝ) ≤ f e := Nat.cast_nonneg _; linarith)
  let C := cut G (S1 ∪ S2)
  let π1 : Sym2 N → Pin := fun e => if e ∈ C then (o1, m + f e) else (i1, m + f e)
  let π2 : Sym2 N → Pin := fun e => if e ∈ C then (o2, m + f e) else (i2, m + f e)
  have good : ∀ {X : Reg} {A : Finset (Sym2 N)} {o i : Side}, A ⊆ B → (∀ e ∈ B, X.Far (o, m + f e) (2 * rho + 10) ∧ X.Far (i, m + f e) (2 * rho + 10)) →
      GoodPins X A (fun e => if e ∈ C then (o, m + f e) else (i, m + f e)) := by
    intro X A o i hA hX
    have snd : ∀ e : Sym2 N, ((if e ∈ C then ((o, m + f e) : Pin) else (i, m + f e)) : Pin).2 = m + f e := by intro e; split_ifs <;> rfl
    refine ⟨fun e he e' he' h => ?_, ?_⟩
    · have := congrArg Prod.snd h
      simp only [snd] at this
      exact f2 e (hA he) e' (hA he') (by omega)
    · refine ⟨fun a => A.toList.idxOf a, fun a ha b hb hab => (List.idxOf_inj (Finset.mem_toList.2 ha)).1 hab, fun e he => ?_⟩
      have h1 : A.toList.idxOf e < A.card := by rw [← Finset.length_toList]; exact List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 he)
      refine ⟨h1, ?_⟩
      have h2 : ((A.toList.idxOf e : ℕ) : ℝ) ≤ B.card := by exact_mod_cast h1.le.trans (Finset.card_le_card hA)
      have h3 := hX e (hA he)
      by_cases hC : e ∈ C
      · simp only [if_pos hC]; exact h3.1.mono (by linarith)
      · simp only [if_neg hC]; exact h3.2.mono (by linarith)
  have cB1 : cut G S1 ⊆ B := by rw [hB]; exact Finset.subset_union_left
  have cB2 : cut G S2 ⊆ B := by rw [hB]; exact Finset.subset_union_right
  obtain ⟨pos1, U1, a1, b1, c1, d1⟩ := H1 π1 (good cB1 fun e he => ⟨(rw' e he).2.2.1, (rw' e he).2.2.2.1⟩)
  obtain ⟨pos2, U2, a2, b2, c2, d2⟩ := H2 π2 (good cB2 fun e he => ⟨(rw' e he).2.2.2.2.1, (rw' e he).2.2.2.2.2.1⟩)
  -- the ring
  obtain ⟨hπ1, r, hr1, hr2⟩ := hπ
  let O : Sym2 N → Pin → Prop := fun e q => q = π e
  let I : Sym2 N → Pin → Prop := fun e q => (e ∈ cut G S1 ∧ q = (o1, m + f e)) ∨ (e ∈ cut G S2 ∧ q = (o2, m + f e))
  have cC : (C.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card cutB
  have R : RingHyp W rho C r O I lam x0 x1 y0 y1 η :=
    { hB := D.hB, h0 := D.h0, h1 := D.h1, hw := D.hw, hh := D.hh, hT := hr1
      hrho := fun e he => by
        have : (r e : ℝ) + 1 ≤ C.card := by exact_mod_cast (hr2 e he).1
        linarith
      hO := fun e he q hq => by rw [show q = π e from hq]; exact (D.far _ _ (by positivity) (hr2 e he).2).1
      hI := fun e he q hq => by
        have h1 : (r e : ℝ) + 1 ≤ C.card := by exact_mod_cast (hr2 e he).1
        have h2 : (0 : ℝ) ≤ r e := Nat.cast_nonneg _
        have h3 : W.Far q (2 * rho + 10) := by
          rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact (rw' e (cutB he)).1
          · exact (rw' e (cutB he)).2.1
        exact ⟨h3.mono (by linarith), h3.mono (by linarith)⟩ }
  let RS := ringSet W rho r O I
  let U : E → Set (ℤ × ℤ) := fun l => {p | p ∈ U1 l ∨ p ∈ U2 l ∨ ∃ e ∈ C, G.lab e = l ∧ p ∈ RS e}
  have m1 : ∀ l, U1 l ⊆ U l := fun l p hp => Or.inl hp
  have m2 : ∀ l, U2 l ⊆ U l := fun l p hp => Or.inr (Or.inl hp)
  have m3 : ∀ {e}, e ∈ C → RS e ⊆ U (G.lab e) := fun he p hp => Or.inr (Or.inr ⟨_, he, rfl, hp⟩)
  -- the pins inside
  have pin1 : ∀ e ∈ cut G S1, V1.pt (π1 e) ∈ U1 (G.lab e) := by
    intro e; induction e with
    | _ u v =>
      intro he
      rcases mem_cut.1 he with ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact (d1 u h1 v h2 h).right_mem
      · have := (d1 v h1 u h2 h.symm).right_mem
        rwa [Sym2.eq_swap] at this
  have pin2 : ∀ e ∈ cut G S2, V2.pt (π2 e) ∈ U2 (G.lab e) := by
    intro e; induction e with
    | _ u v =>
      intro he
      rcases mem_cut.1 he with ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact (d2 u h1 v h2 h).right_mem
      · have := (d2 v h1 u h2 h.symm).right_mem
        rwa [Sym2.eq_swap] at this
  -- ring points inside belong to pins
  have inn : ∀ e ∈ C, ∀ p ∈ RS e, p ∈ (W.shrink rho).lat → (e ∈ cut G S1 ∧ p = V1.pt (π1 e)) ∨ (e ∈ cut G S2 ∧ p = V2.pt (π2 e)) := by
    intro e he p hp hp'
    obtain ⟨q, hq, rfl⟩ := R.inner he hp hp'
    have hr := rw' e (cutB he)
    rcases hq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · refine Or.inl ⟨h1, ?_⟩
      simp only [π1, if_pos he]; exact hr.2.2.2.2.2.2.1.symm
    · refine Or.inr ⟨h1, ?_⟩
      simp only [π2, if_pos he]; exact hr.2.2.2.2.2.2.2.1.symm
  have finA : ∀ P : Sym2 N → Prop, {e | P e}.Finite := fun P => Set.toFinite _
  have finE : ∀ P : E → Prop, {e | P e}.Finite := fun P => Set.toFinite _
  -- joining both parts
  have pass : ∀ u ∈ S1, ∀ v ∈ S2, G.Adj u v → Joined (U (G.lab s(u, v))) (pos1 u) (pos2 v) := by
    intro u hu v hv huv
    have hv1 : v ∉ S1 := fun h => hdis v h hv
    have hu2 : u ∉ S2 := hdis u hu
    have e1 : s(u, v) ∈ cut G S1 := mem_cut.2 ⟨huv, Or.inl ⟨hu, hv1⟩⟩
    have e2 : s(u, v) ∈ cut G S2 := mem_cut.2 ⟨huv, Or.inr ⟨hv, hu2⟩⟩
    have e3 : s(u, v) ∉ C := fun h => by
      rcases mem_cut.1 h with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h (Finset.mem_union_right _ hv)
      · exact h (Finset.mem_union_left _ hu)
    have j1 := (d1 u hu v hv1 huv).mono (m1 _)
    have j2 := d2 v hv u hu2 huv.symm
    rw [Sym2.eq_swap] at j2
    have j2 := j2.mono (m2 _)
    have hs := (rw' _ (cB1 e1)).2.2.2.2.2.2.2.2
    simp only [π1, π2, if_neg e3] at j1 j2
    exact (j1.step hs j2.right_mem).trans j2.symm
  have out : ∀ e ∈ C, ∀ q, I e q → Joined (U (G.lab e)) ((W.shrink rho).pt q) (V.pt (π e)) := by
    intro e he q hq
    obtain ⟨p0, hO, hI⟩ := R.joined he
    have := ((hI q hq).symm.trans (hO (π e) rfl)).mono (m3 he)
    rwa [(D.far _ _ (by positivity) (hr2 e he).2).2] at this
  refine ⟨fun u => if u ∈ S1 then pos1 u else pos2 u, U, ?_, ?_, ?_, ?_⟩
  · rintro l p (hp | hp | ⟨e, h, -, hp⟩)
    · have := shrink_lat (V := W) (d := 0) (d' := rho) (by have : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _; linarith) (D.sub1 (a1 l hp))
      rwa [shrink_zero, D.lat] at this
    · have := shrink_lat (V := W) (d := 0) (d' := rho) (by have : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _; linarith) (D.sub2 (a2 l hp))
      rwa [shrink_zero, D.lat] at this
    · rw [← D.lat]; exact R.sub h hp
  · intro p
    by_cases p1 : p ∈ V1.lat
    · refine (Set.ncard_le_ncard ?_ (finE _)).trans (b1 p)
      rintro l (hp | hp | ⟨e, h, rfl, hp⟩)
      · exact hp
      · exact absurd (a2 l hp) (D.disj p p1)
      · rcases inn e h p hp (D.sub1 p1) with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · exact pin1 e h'
        · exact absurd (a2 _ (pin2 e h')) (D.disj _ p1)
    by_cases p2 : p ∈ V2.lat
    · refine (Set.ncard_le_ncard ?_ (finE _)).trans (b2 p)
      rintro l (hp | hp | ⟨e, h, rfl, hp⟩)
      · exact absurd (a1 l hp) p1
      · exact hp
      · rcases inn e h p hp (D.sub2 p2) with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · exact absurd (a1 _ (pin1 e h')) p1
        · exact pin2 e h'
    · have hl := R.load (a := 1) (b := 1) ?_ ?_ p
      · refine (Set.ncard_le_ncard (t := G.lab '' {e | e ∈ C ∧ p ∈ RS e}) ?_ (finE _)).trans ((Set.ncard_image_le (finA _)).trans (hl.trans (by norm_num [Load])))
        rintro l (hp | hp | ⟨e, h, rfl, hp⟩)
        · exact absurd (a1 l hp) p1
        · exact absurd (a2 l hp) p2
        · exact ⟨e, ⟨h, hp⟩, rfl⟩
      · intro q
        rw [Set.ncard_le_one (finA _)]
        rintro e ⟨he, h⟩ e' ⟨he', h'⟩
        exact hπ1 e he e' he' ((show q = π e from h).symm.trans h')
      · intro q
        rw [Set.ncard_le_one (finA _)]
        rintro e ⟨he, h⟩ e' ⟨he', h'⟩
        have e1 : q.2 = m + f e := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
        have e2 : q.2 = m + f e' := by rcases h' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
        exact f2 e (cutB he) e' (cutB he') (by omega)
  · intro u hu v hv huv
    by_cases hu1 : u ∈ S1 <;> by_cases hv1 : v ∈ S1
    · simp only [if_pos hu1, if_pos hv1]
      exact (c1 u hu1 v hv1 huv).mono (m1 _)
    · simp only [if_pos hu1, if_neg hv1]
      exact pass u hu1 v ((Finset.mem_union.1 hv).resolve_left hv1) huv
    · simp only [if_neg hu1, if_pos hv1]
      have := (pass v hv1 u ((Finset.mem_union.1 hu).resolve_left hu1) huv.symm).symm
      rwa [Sym2.eq_swap] at this
    · simp only [if_neg hu1, if_neg hv1]
      have hu2 := (Finset.mem_union.1 hu).resolve_left hu1
      exact (c2 u hu2 v ((Finset.mem_union.1 hv).resolve_left hv1) huv).mono (m2 _)
  · intro u hu v hv huv
    have hv1 : v ∉ S1 := fun h => hv (Finset.mem_union_left _ h)
    have hv2 : v ∉ S2 := fun h => hv (Finset.mem_union_right _ h)
    have he : s(u, v) ∈ C := mem_cut.2 ⟨huv, Or.inl ⟨hu, hv⟩⟩
    have hr := rw' _ (cutB he)
    by_cases hu1 : u ∈ S1
    · simp only [if_pos hu1]
      have e1 : s(u, v) ∈ cut G S1 := mem_cut.2 ⟨huv, Or.inl ⟨hu1, hv1⟩⟩
      refine ((d1 u hu1 v hv1 huv).mono (m1 _)).trans ?_
      simp only [π1, if_pos he]
      rw [hr.2.2.2.2.2.2.1]
      exact out _ he _ (Or.inl ⟨e1, rfl⟩)
    · simp only [if_neg hu1]
      have hu2 := (Finset.mem_union.1 hu).resolve_left hu1
      have e2 : s(u, v) ∈ cut G S2 := mem_cut.2 ⟨huv, Or.inl ⟨hu2, hv2⟩⟩
      refine ((d2 u hu2 v hv2 huv).mono (m2 _)).trans ?_
      simp only [π2, if_pos he]
      rw [hr.2.2.2.2.2.2.2.1]
      exact out _ he _ (Or.inr ⟨e2, rfl⟩)

end PlanarLayout
