import conjectures.round_selection.Upper
import conjectures.round_selection.Rank

/-!
From `k` rounds to `k + 1`: ask `G`; then look for the thing among those that can still stand at place `t`, in `k` rounds.
-/

namespace Rounds

open Finset

variable {n w : ℕ}

/-- The number of things before `x` is its place. -/
lemma card_below_self (σ : Equiv.Perm (Fin n)) (x : Fin n) : #{y | σ y < σ x} = (σ x : ℕ) := by
  have := card_below σ (σ x) (σ x).isLt.le
  simpa only [Fin.lt_def] using this

/-- An injective key gives an order. -/
lemma perm_of_key {L : Type*} [LinearOrder L] (f : Fin n → L) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x y, σ x < σ y ↔ f x < f y := by
  classical
  have h0 : ∀ x, #{z | f z < f x} < n := fun x => by
    have : ({z | f z < f x} : Finset (Fin n)) ⊂ univ :=
      (ssubset_univ_iff).mpr fun h => by have := h ▸ mem_univ x; simp at this
    simpa using card_lt_card this
  have h1 : ∀ x y, f x < f y → #{z | f z < f x} < #{z | f z < f y} := by
    intro x y hxy
    refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans hxy
    · have := h (show x ∈ ({z | f z < f y} : Finset (Fin n)) by simp [hxy]); simp at this
  let g : Fin n → Fin n := fun x => ⟨#{z | f z < f x}, h0 x⟩
  have h2 : ∀ x y, g x < g y ↔ f x < f y := by
    intro x y
    refine ⟨fun h => ?_, fun h => h1 x y h⟩
    by_contra h'
    rcases (not_lt.mp h').eq_or_lt with e | e
    · have := hf e; subst this; exact lt_irrefl _ h
    · exact absurd (h1 y x e) (not_lt.mpr (le_of_lt h))
  have h3 : Function.Injective g := by
    intro x y h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hf e)) with e | e
    · exact absurd h ((h2 x y).mpr e).ne
    · exact absurd h ((h2 y x).mpr e).ne'
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp h3), h2⟩

/-- The order of a list `e` of things. -/
noncomputable def res (e : Fin w ↪ Fin n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin w) :=
  (perm_of_key (fun a => σ (e a)) fun _ _ h => e.injective (σ.injective h)).choose

lemma res_lt (e : Fin w ↪ Fin n) (σ : Equiv.Perm (Fin n)) (a b : Fin w) : res e σ a < res e σ b ↔ σ (e a) < σ (e b) :=
  (perm_of_key (fun a => σ (e a)) fun _ _ h => e.injective (σ.injective h)).choose_spec a b

lemma exists_emb (hw : w ≤ n) (S : Finset (Fin n)) : ∃ e : Fin w ↪ Fin n, #S ≤ w → ∀ x ∈ S, ∃ a, e a = x := by
  classical
  by_cases h : #S ≤ w
  · obtain ⟨S', h1, h2⟩ := exists_superset_card_eq h (by simpa using hw)
    refine ⟨(S'.orderEmbOfFin h2).toEmbedding, fun _ x hx => ?_⟩
    have : x ∈ Set.range (S'.orderEmbOfFin h2) := by rw [range_orderEmbOfFin]; exact mem_coe.mpr (h1 hx)
    exact this
  · exact ⟨(Fin.castLEEmb hw), fun h' => absurd h' h⟩

/-- A list of `w` things that contains `S`. -/
noncomputable def emb (hw : w ≤ n) (S : Finset (Fin n)) : Fin w ↪ Fin n := (exists_emb hw S).choose

lemma emb_mem (hw : w ≤ n) {S : Finset (Fin n)} (h : #S ≤ w) {x : Fin n} (hx : x ∈ S) : ∃ a, emb hw S a = x :=
  (exists_emb hw S).choose_spec h x hx

/-- Questions about lists of things, put together. -/
def glue {β : Type*} (e : β → Fin w ↪ Fin n) (H : β → SimpleGraph (Fin w)) : SimpleGraph (Fin n) where
  Adj x y := ∃ b a a', (H b).Adj a a' ∧ e b a = x ∧ e b a' = y
  symm := ⟨fun _ _ ⟨b, a, a', h, h1, h2⟩ => ⟨b, a', a, h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨b, _, _, h, h1, h2⟩ => h.ne ((e b).injective (h1.trans h2.symm))⟩

lemma glue_edges {β : Type*} [Fintype β] (e : β → Fin w ↪ Fin n) (H : β → SimpleGraph (Fin w)) :
    (glue e H).edgeSet.ncard ≤ ∑ b, (H b).edgeSet.ncard := by
  classical
  have h1 : (glue e H).edgeSet ⊆ (univ.biUnion fun b => (H b).edgeFinset.image (Sym2.map (e b)) : Finset (Sym2 (Fin n))) := by
    intro s
    induction s using Sym2.ind with | _ x y => ?_
    intro h
    obtain ⟨b, a, a', h, h1, h2⟩ := (SimpleGraph.mem_edgeSet _).mp h
    refine mem_coe.mpr (mem_biUnion.mpr ⟨b, mem_univ _, mem_image.mpr ⟨s(a, a'), ?_, ?_⟩⟩)
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h
    · rw [Sym2.map_mk, h1, h2]
  calc _ ≤ _ := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := sum_le_sum fun b _ => by
      refine card_image_le.trans (le_of_eq ?_)
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

/-- Two equal orders of the places. -/
lemma eq_of_lt_iff {σ τ : Equiv.Perm (Fin n)} (h : ∀ x y, σ x < σ y ↔ τ x < τ y) : σ = τ := by
  ext x
  rw [← card_below_self σ x, ← card_below_self τ x]
  congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; exact h y x

/-- A thing that cannot stand at `t` is known to be on one side. -/
lemma out_side {K : Fin n → Fin n → Prop} {σ : Equiv.Perm (Fin n)} (hKs : ∀ x y, K x y → σ x < σ y) {t : Fin n}
    {x : Fin n} [DecidablePred fun y => K y x] [DecidablePred fun y => K x y]
    (hx : ¬ (#{y | K y x} < (t : ℕ) + 1 ∧ #{y | K x y} < n - t)) : σ x < t ↔ n - t ≤ #{y | K x y} := by
  classical
  have h0 := (σ x).isLt
  have h1 : #{y | K y x} ≤ σ x := by
    calc _ ≤ #{y | σ y < σ x} := card_le_card fun y hy => by
          simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hKs _ _ hy
      _ = _ := card_below_self σ x
  have h2 : #{y | K x y} + σ x + 1 ≤ n := by
    have a1 : #{y | (σ y : ℕ) < σ x + 1} + #{y | ¬ (σ y : ℕ) < σ x + 1} = n := by
      rw [card_filter_add_card_filter_not]; simp
    rw [card_below σ _ h0] at a1
    have a2 : #{y | K x y} ≤ #{y | ¬ (σ y : ℕ) < σ x + 1} := card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have := Fin.lt_def.mp (hKs _ _ hy); omega
    omega
  rw [Fin.lt_def]
  constructor
  · intro h; by_contra h'; exact hx ⟨by omega, by omega⟩
  · intro h; omega

open Classical in
theorem sel_step {k B : ℕ} {u : ℝ} (hw : 12 * B + 3 ≤ w) (hwn : w ≤ n) (G : SimpleGraph (Fin n))
    (hG : ∀ (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)),
        #{p ∈ W ×ˢ W | σ p.1 < σ p.2 ∧ ¬ Relation.TransGen (Ans G σ) p.1 p.2} ≤ #W * B) (t : Fin n)
    (hk : ∀ t' : Fin w, SelectsInRounds k w t' u) : SelectsInRounds (k + 1) n t (G.edgeSet.ncard + u) := by
  choose Q h1 h2 h3 using hk
  set S : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => Cand (Relation.TransGen (Ans G σ)) t (t + 1) with hS
  set e : Equiv.Perm (Fin n) → Fin w ↪ Fin n := fun σ => emb hwn (S σ) with he
  have hSe : ∀ σ τ, SameAnswers G σ τ → e σ = e τ := by
    intro σ τ h; simp only [he, hS, ans_eq h]
  have hc : ∀ σ, #(S σ) ≤ w := by
    intro σ
    refine le_trans (cand_card (fun _ _ _ => Relation.TransGen.trans) σ (B := B) (fun W => ?_) _ _) (by omega)
    convert hG σ W
  have hmem : ∀ σ, σ.symm t ∈ S σ := fun σ => mem_cand (σ := σ) (fun _ _ => ans_lt) (by simp) (by simp)
  have ha : ∀ σ, ∃ a, e σ a = σ.symm t := fun σ => emb_mem hwn (hc σ) (hmem σ)
  -- the place of the thing in the short list
  have hval : ∀ σ a, e σ a = σ.symm t → (res (e σ) σ a : ℕ) = #{b | σ (e σ b) < t} := by
    intro σ a h
    rw [← card_below_self (res (e σ) σ) a]
    congr 1; ext b
    simp only [mem_filter, mem_univ, true_and]
    rw [res_lt, h, Equiv.apply_symm_apply]
  have hTex : ∀ σ, ∃ T : Fin w, (T : ℕ) = #{b | σ (e σ b) < t} ∧ e σ ((res (e σ) σ).symm T) = σ.symm t := by
    intro σ
    obtain ⟨a, h⟩ := ha σ
    exact ⟨res (e σ) σ a, hval σ a h, by rw [Equiv.symm_apply_apply]; exact h⟩
  choose T hT1 hT2 using hTex
  have hTT : ∀ σ τ, SameAnswers G σ τ → T σ = T τ := by
    intro σ τ h
    refine Fin.ext ?_
    rw [hT1, hT1, ← hSe σ τ h]
    have key : ∀ ρ : Equiv.Perm (Fin n), #{b | ρ (e σ b) < t} + #{x | x ∉ univ.map (e σ) ∧ ρ x < t} = t := by
      intro ρ
      have a1 : #{b | ρ (e σ b) < t} = #{x | x ∈ univ.map (e σ) ∧ ρ x < t} := by
        rw [← card_map (e σ)]
        congr 1; ext x
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact ⟨⟨b, rfl⟩, hb⟩
        · rintro ⟨⟨b, rfl⟩, hb⟩; exact ⟨b, hb, rfl⟩
      have a2 : #{x | ρ x < t} = t := by
        have := card_below ρ t t.isLt.le
        simpa only [Fin.lt_def] using this
      rw [a1, ← card_union_of_disjoint]
      · refine Eq.trans ?_ a2
        congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro x hx hx'
        simp only [mem_filter, mem_univ, true_and] at hx hx'; exact hx'.1 hx.1
    have b1 := key σ
    have b2 := key τ
    have b3 : #{x | x ∉ univ.map (e σ) ∧ σ x < t} = #{x | x ∉ univ.map (e σ) ∧ τ x < t} := by
      congr 1; ext x
      simp only [mem_filter, mem_univ, true_and]
      refine and_congr_right fun hx => ?_
      have hx' : x ∉ S σ := fun hxS => hx (by
        obtain ⟨a, h⟩ := emb_mem hwn (hc σ) hxS
        exact mem_map.mpr ⟨a, mem_univ _, h⟩)
      have hxσ : ¬ (#{y | Relation.TransGen (Ans G σ) y x} < (t : ℕ) + 1 ∧ #{y | Relation.TransGen (Ans G σ) x y} < n - t) := by
        intro h'; exact hx' (by simp only [hS, Cand, mem_filter, mem_univ, true_and]; convert h')
      have hxτ : ¬ (#{y | Relation.TransGen (Ans G τ) y x} < (t : ℕ) + 1 ∧ #{y | Relation.TransGen (Ans G τ) x y} < n - t) := by
        rw [← ans_eq h]; exact hxσ
      rw [out_side (fun _ _ => ans_lt) hxσ, out_side (fun _ _ => ans_lt) hxτ, ans_eq h]
    omega
  set P : Fin k → Equiv.Perm (Fin n) → SimpleGraph (Fin n) :=
    fun i σ => glue (fun _ : Unit => e σ) fun _ => Q (T σ) i (res (e σ) σ) with hP
  have hin : ∀ i σ τ, SameAnswers G σ τ → SameAnswers (P i σ) σ τ →
      SameAnswers (Q (T σ) i (res (e σ) σ)) (res (e σ) σ) (res (e σ) τ) := by
    intro i σ τ hG' hP' x y hxy
    rw [res_lt, res_lt]
    exact hP' _ _ ⟨(), x, y, hxy, rfl, rfl⟩
  refine ⟨Fin.cons (fun _ => G) P, fun i σ τ => ?_, fun σ τ hall => ?_, fun σ => ?_⟩
  · refine Fin.cases (fun _ => rfl) (fun i h => ?_) i
    have hG' : SameAnswers G σ τ := h 0 (Fin.succ_pos i)
    have hP' : ∀ j < i, SameAnswers (P j σ) σ τ := fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)
    simp only [Fin.cons_succ, hP]
    rw [← hSe σ τ hG', ← hTT σ τ hG', h1 (T σ) i _ _ fun j hj => hin j σ τ hG' (hP' j hj)]
  · have hG' : SameAnswers G σ τ := hall 0
    have hP' : ∀ i, SameAnswers (P i σ) σ τ := fun i => hall i.succ
    have hres := h2 (T σ) _ _ fun i => hin i σ τ hG' (hP' i)
    rw [← hT2 σ, ← hT2 τ, ← hSe σ τ hG', ← hTT σ τ hG', hres]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine add_le_add le_rfl (le_trans (sum_le_sum fun i _ => ?_) (h3 (T σ) (res (e σ) σ)))
    have := glue_edges (fun _ : Unit => e σ) fun _ => Q (T σ) i (res (e σ) σ)
    rw [Fintype.sum_unique] at this
    exact_mod_cast this

end Rounds
