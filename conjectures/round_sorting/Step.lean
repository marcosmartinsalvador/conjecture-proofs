import conjectures.round_sorting.Upper
import conjectures.round_sorting.Rank

/-!
From `k` rounds to `k + 1`: ask `G`; then sort, for every block of places, the things that can stand there, in `k` rounds.
-/

namespace Rounds

open Finset

variable {n w : ℕ}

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

/-- The orders of the blocks give the whole order. -/
lemma eq_of_blocks {σ τ : Equiv.Perm (Fin n)}
    (h : ∀ x y : Fin n, σ x = τ y → (σ x < σ y ↔ τ x < τ y)) : σ = τ := by
  have key : ∀ t : ℕ, ∀ x y : Fin n, (σ x : ℕ) = t → (τ y : ℕ) = t → x = y := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro x y hx hy
      by_contra hne
      have e : σ x = τ y := Fin.ext (hx.trans hy.symm)
      have h1 := h x y e
      have a1 : ¬ (τ x : ℕ) < t := fun hlt => by
        have := ih _ hlt (σ.symm (τ x)) x (by simp) rfl
        have h2 : σ x = τ x := by
          have h3 := congrArg σ this
          rw [Equiv.apply_symm_apply] at h3; exact h3.symm
        rw [h2] at hx; omega
      have a2 : ¬ (σ y : ℕ) < t := fun hlt => by
        have := ih _ hlt y (τ.symm (σ y)) rfl (by simp)
        have h2 : τ y = σ y := by
          have h3 := congrArg τ this
          simpa using h3
        rw [h2] at hy; omega
      have a3 : (σ y : ℕ) ≠ t := fun h3 => hne (σ.injective (Fin.ext (hx.trans h3.symm)))
      have a4 : (τ x : ℕ) ≠ t := fun h3 => hne (τ.injective (Fin.ext (h3.trans hy.symm)))
      rw [Fin.lt_def, Fin.lt_def] at h1
      omega
  ext x
  have := key (σ x) x (τ.symm (σ x)) rfl (by simp)
  have h3 := congrArg τ this
  rw [Equiv.apply_symm_apply] at h3
  rw [h3]

open Classical in
theorem step {k m B : ℕ} {u : ℝ} (hm : 0 < m) (hw : m + 12 * B + 2 ≤ w) (hwn : w ≤ n) (G : SimpleGraph (Fin n))
    (hG : ∀ (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)),
        #{p ∈ W ×ˢ W | σ p.1 < σ p.2 ∧ ¬ Relation.TransGen (Ans G σ) p.1 p.2} ≤ #W * B)
    (hk : SortsInRounds k w u) : SortsInRounds (k + 1) n (G.edgeSet.ncard + ((n / m + 1 : ℕ) : ℝ) * u) := by
  obtain ⟨Q, h1, h2, h3⟩ := hk
  -- the things that can stand in block `b`
  set S : Fin (n / m + 1) → Equiv.Perm (Fin n) → Finset (Fin n) :=
    fun b σ => Cand (Relation.TransGen (Ans G σ)) (b * m) (b * m + m) with hS
  set e : Fin (n / m + 1) → Equiv.Perm (Fin n) → Fin w ↪ Fin n := fun b σ => emb hwn (S b σ) with he
  have hSe : ∀ σ τ, SameAnswers G σ τ → ∀ b, e b σ = e b τ := by
    intro σ τ h b; simp only [he, hS, ans_eq h]
  set P : Fin k → Equiv.Perm (Fin n) → SimpleGraph (Fin n) :=
    fun i σ => glue (fun b => e b σ) fun b => Q i (res (e b σ) σ) with hP
  -- answers inside a block
  have hin : ∀ i σ τ, SameAnswers G σ τ → SameAnswers (P i σ) σ τ → ∀ b,
      SameAnswers (Q i (res (e b σ) σ)) (res (e b σ) σ) (res (e b σ) τ) := by
    intro i σ τ hG' hP' b x y hxy
    rw [res_lt, res_lt]
    exact hP' _ _ ⟨b, x, y, hxy, rfl, rfl⟩
  refine ⟨Fin.cons (fun _ => G) P, fun i σ τ => ?_, fun σ τ hall => ?_, fun σ => ?_⟩
  · refine Fin.cases (fun _ => rfl) (fun i h => ?_) i
    have hG' : SameAnswers G σ τ := h 0 (Fin.succ_pos i)
    have hP' : ∀ j < i, SameAnswers (P j σ) σ τ := fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)
    simp only [Fin.cons_succ, hP]
    have a1 : (fun b => e b σ) = fun b => e b τ := funext fun b => hSe σ τ hG' b
    have a2 : (fun b => Q i (res (e b σ) σ)) = fun b => Q i (res (e b τ) τ) := by
      funext b
      rw [← hSe σ τ hG' b]
      exact h1 i _ _ fun j hj => hin j σ τ hG' (hP' j hj) b
    rw [a1, a2]
  · have hG' : SameAnswers G σ τ := hall 0
    have hP' : ∀ i, SameAnswers (P i σ) σ τ := fun i => hall i.succ
    have hres : ∀ b, res (e b σ) σ = res (e b σ) τ := fun b => h2 _ _ fun i => hin i σ τ hG' (hP' i) b
    refine eq_of_blocks fun x y hxy => ?_
    -- the block of this place
    have hx := (σ x).isLt
    have hb : (σ x : ℕ) / m < n / m + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hx.le)
    set b : Fin (n / m + 1) := ⟨(σ x : ℕ) / m, hb⟩ with hbdef
    have b1 : (b : ℕ) * m ≤ σ x := Nat.div_mul_le_self _ _
    have b2 : (σ x : ℕ) < b * m + m := by
      have := Nat.lt_div_mul_add (a := (σ x : ℕ)) hm; exact this
    have hc : #(S b σ) ≤ w := by
      refine le_trans (cand_card (fun _ _ _ => Relation.TransGen.trans) σ (B := B) (fun W => ?_) _ _) hw
      convert hG σ W
    have c1 : x ∈ S b σ := mem_cand (fun _ _ => ans_lt) b1 b2
    have c2 : y ∈ S b σ := by
      have : y ∈ S b τ := mem_cand (fun _ _ => ans_lt) (hxy ▸ b1) (hxy ▸ b2)
      simpa only [hS, ans_eq hG'] using this
    obtain ⟨a, ha⟩ := emb_mem hwn hc c1
    obtain ⟨a', ha'⟩ := emb_mem hwn hc c2
    have d1 := res_lt (e b σ) σ a a'
    have d2 := res_lt (e b σ) τ a a'
    rw [← hres b] at d2
    have d3 : e b σ a = x := ha
    have d4 : e b σ a' = y := ha'
    rw [d3, d4] at d1 d2
    exact d1.symm.trans d2
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine add_le_add le_rfl ?_
    calc ∑ i, ((P i σ).edgeSet.ncard : ℝ) ≤ ∑ i, ∑ b, ((Q i (res (e b σ) σ)).edgeSet.ncard : ℝ) :=
          sum_le_sum fun i _ => by exact_mod_cast glue_edges _ _
      _ = ∑ b, ∑ i, ((Q i (res (e b σ) σ)).edgeSet.ncard : ℝ) := sum_comm
      _ ≤ ∑ _b : Fin (n / m + 1), u := sum_le_sum fun b _ => h3 _
      _ = _ := by simp

end Rounds
