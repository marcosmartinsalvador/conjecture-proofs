import conjectures.berge_fulkerson_surfaces.Defs
import conjectures.berge_fulkerson_surfaces.Pairing

/-!
Labellings of the part of `G` outside a patch, and what can be done with them: exchanging the names of the colours, turning the patch by a
symmetry, and switching two colours along paths (three disjoint pairs of colours at once).
-/

namespace BFS

open Finset

variable {V : Type}

/-- A patch with its ends in a fixed order. -/
structure Frame (n k : ℕ) where
  P : Patch n
  en : Fin k → Fin n × Fin 3
  symm : ∀ p i q j, P.pm p i = some (q, j) → P.pm q j = some (p, i)
  out : ∀ p i, P.pm p i = none ↔ ∃ e, en e = (p, i)
  inj : ∀ e e', en e = en e' → e = e'

/-- the dart of `G` that the dart `x` of the patch goes to -/
def Patch.Emb.d {n : ℕ} {P : Patch n} {G : Cubic V} (E : P.Emb G) (x : Fin n × Fin 3) : Dart V := (E.f x.1, E.g x.1 x.2)

theorem Patch.Emb.d_inj {n : ℕ} {P : Patch n} {G : Cubic V} (E : P.Emb G) {x y : Fin n × Fin 3} (h : E.d x = E.d y) : x = y := by
  obtain ⟨p, i⟩ := x; obtain ⟨q, j⟩ := y
  simp only [Patch.Emb.d, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := E.inj h1
  subst h1
  rw [(E.g p).injective h2]

/-- The dart belongs to an inner edge of the patch. -/
def Patch.Emb.Inner {n : ℕ} {P : Patch n} {G : Cubic V} (E : P.Emb G) (d : Dart V) : Prop := ∃ x : Fin n × Fin 3, d = E.d x ∧ P.pm x.1 x.2 ≠ none

variable {n k : ℕ} {F : Frame n k} {G : Cubic V}

theorem inner_mate (E : F.P.Emb G) (d : Dart V) (h : E.Inner (G.mate d)) : E.Inner d := by
  obtain ⟨⟨p, i⟩, h1, h2⟩ := h
  obtain ⟨⟨q, j⟩, hq⟩ := Option.ne_none_iff_exists'.1 h2
  have h3 := E.edge p i q j hq
  refine ⟨(q, j), ?_, ?_⟩
  · rw [← G.invol d, h1]; exact h3
  · simp only at hq ⊢; rw [F.symm _ _ _ _ hq]; simp

theorem inner_mate_iff (E : F.P.Emb G) (d : Dart V) : E.Inner (G.mate d) ↔ E.Inner d :=
  ⟨inner_mate E d, fun h => inner_mate E _ (by rwa [G.invol])⟩

theorem end_not_inner (E : F.P.Emb G) (e : Fin k) : ¬ E.Inner (E.d (F.en e)) := by
  rintro ⟨x, h1, h2⟩
  rw [← E.d_inj h1] at h2
  exact h2 ((F.out _ _).2 ⟨e, rfl⟩)

/-- A dart at a patch vertex that is not inner is an end. -/
theorem end_of_not_inner (E : F.P.Emb G) (d : Dart V) (h : ¬ E.Inner d) (hv : d.1 ∈ Set.range E.f) : ∃ e, d = E.d (F.en e) := by
  obtain ⟨p, hp⟩ := hv
  have hd : d = E.d (p, (E.g p).symm d.2) := by
    simp only [Patch.Emb.d, Equiv.apply_symm_apply, hp]
  by_cases h2 : F.P.pm p ((E.g p).symm d.2) = none
  · obtain ⟨e, he⟩ := (F.out _ _).1 h2
    exact ⟨e, by rw [he]; exact hd⟩
  · exact absurd ⟨_, hd, h2⟩ h

/-- `M d c`: the colour `c` is on the edge of the dart `d`. All is right outside the inner edges of the patch and at the vertices outside it. -/
structure Outer (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) : Prop where
  mate : ∀ d, ¬ E.Inner d → M (G.mate d) = M d
  card : ∀ d, ¬ E.Inner d → (univ.filter fun c => M d c = true).card = 2
  vtx : ∀ v, v ∉ Set.range E.f → ∀ c, ∃ i, ∀ j, M (v, j) c = true ↔ j = i

/-- The colours of a pair. -/
def fst2 (z : Fin 3) : Fin 6 := ⟨2 * z.val, by omega⟩
def snd2 (z : Fin 3) : Fin 6 := ⟨2 * z.val + 1, by omega⟩
/-- The pair of a colour: 0,1 | 2,3 | 4,5. -/
def half (c : Fin 6) : Fin 3 := ⟨c.val / 2, by omega⟩

theorem half_cases (c : Fin 6) : c = fst2 (half c) ∨ c = snd2 (half c) := by revert c; decide
theorem half_fst (z : Fin 3) : half (fst2 z) = z := by revert z; decide
theorem half_snd (z : Fin 3) : half (snd2 z) = z := by revert z; decide

theorem card_switch : ∀ (m : Fin 6 → Bool) (w : Fin 3 → Bool), (∀ z, w z = true → m (fst2 z) ≠ m (snd2 z)) →
    (univ.filter fun c => m c = true).card = 2 → (univ.filter fun c => (m c ^^ w (half c)) = true).card = 2 := by decide +kernel

theorem vtx_switch : ∀ (a b : Fin 3) (w : Fin 3 → Bool), (∀ i, w i = true → decide (i = a) ≠ decide (i = b)) → (a ≠ b → w a = w b) →
    ∃ i, ∀ j, (decide (j = a) ^^ w j) = true ↔ j = i := by decide +kernel

/-- Exactly one of the two colours of the pair `z` is on `d`. -/
def Kem (M : Dart V → Fin 6 → Bool) (z : Fin 3) (d : Dart V) : Prop := M d (fst2 z) ≠ M d (snd2 z)

/-- The paths of two colours outside the patch. -/
theorem kempe [Finite V] (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) (hM : Outer E M) (z : Fin 3) :
    ∃ π : Fin k → Fin k, (∀ e, Kem M z (E.d (F.en e)) → Kem M z (E.d (F.en (π e))) ∧ π e ≠ e ∧ π (π e) = e) ∧
      ∀ S : Fin k → Prop, (∀ e, Kem M z (E.d (F.en e)) → (S (π e) ↔ S e)) →
        ∃ K : Dart V → Prop, (∀ d, K d → ¬ E.Inner d ∧ Kem M z d) ∧ (∀ d, K (G.mate d) ↔ K d) ∧
          (∀ v, v ∉ Set.range E.f → ∀ i j, Kem M z (v, i) → Kem M z (v, j) → (K (v, i) ↔ K (v, j))) ∧
          ∀ e, Kem M z (E.d (F.en e)) → (K (E.d (F.en e)) ↔ S e) := by
  classical
  have hpos : ∀ v c, ∃ i : Fin 3, v ∉ Set.range E.f → ∀ j, M (v, j) c = true ↔ j = i := by
    intro v c
    by_cases hv : v ∈ Set.range E.f
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨i, hi⟩ := hM.vtx v hv c
      exact ⟨i, fun _ => hi⟩
  choose pos hpos using hpos
  -- at an outer vertex the darts with exactly one of the two colours are `pos a` and `pos b`, if these are different
  have hk : ∀ v, v ∉ Set.range E.f → ∀ i, Kem M z (v, i) ↔
      (pos v (fst2 z) ≠ pos v (snd2 z) ∧ (i = pos v (fst2 z) ∨ i = pos v (snd2 z))) := by
    intro v hv i
    have h1 := hpos v (fst2 z) hv i
    have h2 := hpos v (snd2 z) hv i
    unfold Kem
    rw [Ne, Bool.eq_iff_iff, h1, h2]
    constructor
    · intro h
      constructor
      · intro h3; rw [h3] at h; exact h Iff.rfl
      · by_contra h3; push Not at h3; exact h ⟨fun h4 => absurd h4 h3.1, fun h4 => absurd h4 h3.2⟩
    · rintro ⟨h3, h4 | h4⟩ h5
      · exact h3 (h4.symm.trans (h5.1 h4))
      · exact h3 ((h5.2 h4).symm.trans h4)
  let X := {d : Dart V // ¬ E.Inner d ∧ Kem M z d}
  have ρ0 : ∀ d : Dart V, ¬ E.Inner d ∧ Kem M z d → ¬ E.Inner (G.mate d) ∧ Kem M z (G.mate d) := by
    rintro d ⟨h1, h2⟩
    refine ⟨fun h => h1 (inner_mate E d h), ?_⟩
    unfold Kem; rw [hM.mate d h1]; exact h2
  let ρ : X → X := fun d => ⟨G.mate d.1, ρ0 d.1 d.2⟩
  let s0 : Dart V → Dart V := fun d => if d.1 ∈ Set.range E.f then d else
    (d.1, if d.2 = pos d.1 (fst2 z) then pos d.1 (snd2 z) else pos d.1 (fst2 z))
  have s1 : ∀ d, (s0 d).1 = d.1 := by intro d; simp only [s0]; split_ifs <;> rfl
  have σ0 : ∀ d : Dart V, ¬ E.Inner d ∧ Kem M z d → ¬ E.Inner (s0 d) ∧ Kem M z (s0 d) := by
    rintro ⟨v, i⟩ ⟨h1, h2⟩
    by_cases hv : v ∈ Set.range E.f
    · simp only [s0, hv, if_true]; exact ⟨h1, h2⟩
    · constructor
      · rintro ⟨x, h3, -⟩
        apply hv; refine ⟨x.1, ?_⟩
        have := congrArg Prod.fst h3
        rw [s1] at this; exact this.symm
      · simp only [s0, hv, if_false]
        have h3 := (hk v hv i).1 h2
        rw [hk v hv]
        refine ⟨h3.1, ?_⟩
        split_ifs
        · right; rfl
        · left; rfl
  let σ : X → X := fun d => ⟨s0 d.1, σ0 d.1 d.2⟩
  have hσfix : ∀ x : X, σ x = x ↔ x.1.1 ∈ Set.range E.f := by
    rintro ⟨⟨v, i⟩, h1, h2⟩
    rw [Subtype.ext_iff]
    change s0 (v, i) = (v, i) ↔ v ∈ Set.range E.f
    by_cases hv : v ∈ Set.range E.f
    · simp only [s0, hv, if_true]
    · simp only [s0, hv, if_false, iff_false, Prod.mk.injEq, true_and]
      have h3 := (hk v hv i).1 h2
      split_ifs with h4
      · intro h5; exact h3.1 (h4.symm.trans h5.symm)
      · intro h5; exact h4 h5.symm
  have hσ : ∀ x, σ (σ x) = x := by
    rintro ⟨⟨v, i⟩, h1, h2⟩
    apply Subtype.ext
    change s0 (s0 (v, i)) = (v, i)
    by_cases hv : v ∈ Set.range E.f
    · simp only [s0, hv, if_true]
    · have h3 := (hk v hv i).1 h2
      simp only [s0, hv, if_false, Prod.mk.injEq, true_and]
      by_cases h4 : i = pos v (fst2 z)
      · simp only [h4, if_true, if_neg (Ne.symm h3.1)]
      · simp only [h4, if_false, if_true]
        rcases h3.2 with h5 | h5
        · exact absurd h5 h4
        · exact h5.symm
  have hρ : ∀ x, ρ (ρ x) = x := fun x => Subtype.ext (G.invol x.1)
  have hne : ∀ x, ρ x ≠ x := fun x h => G.ne x.1 (congrArg Subtype.val h)
  obtain ⟨π, hπ, hS⟩ := exists_pairing ρ σ hρ hσ hne
  -- the ends
  let en : ∀ e, Kem M z (E.d (F.en e)) → X := fun e he => ⟨E.d (F.en e), end_not_inner E e, he⟩
  have hen : ∀ e he, σ (en e he) = en e he := fun e he => (hσfix _).2 ⟨_, rfl⟩
  have hex : ∀ e : Fin k, ∃ e' : Fin k, ∀ he : Kem M z (E.d (F.en e)), (π (en e he)).1 = E.d (F.en e') := by
    intro e
    by_cases he : Kem M z (E.d (F.en e))
    · obtain ⟨e', h'⟩ := end_of_not_inner E (π (en e he)).1 (π (en e he)).2.1 ((hσfix _).1 (hπ _ (hen e he)).1)
      exact ⟨e', fun _ => h'⟩
    · exact ⟨e, fun h => absurd h he⟩
  choose q hq using hex
  have hq1 : ∀ e, Kem M z (E.d (F.en e)) → Kem M z (E.d (F.en (q e))) := by
    intro e he; rw [← hq e he]; exact (π (en e he)).2.2
  have hq2 : ∀ e (he : Kem M z (E.d (F.en e))), π (en e he) = en (q e) (hq1 e he) := fun e he => Subtype.ext (hq e he)
  refine ⟨q, fun e he => ⟨hq1 e he, ?_, ?_⟩, ?_⟩
  · intro h
    apply (hπ _ (hen e he)).2.1
    apply Subtype.ext
    rw [hq e he, h]
  · have h1 := (hπ _ (hen e he)).2.2
    rw [hq2 e he, hq2 (q e) (hq1 e he)] at h1
    exact F.inj _ _ (E.d_inj (congrArg Subtype.val h1))
  · intro S hSq
    obtain ⟨K, k1, k2, k3⟩ := hS (fun x => ∃ e, x.1 = E.d (F.en e) ∧ S e) (by
      intro x hx
      obtain ⟨e, he⟩ := end_of_not_inner E x.1 x.2.1 ((hσfix x).1 hx)
      have hke : Kem M z (E.d (F.en e)) := by rw [← he]; exact x.2.2
      have hxe : x = en e hke := Subtype.ext he
      subst hxe
      rw [hq2 e hke]
      constructor
      · rintro ⟨e', h1, h2⟩
        have : q e = e' := F.inj _ _ (E.d_inj h1)
        subst this
        exact ⟨e, rfl, (hSq e hke).1 h2⟩
      · rintro ⟨e', h1, h2⟩
        have : e = e' := F.inj _ _ (E.d_inj h1)
        subst this
        exact ⟨q e, rfl, (hSq e hke).2 h2⟩)
    refine ⟨fun d => ∃ h, K ⟨d, h⟩, fun d ⟨h, _⟩ => h, ?_, ?_, ?_⟩
    · intro d
      constructor
      · rintro ⟨h, h1⟩
        have h2 := ρ0 _ h
        rw [G.invol] at h2
        refine ⟨h2, ?_⟩
        rw [← k1]; exact h1
      · rintro ⟨h, h1⟩
        exact ⟨ρ0 _ h, (k1 ⟨d, h⟩).2 h1⟩
    · intro v hv
      -- it is enough to go from `pos a` to `pos b`
      have main : ∀ i j, Kem M z (v, i) → Kem M z (v, j) → (∃ h, K ⟨(v, i), h⟩) → ∃ h, K ⟨(v, j), h⟩ := by
        rintro i j hi hj ⟨h, h1⟩
        by_cases hij : i = j
        · subst hij; exact ⟨h, h1⟩
        · have a1 := (hk v hv i).1 hi
          have a2 := (hk v hv j).1 hj
          have h2 : s0 (v, i) = (v, j) := by
            simp only [s0, hv, if_false, Prod.mk.injEq, true_and]
            split_ifs with h4
            · rcases a2.2 with h5 | h5
              · exact absurd (h4.trans h5.symm) hij
              · exact h5.symm
            · rcases a2.2 with h5 | h5
              · exact h5.symm
              · rcases a1.2 with h6 | h6
                · exact absurd h6 h4
                · exact absurd (h6.trans h5.symm) hij
          have h3 := σ0 _ h
          rw [h2] at h3
          refine ⟨h3, ?_⟩
          have h4 := (k2 ⟨(v, i), h⟩).2 h1
          have h5 : σ ⟨(v, i), h⟩ = ⟨(v, j), h3⟩ := Subtype.ext h2
          rwa [h5] at h4
      exact fun i j hi hj => ⟨main i j hi hj, main j i hj hi⟩
    · intro e he
      have h1 := k3 (en e he) (hen e he)
      constructor
      · rintro ⟨h, h2⟩
        obtain ⟨e', h3, h4⟩ := h1.1 h2
        rwa [F.inj _ _ (E.d_inj h3)]
      · intro h
        exact ⟨(en e he).2, h1.2 ⟨e, rfl, h⟩⟩

/-- Switching three disjoint pairs of colours at once. -/
theorem switch [Finite V] (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) (hM : Outer E M) :
    ∃ π : Fin 3 → Fin k → Fin k,
      (∀ z e, Kem M z (E.d (F.en e)) → Kem M z (E.d (F.en (π z e))) ∧ π z e ≠ e ∧ π z (π z e) = e) ∧
      ∀ S : Fin 3 → Fin k → Bool, (∀ z e, S z e = true → Kem M z (E.d (F.en e))) →
        (∀ z e, Kem M z (E.d (F.en e)) → S z (π z e) = S z e) →
        ∃ M', Outer E M' ∧ ∀ e c, M' (E.d (F.en e)) c = (M (E.d (F.en e)) c ^^ S (half c) e) := by
  classical
  choose π h1 h2 using fun z => kempe E M hM z
  refine ⟨π, fun z e => h1 z e, ?_⟩
  intro S hS1 hS2
  choose K k1 k2 k3 k4 using fun z => h2 z (fun e => S z e = true) (fun e he => by rw [hS2 z e he])
  refine ⟨fun d c => M d c ^^ decide (K (half c) d), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d hd
    funext c
    simp only [hM.mate d hd, k2]
  · intro d hd
    exact card_switch (M d) (fun z => decide (K z d)) (fun z hz => (k1 z d (of_decide_eq_true hz)).2) (hM.card d hd)
  · intro v hv c
    obtain ⟨a, ha⟩ := hM.vtx v hv (fst2 (half c))
    obtain ⟨b, hb⟩ := hM.vtx v hv (snd2 (half c))
    have ha' : ∀ j, M (v, j) (fst2 (half c)) = decide (j = a) := fun j => by rw [Bool.eq_iff_iff, ha, decide_eq_true_iff]
    have hb' : ∀ j, M (v, j) (snd2 (half c)) = decide (j = b) := fun j => by rw [Bool.eq_iff_iff, hb, decide_eq_true_iff]
    have hw : ∀ i, decide (K (half c) (v, i)) = true → decide (i = a) ≠ decide (i = b) := by
      intro i hi
      have := (k1 _ _ (of_decide_eq_true hi)).2
      unfold Kem at this
      rwa [ha', hb'] at this
    have hab : a ≠ b → decide (K (half c) (v, a)) = decide (K (half c) (v, b)) := by
      intro hne
      have : K (half c) (v, a) ↔ K (half c) (v, b) := by
        apply k3 _ v hv
        · unfold Kem; rw [ha', hb']; simp [hne]
        · unfold Kem; rw [ha', hb']; simp [Ne.symm hne]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; exact this
    rcases half_cases c with h | h
    · obtain ⟨i, hi⟩ := vtx_switch a b (fun i => decide (K (half c) (v, i))) hw hab
      refine ⟨i, fun j => ?_⟩
      rw [← hi j, ← ha' j, ← h]
    · obtain ⟨i, hi⟩ := vtx_switch b a (fun i => decide (K (half c) (v, i))) (fun i hi => (hw i hi).symm) (fun hne => (hab hne.symm).symm)
      refine ⟨i, fun j => ?_⟩
      rw [← hi j, ← hb' j, ← h]
  · intro e c
    simp only
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h; exact (k4 _ e (k1 _ _ h).2).1 h
    · intro h; exact (k4 _ e (hS1 _ e h)).2 h

end BFS
