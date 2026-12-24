import conjectures.berge_fulkerson_surfaces.Short

/-!
# Neighbours, and patches given by neighbours
-/

namespace BFS

open Finset Classical

variable {V : Type} [Fintype V]

/-- `x` and `y` are joined by an edge. -/
def Adj (G : Cubic V) (x y : V) : Prop := ∃ d : Dart V, d.1 = x ∧ (G.mate d).1 = y

theorem Adj.symm {G : Cubic V} {x y : V} (h : Adj G x y) : Adj G y x := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨G.mate d, h2, by rw [G.invol, h1]⟩

theorem Adj.ne {G : Cubic V} {c : ℕ} (M : Min G c) {x y : V} (h : Adj G x y) : x ≠ y := by
  obtain ⟨d, h1, h2⟩ := h
  rintro rfl
  exact no_loop M d (h2.trans h1.symm)

/-- The conditions on a patch that make it a simple graph with deleted edges. -/
structure Patch.Fine {n : ℕ} (P : Patch n) (SP : Fin n → Option (Fin 3)) : Prop where
  sym : ∀ p i q j, P.pm p i = some (q, j) → P.pm q j = some (p, i)
  simple : ∀ p i i' q j j', P.pm p i = some (q, j) → P.pm p i' = some (q, j') → i = i'
  del : ∀ p i, SP p = some i → ∃ q j, P.pm p i = some (q, j) ∧ SP q = some j

/-- A patch in `G`: different vertices, joined as in the patch. -/
theorem emb_of_adj {G : Cubic V} {c : ℕ} (M : Min G c) {n : ℕ} (P : Patch n) {SP : Fin n → Option (Fin 3)}
    (hP : P.Fine SP) (f : Fin n → V)
    (hf : Function.Injective f) (ha : ∀ p i q j, P.pm p i = some (q, j) → Adj G (f p) (f q)) :
    ∃ E : P.Emb G, E.f = f := by
  have key : ∀ p, ∃ g : Equiv.Perm (Fin 3), ∀ i q j, P.pm p i = some (q, j) → (G.mate (f p, g i)).1 = f q := by
    intro p
    let s : Finset (Fin 3) := univ.filter (fun i => ∃ q j, P.pm p i = some (q, j))
    have h1 : ∀ i, ∃ t : Fin 3, ∀ q j, P.pm p i = some (q, j) → (G.mate (f p, t)).1 = f q := by
      intro i
      by_cases h : ∃ q j, P.pm p i = some (q, j)
      · obtain ⟨q, j, h⟩ := h
        obtain ⟨⟨x, t⟩, d1, d2⟩ := ha p i q j h
        simp only at d1
        subst d1
        refine ⟨t, fun q' j' h' => ?_⟩
        rw [h] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        exact d2
      · exact ⟨0, fun q j h' => absurd ⟨q, j, h'⟩ h⟩
    choose t ht using h1
    have hinj : Set.InjOn t s := by
      intro i hi i' hi' h
      simp only [s, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hi'
      obtain ⟨q, j, hq⟩ := hi
      obtain ⟨q', j', hq'⟩ := hi'
      have a1 := ht i q j hq
      have a2 := ht i' q' j' hq'
      rw [h, a2] at a1
      have := hf a1
      subst this
      exact hP.simple p i i' _ _ _ hq hq'
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin 3) (t := (univ : Finset (Fin 3)))
      (by simp) (subset_univ (s.image t)) hinj
    refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun i q j h => ?_⟩
    have : (g i : Fin 3) = t i := hg i (by simp only [s, mem_filter, mem_univ, true_and]; exact ⟨q, j, h⟩)
    have e : (g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))) i = (g i : Fin 3) := rfl
    rw [e, this]
    exact ht i q j h
  choose g hg using key
  refine ⟨⟨f, hf, g, ?_⟩, rfl⟩
  intro p i q j h
  apply no_digon M
  · exact hg p i q j h
  · rw [G.invol]
    exact (hg q j p i (hP.sym p i q j h)).symm

/-- The deleted darts of a patch in `G`. -/
noncomputable def patchS {G : Cubic V} {n : ℕ} {P : Patch n} (E : P.Emb G) (SP : Fin n → Option (Fin 3)) :
    V → Option (Fin 3) := fun v => if h : ∃ p, E.f p = v then (SP h.choose).map (E.g h.choose) else none

theorem patchS_in {G : Cubic V} {n : ℕ} {P : Patch n} (E : P.Emb G) (SP : Fin n → Option (Fin 3)) (p : Fin n) :
    patchS E SP (E.f p) = (SP p).map (E.g p) := by
  have h : ∃ q, E.f q = E.f p := ⟨p, rfl⟩
  have h2 : h.choose = p := E.inj h.choose_spec
  unfold patchS
  rw [dif_pos h, h2]

theorem patchS_out {G : Cubic V} {n : ℕ} {P : Patch n} (E : P.Emb G) (SP : Fin n → Option (Fin 3)) (v : V)
    (hv : v ∉ Set.range E.f) : patchS E SP v = none := by
  unfold patchS
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact hv ⟨p, hp⟩

theorem patchS_iff {G : Cubic V} {n : ℕ} {P : Patch n} (E : P.Emb G) (SP : Fin n → Option (Fin 3)) (d : Dart V) :
    patchS E SP d.1 = some d.2 ↔ ∃ p i, SP p = some i ∧ d = (E.f p, E.g p i) := by
  constructor
  · intro h
    by_cases hd : d.1 ∈ Set.range E.f
    · obtain ⟨p, hp⟩ := hd
      rw [← hp, patchS_in, Option.map_eq_some_iff] at h
      obtain ⟨i, h1, h2⟩ := h
      exact ⟨p, i, h1, Prod.ext hp.symm h2.symm⟩
    · rw [patchS_out E SP _ hd] at h
      exact absurd h (by simp)
  · rintro ⟨p, i, h1, rfl⟩
    simp only
    rw [patchS_in, h1]
    rfl

theorem patchS_mate {G : Cubic V} {n : ℕ} {P : Patch n} {SP : Fin n → Option (Fin 3)} (hP : P.Fine SP)
    (E : P.Emb G) (d : Dart V) (h : patchS E SP d.1 = some d.2) :
    patchS E SP (G.mate d).1 = some (G.mate d).2 := by
  rw [patchS_iff] at h ⊢
  obtain ⟨p, i, h1, rfl⟩ := h
  obtain ⟨q, j, h2, h3⟩ := hP.del p i h1
  exact ⟨q, j, h3, E.edge p i q j h2⟩

theorem patchS_card {G : Cubic V} {n : ℕ} {P : Patch n} {SP : Fin n → Option (Fin 3)} (E : P.Emb G) :
    (dels (patchS E SP)).card ≤ (univ.filter fun p => SP p ≠ none).card := by
  have : dels (patchS E SP) ⊆ (univ.filter fun p => SP p ≠ none).image
      (fun p => (E.f p, E.g p ((SP p).getD 0))) := by
    intro d hd
    rw [mem_dels, patchS_iff] at hd
    obtain ⟨p, i, h1, rfl⟩ := hd
    rw [mem_image]
    exact ⟨p, by simp [h1], by simp [h1]⟩
  exact (card_le_card this).trans card_image_le

/-- One or two edges of a patch in a smallest graph can be deleted. -/
theorem patch_del {G : Cubic V} {c : ℕ} (M : Min G c) {n : ℕ} {P : Patch n} {SP : Fin n → Option (Fin 3)}
    (hP : P.Fine SP) (E : P.Emb G) (h1 : ∃ p, SP p ≠ none)
    (h2 : (univ.filter fun p => SP p ≠ none).card ≤ 4) : G.DelBF (patchS E SP) := by
  refine del_small M _ (patchS_mate hP E) ?_ ((patchS_card E).trans h2)
  obtain ⟨p, hp⟩ := h1
  refine ⟨E.f p, ?_⟩
  rw [patchS_in]
  simpa using hp

/-- What the finite check says about a patch: a graph that contains it has the six matchings as soon as the
graph without the edges `SP` of the patch has a colouring. -/
def Patch.Red {n : ℕ} (P : Patch n) (SP : Fin n → Option (Fin 3)) : Prop :=
  ∀ (W : Type) [Fintype W] (G : Cubic W) (E : P.Emb G) (S : W → Option (Fin 3)),
    (∀ p, S (E.f p) = (SP p).map (E.g p)) → (∀ v, v ∉ Set.range E.f → S v = none) → G.DelBF S → G.BF

/-- So such a patch is not in a smallest graph. -/
theorem not_patch {G : Cubic V} {c : ℕ} (M : Min G c) {n : ℕ} {P : Patch n} {SP : Fin n → Option (Fin 3)}
    (hP : P.Fine SP) (hR : P.Red SP) (h1 : ∃ p, SP p ≠ none)
    (h2 : (univ.filter fun p => SP p ≠ none).card ≤ 4) (f : Fin n → V) (hf : Function.Injective f)
    (ha : ∀ p i q j, P.pm p i = some (q, j) → Adj G (f p) (f q)) : False := by
  obtain ⟨E, rfl⟩ := emb_of_adj M P hP f hf ha
  exact M.nbf (hR V G E (patchS E SP) (patchS_in E SP) (patchS_out E SP) (patch_del M hP E h1 h2))

end BFS
