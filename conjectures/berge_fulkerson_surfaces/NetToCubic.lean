import conjectures.berge_fulkerson_surfaces.NetContract

/-!
# A net without vertices of degree 2 is a cubic graph with labelled corners
-/

namespace BFS

open Finset Classical

/-- Corner labels as in `Cubic.Faces`, with `2 c` labels missing. -/
def Cubic.FacesC {V : Type} (G : Cubic V) [Fintype V] (c : ℕ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (face : V × Fin 3 → F), Function.Surjective face ∧
    (∀ d : Dart V, s(face (d.1, d.2 + 1), face (d.1, d.2 + 2)) =
      s(face ((G.mate d).1, (G.mate d).2 + 1), face ((G.mate d).1, (G.mate d).2 + 2))) ∧
    Fintype.card V ≤ 2 * Fintype.card F + 2 * c

/-- All cubic graphs of the class with fewer than `n` vertices have the six matchings. -/
def Smaller (c n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : Cubic W), Fintype.card W < n → G.TwoConn → G.FacesC c → G.BF

section
variable {D V L : Type} [Fintype V] [Fintype L] {S : Finset D} {a : D → D} {v : D → V} {lam : D → Sym2 L}

/-- The type of the vertices of degree 3. -/
abbrev W3 (S : Finset D) (v : D → V) : Type := {x : V // (star S v x).card = 3}

noncomputable def eF (w : W3 S v) : star S v w.1 ≃ Fin 3 := Finset.equivFinOfCardEq w.2

/-- The darts of the net are the darts of the cubic graph. -/
noncomputable def eD (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) : W3 S v × Fin 3 ≃ {d : D // d ∈ S} where
  toFun := fun z => ⟨((eF z.1).symm z.2).1, (mem_star.mp ((eF z.1).symm z.2).2).1⟩
  invFun := fun d => (⟨v d.1, h3 d.1 d.2⟩, eF ⟨v d.1, h3 d.1 d.2⟩ ⟨d.1, mem_star.mpr ⟨d.2, rfl⟩⟩)
  left_inv := by
    rintro ⟨⟨x, hx⟩, i⟩
    have h := (mem_star.mp ((eF ⟨x, hx⟩).symm i).2).2
    simp only at h
    ext
    · exact h
    · simp only
      have : ∀ (y : V) (hy : (star S v y).card = 3) (e : star S v x) (he : e.1 ∈ star S v y), y = x →
          (eF ⟨y, hy⟩ ⟨e.1, he⟩) = eF ⟨x, hx⟩ e := by
        rintro y hy e he rfl
        rfl
      rw [this _ _ _ _ h, Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨d, hd⟩
    simp

theorem eD_v (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) (z : W3 S v × Fin 3) : v (eD h3 z).1 = z.1.1 :=
  (mem_star.mp ((eF z.1).symm z.2).2).2

/-- The cubic graph of a net without vertices of degree 2. -/
noncomputable def toCubic (N : Net S a v lam) (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) : Cubic (W3 S v) where
  mate := fun z => (eD h3).symm ⟨a (eD h3 z).1, N.mem _ (eD h3 z).2⟩
  invol := by
    intro z
    simp [N.inv]
  ne := by
    intro z h
    have := congrArg (eD h3) h
    rw [Equiv.apply_symm_apply] at this
    exact N.ne _ (congrArg Subtype.val this)

theorem eD_mate (N : Net S a v lam) (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) (z : W3 S v × Fin 3) :
    (eD h3 ((toCubic N h3).mate z)).1 = a (eD h3 z).1 := by
  simp [toCubic]

theorem toCubic_conn (N : Net S a v lam) (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) (C : Con S a v) :
    (toCubic N h3).TwoConn := by
  intro X hX hX'
  let A : Set V := {x | ∃ h, (⟨x, h⟩ : W3 S v) ∈ X}
  have hA : ∀ z : W3 S v × Fin 3, v (eD h3 z).1 ∈ A ↔ z.1 ∈ X := by
    intro z
    rw [show v (eD h3 z).1 = z.1.1 from eD_v h3 z]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.1.2, h⟩⟩
  have h1 : ∃ d ∈ S, v d ∈ A := by
    obtain ⟨w, hw⟩ := hX
    exact ⟨(eD h3 (w, 0)).1, (eD h3 (w, 0)).2, (hA (w, 0)).mpr hw⟩
  have h2 : ∃ d ∈ S, v d ∉ A := by
    obtain ⟨w, hw⟩ : ∃ w, w ∉ X := by
      by_contra h
      push Not at h
      exact hX' (eq_univ_iff_forall.mpr h)
    exact ⟨(eD h3 (w, 0)).1, (eD h3 (w, 0)).2, fun h => hw ((hA (w, 0)).mp h)⟩
  refine le_trans (C A h1 h2) ?_
  refine card_le_card_of_surjOn (fun z => (eD h3 z).1) ?_
  intro d hd
  rw [mem_coe, mem_cut] at hd
  refine ⟨(eD h3).symm ⟨d, hd.1⟩, ?_, by simp⟩
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
  have e1 : (eD h3 ((eD h3).symm ⟨d, hd.1⟩)).1 = d := by simp
  rw [← hA, ← hA, eD_mate, e1]
  exact hd.2

theorem star_eD (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) (w : W3 S v) :
    star S v w.1 = {(eD h3 (w, 0)).1, (eD h3 (w, 1)).1, (eD h3 (w, 2)).1} := by
  ext d
  simp only [mem_star, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hd, hv⟩
    obtain ⟨⟨w', i⟩, hz⟩ := (eD h3).surjective ⟨d, hd⟩
    have hw : w' = w := by
      apply Subtype.ext
      have := eD_v h3 (w', i)
      rw [hz] at this
      exact this.symm.trans hv
    subst hw
    have : d = (eD h3 (w', i)).1 := by rw [hz]
    rw [this]
    fin_cases i <;> simp
  · rintro (h | h | h) <;> rw [h] <;> exact ⟨(eD h3 _).2, eD_v h3 _⟩

theorem eD_ne (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) (w : W3 S v) {i j : Fin 3} (h : i ≠ j) :
    (eD h3 (w, i)).1 ≠ (eD h3 (w, j)).1 := by
  intro h'
  have := (eD h3).injective (Subtype.ext h')
  simp at this
  exact h this

theorem card_W3 : Fintype.card (W3 S v) = (cub S v).card := by
  rw [Fintype.card_subtype]
  rfl

theorem toCubic_faces (N : Net S a v lam) (h3 : ∀ d ∈ S, (star S v (v d)).card = 3) {c : ℕ}
    (hc : (cub S v).card ≤ 2 * (used S lam).card + 2 * c) : (toCubic N h3).FacesC c := by
  have key : ∀ w : W3 S v, ∃ f : Fin 3 → L, ∀ i, lam (eD h3 (w, i)).1 = s(f (i + 1), f (i + 2)) := by
    intro w
    obtain ⟨i, j, k, h1, h2, h3'⟩ := N.lam3 _ _ _ (eD_ne h3 w (by decide : (0 : Fin 3) ≠ 1))
      (eD_ne h3 w (by decide : (0 : Fin 3) ≠ 2)) (eD_ne h3 w (by decide : (1 : Fin 3) ≠ 2)) w.1 (star_eD h3 w)
    refine ⟨![i, j, k], fun t => ?_⟩
    fin_cases t
    · simpa using h1
    · simpa [Sym2.eq_swap] using h2
    · simpa using h3'
  choose f hf using key
  have hmem : ∀ z : W3 S v × Fin 3, f z.1 z.2 ∈ used S lam := by
    rintro ⟨w, i⟩
    simp only [used, mem_filter, mem_univ, true_and]
    refine ⟨(eD h3 (w, i + 1)).1, (eD h3 (w, i + 1)).2, ?_⟩
    rw [hf, show i + 1 + 2 = i by fin_cases i <;> rfl]
    simp
  refine ⟨{l // l ∈ used S lam}, inferInstance, fun z => ⟨f z.1 z.2, hmem z⟩, ?_, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    have hl' := hl
    simp only [used, mem_filter, mem_univ, true_and] at hl'
    obtain ⟨d, hd, h⟩ := hl'
    obtain ⟨⟨w, i⟩, hz⟩ := (eD h3).surjective ⟨d, hd⟩
    have : d = (eD h3 (w, i)).1 := by rw [hz]
    rw [this, hf, Sym2.mem_iff] at h
    rcases h with h | h
    · exact ⟨(w, i + 1), Subtype.ext h.symm⟩
    · exact ⟨(w, i + 2), Subtype.ext h.symm⟩
  · intro z
    have h1 := hf z.1 z.2
    have h2 := hf ((toCubic N h3).mate z).1 ((toCubic N h3).mate z).2
    have h3' : lam (eD h3 ((toCubic N h3).mate z)).1 = lam (eD h3 z).1 := by
      rw [eD_mate]
      exact N.lama _ (eD h3 z).2
    have h4 : s(f z.1 (z.2 + 1), f z.1 (z.2 + 2)) = s(f ((toCubic N h3).mate z).1
        (((toCubic N h3).mate z).2 + 1), f ((toCubic N h3).mate z).1 (((toCubic N h3).mate z).2 + 2)) := by
      rw [← h1, ← h2]
      exact h3'.symm
    rw [Sym2.eq_iff] at h4 ⊢
    simpa [Subtype.ext_iff] using h4
  · rw [card_W3, Fintype.card_coe]
    exact hc

theorem toCubic_col (N : Net S a v lam) (h3 : ∀ d ∈ S, (star S v (v d)).card = 3)
    (h : (toCubic N h3).BF) : Colourable S a v := by
  obtain ⟨M, h1, h2, h4⟩ := h
  let c : D → Finset (Fin 6) := fun d => if hd : d ∈ S then M ((eD h3).symm ⟨d, hd⟩) else ∅
  have hc : ∀ z, c (eD h3 z).1 = M z := by
    intro z
    have : (⟨(eD h3 z).1, (eD h3 z).2⟩ : {d // d ∈ S}) = eD h3 z := rfl
    simp only [c, (eD h3 z).2, dite_true, this, Equiv.symm_apply_apply]
  have hz : ∀ d ∈ S, ∃ z, d = (eD h3 z).1 := by
    intro d hd
    obtain ⟨z, hz⟩ := (eD h3).surjective ⟨d, hd⟩
    exact ⟨z, by rw [hz]⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨z, rfl⟩ := hz d hd
    rw [hc]
    exact h2 z
  · intro d hd
    obtain ⟨z, rfl⟩ := hz d hd
    rw [← eD_mate N h3, hc, hc]
    exact h1 z
  · intro x _
    by_cases hx : (star S v x).card = 3
    · rw [vok_three (eD_ne h3 ⟨x, hx⟩ (by decide : (0 : Fin 3) ≠ 1))
        (eD_ne h3 ⟨x, hx⟩ (by decide : (0 : Fin 3) ≠ 2)) (eD_ne h3 ⟨x, hx⟩ (by decide : (1 : Fin 3) ≠ 2))
        (star_eD h3 ⟨x, hx⟩)]
      · rw [hc, hc, hc]
        exact ⟨h4 _ _ _ (by decide), h4 _ _ _ (by decide), h4 _ _ _ (by decide)⟩
      all_goals rw [hc]; exact h2 _
    · have : star S v x = ∅ := by
        by_contra hne
        obtain ⟨d, hd⟩ := nonempty_iff_ne_empty.mpr hne
        rw [mem_star] at hd
        exact hx (hd.2 ▸ h3 d hd.1)
      intro i
      rw [this]
      simp

end

/-- Every net of the class with few vertices of degree 3 has a colouring. -/
theorem net_col {D V L : Type} [Fintype V] [Fintype L] {a : D → D} {lam : D → Sym2 L} {c n : ℕ}
    (hn : Smaller c n) : ∀ (m : ℕ) (S : Finset D) (v : D → V), S.card = m → Net S a v lam → Con S a v →
      (cub S v).card < n → (cub S v).card ≤ 2 * (used S lam).card + 2 * c → Colourable S a v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S v hm N C h1 h2
    by_cases h : ∀ d ∈ S, (star S v (v d)).card = 3
    · exact toCubic_col N h (hn _ _ (by rw [card_W3]; exact h1) (toCubic_conn N h C) (toCubic_faces N h h2))
    · push Not at h
      obtain ⟨d, hd, h⟩ := h
      rcases step_two N C ((N.deg d hd).resolve_right h) with h' | ⟨S', v', e1, e2, e3, e4, e5, e6⟩
      · exact h'
      · exact e6 (ih S'.card (hm ▸ e1) S' v' rfl e2 e3 (e5 ▸ h1) (by rw [e4, e5]; exact h2))

end BFS
