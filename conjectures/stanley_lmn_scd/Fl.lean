import conjectures.stanley_lmn_scd.Legs

/-!
# States with tokens
-/

namespace StanleyLmn

open Finset

variable {m n : ℕ} {ι : Type*} [Fintype ι]

/-- a set of tokens and the rest -/
noncomputable def spl {α : Type*} (y : ι → α) (hy : Function.Injective y) :
    ι ⊕ {w : α // ∀ o, w ≠ y o} ≃ α :=
  Equiv.ofBijective (Sum.elim y Subtype.val) (by
    constructor
    · rintro (o | w) (o' | w') h
      · rw [hy h]
      · exact absurd h.symm (w'.2 o)
      · exact absurd h (w.2 o')
      · rw [Subtype.ext h]
    · intro w
      by_cases h : ∃ o, w = y o
      · obtain ⟨o, rfl⟩ := h; exact ⟨Sum.inl o, rfl⟩
      · push Not at h; exact ⟨Sum.inr ⟨w, h⟩, rfl⟩)

theorem spl_inl {α : Type*} (y : ι → α) (hy : Function.Injective y) (o : ι) :
    spl y hy (Sum.inl o) = y o := rfl
theorem spl_inr {α : Type*} (y : ι → α) (hy : Function.Injective y) (w : {w : α // ∀ o, w ≠ y o}) :
    spl y hy (Sum.inr w) = w.1 := rfl

/-- `Fl m n i x x' S`: tokens `o : ι` at `x o` on the lower side and `x' o` on the upper side of level
`i`; for every `σ ∈ S` there is a state in which the chain at `x o` ends at `x' (σ o)`, and all these
states agree outside of the tokens. -/
def Fl (m n i : ℕ) (x x' : ι → Sl n m i) (S : Set (Equiv.Perm ι)) : Prop :=
  Function.Injective x ∧ Function.Injective x' ∧ ∃ R : Sl n m i → Sl n m i, ∀ σ ∈ S,
    ∃ P, St m n i P ∧ (∀ o, P (x o) = x' (σ o)) ∧ ∀ z, (∀ o, z ≠ x o) → P z = R z

/-- positions as a set of tuples -/
def pos {i : ℕ} (x : ι → Sl n m i) : Finset (Fin m → ℕ) := univ.image fun o => (x o).1

theorem pos_sub {i : ℕ} (x : ι → Sl n m i) : pos x ⊆ srt n m (i : ℤ) := by
  intro w hw
  obtain ⟨o, -, rfl⟩ := mem_image.1 hw
  exact (x o).2

theorem card_pos' {i : ℕ} {x : ι → Sl n m i} (hx : Function.Injective x) : #(pos x) = Fintype.card ι := by
  have h : Function.Injective fun o => (x o).1 := fun _ _ h => hx (Subtype.ext h)
  rw [pos, card_image_of_injective _ h, card_univ]

theorem mem_pos {i : ℕ} {x : ι → Sl n m i} {z : Sl n m i} : z.1 ∈ pos x ↔ ∃ o, z = x o := by
  constructor
  · intro h
    obtain ⟨o, -, h⟩ := mem_image.1 h
    exact ⟨o, Subtype.ext h.symm⟩
  · rintro ⟨o, rfl⟩; exact mem_image.2 ⟨o, mem_univ _, rfl⟩

/-- the points without token -/
abbrev Fr {i : ℕ} (x : ι → Sl n m i) : Type _ := {z : Sl n m i // ∀ o, z ≠ x o}

noncomputable instance {i : ℕ} (x : ι → Sl n m i) : Fintype (Fr x) := Fintype.ofFinite _

theorem card_Fr {i : ℕ} {x : ι → Sl n m i} (hx : Function.Injective x) :
    Fintype.card (Fr x) + Fintype.card ι = Fintype.card (Sl n m i) := by
  rw [← Fintype.card_congr (spl x hx), Fintype.card_sum]; ring

/-- forget level and freeness -/
def undF {i : ℕ} {x : ι → Sl n m i} (A : Finset (Fr x)) : Finset (Fin m → ℕ) :=
  A.map ⟨fun z => z.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

theorem card_undF {i : ℕ} {x : ι → Sl n m i} (A : Finset (Fr x)) : #(undF A) = #A := card_map _

theorem undF_sub {i : ℕ} {x : ι → Sl n m i} (A : Finset (Fr x)) : undF A ⊆ srt n m (i : ℤ) := by
  intro w hw
  obtain ⟨z, -, rfl⟩ := mem_map.1 hw
  exact z.1.2

theorem undF_disj {i : ℕ} {x : ι → Sl n m i} (A : Finset (Fr x)) : Disjoint (undF A) (pos x) := by
  rw [disjoint_left]
  intro w hw hw'
  obtain ⟨z, -, rfl⟩ := mem_map.1 hw
  obtain ⟨o, ho⟩ := mem_pos.1 hw'
  exact z.2 o ho

theorem undF_nb {i : ℕ} {y : ι → Sl n m i} {x : ι → Sl n m (i + 1)} (A : Finset (Fr y)) :
    undF (univ.filter fun z : Fr x => ∃ w ∈ A, cv w.1 z.1) = upS n m (i : ℤ) (undF A) \ pos x := by
  ext u
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_map.1 h
    obtain ⟨-, w, hw, hwz⟩ := mem_filter.1 hz
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨z.1.2, w.1.1, mem_map.2 ⟨w, hw, rfl⟩, hwz⟩, fun h => ?_⟩
    obtain ⟨o, ho⟩ := mem_pos.1 h
    exact z.2 o ho
  · intro h
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    obtain ⟨hu, w', hw', hwu⟩ := mem_filter.1 h1
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hw'
    refine mem_map.2 ⟨⟨⟨u, hu⟩, fun o ho => h2 (mem_pos.2 ⟨o, ho⟩)⟩, mem_filter.2 ⟨mem_univ _, w, hw, hwu⟩, rfl⟩

theorem undF_nbd {i : ℕ} {y : ι → Sl n m i} {x : ι → Sl n m (i + 1)} (F : Finset (Fr x)) :
    undF (univ.filter fun w : Fr y => ∃ z ∈ F, cv w.1 z.1)
      = loS n m ((i + 1 : ℕ) : ℤ) (undF F) \ pos y := by
  have e : (((i + 1 : ℕ) : ℤ) - 1) = i := by push_cast; ring
  ext u
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_map.1 h
    obtain ⟨-, z, hz, hwz⟩ := mem_filter.1 hw
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨by rw [e]; exact w.1.2, z.1.1, mem_map.2 ⟨z, hz, rfl⟩, hwz⟩, fun h => ?_⟩
    obtain ⟨o, ho⟩ := mem_pos.1 h
    exact w.2 o ho
  · intro h
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    obtain ⟨hu, z', hz', huz⟩ := mem_filter.1 h1
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hz'
    rw [e] at hu
    refine mem_map.2 ⟨⟨⟨u, hu⟩, fun o ho => h2 (mem_pos.2 ⟨o, ho⟩)⟩, mem_filter.2 ⟨mem_univ _, z, hz, huz⟩, rfl⟩

/-- **One step with tokens.** On the lower side the tokens move from `x` to `y`, in all the ways given
by `G`, on the upper side from `x'` to `y'`. -/
theorem fl_step {i : ℕ} (hi : 2 * (i + 1) ≤ m * n) {x x' : ι → Sl n m (i + 1)} {S G : Set (Equiv.Perm ι)}
    (hS : S.Nonempty) (h : Fl m n (i + 1) x x' S) {y y' : ι → Sl n m i} (hy : Function.Injective y)
    (hy' : Function.Injective y') (hyx : ∀ γ ∈ G, ∀ o, (y (γ o)).1 ≤ (x o).1)
    (hyx' : ∀ o, (y' o).1 ≤ (x' o).1) (hSP : SPt n m i (pos x) (pos y) (pos x') (pos y')) :
    Fl m n i y y' {τ | ∃ σ ∈ S, ∃ γ ∈ G, τ = σ * γ⁻¹} := by
  classical
  obtain ⟨hx, hx', R, hR⟩ := h
  obtain ⟨σ0, hσ0⟩ := hS
  obtain ⟨P0, -, hP0, hP0R⟩ := hR σ0 hσ0
  have hfr : ∀ z, (∀ o, z ≠ x o) ↔ ∀ o, P0 z ≠ x' o := by
    intro z
    constructor
    · intro hz o ho
      apply hz (σ0.symm o)
      apply P0.injective
      rw [hP0, Equiv.apply_symm_apply, ho]
    · rintro hz o rfl
      exact hz (σ0 o) (hP0 o)
  let ρ : Fr x ≃ Fr x' := P0.subtypeEquiv hfr
  have hc : Fintype.card (Fr y) = Fintype.card (Fr y') := by
    have h1 := card_Fr hy
    have h2 := card_Fr hy'
    omega
  obtain ⟨f, g, π', hf, -, hfl, hgl, hfg⟩ := hall_step_of_sp
    (fun (w : Fr y) (z : Fr x) => cv w.1 z.1) (fun (w : Fr y') (z : Fr x') => cv w.1 z.1) ρ hc (by
      intro A F hF
      have h1 := hSP (undF A) (undF_sub A) (undF_disj A) (undF F) (undF_sub F) (undF_disj F)
      unfold Ineq at h1
      rw [← undF_nb (x := x), ← undF_nbd (y := y')] at h1
      simp only [card_undF] at h1
      exact h1 hF)
  refine ⟨hy, hy', fun w => if hw : ∀ o, w ≠ y o then (π' ⟨w, hw⟩).1 else w, ?_⟩
  rintro τ ⟨σ, hσ, γ, hγ, rfl⟩
  obtain ⟨P, hP, hPx, hPR⟩ := hR σ hσ
  have hPP : ∀ z : Fr x, P z.1 = (ρ z).1 := fun z => by rw [hPR z.1 z.2, ← hP0R z.1 z.2]; rfl
  let P' : Equiv.Perm (Sl n m i) :=
    (spl y hy).symm.trans ((Equiv.sumCongr (σ * γ⁻¹) π').trans (spl y' hy'))
  let F : Sl n m i → Sl n m (i + 1) := fun w =>
    Sum.elim (fun o => x (γ⁻¹ o)) (fun z => (f z).1) ((spl y hy).symm w)
  let Gg : Sl n m i → Sl n m (i + 1) := fun w =>
    Sum.elim x' (fun z => (g z).1) ((spl y' hy').symm w)
  have hP'y : ∀ o, P' (y o) = y' ((σ * γ⁻¹) o) := by
    intro o
    have : (spl y hy).symm (y o) = Sum.inl o := by rw [← spl_inl y hy o, Equiv.symm_apply_apply]
    simp only [P', Equiv.trans_apply, this]; rfl
  have hP'f : ∀ w (hw : ∀ o, w ≠ y o), P' w = (π' ⟨w, hw⟩).1 := by
    intro w hw
    have : (spl y hy).symm w = Sum.inr ⟨w, hw⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    simp only [P', Equiv.trans_apply, this]; rfl
  refine ⟨P', ?_, hP'y, fun z hz => ?_⟩
  · refine st_step hi hP F Gg P' ?_ ?_ ?_ ?_
    · intro w w' he
      obtain ⟨u, rfl⟩ := (spl y hy).surjective w
      obtain ⟨u', rfl⟩ := (spl y hy).surjective w'
      simp only [F, Equiv.symm_apply_apply] at he
      rcases u with o | z <;> rcases u' with o' | z' <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
      · rw [γ⁻¹.injective (hx he)]
      · exact absurd he.symm ((f z').2 _)
      · exact absurd he ((f z).2 _)
      · rw [hf (Subtype.ext he)]
    · intro w
      obtain ⟨u, rfl⟩ := (spl y hy).surjective w
      simp only [F, Equiv.symm_apply_apply]
      rcases u with o | z
      · have := hyx γ hγ (γ⁻¹ o)
        simpa [spl_inl] using this
      · exact hfl z
    · intro w
      obtain ⟨u, rfl⟩ := (spl y' hy').surjective w
      simp only [Gg, Equiv.symm_apply_apply]
      rcases u with o | z
      · exact hyx' o
      · exact hgl z
    · intro w
      obtain ⟨u, rfl⟩ := (spl y hy).surjective w
      simp only [F, Gg, P', Equiv.trans_apply, Equiv.symm_apply_apply]
      rcases u with o | z
      · simp only [Sum.elim_inl, Equiv.sumCongr_apply, Sum.map_inl, hPx]; rfl
      · simp only [Sum.elim_inr, Equiv.sumCongr_apply, Sum.map_inr]
        rw [hPP, hfg]
  · rw [hP'f z hz]
    show _ = if hw : ∀ o, z ≠ y o then (π' ⟨z, hw⟩).1 else z
    rw [dite_eq_left_of_eq_true (eq_true hz)]

end StanleyLmn
