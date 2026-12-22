import conjectures.white_genus.DiagK
import conjectures.white_genus.Tab

/-!
# Row systems with a few long faces of equal length

`Stage S δ F r y`: a row system on residues and marks in which all faces are quadrangles
(2 corners) except `F` faces with `δ + 2` corners each; the face `f < F` runs through the rows
`r f 0, r f 1, …` and the symbols `y f 0, y f 1, …`.

* `Stage.faces`: this gives a rotation system with `2 * faces + F * δ ≥ l (m + n) + 2 m n`.
* `Stage.op`: if also the condition `OpReady` holds (what `Sys.rowOp` needs), one more row
  uses up the last long face.
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function Finset

/-- The steps of the changed row when a long face is used up: `y 0, y (δ + 1), y δ, …, y 1`. -/
def ChainPair {σ : Type} (δ : ℕ) (y : ℕ → σ) (u v : σ) : Prop :=
  (y 0 = u ∧ y (δ + 1) = v) ∨ ∃ j, 1 ≤ j ∧ j ≤ δ ∧ y (j + 1) = u ∧ y j = v

/-- Every residue is followed by every mark in some row. -/
def Dia {ρ : Type} {m n : ℕ} (S : Sys ρ (ZMod m ⊕ Fin n)) : Prop :=
  ∀ (b : ZMod m) (c : Fin n), ∃ t, S.a t (.inl b) = .inr c

/-- All faces are quadrangles, except `F` faces with `δ + 2` corners. -/
structure Stage {ρ : Type} {m n : ℕ} (S : Sys ρ (ZMod m ⊕ Fin n)) (δ F : ℕ)
    (r : ℕ → ℕ → ρ) (y : ℕ → ℕ → ZMod m ⊕ Fin n) : Prop where
  acyc : ∀ (t : ρ) (u v : ZMod m ⊕ Fin n), ∃ i : ℕ, (S.a t)^[i] u = v
  mcyc : ∀ (v : ZMod m ⊕ Fin n) (t t' : ρ), ∃ i : ℕ, (fun x => S.mate x v)^[i] t = t'
  rper : ∀ f, f < F → r f (δ + 2) = r f 0
  yper : ∀ f, f < F → y f (δ + 2) = y f 0
  step : ∀ f, f < F → ∀ j, j < δ + 2 → S.a (r f j) (y f j) = y f (j + 1)
  link : ∀ f, f < F → ∀ j, j < δ + 2 → S.mate (r f j) (y f (j + 1)) = r f (j + 1)
  quad : ∀ t v, (∀ f, f < F → ∀ j, j < δ + 2 → ¬ (t = r f j ∧ v = y f (j + 1))) → S.Q t v
  cov : ∀ (b : ZMod m) (c : Fin n), (∃ t, S.a t (.inl b) = .inr c) ∨
    ∃ f, f < F ∧ ChainPair δ (y f) (.inl b) (.inr c)

/-- What is needed to use up the long faces with new rows. -/
structure OpReady {ρ : Type} {m n : ℕ} (S : Sys ρ (ZMod m ⊕ Fin n)) (δ F : ℕ)
    (r : ℕ → ℕ → ρ) (y : ℕ → ℕ → ZMod m ⊕ Fin n) : Prop where
  inj : ∀ f, f < F → ∀ i j, i < δ + 2 → j < δ + 2 → y f i = y f j → i = j
  own : ∀ f, f < F → ∀ f', f' < F → ∀ j, j < δ + 2 → r f' j = r f 0 → f' = f ∧ j = 0
  disj : ∀ f, f < F → ∀ f', f' < F → ∀ j, j < δ + 2 → ∀ j', j' < δ + 2 →
    r f j = r f' j' → y f (j + 1) = y f' (j' + 1) → f = f'
  bare : ∀ f, f < F → ¬ ∃ (b : ZMod m) (c : Fin n), y f 0 = .inl b ∧ y f 1 = .inr c
  colour : ∀ f, f < F → ∃ E : ZMod m ⊕ Fin n → Prop, E (y f 0) ∧
    (∀ j, 2 ≤ j → j ≤ δ + 1 → ¬ E (y f j)) ∧
    (∀ u, E u → ¬ E (S.a (r f 0) u) ∧ ∀ j, 2 ≤ j → j ≤ δ + 1 → S.a (r f 0) u ≠ y f j) ∧
    (∀ u, ¬ E u → (∀ j, 2 ≤ j → j ≤ δ + 1 → u ≠ y f j) →
      E (S.a (r f 0) u) ∨ ∃ j, 2 ≤ j ∧ j ≤ δ + 1 ∧ S.a (r f 0) u = y f j) ∧
    (∀ j, 2 ≤ j → j ≤ δ + 1 → E (S.a (r f 0) (y f j)))

section

variable {ρ : Type} {m n δ F : ℕ} [NeZero m] {S : Sys ρ (ZMod m ⊕ Fin n)}
  {r : ℕ → ℕ → ρ} {y : ℕ → ℕ → ZMod m ⊕ Fin n}

theorem Stage.phi_long (h : Stage S δ F r y) {f j : ℕ} (hf : f < F) (hj : j < δ + 1) :
    S.phi (r f j, y f (j + 1)) = (r f (j + 1), y f (j + 1 + 1)) := by
  unfold Sys.phi
  show (S.mate (r f j) (y f (j + 1)), S.a (S.mate (r f j) (y f (j + 1))) (y f (j + 1))) = _
  rw [h.link f hf j (by omega), h.step f hf (j + 1) (by omega)]

theorem Stage.phi_last (h : Stage S δ F r y) {f : ℕ} (hf : f < F) :
    S.phi (r f (δ + 1), y f (δ + 2)) = (r f 0, y f 1) := by
  unfold Sys.phi
  show (S.mate (r f (δ + 1)) (y f (δ + 1 + 1)),
    S.a (S.mate (r f (δ + 1)) (y f (δ + 1 + 1))) (y f (δ + 1 + 1))) = _
  rw [h.link f hf (δ + 1) (by omega), show δ + 1 + 1 = δ + 2 from rfl, h.rper f hf, h.yper f hf,
    h.step f hf 0 (by omega)]

theorem Stage.phi_quad (h : Stage S δ F r y) {t : ρ} {v : ZMod m ⊕ Fin n}
    (hq : ∀ f, f < F → ∀ j, j < δ + 2 → ¬ (t = r f j ∧ v = y f (j + 1))) :
    S.phi (S.phi (t, v)) = (t, v) := by
  obtain ⟨h1, h2⟩ := h.quad t v hq
  unfold Sys.phi
  show (S.mate (S.mate t v) (S.a (S.mate t v) v),
    S.a (S.mate (S.mate t v) (S.a (S.mate t v) v)) (S.a (S.mate t v) v)) = _
  rw [h1, h2]

theorem Stage.phi_it (h : Stage S δ F r y) {f : ℕ} (hf : f < F) :
    ∀ j, j < δ + 2 → S.phi^[j] (r f 0, y f 1) = (r f j, y f (j + 1)) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [iterate_succ_apply', ih (by omega), h.phi_long hf (by omega)]

theorem Stage.phi_per (h : Stage S δ F r y) {f : ℕ} (hf : f < F) :
    S.phi^[δ + 2] (r f 0, y f 1) = (r f 0, y f 1) := by
  rw [show δ + 2 = (δ + 1) + 1 from rfl, iterate_succ_apply', h.phi_it hf (δ + 1) (by omega)]
  exact h.phi_last hf

theorem Stage.phi_inj [Fintype ρ] (h : Stage S δ F r y) : Injective S.phi := by
  classical
  refine Finite.injective_iff_surjective.mpr ?_
  rintro ⟨t, v⟩
  by_cases hq : ∀ f, f < F → ∀ j, j < δ + 2 → ¬ (t = r f j ∧ v = y f (j + 1))
  · exact ⟨_, h.phi_quad hq⟩
  · push Not at hq
    obtain ⟨f, hf, j, hj, rfl, rfl⟩ := hq
    rcases j with _ | j
    · exact ⟨_, h.phi_last hf⟩
    · exact ⟨_, h.phi_long hf (by omega)⟩

/-- The number of faces: all corners are used by quadrangles, up to `F δ`. -/
theorem Stage.count [Fintype ρ] [DecidableEq ρ] (h : Stage S δ F r y) :
    Fintype.card ρ * (m + n) ≤ 2 * norb S.phi + F * δ := by
  have hinj := h.phi_inj
  have h1 := sum_eq_sum_orbs hinj (fun _ => (1 : ℕ))
  have hcard : ∑ _x : ρ × (ZMod m ⊕ Fin n), (1 : ℕ) = Fintype.card ρ * (m + n) := by
    simp [ZMod.card]
  rw [hcard] at h1
  rw [h1]
  have h2 : ∀ O ∈ univ.image (orb S.phi), ∑ _y ∈ O, (1 : ℕ) ≤
      2 + ∑ f ∈ range F, if O = orb S.phi (r f 0, y f 1) then δ else 0 := by
    intro O hO
    obtain ⟨⟨t, v⟩, -, rfl⟩ := Finset.mem_image.1 hO
    by_cases hq : ∀ f, f < F → ∀ j, j < δ + 2 → ¬ (t = r f j ∧ v = y f (j + 1))
    · have h3 := orb_eq_image (f := S.phi) (x := (t, v)) (k := 2) (by omega) (h.phi_quad hq)
      have h4 : (orb S.phi (t, v)).card ≤ 2 := by
        rw [h3]; exact Finset.card_image_le.trans (by simp)
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      omega
    · push Not at hq
      obtain ⟨f, hf, j, hj, rfl, rfl⟩ := hq
      have h5 : (r f j, y f (j + 1)) ∈ orb S.phi (r f 0, y f 1) :=
        mem_orb.2 ⟨j, h.phi_it hf j hj⟩
      rw [orb_eq_of_mem hinj h5]
      have h3 := orb_eq_image (f := S.phi) (x := (r f 0, y f 1)) (k := δ + 2) (by omega)
        (h.phi_per hf)
      have h4 : (orb S.phi (r f 0, y f 1)).card ≤ δ + 2 := by
        rw [h3]; exact Finset.card_image_le.trans (by simp)
      have h6 : δ ≤ ∑ f' ∈ range F,
          if orb S.phi (r f 0, y f 1) = orb S.phi (r f' 0, y f' 1) then δ else 0 := by
        have := Finset.single_le_sum (s := range F)
          (f := fun f' => if orb S.phi (r f 0, y f 1) = orb S.phi (r f' 0, y f' 1) then δ else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hf)
        simpa using this
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      omega
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_comm]
  have h7 : ∀ f ∈ range F, (∑ O ∈ univ.image (orb S.phi),
      if O = orb S.phi (r f 0, y f 1) then δ else 0) ≤ δ := by
    intro f _
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h8 := Finset.sum_le_sum h7
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h8
  have h9 : (univ.image (orb S.phi)).card = norb S.phi := rfl
  rw [h9]
  omega

/-- The rotation system of a stage. -/
theorem Stage.faces [Fintype ρ] {l : ℕ} (hl : Fintype.card ρ = l) (h : Stage S δ F r y)
    (hd : Dia S) :
    ∃ R : Rot l m n, l * (m + n) + 2 * (m * n) ≤ 2 * R.faces + F * δ := by
  classical
  let e : ZMod m ⊕ Fin n ≃ Fin m ⊕ Fin n :=
    Equiv.sumCongr (Fintype.equivFinOfCardEq (ZMod.card m)) (Equiv.refl _)
  choose D hD using hd
  obtain ⟨R, hR⟩ := faces_ge_phi hl S h.acyc h.mcyc h.phi_inj e
    (fun b c => D ((Fintype.equivFinOfCardEq (ZMod.card m)).symm b) c) (fun b c => hD _ c)
  have := h.count
  rw [hl] at this
  exact ⟨R, by omega⟩

/-- One more row uses up the last long face. -/
theorem Stage.op [Finite ρ] (hδ : 1 ≤ δ) (hs : (m + n) % 4 = (δ + 2) % 4)
    (h : Stage S δ (F + 1) r y) (H : OpReady S δ (F + 1) r y) :
    ∃ S' : Sys (Option ρ) (ZMod m ⊕ Fin n), Stage S' δ F (fun f j => some (r f j)) y ∧
      OpReady S' δ F (fun f j => some (r f j)) y ∧ (Dia S → Dia S') := by
  obtain ⟨E, hE0, hED, hEO, hOE, hDE⟩ := H.colour F (by omega)
  have hF : F < F + 1 := by omega
  obtain ⟨S', h1, h2, h3, h4, h5, h6, h7, h8⟩ := S.rowOp h.acyc h.mcyc δ hδ
    (by simpa [ZMod.card] using hs) (r F) (y F) (h.rper F hF) (h.yper F hF) (h.step F hF)
    (h.link F hF) (H.inj F hF)
    (fun j h0 hj he => by have := (H.own F hF F hF j hj he).2; omega)
    (fun t v => ∃ f, f < F ∧ ∃ j, j < δ + 2 ∧ t = r f j ∧ v = y f (j + 1))
    (by
      rintro t v ⟨f, hf, j, hj, rfl, rfl⟩
      constructor
      · intro he; have := (H.own F hF f (by omega) j hj he).1; omega
      · rw [h.link f (by omega) j hj]
        intro he
        rcases Nat.lt_or_ge (j + 1) (δ + 2) with h7 | h7
        · have := (H.own F hF f (by omega) (j + 1) h7 he).1; omega
        · rw [show j + 1 = δ + 2 by omega, h.rper f (by omega)] at he
          have := (H.own F hF f (by omega) 0 (by omega) he).1; omega)
    (by
      rintro j hj ⟨f, hf, j', hj', h7, h8⟩
      have := H.disj F hF f (by omega) j hj j' hj' h7 h8; omega)
    (by
      intro t v hP hX
      refine h.quad t v (fun f hf j hj => ?_)
      rcases Nat.lt_or_ge f F with h7 | h7
      · intro h8; exact hP ⟨f, h7, j, hj, h8⟩
      · rw [show f = F by omega]; exact hX j hj)
    E hE0 hED hEO hOE hDE
  have hne : ∀ f, f < F → ∀ j, j < δ + 2 → r f j ≠ r F 0 := by
    intro f hf j hj he; have := (H.own F hF f (by omega) j hj he).1; omega
  have hstp : ∀ b c, (∃ t, S.a t (.inl b) = .inr c) → ∃ t, S'.a t (.inl b) = .inr c := by
    rintro b c ⟨t, ht⟩
    have hx : ¬ (t = r F 0 ∧ (Sum.inl b : ZMod m ⊕ Fin n) = y F 0) := by
      rintro ⟨rfl, h9⟩
      refine H.bare F hF ⟨b, c, h9.symm, ?_⟩
      rw [← ht, h9, h.step F hF 0 (by omega)]
    obtain ⟨o, ho⟩ := h6 t (.inl b) hx
    exact ⟨o, by rw [ho, ht]⟩
  refine ⟨S', ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun hd b c => hstp b c (hd b c)⟩
  · intro f hf; show some _ = some _; rw [h.rper f (by omega)]
  · intro f hf; exact h.yper f (by omega)
  · intro f hf j hj
    show S'.a (some (r f j)) _ = _
    rw [h3 _ _ (hne f hf j hj)]; exact h.step f (by omega) j hj
  · intro f hf j hj
    show S'.mate (some (r f j)) _ = some _
    rw [h4 _ _ ⟨f, hf, j, hj, rfl, rfl⟩, h.link f (by omega) j hj]
  · intro o v hq
    refine h5 o v ?_
    rintro t rfl ⟨f, hf, j, hj, g7, g8⟩
    exact hq f hf j hj ⟨by rw [g7], g8⟩
  · intro b c
    rcases h.cov b c with h9 | ⟨f, hf, h9⟩
    · exact Or.inl (hstp b c h9)
    · rcases Nat.lt_or_ge f F with h10 | h10
      · exact Or.inr ⟨f, h10, h9⟩
      · left
        rw [show f = F by omega] at h9
        rcases h9 with ⟨g1, g2⟩ | ⟨j, g1, g2, g3, g4⟩
        · exact ⟨some (r F 0), by rw [← g1, h7, g2]⟩
        · exact ⟨some (r F 0), by rw [← g3, h8 (j + 1) (by omega) (by omega), ← g4]; rfl⟩
  · intro f hf; exact H.inj f (by omega)
  · intro f hf f' hf' j hj he
    exact H.own f (by omega) f' (by omega) j hj (Option.some.inj he)
  · intro f hf f' hf' j hj j' hj' he
    exact H.disj f (by omega) f' (by omega) j hj j' hj' (Option.some.inj he)
  · intro f hf; exact H.bare f (by omega)
  · intro f hf
    obtain ⟨E, g1, g2, g3, g4, g5⟩ := H.colour f (by omega)
    have ha : ∀ u, S'.a (some (r f 0)) u = S.a (r f 0) u :=
      fun u => h3 _ _ (hne f hf 0 (by omega))
    refine ⟨E, g1, g2, ?_, ?_, ?_⟩
    · intro u hu; show ¬ E (S'.a (some (r f 0)) u) ∧ ∀ j, _ → _ → S'.a (some (r f 0)) u ≠ _
      rw [ha]; exact g3 u hu
    · intro u hu hu2
      show E (S'.a (some (r f 0)) u) ∨ ∃ j, 2 ≤ j ∧ j ≤ δ + 1 ∧ S'.a (some (r f 0)) u = y f j
      rw [ha]; exact g4 u hu hu2
    · intro j hj hj'; show E (S'.a (some (r f 0)) _); rw [ha]; exact g5 j hj hj'

/-- `j ≤ F` more rows. -/
theorem Stage.ops [Fintype ρ] {l : ℕ} (hl : Fintype.card ρ = l) (hδ : 1 ≤ δ)
    (hs : (m + n) % 4 = (δ + 2) % 4) (h : Stage S δ F r y) (H : OpReady S δ F r y) (j : ℕ)
    (hj : j ≤ F) (hd : j = F ∨ Dia S) :
    ∃ R : Rot (l + j) m n, (l + j) * (m + n) + 2 * (m * n) ≤ 2 * R.faces + (F - j) * δ := by
  induction j generalizing ρ l F with
  | zero =>
    refine h.faces hl ?_
    rcases hd with rfl | hd
    · intro b c
      rcases h.cov b c with h1 | ⟨f, hf, -⟩
      · exact h1
      · omega
    · exact hd
  | succ j ih =>
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨S', h1, h2, h3⟩ := h.op hδ hs H
    have := ih (ρ := Option ρ) (l := l + 1) (by rw [Fintype.card_option, hl]) h1 h2 (by omega)
      (hd.imp (fun h => by omega) h3)
    rw [show l + 1 + j = l + (j + 1) by omega, show F - j = F + 1 - (j + 1) by omega] at this
    exact this

end

end WhiteGenus
