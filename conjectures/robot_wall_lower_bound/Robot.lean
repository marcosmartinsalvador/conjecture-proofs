import conjectures.robot_wall_lower_bound.Agree

/-! The walk, for fixed contents of the small copies, is a robot in the sense of the information
lemma: it chooses sides from the pattern that it has seen. -/

namespace WallLower

open Finset

section Robot

variable {T : ℕ} [NeZero T] {Λ : TopLaw T} {n l : ℕ} {c : Str × ℤ}
  {h : Cnt Λ (l + 1) → ℤ → Str → Bool} {P : Cnt Λ (l + 1) → ℕ → ℤ × Str}

lemma bool_two : ∀ {a b c : Bool}, a ≠ b → c ≠ b → a = c := by decide

lemma bool_not : ∀ {a b : Bool}, a ≠ b → a = !b := by decide

lemma opd_side {q : ℤ} {p : ℕ → ℤ × Str} {t : Fin T} {σ : Bool} {i : ℕ} (h : opd q p c t σ i) :
    (p i).2 0 = σ := (eq_cns.1 h.1.1.1).1

lemma Hyp.fst_causal (H : Hyp h P c) {θ θ' : Λ.Θ} {u : Fin T × Bool → Cnt Λ l}
    {ι : Equiv.Perm (Fin T)} (hι : InOrder (qq T l) (pl l (P (mkC θ u))) c ι) {t : Fin T}
    (hag : ∀ t' < t, ∀ σ, Λ.on θ (ι t') σ = Λ.on θ' (ι t') σ) {i : ℕ}
    (hf : fstT (qq T l) n (pl l (P (mkC θ u))) c (ι t) i) :
    fstT (qq T l) n (pl l (P (mkC θ' u))) c (ι t) i ∧
      (pl l (P (mkC θ u)) i).2 0 = (pl l (P (mkC θ' u)) i).2 0 := by
  obtain ⟨σ, hσ⟩ := hf.2.1
  have key := H.agree (θ := θ) (θ' := θ') (u := u) (i := i)
    (fun j hj h1 => by
      obtain ⟨o, _, h2, _⟩ := id hσ.2
      exact hσ.2.mono (qq_pos (l + 1)) h2 (h2.le_of_inn h1) hj.le)
    (fun t'' σ'' j hj h1 => by
      obtain ⟨t', rfl⟩ := ι.surjective t''
      by_cases h2 : t' < t
      · exact hag t' h2 σ''
      · obtain ⟨i', h3, h4⟩ := hι t t' (not_lt.1 h2) σ'' j h1
        exact absurd h4 (hf.2.2 i' (by omega)))
  have key2 := pl_congr key l
  exact ⟨fst_congr key2 hf, by rw [key2 i le_rfl]⟩

lemma Hyp.sdf_causal (H : Hyp h P c) {θ θ' : Λ.Θ} {u : Fin T × Bool → Cnt Λ l}
    {ι : Equiv.Perm (Fin T)} (hι : ∀ θ, InOrder (qq T l) (pl l (P (mkC θ u))) c ι) {t : Fin T}
    (hag : ∀ t' < t, ∀ σ, Λ.on θ (ι t') σ = Λ.on θ' (ι t') σ) :
    sdf (qq T l) n (pl l (P (mkC θ u))) c (ι t) = sdf (qq T l) n (pl l (P (mkC θ' u))) c (ι t) := by
  by_cases h1 : ∃ i ≤ n, ∃ σ, opd (qq T l) (pl l (P (mkC θ u))) c (ι t) σ i
  · obtain ⟨i, hi, h2⟩ := h1
    obtain ⟨j, hj, h3⟩ := exists_fst hi h2
    obtain ⟨h4, h5⟩ := H.fst_causal (hι θ) hag h3
    rw [sdf_of_fst h3, sdf_of_fst h4, h5]
  · have h2 : ¬ ∃ i ≤ n, ∃ σ, opd (qq T l) (pl l (P (mkC θ' u))) c (ι t) σ i := by
      rintro ⟨i, hi, h2⟩
      obtain ⟨j, hj, h3⟩ := exists_fst hi h2
      obtain ⟨h4, h5⟩ := H.fst_causal (hι θ') (fun t' ht' σ => (hag t' ht' σ).symm) h3
      exact h1 ⟨j, h4.1, h4.2.1⟩
    rw [sdf_of_not h1, sdf_of_not h2]

lemma Hyp.same (H : Hyp h P c) {θ θ' : Λ.Θ} {u : Fin T × Bool → Cnt Λ l}
    {ι : Equiv.Perm (Fin T)} (hι : InOrder (qq T l) (pl l (P (mkC θ u))) c ι)
    (h1 : ∀ t, Λ.on θ t (sdf (qq T l) n (pl l (P (mkC θ u))) c t)
      = Λ.on θ' t (sdf (qq T l) n (pl l (P (mkC θ u))) c t))
    (h2 : ∀ t, opf (qq T l) n (pl l (P (mkC θ u))) c t = true →
      Λ.on θ t (!sdf (qq T l) n (pl l (P (mkC θ u))) c t)
        = Λ.on θ' t (!sdf (qq T l) n (pl l (P (mkC θ u))) c t)) :
    Same T (qq T l) n (pl l (P (mkC θ u))) (pl l (P (mkC θ' u))) c := by
  classical
  have hB : ∀ t σ, ∀ j ≤ n, ent (qq T l) (pl l (P (mkC θ u))) c t σ j → Λ.on θ t σ = Λ.on θ' t σ := by
    intro t σ j hj h3
    obtain ⟨j1, hj1, h3'⟩ : ∃ i ≤ j, ∃ σ, opd (qq T l) (pl l (P (mkC θ u))) c t σ i := by
      obtain ⟨t, rfl⟩ := ι.surjective t
      exact hι t t le_rfl σ j h3
    obtain ⟨j0, h4, h5⟩ := exists_fst (hj1.trans hj) h3'
    obtain ⟨σ', h6⟩ := h5.2.1
    have h7 := sdf_of_fst h5
    rw [opd_side h6] at h7
    by_cases h8 : σ = σ'
    · have := h1 t; rw [h7, ← h8] at this; exact this
    · have h9 : σ = !σ' := bool_not h8
      have h10 : opf (qq T l) n (pl l (P (mkC θ u))) c t = true := by
        unfold opf
        refine decide_eq_true fun σ'' => ?_
        by_cases h11 : σ'' = σ'
        · exact ⟨j0, h5.1, h11 ▸ h6.ent (qq_pos l)⟩
        · have : σ'' = σ := bool_two h11 h8
          exact ⟨j, hj, this ▸ h3⟩
      have := h2 t h10; rw [h7, ← h9] at this; exact this
  intro i hi hact
  refine pl_congr ?_ l
  rcases hact with ha | ha
  · exact H.agree (fun j hj h1 => by
        obtain ⟨o, _, h2, _⟩ := id ha
        exact act.mono (qq_pos (l + 1)) ha h2 (h2.le_of_inn h1) hj.le)
      fun t σ j hj h3 => hB t σ j (by omega) h3
  · have : ∀ m ≤ i, ∀ j ≤ m, P (mkC θ u) j = P (mkC θ' u) j := by
      intro m
      induction m with
      | zero => exact fun _ => H.agree (fun j hj => by omega) (fun t σ j hj => by omega)
      | succ m ih =>
        intro hm
        have h3 := ih (by omega)
        refine H.agree (fun j hj h4 => ?_) fun t σ j hj h4 => hB t σ j (by omega) h4
        have h5 : ∀ j' ≤ j, pl (l + 1) (P (mkC θ u)) j' = pl (l + 1) (P (mkC θ' u)) j' :=
          pl_congr (fun j' hj' => h3 j' (by omega)) (l + 1)
        refine (act_congr h5).2 ?_
        obtain ⟨o, _, h6, _⟩ := id ha
        exact act.mono (qq_pos (l + 1)) ha h6 (h6.le_of_inn ((inn_congr (h5 j le_rfl)).1 h4)) (by omega)
    exact this i le_rfl

/-- some randomness that gives the pattern `β` -/
noncomputable def thb (Λ : TopLaw T) (β : Fin T → Bool → Bool) : Λ.Θ := (Λ.surj β).choose

lemma on_thb (β : Fin T → Bool → Bool) : Λ.on (thb Λ β) = β := (Λ.surj β).choose_spec

/-- the walk as a robot that sees the pattern, slots counted in the order `ι` -/
noncomputable def rob (n : ℕ) (H : Hyp h P c) (u : Fin T × Bool → Cnt Λ l) (ι : Equiv.Perm (Fin T))
    (hι : ∀ θ, InOrder (qq T l) (pl l (P (mkC θ u))) c ι) : Rob T Bool where
  sd β t := sdf (qq T l) n (pl l (P (mkC (thb Λ fun t => β (ι.symm t)) u))) c (ι t)
  op β t := opf (qq T l) n (pl l (P (mkC (thb Λ fun t => β (ι.symm t)) u))) c (ι t)
  causal β β' t hb := by
    refine H.sdf_causal hι fun t' ht' σ => ?_
    rw [on_thb, on_thb]
    simp only [Equiv.symm_apply_apply, hb t' ht']
  view β β' h1 h2 := by
    have hs := H.same (n := n) (θ := thb Λ fun t => β (ι.symm t)) (θ' := thb Λ fun t => β' (ι.symm t))
      (u := u) (hι _) (fun t => by
        obtain ⟨t, rfl⟩ := ι.surjective t
        rw [on_thb, on_thb]
        simpa only [Equiv.symm_apply_apply] using h1 t) (fun t ht => by
        obtain ⟨t, rfl⟩ := ι.surjective t
        have := h2 t ht
        rw [on_thb, on_thb]
        simpa only [Equiv.symm_apply_apply] using this)
    exact ⟨funext fun t => (hs.sdf _).symm, funext fun t => (hs.opf _).symm⟩

lemma rob_sd (H : Hyp h P c) (u : Fin T × Bool → Cnt Λ l) (ι : Equiv.Perm (Fin T))
    (hι : ∀ θ, InOrder (qq T l) (pl l (P (mkC θ u))) c ι) (θ : Λ.Θ) (t : Fin T) :
    (rob n H u ι hι).sd (fun t => Λ.on θ (ι t)) t
      = sdf (qq T l) n (pl l (P (mkC θ u))) c (ι t) := by
  simp only [rob, Equiv.apply_symm_apply]
  rw [H.path_on (on_thb (Λ.on θ))]

lemma rob_op (H : Hyp h P c) (u : Fin T × Bool → Cnt Λ l) (ι : Equiv.Perm (Fin T))
    (hι : ∀ θ, InOrder (qq T l) (pl l (P (mkC θ u))) c ι) (θ : Λ.Θ) (t : Fin T) :
    (rob n H u ι hι).op (fun t => Λ.on θ (ι t)) t
      = opf (qq T l) n (pl l (P (mkC θ u))) c (ι t) := by
  simp only [rob, Equiv.apply_symm_apply]
  rw [H.path_on (on_thb (Λ.on θ))]

/-- the order in which the slots are opened does not depend on the randomness -/
lemma Hyp.exists_order (H : Hyp h P c) (u : Fin T × Bool → Cnt Λ l) (θ₀ : Λ.Θ)
    (ho : ∃ i, opn1 (qq T (l + 1)) (pl (l + 1) (P (mkC θ₀ u))) c i) :
    ∃ ι : Equiv.Perm (Fin T), (ι = Equiv.refl _ ∨ ι = Fin.revPerm) ∧
      ∀ θ, InOrder (qq T l) (pl l (P (mkC θ u))) c ι := by
  obtain ⟨o, ho⟩ := ho
  have h1 : ∀ θ, opn1 (qq T (l + 1)) (pl (l + 1) (P (mkC θ u))) c o ∧
      (P (mkC θ₀ u) o) = (P (mkC θ u) o) := by
    intro θ
    have h2 := H.path_open (mkC θ u) ho
    exact ⟨(opn1_congr (pl_congr h2 (l + 1))).1 ho, h2 o le_rfl⟩
  rcases ho.1.2 with h2 | h2
  · refine ⟨Equiv.refl _, Or.inl rfl, fun θ => ?_⟩
    refine inOrder_left (H.good _ (l + 1)) (qq_pos l) (h1 θ).1 ?_
    rw [pl_apply] at h2 ⊢
    rw [← (h1 θ).2]; exact h2
  · refine ⟨Fin.revPerm, Or.inr rfl, fun θ => ?_⟩
    refine inOrder_right (H.good _ (l + 1)) (qq_pos l) (h1 θ).1 ?_
    rw [pl_apply] at h2 ⊢
    rw [← (h1 θ).2]; exact h2

end Robot

end WallLower
