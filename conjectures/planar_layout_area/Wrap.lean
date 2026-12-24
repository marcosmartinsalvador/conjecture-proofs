import conjectures.planar_layout_area.Fits

/-! A ring around a layout: the wires get new pins. -/

namespace PlanarLayout

open Reg Classical

/-- **A ring around a layout.** `lb` tells the label of a track. -/
theorem wrap {ι E : Type*} [Fintype E] {W : Reg} {rho : ℝ} {A : Finset ι} {T : ι → ℕ} {O I : ι → Pin → Prop} {lam x0 x1 y0 y1 η : ℝ} (R : RingHyp W rho A T O I lam x0 x1 y0 y1 η) (hr0 : 0 ≤ rho)
    (lb : ι → E) {U' : E → Set (ℤ × ℤ)} (h1 : ∀ l, U' l ⊆ (W.shrink rho).lat) (h2 : ∀ p, {l | p ∈ U' l}.ncard ≤ Load)
    (hI : ∀ i ∈ A, ∀ q, I i q → (W.shrink rho).pt q ∈ U' (lb i)) (hO1 : ∀ q, {i | i ∈ A ∧ O i q}.ncard ≤ 1) (hI1 : ∀ q, {i | i ∈ A ∧ I i q}.ncard ≤ 1) :
    ∃ U : E → Set (ℤ × ℤ), (∀ l, U l ⊆ W.lat) ∧ (∀ p, {l | p ∈ U l}.ncard ≤ Load) ∧ (∀ l, U' l ⊆ U l) ∧
      ∀ i ∈ A, ∃ p0, (∀ q, O i q → Joined (U (lb i)) p0 (W.pt q)) ∧ (∀ q, I i q → Joined (U (lb i)) p0 ((W.shrink rho).pt q)) := by
  have finE : ∀ P : E → Prop, {e | P e}.Finite := fun P => Set.toFinite _
  have finA : ∀ P : ι → Prop, {i | i ∈ A ∧ P i}.Finite := fun P => A.finite_toSet.subset fun e he => he.1
  refine ⟨fun l => {p | p ∈ U' l ∨ ∃ i ∈ A, lb i = l ∧ p ∈ ringSet W rho T O I i}, ?_, ?_, fun l p hp => Or.inl hp, ?_⟩
  · rintro l p (hp | ⟨i, hi, -, hp⟩)
    · have := shrink_lat (V := W) (d := 0) (d' := rho) hr0 (h1 l hp)
      rwa [shrink_zero] at this
    · exact R.sub hi hp
  · intro p
    by_cases p1 : p ∈ (W.shrink rho).lat
    · refine (Set.ncard_le_ncard ?_ (finE _)).trans (h2 p)
      rintro l (hp | ⟨i, hi, rfl, hp⟩)
      · exact hp
      · obtain ⟨q, hq, rfl⟩ := R.inner hi hp p1
        exact hI i hi q hq
    · refine (Set.ncard_le_ncard (t := lb '' {i | i ∈ A ∧ p ∈ ringSet W rho T O I i}) ?_ (finE _)).trans ((Set.ncard_image_le (finA _)).trans ((R.load hO1 hI1 p).trans (by norm_num [Load])))
      rintro l (hp | ⟨i, hi, rfl, hp⟩)
      · exact absurd (h1 l hp) p1
      · exact ⟨i, ⟨hi, hp⟩, rfl⟩
  · intro i hi
    obtain ⟨p0, a, b⟩ := R.joined hi
    have s : ringSet W rho T O I i ⊆ {p | p ∈ U' (lb i) ∨ ∃ i' ∈ A, lb i' = lb i ∧ p ∈ ringSet W rho T O I i'} := fun p hp => Or.inr ⟨i, hi, rfl, hp⟩
    exact ⟨p0, fun q hq => (a q hq).mono s, fun q hq => (b q hq).mono s⟩

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E}

/-- the pin of an edge that leaves belongs to its label -/
theorem Emb.pin_mem {S : Finset N} {V : Reg} {π : Sym2 N → Pin} {pos : N → ℤ × ℤ} {U : E → Set (ℤ × ℤ)}
    (h : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → Joined (U (G.lab s(u, v))) (pos u) (V.pt (π s(u, v)))) : ∀ e ∈ cut G S, V.pt (π e) ∈ U (G.lab e) := by
  intro e; induction e with
  | _ u v =>
    intro he
    rcases mem_cut.1 he with ⟨h', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact (h u h1 v h2 h').right_mem
    · have := (h v h1 u h2 h'.symm).right_mem
      rwa [Sym2.eq_swap] at this

/-- New pins for the same set. -/
theorem Emb.rewire {S : Finset N} {V : Reg} {rho lam x0 x1 y0 y1 η : ℝ} {π π' : Sym2 N → Pin} (h : Emb G S (V.shrink rho) π') (hB : V.Box lam x0 x1 y0 y1 η) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 10)
    (hw : 2 * η + 2 * rho + 30 ≤ x1 - x0) (hh : 2 * η + 2 * rho + 30 ≤ y1 - y0) (hr : 6 * ((cut G S).card : ℝ) + 3 ≤ rho)
    (hπ : GoodPins V (cut G S) π) (i1 : ∀ e ∈ cut G S, ∀ e' ∈ cut G S, π' e = π' e' → e = e') (i2 : ∀ e ∈ cut G S, V.Far (π' e) (rho + 10)) : Emb G S V π := by
  obtain ⟨pos, U', a, b, c, d⟩ := h
  obtain ⟨p1, r, r1, r2⟩ := hπ
  have R : RingHyp V rho (cut G S) r (fun e q => q = π e) (fun e q => q = π' e) lam x0 x1 y0 y1 η :=
    { hB := hB, h0 := h0, h1 := h1, hw := hw, hh := hh, hT := r1
      hrho := fun e he => by
        have : (r e : ℝ) + 1 ≤ (cut G S).card := by exact_mod_cast (r2 e he).1
        have : (0 : ℝ) ≤ r e := Nat.cast_nonneg _
        linarith
      hO := fun e he q hq => by rw [show q = π e from hq]; exact (r2 e he).2
      hI := fun e he q hq => by
        have : (r e : ℝ) + 1 ≤ (cut G S).card := by exact_mod_cast (r2 e he).1
        rw [show q = π' e from hq]
        exact ⟨(i2 e he).mono (by linarith), (i2 e he).mono (by linarith)⟩ }
  have one : ∀ {f : Sym2 N → Pin}, (∀ e ∈ cut G S, ∀ e' ∈ cut G S, f e = f e' → e = e') → ∀ q, {e | e ∈ cut G S ∧ q = f e}.ncard ≤ 1 := by
    intro f hf q
    rw [Set.ncard_le_one (Set.toFinite _)]
    rintro e ⟨he, h⟩ e' ⟨he', h'⟩
    exact hf e he e' he' (h.symm.trans h')
  obtain ⟨U, u1, u2, u3, u4⟩ := wrap R (by have : (0 : ℝ) ≤ (cut G S).card := Nat.cast_nonneg _
                                           linarith) G.lab a b (fun e he q hq => by rw [show q = π' e from hq]; exact Emb.pin_mem d e he) (one p1) (one i1)
  refine ⟨pos, U, u1, u2, fun u hu v hv huv => (c u hu v hv huv).mono (u3 _), fun u hu v hv huv => ?_⟩
  obtain ⟨p0, o, i⟩ := u4 _ (mem_cut.2 ⟨huv, Or.inl ⟨hu, hv⟩⟩)
  exact ((d u hu v hv huv).mono (u3 _)).trans ((i _ rfl).symm.trans (o _ rfl))

end PlanarLayout
