import conjectures.heawood_empire.Tube

/-!
# Many flips and many tubes, and the two-sided map at the end
-/

open Function

namespace HeawoodEmpire
namespace Darts
open TubeTab

variable {D Q K ι κ : Type}

/-- Flips in different triangles, one after another. -/
theorem flips [DecidableEq ι] {E : Darts D} {vt : D → K} (T : Tw E vt) (τ : D → Q)
    (hτ : ∀ d, τ (E.nxt d) = τ d) (a : ι → D)
    (ha : Injective fun p : ι × Bool => τ (if p.2 then E.rev (a p.1) else a p.1)) (S : Finset ι) :
    ∃ (E' : Darts D) (vt' : D → K), Tw E' vt' ∧ E'.rev = E.rev ∧ E'.root = E.root ∧
      (∀ x, (∀ i ∈ S, τ x ≠ τ (a i) ∧ τ x ≠ τ (E.rev (a i))) → E'.nxt x = E.nxt x ∧ vt' x = vt x) ∧
      (∀ i ∈ S, ends E' vt' (a i) =
        (vt (E.nxt (E.nxt (a i))), vt (E.nxt (E.nxt (E.rev (a i)))))) ∧
      ∀ x, (∀ i ∈ S, x ≠ a i ∧ x ≠ E.rev (a i)) → ends E' vt' x = ends E vt x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨E, vt, T, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨E1, v1, T1, r1, ro1, n1, s1, o1⟩ := ih
    have d00 : ∀ j, j ≠ i → τ (a i) ≠ τ (a j) := fun j hj h => hj (congrArg Prod.fst (@ha (i, false) (j, false) h)).symm
    have d01 : ∀ j, τ (a i) ≠ τ (E.rev (a j)) := fun j h => by simpa using congrArg Prod.snd (@ha (i, false) (j, true) h)
    have d10 : ∀ j, τ (E.rev (a i)) ≠ τ (a j) := fun j h => by simpa using congrArg Prod.snd (@ha (i, true) (j, false) h)
    have d11 : ∀ j, j ≠ i → τ (E.rev (a i)) ≠ τ (E.rev (a j)) := fun j hj h =>
      hj (congrArg Prod.fst (@ha (i, true) (j, true) h)).symm
    have ne : ∀ j ∈ S, j ≠ i := fun j hj e => hi (e ▸ hj)
    have k0 : ∀ x, τ x = τ (a i) → E1.nxt x = E.nxt x ∧ v1 x = vt x := fun x hx =>
      n1 x fun j hj => ⟨by rw [hx]; exact d00 j (ne j hj), by rw [hx]; exact d01 j⟩
    have k1 : ∀ x, τ x = τ (E.rev (a i)) → E1.nxt x = E.nxt x ∧ v1 x = vt x := fun x hx =>
      n1 x fun j hj => ⟨by rw [hx]; exact d10 j, by rw [hx]; exact d11 j (ne j hj)⟩
    have e1 : E1.nxt (a i) = E.nxt (a i) := (k0 _ rfl).1
    have e2 : E1.nxt (E.nxt (a i)) = E.nxt (E.nxt (a i)) := (k0 _ (hτ _)).1
    have f1 : E1.nxt (E.rev (a i)) = E.nxt (E.rev (a i)) := (k1 _ rfl).1
    have f2 : E1.nxt (E.nxt (E.rev (a i))) = E.nxt (E.nxt (E.rev (a i))) := (k1 _ (hτ _)).1
    have q : E1.Quad (a i) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [r1]; exact E.rev_ne _
      · rw [r1, e1]; exact fun h => d10 i (by rw [h, hτ])
      · rw [r1, e1, e2]; exact fun h => d10 i (by rw [h, hτ, hτ])
    refine ⟨flip q, E1.fvt v1 (a i), flip_tw q T1, r1, ro1, ?_, ?_, ?_⟩
    · intro x hx
      have hxi := hx i (Finset.mem_insert_self _ _)
      obtain ⟨g1, g2⟩ := n1 x fun j hj => hx j (Finset.mem_insert_of_mem hj)
      constructor
      · rw [flip_nxt, fnxt_out, g1]
        simp only [r1, e1, e2, f1, f2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
        · exact hxi.1 rfl
        · exact hxi.1 (hτ _)
        · exact hxi.1 (by rw [hτ, hτ])
        · exact hxi.2 rfl
        · exact hxi.2 (hτ _)
        · exact hxi.2 (by rw [hτ, hτ])
      · rw [fvt_out, g2]
        · rintro rfl; exact hxi.1 rfl
        · rw [r1]; rintro rfl; exact hxi.2 rfl
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [flip_ends q T1, r1, e1, e2, f1, f2, (k0 _ (by rw [hτ, hτ])).2, (k1 _ (by rw [hτ, hτ])).2]
      · rw [flip_ends_out q T1, s1 j hj]
        · exact fun h => d00 j (ne j hj) (by rw [h])
        · rw [r1]; exact fun h => d10 j (by rw [h])
    · intro x hx
      have hxi := hx i (Finset.mem_insert_self _ _)
      rw [flip_ends_out q T1 hxi.1 (by rw [r1]; exact hxi.2)]
      exact o1 x fun j hj => hx j (Finset.mem_insert_of_mem hj)

theorem osix_inj {E : Darts D} (τ : D → Q) (hτ : ∀ d, τ (E.nxt d) = τ d) {a b : D} (h : τ a ≠ τ b) :
    Injective (E.osix a b) := by
  have n := E.nxt_ne
  have n2 := E.nxt2_ne
  have ab : ∀ x y, τ x = τ a → τ y = τ b → x ≠ y := fun x y hx hy e => h (by rw [← hx, e, hy])
  have h1 := hτ a
  have h2 : τ (E.nxt (E.nxt a)) = τ a := by rw [hτ, hτ]
  have h3 := hτ b
  have h4 : τ (E.nxt (E.nxt b)) = τ b := by rw [hτ, hτ]
  have key : ∀ i j : Fin 6, i < j → E.osix a b i ≠ E.osix a b j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | (exfalso; revert hij; decide)
      | exact (n _).symm
      | exact (n2 _).symm
      | exact ab _ _ rfl rfl
      | exact ab _ _ rfl h3
      | exact ab _ _ rfl h4
      | exact ab _ _ h1 rfl
      | exact ab _ _ h1 h3
      | exact ab _ _ h1 h4
      | exact ab _ _ h2 rfl
      | exact ab _ _ h2 h3
      | exact ab _ _ h2 h4
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key _ _ h)
  · exact h
  · exact absurd hij.symm (key _ _ h)

/-- Tubes between different triangles, one after another. -/
theorem tubes [DecidableEq κ] [Fintype D] {E : Darts D} {vt : D → K} (T : Tw E vt) (τ : D → Q)
    (hτ : ∀ d, τ (E.nxt d) = τ d) (a b : κ → D) (s : κ → Fin 3)
    (ha : Injective fun p : κ × Bool => τ (if p.2 then b p.1 else a p.1)) (S : Finset κ) :
    ∃ (D' : Type) (_ : Fintype D') (E' : Darts D') (vt' : D' → K) (e : D → D'), Tw E' vt' ∧ Injective e ∧
      Fintype.card D' = Fintype.card D + 12 * S.card ∧
      (∀ x, (∀ i ∈ S, τ x ≠ τ (a i) ∧ τ x ≠ τ (b i)) → E'.nxt (e x) = e (E.nxt x)) ∧
      (∀ x, ends E' vt' (e x) = ends E vt x) ∧
      ∀ i ∈ S, ∀ k, ∃ y, ends E' vt' y =
        (vt (E.osix (a i) (b i) (cA (s i) k)), vt (E.osix (a i) (b i) (cB (s i) k))) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨D, inferInstance, E, vt, id, T, injective_id, by simp, fun _ _ => rfl, fun _ => rfl, by simp⟩
  | insert i S hi ih =>
    obtain ⟨D1, F1, E1, v1, e, T1, he, hc, n1, o1, s1⟩ := ih
    have v1e : ∀ x, v1 (e x) = vt x := fun x => congrArg Prod.fst (o1 x)
    have d00 : ∀ j, j ≠ i → τ (a i) ≠ τ (a j) := fun j hj h => hj (congrArg Prod.fst (@ha (i, false) (j, false) h)).symm
    have d01 : ∀ j, τ (a i) ≠ τ (b j) := fun j h => by simpa using congrArg Prod.snd (@ha (i, false) (j, true) h)
    have d10 : ∀ j, τ (b i) ≠ τ (a j) := fun j h => by simpa using congrArg Prod.snd (@ha (i, true) (j, false) h)
    have d11 : ∀ j, j ≠ i → τ (b i) ≠ τ (b j) := fun j hj h =>
      hj (congrArg Prod.fst (@ha (i, true) (j, true) h)).symm
    have ne : ∀ j ∈ S, j ≠ i := fun j hj e => hi (e ▸ hj)
    have k0 : ∀ x, τ x = τ (a i) → E1.nxt (e x) = e (E.nxt x) := fun x hx =>
      n1 x fun j hj => ⟨by rw [hx]; exact d00 j (ne j hj), by rw [hx]; exact d01 j⟩
    have k1 : ∀ x, τ x = τ (b i) → E1.nxt (e x) = e (E.nxt x) := fun x hx =>
      n1 x fun j hj => ⟨by rw [hx]; exact d10 j, by rw [hx]; exact d11 j (ne j hj)⟩
    have ho : ∀ k, E1.osix (e (a i)) (e (b i)) k = e (E.osix (a i) (b i) k) := by
      have a1 := k0 (a i) rfl
      have a2 := k0 (E.nxt (a i)) (hτ _)
      have b1 := k1 (b i) rfl
      have b2 := k1 (E.nxt (b i)) (hτ _)
      intro k; fin_cases k <;> simp [osix, a1, a2, b1, b2]
    have hoi : Injective (E1.osix (e (a i)) (e (b i))) := by
      intro k l h
      rw [ho, ho] at h
      exact osix_inj τ hτ (d01 i) (he h)
    have hτo : ∀ k, τ (E.osix (a i) (b i) k) = τ (a i) ∨ τ (E.osix (a i) (b i) k) = τ (b i) := by
      intro k; fin_cases k <;> simp [osix, hτ]
    refine ⟨D1 ⊕ Fin 12, inferInstance, tube hoi (osix_nxt E1 _ _) (s i) T1.tw,
      tvt (E1.osix (e (a i)) (e (b i))) (s i) v1, fun x => .inl (e x), tube_tw _ _ _ _ T1,
      fun x y h => he (Sum.inl.inj h), ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, hc, Finset.card_insert_of_notMem hi, Fintype.card_fin]; ring
    · intro x hx
      have hxi := hx i (Finset.mem_insert_self _ _)
      rw [tube_nxt, tnxt_out, n1 x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
      intro k h
      rw [ho] at h
      have := he h
      rcases hτo k with h' | h' <;> rw [this] at h'
      · exact hxi.1 h'
      · exact hxi.2 h'
    · intro x; rw [tube_ends, o1]
    · intro j hj k
      rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨y, hy⟩ := tube_new hoi (osix_nxt E1 _ _) (s j) T1.tw (vt := v1) k
        exact ⟨y, by rw [hy, ho, ho, v1e, v1e]⟩
      · obtain ⟨y, hy⟩ := s1 j hj k
        exact ⟨.inl y, by rw [tube_ends, hy]⟩

/-- Flips and tubes together. -/
theorem surgery [Fintype ι] [Fintype κ] [Fintype D] {E : Darts D} {vt : D → K} (T : Tw E vt) (τ : D → Q)
    (hτ : ∀ d, τ (E.nxt d) = τ d) (f : ι → D) (a b : κ → D) (s : κ → Fin 3)
    (hf : Injective fun p : ι × Bool => τ (if p.2 then E.rev (f p.1) else f p.1))
    (ht : Injective fun p : κ × Bool => τ (if p.2 then b p.1 else a p.1))
    (hd : ∀ i j, τ (f i) ≠ τ (a j) ∧ τ (f i) ≠ τ (b j) ∧ τ (E.rev (f i)) ≠ τ (a j) ∧ τ (E.rev (f i)) ≠ τ (b j)) :
    ∃ (D' : Type) (_ : Fintype D') (E' : Darts D') (vt' : D' → K), Tw E' vt' ∧
      Fintype.card D' = Fintype.card D + 12 * Fintype.card κ ∧
      (∀ x, (∀ i, x ≠ f i ∧ x ≠ E.rev (f i)) → ∃ y, ends E' vt' y = ends E vt x) ∧
      (∀ i, ∃ y, ends E' vt' y = (vt (E.nxt (E.nxt (f i))), vt (E.nxt (E.nxt (E.rev (f i)))))) ∧
      ∀ i k, ∃ y, ends E' vt' y =
        (vt (E.osix (a i) (b i) (cA (s i) k)), vt (E.osix (a i) (b i) (cB (s i) k))) := by
  classical
  obtain ⟨E1, v1, T1, r1, ro1, n1, s1, o1⟩ := flips T τ hτ f hf Finset.univ
  -- the triangles of the tubes are not touched by the flips
  have ka : ∀ j x, τ x = τ (a j) → E1.nxt x = E.nxt x ∧ v1 x = vt x := fun j x hx =>
    n1 x fun i _ => ⟨by rw [hx]; exact (hd i j).1.symm, by rw [hx]; exact (hd i j).2.2.1.symm⟩
  have kb : ∀ j x, τ x = τ (b j) → E1.nxt x = E.nxt x ∧ v1 x = vt x := fun j x hx =>
    n1 x fun i _ => ⟨by rw [hx]; exact (hd i j).2.1.symm, by rw [hx]; exact (hd i j).2.2.2.symm⟩
  -- names of the new triangles
  let O : κ → Fin 6 → D := fun j => E1.osix (a j) (b j)
  have hO : ∀ j k, O j k = E.osix (a j) (b j) k := by
    intro j k
    have a1 := (ka j _ rfl).1
    have a2 := (ka j _ (hτ (a j))).1
    have b1 := (kb j _ rfl).1
    have b2 := (kb j _ (hτ (b j))).1
    fin_cases k <;> simp [O, osix, a1, a2, b1, b2]
  have hvO : ∀ j k, v1 (O j k) = vt (O j k) := by
    intro j k
    rw [hO]
    fin_cases k
    · exact (ka j _ rfl).2
    · exact (ka j _ (hτ _)).2
    · exact (ka j (E.nxt (E.nxt (a j))) (by rw [hτ, hτ])).2
    · exact (kb j _ rfl).2
    · exact (kb j _ (hτ _)).2
    · exact (kb j (E.nxt (E.nxt (b j))) (by rw [hτ, hτ])).2
  let Q' := Quot fun x y => E1.nxt x = y
  let τ' : D → Q' := Quot.mk _
  have hτ' : ∀ d, τ' (E1.nxt d) = τ' d := fun d =>
    (Quot.sound (r := fun x y => E1.nxt x = y) rfl).symm
  -- a new triangle at a tube is an old triangle
  have back : ∀ j (c : Bool) x, τ' x = τ' (if c then b j else a j) → τ x = τ (if c then b j else a j) := by
    intro j c x h
    have key : ∀ x y, E1.nxt x = y → (τ x = τ (if c then b j else a j) ↔ τ y = τ (if c then b j else a j)) := by
      rintro x _ rfl
      have ab : ∀ z, τ z = τ (if c then b j else a j) → E1.nxt z = E.nxt z := by
        intro z hz; cases c
        · exact (ka j z (by simpa using hz)).1
        · exact (kb j z (by simpa using hz)).1
      constructor
      · intro hx; rw [ab x hx, hτ, hx]
      · intro hx
        have h1 := ab _ hx
        have h2 : τ (E1.nxt (E1.nxt x)) = τ (if c then b j else a j) := by rw [h1, hτ, hx]
        have h3 := ab _ h2
        rw [E1.nxt3] at h3
        rw [h3, hτ, h2]
    have := congrArg (Quot.lift (fun x => τ x = τ (if c then b j else a j)) fun x y h => propext (key x y h)) h
    exact this.mpr rfl
  have ht' : Injective fun p : κ × Bool => τ' (if p.2 then b p.1 else a p.1) :=
    fun p q h => ht (back q.1 q.2 _ h)
  obtain ⟨D2, F2, E2, v2, e, T2, he, hc, n2, o2, s2⟩ := tubes T1 τ' hτ' a b s ht' Finset.univ
  refine ⟨D2, F2, E2, v2, T2, by rw [hc]; rfl, fun x hx => ⟨e x, by rw [o2, o1 x fun i _ => hx i]⟩,
    fun i => ⟨e (f i), by rw [o2, s1 i (Finset.mem_univ _)]⟩, fun i k => ?_⟩
  obtain ⟨y, hy⟩ := s2 i (Finset.mem_univ _) k
  refine ⟨y, ?_⟩
  rw [hy]
  change (v1 (O i _), v1 (O i _)) = _
  rw [hvO, hvO, hO, hO]

end Darts

/-- Two-sided drawings with `n` empires of `m` countries and `c` directed borders, all empires joined. -/
def Tp (c m n : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (E : Darts D) (vt : D → Fin n × Fin m), Tw E vt ∧ Fintype.card D = c ∧
    ∀ i j, i ≠ j → (∃ d, (vt d).1 = i ∧ (vt (E.nxt d)).1 = j) ∨ ∃ d, (vt d).1 = j ∧ (vt (E.nxt d)).1 = i

/-- One more handle. -/
theorem Tp.tube {c m n : ℕ} (h : Tp c m n) (hc : 3 < c) : Tp (c + 12) m n := by
  classical
  obtain ⟨D, F, E, vt, T, h1, h2⟩ := h
  let Q := Quot fun x y => E.nxt x = y
  let τ : D → Q := Quot.mk _
  have hτ : ∀ d, τ (E.nxt d) = τ d := fun d =>
    (Quot.sound (r := fun x y => E.nxt x = y) rfl).symm
  -- a second triangle
  obtain ⟨b, hb⟩ : ∃ b, b ∉ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D) := by
    by_contra hh
    push_neg at hh
    have h3 : Finset.univ ⊆ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D) := fun x _ => hh x
    have h4 := Finset.card_le_card h3
    rw [Finset.card_univ, h1] at h4
    have := h4.trans Finset.card_le_three
    omega
  have hab : τ E.root ≠ τ b := by
    intro h
    have key : ∀ x y, E.nxt x = y → ((x ∈ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D)) ↔
        y ∈ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D)) := by
      rintro x _ rfl
      have i := E.nxt_inj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · simp
        · simp
        · left; exact E.nxt3 _
      · rintro (h | h | h)
        · right; right; exact i (by rw [h, E.nxt3])
        · left; exact i h
        · right; left; exact i h
    have := congrArg (Quot.lift (fun x => x ∈ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D))
      fun x y h => propext (key x y h)) h
    exact hb ((iff_of_eq this).mp (Finset.mem_insert_self _ _))
  obtain ⟨D', F', E', v', e, T', -, h3, -, h4, -⟩ := Darts.tubes (κ := Unit) T τ hτ (fun _ => E.root) (fun _ => b)
    (fun _ => 0) (by
      rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ h
      cases x <;> cases y <;> first | rfl | exact absurd h hab | exact absurd h.symm hab) Finset.univ
  refine ⟨D', F', E', v', T', by rw [h3, h1]; simp, fun i j hij => ?_⟩
  have h5 : ∀ d, v' (e d) = vt d ∧ v' (E'.nxt (e d)) = vt (E.nxt d) := fun d =>
    ⟨congrArg Prod.fst (h4 d), congrArg Prod.snd (h4 d)⟩
  rcases h2 i j hij with ⟨d, a1, a2⟩ | ⟨d, a1, a2⟩
  · exact .inl ⟨e d, by rw [(h5 d).1, a1], by rw [(h5 d).2, a2]⟩
  · exact .inr ⟨e d, by rw [(h5 d).1, a1], by rw [(h5 d).2, a2]⟩

/-- From directed borders to the map. -/
theorem Tp.possible {c m n : ℕ} (h : Tp c m n) : ∃ χ : ℤ, 6 * χ = 6 * (m * n) - c ∧ Possible true χ m n := by
  classical
  obtain ⟨D, F, E, vt, T, hcard, hj⟩ := h
  let G : D × Bool → Fin n × Fin m := fun x => vt (if x.2 then E.nxt x.1 else x.1)
  have Ge : ∀ x, G (E.toMap.e x) = G x := by
    rintro ⟨d, b⟩; cases b <;> simp [G, E.nxt3]
  have hv' : ∀ d, vt (E.nxt (E.rev d)) = vt d := fun d => by rw [← T.hv, E.rev_rev]
  have Gf : ∀ x, G (E.toMap.f x) = G x := by
    rintro ⟨d, b⟩
    cases b <;> simp [G, T.tw, T.hv, hv']
  have Gs : Surjective G := fun p => by
    obtain ⟨d, rfl⟩ := T.sur p; exact ⟨(d, false), rfl⟩
  have Ce : ∀ d, cell E.toMap.e E.toMap.f (d, true) = cell E.toMap.e E.toMap.f (E.nxt d, false) :=
    fun d => (cell_left (a := E.toMap.e) (b := E.toMap.f) (d, true)).symm
  have key : ∀ d d', vt d = vt d' →
      cell E.toMap.e E.toMap.f (d, false) = cell E.toMap.e E.toMap.f (d', false) := by
    intro d d' hd
    have := T.sep (fun x => cell E.toMap.e E.toMap.f (x, false) = cell E.toMap.e E.toMap.f (d', false))
      ?_ d d' hd
    · exact this.mpr rfl
    · intro d
      have := cell_right (a := E.toMap.e) (b := E.toMap.f) (d, true)
      rw [Darts.toMap_f, Darts.fP_apply, T.tw, Ce] at this
      exact congrArg (· = _) this
  have Gsep : ∀ x y, G x = G y → cell E.toMap.e E.toMap.f x = cell E.toMap.e E.toMap.f y := by
    have : ∀ x, cell E.toMap.e E.toMap.f x =
        cell E.toMap.e E.toMap.f (if x.2 then E.nxt x.1 else x.1, false) := by
      rintro ⟨d, b⟩; cases b
      · rfl
      · exact Ce d
    intro x y h
    rw [this x, this y]
    exact key _ _ h
  let φ : E.toMap.Country ≃ Fin n × Fin m := cellEquiv G Ge Gf Gs Gsep
  have h1 : Nat.card E.toMap.Country = n * m := by
    rw [Nat.card_congr φ]; simp
  have h2 := E.toMap.card_border
  have h3 := E.toMap.card_corner E.toMap_tri
  have h4 : Fintype.card (D × Bool) = 2 * c := by rw [Fintype.card_prod, hcard]; simp; ring
  rw [h4] at h2 h3
  refine ⟨E.toMap.euler, ?_, D × Bool, inferInstance, E.toMap, rfl, ?_, fun C => (φ C).1, fun i => ?_, fun i j hij => ?_⟩
  · unfold SurfaceMap.euler
    rw [h1]
    push_cast
    have h2' : (2 * c : ℤ) = 4 * (Nat.card (Cells E.toMap.v E.toMap.f) : ℤ) := by exact_mod_cast h2
    have h3' : (2 * c : ℤ) = 6 * (Nat.card (Cells E.toMap.v E.toMap.e) : ℤ) := by exact_mod_cast h3
    linarith
  · refine ⟨fun _ => rfl, fun _ => ⟨fun x => x.2, ?_⟩⟩
    rintro ⟨d, b⟩
    cases b <;> simp [T.tw]
  · rw [Nat.card_congr (φ.subtypeEquiv (q := fun p : Fin n × Fin m => p.1 = i) fun C => Iff.rfl)]
    let ψ : {p : Fin n × Fin m // p.1 = i} ≃ Fin m :=
      ⟨fun p => p.1.2, fun k => ⟨(i, k), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by
        have h : a = i := h
        subst h; rfl, fun k => rfl⟩
    rw [Nat.card_congr ψ]; simp
  · have hG : ∀ x, (φ (E.toMap.country x)).1 = (G x).1 := fun x => rfl
    simp only [hG]
    rcases hj i j hij with ⟨d, e1, e2⟩ | ⟨d, e1, e2⟩
    · exact ⟨(d, false), e1, e2⟩
    · exact ⟨(d, true), e2, e1⟩

end HeawoodEmpire
