import conjectures.shuffle_sorting.Ends

/-! Gadget A, with its numerical conditions. -/

namespace ShuffleSort

open Finset

lemma zr_restrict {R W : Type*} [Fintype R] [Fintype W] (f : R → W) (hf : Function.Injective f) (y : W → Bool) :
    zr (y ∘ f) ≤ zr y := by
  unfold zr
  refine card_le_card_of_injOn f (fun a ha => ?_) (hf.injOn)
  simpa using ha

lemma crowded_zero {P : Type} [Fintype P] {J1 : Type} [Fintype J1] {g : ℕ} (x : P → Bool) (e : P ≃ J1 × V g) (h : ∀ p, x p = true) :
    crowded x e = 0 := by
  unfold crowded
  refine sum_eq_zero fun j _ => ?_
  unfold crowd
  have : zr (fun v => x (e.symm (j, v))) = 0 := by
    unfold zr; rw [card_eq_zero, filter_eq_empty_iff]; intro v _; simp [h]
  rw [this]; simp

/-- The words near the two ends of a small cube. -/
def nearEnds (g : ℕ) : Finset (V g) := {v | wt v < 4 ∨ wt (neg v) < 4}

theorem ends_exists (I : Type) [Fintype I] [DecidableEq I] (K ρ g w1 mmax U : ℕ) (vv : ℕ → ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hρ : 1 ≤ ρ) (hρg : ρ + g ≤ K) (hw1 : w1 ≤ K) (hlow : #{v : V K | wt v < w1} ≤ 2 ^ (K - ρ))
    (hvv : ∀ m s, s * ∑ w ∈ range (w1 + 1), K.choose w ≤ m * K.choose (K / 2) → s ≤ vv m)
    (hJ : 0 < Fintype.card I * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)))
    (hmax : mmax ≤ Fintype.card I * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)))
    (hU : Fintype.card I * (2 * 2 ^ (K - ρ)) + Fintype.card I * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)) * #(nearEnds g) ≤ U)
    (hU2 : U ≤ Fintype.card I * 2 ^ K)
    (hnum : ∑ m ∈ Icc (2 ^ w1) mmax, ((∑ j ∈ range (vv m + 1), (Fintype.card I * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)) * 2 ^ g).choose j : ℕ) : ℝ) *
      ((((Fintype.card I * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)) : ℕ) : ℝ) * 2 ^ g + 1) *
        Real.exp (3 * (m / ((Fintype.card I * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)) : ℕ) : ℝ) : ℝ) ^ 7 * m) *
      (m / ((Fintype.card I * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)) : ℕ) : ℝ) : ℝ) ^ (ε * m / 2)) < 1 / 2) :
    ∃ F : (I × V K → Bool) → I × V K → Bool, Net K 2 F ∧ ∃ up : Finset (I × V K), #up = U ∧
      ∀ x, (zr x ≤ mmax → (#{w | F x w = false ∧ w ∉ up} : ℝ) ≤ ε * zr x) ∧
        (on x ≤ mmax → (#{w | F x w = true ∧ w ∉ up} : ℝ) ≤ ε * on x) := by
  classical
  set M := Fintype.card I with hM
  set a := 2 ^ (K - ρ - g) * (2 ^ ρ - 2) with ha
  have h2ρ : 2 ≤ 2 ^ ρ := by calc 2 = 2 ^ 1 := rfl
                              _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ
  have hK1 : 2 ^ (K - ρ) * 2 ^ ρ = 2 ^ K := by rw [← pow_add]; congr 1; omega
  have hK2 : 2 ^ (K - ρ - g) * 2 ^ g = 2 ^ (K - ρ) := by rw [← pow_add]; congr 1; omega
  have hag : a * 2 ^ g = 2 ^ K - 2 * 2 ^ (K - ρ) := by
    rw [ha, mul_right_comm, hK2, Nat.mul_sub, hK1, mul_comm 2]
  have h2K : 2 * 2 ^ (K - ρ) ≤ 2 ^ K := by rw [← hK1, mul_comm]; exact Nat.mul_le_mul_left _ h2ρ
  -- the places that go up at once
  have hneg : #{v : V K | wt (neg v) < w1} ≤ 2 ^ (K - ρ) := by
    refine le_trans (le_of_eq ?_) hlow
    exact card_equiv negE_aux.toPerm fun v => by simp [Function.Involutive.toPerm]
  obtain ⟨P, hP1, hP2⟩ := exists_superset_card_eq (s := ({v : V K | wt v < w1 ∨ wt (neg v) < w1} : Finset _)) (n := 2 * 2 ^ (K - ρ))
    (by rw [filter_or]; exact (card_union_le _ _).trans (by omega)) (by simpa using h2K)
  set Z := Pᶜ with hZ
  have hZ1 : ∀ v ∈ Z, w1 ≤ wt v ∧ w1 ≤ wt (neg v) := by
    intro v hv
    by_contra hcon
    refine (mem_compl.1 hv) (hP1 ?_)
    simp only [mem_filter, mem_univ, true_and]
    by_contra hcon2
    push Not at hcon2
    exact hcon hcon2
  have hZc : #Z = a * 2 ^ g := by rw [hZ, card_compl, hP2, hag]; simp
  let R := {p : I × V K // p.2 ∈ Z}
  let Rc := {p : I × V K // ¬ p.2 ∈ Z}
  have hcR : ∀ Z' : Finset (V K), Fintype.card {p : I × V K // p.2 ∈ Z'} = M * #Z' := by
    intro Z'
    rw [Fintype.card_subtype, hM, ← card_univ, ← card_product]
    congr 1; ext p; simp
  let J1 := Fin (M * a)
  let J2 := Fin (M * (2 * 2 ^ (K - ρ - g)))
  have cR : Fintype.card R = Fintype.card J1 * 2 ^ g := by rw [hcR Z, hZc]; simp [J1, mul_assoc]
  have cRc : Fintype.card Rc = Fintype.card J2 * 2 ^ g := by
    have h1 : Fintype.card Rc = M * #P := by
      rw [← hcR P]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by simp [hZ])
    rw [h1, hP2, ← hK2]; simp [J2]; ring
  have cJ1 : Fintype.card J1 = M * a := by simp [J1]
  -- the two families of patterns
  let Fm1 : ℕ → Finset (R → Bool) := fun m => ({y ∈ monoc I K | zr y = m}).image fun y => fun p : R => y p.1
  let Fm2 : ℕ → Finset (R → Bool) := fun m => ({y ∈ monoc I K | zr y = m}).image fun y => fun p : R => y (p.1.1, neg p.1.2)
  let Cnt : ℕ → ℕ := fun m => ∑ j ∈ range (vv m + 1), (M * a * 2 ^ g).choose j
  have hF1 : ∀ m, #(Fm1 m) ≤ Cnt m := by
    intro m
    have := card_high (I := I) (v := vv m) hw1 Z (fun u hu => (hZ1 u hu).1) (hvv m)
    rwa [hcR Z, hZc, ← mul_assoc] at this
  have hF2 : ∀ m, #(Fm2 m) ≤ Cnt m := by
    intro m
    let Z' : Finset (V K) := Z.image neg
    have hc' : #Z' = #Z := card_image_of_injective _ negE_aux.injective
    have := card_high (I := I) (v := vv m) hw1 Z' (fun u hu => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      exact (hZ1 v hv).2) (hvv m)
    rw [hcR Z', hc', hZc, ← mul_assoc] at this
    refine le_trans ?_ this
    let ψ : R → {p : I × V K // p.2 ∈ Z'} := fun p => ⟨(p.1.1, neg p.1.2), mem_image_of_mem _ p.2⟩
    have h1 : Fm2 m = (({y ∈ monoc I K | zr y = m}).image fun y => fun p : {p : I × V K // p.2 ∈ Z'} => y p.1).image fun q => q ∘ ψ := by
      rw [image_image]; rfl
    rw [h1]
    exact card_image_le
  have hz1 : ∀ m, ∀ x ∈ Fm1 m, zr x ≤ m := by
    intro m x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [← (mem_filter.1 hy).2]
    exact zr_restrict (fun p : R => p.1) Subtype.val_injective y
  have hz2 : ∀ m, ∀ x ∈ Fm2 m, zr x ≤ m := by
    intro m x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [← (mem_filter.1 hy).2]
    refine zr_restrict (fun p : R => (p.1.1, neg p.1.2)) (fun p q h => ?_) y
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 (negE_aux.injective h.2))
  have hnum' : ∑ m ∈ Icc (2 ^ w1) mmax, (Cnt m : ℝ) * ((Fintype.card J1 * 2 ^ g + 1) * Real.exp (3 * (m / Fintype.card J1 : ℝ) ^ 7 * m) *
      (m / Fintype.card J1 : ℝ) ^ (ε * m / 2)) < 1 / 2 := by
    rw [cJ1]; exact hnum
  obtain ⟨S1, b1, c1⟩ := few_bad_set (P := R) (J1 := J1) (g := g) cR (by rw [cJ1]; exact hJ) ε (2 ^ w1) mmax (by positivity) (by rw [cJ1]; exact hmax) Cnt Fm1 hF1 hz1 hnum'
  obtain ⟨S2, b2, c2⟩ := few_bad_set (P := R) (J1 := J1) (g := g) cR (by rw [cJ1]; exact hJ) ε (2 ^ w1) mmax (by positivity) (by rw [cJ1]; exact hmax) Cnt Fm2 hF2 hz2 hnum'
  obtain ⟨e1, he1, he2⟩ : ∃ e1 : R ≃ J1 × V g, (∀ m ∈ Icc (2 ^ w1) mmax, ∀ x ∈ Fm1 m, (crowded x e1 : ℝ) ≤ ε * m) ∧
      (∀ m ∈ Icc (2 ^ w1) mmax, ∀ x ∈ Fm2 m, (crowded x e1 : ℝ) ≤ ε * m) := by
    obtain ⟨e1, he⟩ : ∃ e1, e1 ∉ S1 ∪ S2 := by
      by_contra hcon
      push Not at hcon
      have h2 := (card_le_card (fun e _ => hcon e : (univ : Finset (R ≃ J1 × V g)) ⊆ S1 ∪ S2)).trans (card_union_le _ _)
      rw [card_univ] at h2
      have h3 : (Fintype.card (R ≃ J1 × V g) : ℝ) ≤ #S1 + #S2 := by exact_mod_cast h2
      linarith
    rw [mem_union, not_or] at he
    exact ⟨e1, c1 e1 he.1, c2 e1 he.2⟩
  let e2 : Rc ≃ J2 × V g := Fintype.equivOfCardEq (by rw [cRc]; simp)
  let e : I × V K ≃ (J1 ⊕ J2) × V g :=
    (Equiv.sumCompl (fun p : I × V K => p.2 ∈ Z)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumProdDistrib J1 J2 (V g)).symm)
  have hein : ∀ j v, e.symm (Sum.inl j, v) = (e1.symm (j, v)).1 := fun j v => rfl
  let G1 : (I × V K → Bool) → I × V K → Bool := fun x p => bf K (fun u => x (p.1, u)) p.2
  let G2 : (I × V K → Bool) → I × V K → Bool := fun x p => bf g (fun u => x (e.symm ((e p).1, u))) (e p).2
  have hG2 : Basic K G2 := by
    refine Basic.of_prod (g := g) (J := J1 ⊕ J2) (by omega) ?_ e e fun _ _ => rfl
    have h1 : Fintype.card (J1 ⊕ J2) * 2 ^ g = M * 2 ^ (K - g) * 2 ^ g := by
      rw [Fintype.card_sum, add_mul, ← cR, ← cRc]
      have h2 : Fintype.card R + Fintype.card Rc = Fintype.card (I × V K) := by
        rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl _)
      rw [h2, mul_assoc, ← pow_add, show K - g + g = K by omega]
      simp [hM]
    rw [Nat.eq_of_mul_eq_mul_right (by positivity) h1]
    exact dvd_mul_left _ _
  let up0 : Finset (I × V K) := {w | (e w).1.isRight ∨ (e w).2 ∈ nearEnds g}
  have hup0 : #up0 ≤ U := by
    refine le_trans ?_ hU
    have h1 : #up0 = #({t : (J1 ⊕ J2) × V g | t.1.isRight ∨ t.2 ∈ nearEnds g} : Finset _) := card_equiv e fun w => by simp [up0]
    have h2 : ({t : (J1 ⊕ J2) × V g | t.1.isRight ∨ t.2 ∈ nearEnds g} : Finset _) ⊆
        ((univ : Finset J2).image Sum.inr ×ˢ (univ : Finset (V g))) ∪ ((univ : Finset J1).image Sum.inl ×ˢ nearEnds g) := by
      rintro ⟨j | j, v⟩ h
      · simp only [mem_filter, mem_univ, true_and, Sum.isRight_inl, Bool.false_eq_true, false_or] at h
        simp [h]
      · simp
    rw [h1]
    refine (card_le_card h2).trans ((card_union_le _ _).trans ?_)
    rw [card_product, card_product, card_image_of_injective _ Sum.inr_injective, card_image_of_injective _ Sum.inl_injective,
      card_univ, card_univ, card_univ, cJ1]
    have h3 : Fintype.card J2 * Fintype.card (V g) = M * (2 * 2 ^ (K - ρ)) := by
      rw [← hK2]; simp [J2]; ring
    rw [h3]
  obtain ⟨up, hup1, hup2⟩ := exists_superset_card_eq hup0 (by simpa [hM] using hU2)
  have hE0 : ∀ v ∉ nearEnds g, 4 ≤ wt v ∧ 4 ≤ wt (neg v) := by
    intro v hv
    simp only [nearEnds, mem_filter, mem_univ, true_and, not_or, not_lt] at hv
    exact hv
  -- misses are counted by crowded groups
  have hcount : ∀ (b : Bool) (y : I × V K → Bool), #{w | G2 y w = b ∧ w ∉ up} ≤
      ∑ j : J1, #{v | bf g (fun u => y (e1.symm (j, u)).1) v = b ∧ v ∉ nearEnds g} := by
    intro b y
    have h1 : #{w | G2 y w = b ∧ w ∉ up} ≤ #({t : J1 × V g | bf g (fun u => y (e1.symm (t.1, u)).1) t.2 = b ∧ t.2 ∉ nearEnds g} : Finset _) := by
      refine card_le_card_of_surjOn (fun t => e.symm (Sum.inl t.1, t.2)) ?_
      intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
      have h2 : w ∉ up0 := fun h => hw.2 (hup1 h)
      simp only [up0, mem_filter, mem_univ, true_and, not_or] at h2
      rcases hj : (e w).1 with j | j
      · refine ⟨(j, (e w).2), ?_, ?_⟩
        · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          refine ⟨?_, h2.2⟩
          have h3 := hw.1
          simp only [G2, hj] at h3
          exact h3
        · simp only
          rw [← hj]; simp
      · exact absurd (by rw [hj]; rfl) h2.1
    refine h1.trans (le_of_eq ?_)
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => (card_filter _ _).symm
  refine ⟨G2 ∘ G1, (basic_cubes I K).net.comp hG2.net, up, hup2, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 : (#{w | (G2 ∘ G1) x w = false ∧ w ∉ up} : ℝ) ≤ crowded (fun p : R => G1 x p.1) e1 := by
      exact_mod_cast (hcount false (G1 x)).trans (sum_le_sum fun j _ => miss_zero _ hE0 _)
    refine h1.trans ?_
    by_cases hlo : 2 ^ w1 ≤ zr x
    · refine he1 (zr x) (mem_Icc.2 ⟨hlo, hx⟩) _ (mem_image.2 ⟨G1 x, mem_filter.2 ⟨cubes_mem I K x, (basic_cubes I K).zr x⟩, rfl⟩)
    · have : crowded (fun p : R => G1 x p.1) e1 = 0 := by
        refine crowded_zero _ _ fun p => ?_
        by_contra hcon
        rw [Bool.not_eq_true] at hcon
        have h2 := two_pow_wt_le _ _ hcon
        have h3 : zr (fun u => x (p.1.1, u)) ≤ zr x := zr_restrict (fun u => (p.1.1, u)) (fun u v h => (Prod.mk.inj h).2) x
        have h4 : 2 ^ w1 ≤ 2 ^ wt p.1.2 := Nat.pow_le_pow_right (by norm_num) (hZ1 _ p.2).1
        omega
      rw [this]; push_cast; positivity
  · have h1 : (#{w | (G2 ∘ G1) x w = true ∧ w ∉ up} : ℝ) ≤ crowded (fun p : R => !G1 x p.1) e1 := by
      exact_mod_cast (hcount true (G1 x)).trans (sum_le_sum fun j _ => miss_one _ hE0 _)
    refine h1.trans ?_
    let x' : I × V K → Bool := fun p => !x (p.1, neg p.2)
    have hx' : zr x' = on x := by
      rw [← zr_not]
      exact zr_comp (Equiv.prodCongr (Equiv.refl I) negE_aux.toPerm) (fun p => !x p)
    have hG : ∀ i v, G1 x' (i, neg v) = !G1 x (i, v) := by
      intro i v
      have := bf_not K (fun u => x (i, u)) (neg v)
      rw [show (fun j => !(neg v) j) = v from neg_neg' v] at this
      exact this
    have h5 : (fun p : R => !G1 x p.1) = fun p : R => G1 x' (p.1.1, neg p.1.2) := by funext p; exact (hG _ _).symm
    by_cases hlo : 2 ^ w1 ≤ on x
    · rw [h5]
      refine he2 (on x) (mem_Icc.2 ⟨hlo, hx⟩) _ (mem_image.2 ⟨G1 x', mem_filter.2 ⟨cubes_mem I K x', ?_⟩, rfl⟩)
      exact ((basic_cubes I K).zr x').trans hx'
    · have : crowded (fun p : R => !G1 x p.1) e1 = 0 := by
        rw [h5]
        refine crowded_zero _ _ fun p => ?_
        by_contra hcon
        rw [Bool.not_eq_true] at hcon
        have h2 := two_pow_wt_le _ _ hcon
        have h3 : zr (fun u => x' (p.1.1, u)) ≤ zr x' := zr_restrict (fun u => (p.1.1, u)) (fun u v h => (Prod.mk.inj h).2) x'
        have h4 : 2 ^ w1 ≤ 2 ^ wt (neg p.1.2) := Nat.pow_le_pow_right (by norm_num) (hZ1 _ p.2).2
        exact absurd (h4.trans (h2.trans h3)) (by rw [hx']; exact hlo)
      rw [this]; push_cast; positivity

end ShuffleSort
