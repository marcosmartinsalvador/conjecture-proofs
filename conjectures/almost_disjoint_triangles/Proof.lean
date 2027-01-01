import conjectures.almost_disjoint_triangles.Statement
import conjectures.almost_disjoint_triangles.Pair
import conjectures.almost_disjoint_triangles.Count

/-! # Almost disjoint triangles: the theorem -/

namespace AlmostDisjoint

open Finset

/-- the odd number with index `i` -/
def odd (i : ℕ) : ℕ := 2 * i - 1

/-- the point with odd number `x` -/
noncomputable def pt (q : ℝ) (L x : ℕ) : Space := !₂[U q L x, V q L x, (x : ℝ)]

theorem pt_inj {q : ℝ} {L x y : ℕ} (h : pt q L x = pt q L y) : x = y := by
  have := congrArg (fun p : Space => p 2) h
  simpa [pt] using this

/-- a vanishing combination of the points is a dependence -/
theorem dep_of {q : ℝ} {L : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} (h0 : ∑ x ∈ S, c x = 0)
    (h : ∑ x ∈ S, c x • pt q L x = 0) : Dep q L S c := by
  have e : ∀ i : Fin 3, ∑ x ∈ S, c x * pt q L x i = 0 := fun i => by
    have := congrArg (fun p : Space => p i) h
    simpa using this
  refine ⟨h0, ?_, ?_, ?_⟩
  · simpa [pt] using e 2
  · simpa [pt] using e 0
  · simpa [pt] using e 1

/-- weights of a point in the convex hull of a triangle -/
theorem weights {q : ℝ} {L : ℕ} {A : Finset ℕ} {p : Space}
    (h : p ∈ convexHull ℝ ((A.image (pt q L) : Finset Space) : Set Space)) :
    ∃ w : ℕ → ℝ, (∀ x ∈ A, 0 ≤ w x) ∧ (∀ x, x ∉ A → w x = 0) ∧ ∑ x ∈ A, w x = 1 ∧
      ∑ x ∈ A, w x • pt q L x = p := by
  rw [Finset.mem_convexHull'] at h
  obtain ⟨w, h0, h1, h2⟩ := h
  rw [sum_image fun x _ y _ hxy => pt_inj hxy] at h1 h2
  refine ⟨fun x => if x ∈ A then w (pt q L x) else 0, fun x hx => ?_, fun x hx => by simp [hx],
    ?_, ?_⟩
  · simp only [hx, ite_true]; exact h0 _ (mem_image_of_mem _ hx)
  · rw [← h1]; exact sum_congr rfl fun x hx => by simp [hx]
  · rw [← h2]; exact sum_congr rfl fun x hx => by simp [hx]

/-- two different triangles of the family are almost disjoint -/
theorem pair_ok {q : ℝ} {L : ℕ} {A B : Finset ℕ} (hA3 : A.card = 3) (hB3 : B.card = 3)
    (hi : (A ∩ B).card ≤ 1) (hS : Ok L (A ∪ B)) (hq : 24 * (L : ℝ) < q) (hL : L % 2 = 0)
    (gA : Good L (∑ x ∈ A, x)) (gB : Good L (∑ x ∈ B, x)) :
    AlmostDisjointPair (A.image (pt q L)) (B.image (pt q L)) := by
  have main : ∀ p, p ∈ convexHull ℝ ((A.image (pt q L) : Finset Space) : Set Space) →
      p ∈ convexHull ℝ ((B.image (pt q L) : Finset Space) : Set Space) →
      ∃ v, A ∩ B = {v} ∧ p = pt q L v := by
    intro p hpA hpB
    obtain ⟨a, a0, az, a1, a2⟩ := weights hpA
    obtain ⟨b, b0, bz, b1, b2⟩ := weights hpB
    have extA : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M), (∀ x, x ∉ A → f x = 0) →
        ∑ x ∈ A ∪ B, f x = ∑ x ∈ A, f x := fun f hf =>
      (sum_subset subset_union_left fun x _ hx => hf x hx).symm
    have extB : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M), (∀ x, x ∉ B → f x = 0) →
        ∑ x ∈ A ∪ B, f x = ∑ x ∈ B, f x := fun f hf =>
      (sum_subset subset_union_right fun x _ hx => hf x hx).symm
    have hdep : Dep q L (A ∪ B) (fun x => a x - b x) := by
      refine dep_of ?_ ?_
      · rw [sum_sub_distrib, extA a az, extB b bz, a1, b1, sub_self]
      · simp only [sub_smul]
        rw [sum_sub_distrib, extA (fun x => a x • pt q L x) fun x hx => by rw [az x hx, zero_smul],
          extB (fun x => b x • pt q L x) fun x hx => by rw [bz x hx, zero_smul], a2, b2, sub_self]
    have hp : ∀ x ∈ A, x ∉ B → 0 ≤ a x - b x := fun x hx hxB => by
      rw [bz x hxB, sub_zero]; exact a0 x hx
    have hn : ∀ x ∈ B, x ∉ A → a x - b x ≤ 0 := fun x hx hxA => by
      rw [az x hxA, zero_sub]; linarith [b0 x hx]
    rcases Nat.lt_or_ge (A ∩ B).card 1 with h | h
    · exfalso
      have hdis : Disjoint A B := by
        rw [disjoint_iff_inter_eq_empty]; exact card_eq_zero.1 (by omega)
      have nAB : ∀ x ∈ A, x ∉ B := fun _ h => disjoint_left.1 hdis h
      have nBA : ∀ x ∈ B, x ∉ A := fun _ h => disjoint_right.1 hdis h
      have hz := share_none hA3 hB3 hdis hS hq hL gA gB hdep (fun x hx => hp x hx (nAB x hx))
        fun x hx => hn x hx (nBA x hx)
      have : ∑ x ∈ A, a x = 0 := sum_eq_zero fun x hx => by
        have := hz x (mem_union_left B hx)
        simpa [bz x (nAB x hx)] using this
      rw [this] at a1; norm_num at a1
    · obtain ⟨v, hv⟩ := card_eq_one.1 (le_antisymm hi h)
      refine ⟨v, hv, ?_⟩
      have hz := share_one hA3 hB3 hv hS hq hL gA gB hdep hp hn
      have vA : v ∈ A := (mem_inter.1 (hv ▸ mem_singleton_self v)).1
      have az' : ∀ x ∈ A, x ≠ v → a x = 0 := fun x hx hxv => by
        have hxB : x ∉ B := fun hxB => hxv (by
          have := mem_inter.2 ⟨hx, hxB⟩
          rw [hv] at this
          exact mem_singleton.1 this)
        have := hz x (mem_union_left B hx)
        simpa [bz x hxB] using this
      have av : a v = 1 := by
        rw [← a1]
        exact (sum_eq_single_of_mem v vA fun x hx hxv => az' x hx hxv).symm
      rw [← a2, sum_eq_single_of_mem v vA fun x hx hxv => by rw [az' x hx hxv, zero_smul], av,
        one_smul]
  by_cases he : ∃ v, A ∩ B = {v}
  · obtain ⟨v, hv⟩ := he
    have vA : v ∈ A := (mem_inter.1 (hv ▸ mem_singleton_self v)).1
    have vB : v ∈ B := (mem_inter.1 (hv ▸ mem_singleton_self v)).2
    have mA := mem_image_of_mem (pt q L) vA
    have mB := mem_image_of_mem (pt q L) vB
    refine Or.inr ⟨pt q L v, mA, mB, ?_⟩
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v', hv', hp⟩ := main p h1 h2
      rw [hv] at hv'
      rw [hp, singleton_injective hv']
      exact Set.mem_singleton _
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨subset_convexHull ℝ _ (mem_coe.2 mA), subset_convexHull ℝ _ (mem_coe.2 mB)⟩
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.2 ?_)
    rintro p ⟨h1, h2⟩
    obtain ⟨v, hv, -⟩ := main p h1 h2
    exact he ⟨v, hv⟩

/-- three of the points do not lie on a line -/
theorem triangle_ok {q : ℝ} {L : ℕ} {A S : Finset ℕ} (hA3 : A.card = 3) (hAS : A ⊆ S)
    (hS4 : S.card = 4) (hS : Ok L S) (hq : 24 * (L : ℝ) < q) (hL : L % 2 = 0) :
    IsTriangle (A.image (pt q L)) := by
  refine ⟨by rw [card_image_of_injective _ fun x y h => pt_inj h, hA3], ?_⟩
  rw [affineIndependent_iff]
  intro s w h0 h1 e he
  classical
  -- carry the weights over to the indices
  let c : ℕ → ℝ := fun x => if h : pt q L x ∈ A.image (pt q L) then
    (if (⟨pt q L x, h⟩ : A.image (pt q L)) ∈ s then w ⟨pt q L x, h⟩ else 0) else 0
  have cz : ∀ x, x ∉ A → c x = 0 := fun x hx => by
    have : pt q L x ∉ A.image (pt q L) := fun h => by
      obtain ⟨y, hy, hxy⟩ := mem_image.1 h
      exact hx (pt_inj hxy ▸ hy)
    simp only [c, this, dite_false]
  have push : ∀ {M : Type} [AddCommMonoid M] (f : ℝ → Space → M), (∀ p, f 0 p = 0) →
      ∑ x ∈ A, f (c x) (pt q L x) = ∑ e ∈ s, f (w e) e := by
    intro M _ f hf
    let g : Space → M := fun p => f (if h : p ∈ A.image (pt q L) then
      (if (⟨p, h⟩ : A.image (pt q L)) ∈ s then w ⟨p, h⟩ else 0) else 0) p
    have h2 : ∑ e ∈ s, f (w e) e = ∑ e : A.image (pt q L), g e := by
      rw [← sum_subset (subset_univ s) fun e _ he => by
        simp only [g, e.2, dite_eq_left, Subtype.coe_eta, he, ite_false, hf]]
      exact sum_congr rfl fun e he => by
        simp only [g, e.2, dite_eq_left, Subtype.coe_eta, he, ite_true]
    rw [h2, sum_coe_sort (A.image (pt q L)) g, sum_image fun x _ y _ hxy => pt_inj hxy]
  have d : Dep q L A c := by
    refine dep_of ?_ ?_
    · rw [push (fun r _ => r) fun _ => rfl]; exact h0
    · rw [push (fun r p => r • p) fun p => zero_smul ℝ p]; exact h1
  have hz := dep4 hS4 hS hq hL (d.mono hAS fun x _ hx => cz x hx)
  obtain ⟨x, hx, hxe⟩ := mem_image.1 e.2
  have := hz x (hAS hx)
  have hmem : pt q L x ∈ A.image (pt q L) := mem_image_of_mem _ hx
  have hee : (⟨pt q L x, hmem⟩ : A.image (pt q L)) = e := Subtype.ext hxe
  simpa only [c, hmem, dite_eq_left, hee, he, ite_true] using this

/-- the count of pairs -/
theorem upper {n : ℕ} {V : Finset Space} {F : Finset (Finset Space)} (hV : V.card = n)
    (hF : IsFamily V F) : 6 * F.card ≤ n * (n - 1) := by
  classical
  have hdis : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → Disjoint s.offDiag t.offDiag := by
    intro s hs t ht hst
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rw [mem_offDiag] at h1 h2
    have hx : x ∈ convexHull ℝ (s : Set Space) ∩ convexHull ℝ (t : Set Space) :=
      ⟨subset_convexHull ℝ _ h1.1, subset_convexHull ℝ _ h2.1⟩
    have hy : y ∈ convexHull ℝ (s : Set Space) ∩ convexHull ℝ (t : Set Space) :=
      ⟨subset_convexHull ℝ _ h1.2.1, subset_convexHull ℝ _ h2.2.1⟩
    rcases hF.2 s hs t ht hst with h | ⟨v, -, -, h⟩
    · rw [h] at hx; exact hx
    · rw [h] at hx hy
      exact h1.2.2 (hx.trans hy.symm)
  have hcard := card_biUnion hdis
  have hsub : F.biUnion (fun t => t.offDiag) ⊆ V.offDiag := by
    intro p hp
    obtain ⟨t, ht, hpt⟩ := mem_biUnion.1 hp
    exact offDiag_mono (hF.1 t ht).1 hpt
  have h1 := card_le_card hsub
  rw [hcard, sum_congr rfl fun t ht => by rw [offDiag_card, (hF.1 t ht).2.1], sum_const,
    offDiag_card, hV, smul_eq_mul] at h1
  have : n * (n - 1) = n * n - n := by rw [Nat.mul_sub, mul_one]
  omega

/-- the points and the family -/
theorem lower (n : ℕ) : ∃ V F, V.card = n ∧ IsFamily V F ∧ n * (n - 3) ≤ 6 * F.card := by
  classical
  let L := 2 * n
  let q : ℝ := 24 * (L : ℝ) + 1
  have hq : 24 * (L : ℝ) < q := by simp [q]
  have hL : L % 2 = 0 := by omega
  have oinj : ∀ {x y}, 1 ≤ x → 1 ≤ y → odd x = odd y → x = y := by
    intro x y h1 h2 h; unfold odd at h; omega
  have ook : ∀ {s : Finset ℕ}, (∀ x ∈ s, 1 ≤ x ∧ x ≤ n) → Ok L (s.image odd) := by
    intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have := hs x hx
    unfold odd; omega
  have ocard : ∀ {s : Finset ℕ}, (∀ x ∈ s, 1 ≤ x ∧ x ≤ n) → (s.image odd).card = s.card :=
    fun hs => card_image_of_injOn fun x hx y hy h => oinj (hs x hx).1 (hs y hy).1 h
  have ointer : ∀ {s t : Finset ℕ}, (∀ x ∈ s, 1 ≤ x ∧ x ≤ n) → (∀ x ∈ t, 1 ≤ x ∧ x ≤ n) →
      s.image odd ∩ t.image odd = (s ∩ t).image odd := by
    intro s t hs ht
    ext y
    simp only [mem_inter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, x', hx', h⟩
      have := oinj (ht x' hx').1 (hs x hx).1 h
      exact ⟨x, ⟨hx, this ▸ hx'⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨x, h1, rfl⟩, x, h2, rfl⟩
  have ogood : ∀ {s}, s ∈ triples n → Good L (∑ x ∈ s.image odd, x) := by
    intro s hs
    obtain ⟨h3, hb, hsum⟩ := triple_spec hs
    rw [sum_image fun x hx y hy h => oinj (hb x hx).1 (hb y hy).1 h]
    have e : ∑ x ∈ s, odd x + 3 = 2 * ∑ x ∈ s, x := by
      rw [← h3, card_eq_sum_ones, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun x hx => by have := (hb x hx).1; unfold odd; omega
    unfold Good; omega
  let g : Finset ℕ → Finset Space := fun s => (s.image odd).image (pt q L)
  have ginj : ∀ s ∈ triples n, ∀ t ∈ triples n, g s = g t → s = t := by
    intro s hs t ht h
    have h1 := image_injective (fun x y h => pt_inj h) h
    have bs := (triple_spec hs).2.1
    have bt := (triple_spec ht).2.1
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_image.1 (h1 ▸ mem_image_of_mem odd hx)
      exact oinj (bt y hy).1 (bs x hx).1 hxy ▸ hy
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_image.1 (h1.symm ▸ mem_image_of_mem odd hx)
      exact oinj (bs y hy).1 (bt x hx).1 hxy ▸ hy
  have bV : ∀ x ∈ Icc 1 n, 1 ≤ x ∧ x ≤ n := fun x hx => mem_Icc.1 hx
  refine ⟨g (Icc 1 n), (triples n).image g, ?_, ⟨?_, ?_⟩, ?_⟩
  · show ((Icc 1 n).image odd |>.image (pt q L)).card = n
    rw [card_image_of_injective _ fun x y h => pt_inj h, ocard bV, Nat.card_Icc]; omega
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    obtain ⟨h3, hb, hsum⟩ := triple_spec hs
    have hsV : s ⊆ Icc 1 n := fun x hx => mem_Icc.2 (hb x hx)
    refine ⟨image_subset_image (image_subset_image hsV), ?_⟩
    -- a fourth point
    have h4 : 4 ≤ n := by
      by_contra h
      have hc := card_le_card hsV
      rw [h3, Nat.card_Icc] at hc
      have h3n : n = 3 := by omega
      have : s = Icc 1 n := eq_of_subset_of_card_le hsV (by rw [h3, Nat.card_Icc]; omega)
      rw [this, h3n] at hsum
      revert hsum; decide
    obtain ⟨S, h1, h2, hS4⟩ := exists_subsuperset_card_eq hsV (n := 4) (by omega)
      (by rw [Nat.card_Icc]; omega)
    have hbS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n := fun x hx => bV x (h2 hx)
    exact triangle_ok (by rw [ocard hb, h3]) (image_subset_image h1) (by rw [ocard hbS, hS4])
      (ook hbS) hq hL
  · intro s' hs' t' ht' hne
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    have hst : s ≠ t := fun h => hne (by rw [h])
    have bs := (triple_spec hs).2.1
    have bt := (triple_spec ht).2.1
    refine pair_ok (by rw [ocard bs, (triple_spec hs).1]) (by rw [ocard bt, (triple_spec ht).1]) ?_
      ?_ hq hL (ogood hs) (ogood ht)
    · rw [ointer bs bt]
      refine card_image_le.trans ?_
      by_contra h
      exact hst (triples_inter hs ht (by omega))
    · rw [← image_union]
      exact ook fun x hx => (mem_union.1 hx).elim (bs x) (bt x)
  · rw [card_image_of_injOn fun s hs t ht h => ginj s hs t ht h]
    exact triples_card n

end AlmostDisjoint

theorem result : Claim := fun n =>
  ⟨AlmostDisjoint.lower n, fun _ _ hV hF => AlmostDisjoint.upper hV hF⟩
