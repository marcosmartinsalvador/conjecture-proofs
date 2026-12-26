import conjectures.large_sets_kirkman.Statement

/-!
Small facts about the definitions in `Statement.lean`. They would fail if a definition said something else.
Nothing in the main proof uses them.
-/

namespace Kirk.Facts
open Finset

variable {v : ℕ} {K : Set (Set (Finset (Fin v)))} {S : Set (Set (Set (Finset (Fin v))))}

/-- Every day has `v / 3` groups. -/
theorem groups (h : IsKirkman v K) {D : Set (Finset (Fin v))} (hD : D ∈ K) : v = 3 * D.ncard := by
  classical
  have hu : (univ : Finset (Fin v)) = D.toFinset.biUnion id := by
    ext x
    obtain ⟨t, ⟨h1, h2⟩, -⟩ := (h.1 D hD).2 x
    simp only [mem_univ, mem_biUnion, Set.mem_toFinset, id, true_iff]
    exact ⟨t, h1, h2⟩
  have hd : (D.toFinset : Set (Finset (Fin v))).PairwiseDisjoint id := by
    intro a ha b hb hab
    refine disjoint_left.2 fun x hxa hxb => hab ?_
    simp only [Set.coe_toFinset] at ha hb
    exact ((h.1 D hD).2 x).unique ⟨ha, hxa⟩ ⟨hb, hxb⟩
  have hc := congrArg card hu
  have h3 : ∑ t ∈ D.toFinset, (id t).card = ∑ _t ∈ D.toFinset, 3 :=
    sum_congr rfl fun t ht => (h.1 D hD).1 t (Set.mem_toFinset.1 ht)
  rw [card_biUnion hd, card_univ, Fintype.card_fin, h3, sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card'] at hc
  omega

/-- A timetable has `(v - 1) / 2` days. -/
theorem days (hv : 1 ≤ v) (h : IsKirkman v K) : v = 2 * K.ncard + 1 := by
  classical
  let x : Fin v := ⟨0, hv⟩
  have hp : ∀ y, x ≠ y → ∃ D ∈ K, ∃ t ∈ D, x ∈ t ∧ y ∈ t := fun y hy => by
    obtain ⟨p, ⟨h1, h2, h3, h4⟩, -⟩ := h.2 x y hy
    exact ⟨p.1, h1, p.2, h2, h3, h4⟩
  let f : Fin v → Set (Finset (Fin v)) := fun y => if hy : x ≠ y then (hp y hy).choose else ∅
  have hf : ∀ y (hy : x ≠ y), f y ∈ K ∧ ∃ t ∈ f y, x ∈ t ∧ y ∈ t := fun y hy => by
    simp only [f, dite_eq_left hy]; exact (hp y hy).choose_spec
  have hm : ∀ y ∈ univ.erase x, f y ∈ K.toFinset := fun y hy =>
    Set.mem_toFinset.2 (hf y (ne_of_mem_erase hy).symm).1
  have hfib : ∀ D ∈ K.toFinset, #{y ∈ univ.erase x | f y = D} = 2 := by
    intro D hD
    rw [Set.mem_toFinset] at hD
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (h.1 D hD).2 x
    have e : ({y ∈ univ.erase x | f y = D} : Finset (Fin v)) = t.erase x := by
      ext y
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨hy, rfl⟩
        obtain ⟨-, u, hu, hxu, hyu⟩ := hf y (Ne.symm hy)
        exact ⟨hy, h3 u ⟨hu, hxu⟩ ▸ hyu⟩
      · rintro ⟨hy, hyt⟩
        obtain ⟨h5, u, hu, hxu, hyu⟩ := hf y (Ne.symm hy)
        have := (h.2 x y (Ne.symm hy)).unique (y₁ := (f y, u)) (y₂ := (D, t)) ⟨h5, hu, hxu, hyu⟩ ⟨hD, h1, h2, hyt⟩
        exact ⟨hy, (Prod.ext_iff.1 this).1⟩
    rw [e, card_erase_of_mem h2, (h.1 D hD).1 t h1]
  have hc := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl hfib, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card'] at hc
  omega

/-- The condition `v % 6 = 3` of the claim is necessary already for one timetable. -/
theorem mod_six (hv : 2 ≤ v) (h : IsKirkman v K) : v % 6 = 3 := by
  have h1 := days (by omega) h
  have h2 : K.ncard ≠ 0 := by omega
  obtain ⟨D, hD⟩ := Set.nonempty_of_ncard_ne_zero h2
  have := groups h hD
  omega

/-- A large set consists of exactly `v - 2` timetables, as Sylvester asked. -/
theorem timetables (hv : 3 ≤ v) (h : IsLargeSet v S) : S.ncard = v - 2 := by
  classical
  let x : Fin v := ⟨0, by omega⟩
  let y : Fin v := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x, y]
  have h3 : ∀ z ∈ ({x, y}ᶜ : Finset (Fin v)), ({x, y, z} : Finset (Fin v)).card = 3 := by
    intro z hz
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hz
    exact card_eq_three.2 ⟨x, y, z, hxy, Ne.symm hz.1, Ne.symm hz.2, rfl⟩
  have hc : (({x, y}ᶜ : Finset (Fin v)) : Set (Fin v)).ncard = v - 2 := by
    rw [Set.ncard_coe_finset, card_compl, Fintype.card_fin, card_pair hxy]
  rw [← hc]
  symm
  refine Set.ncard_congr (fun z hz => (h.2 {x, y, z} (h3 z (mem_coe.1 hz))).choose) ?_ ?_ ?_
  · intro z hz
    exact (h.2 {x, y, z} (h3 z (mem_coe.1 hz))).choose_spec.1.1
  · intro z w hz hw e
    obtain ⟨hK, D, hD, ht⟩ := (h.2 {x, y, z} (h3 z (mem_coe.1 hz))).choose_spec.1
    obtain ⟨-, E, hE, hu⟩ := (h.2 {x, y, w} (h3 w (mem_coe.1 hw))).choose_spec.1
    simp only at e
    rw [← e] at hE
    have := ((h.1 _ hK).2 x y hxy).unique (y₁ := (D, {x, y, z})) (y₂ := (E, {x, y, w}))
      ⟨hD, ht, by simp, by simp⟩ ⟨hE, hu, by simp, by simp⟩
    have hs : ({x, y, z} : Finset (Fin v)) = {x, y, w} := (Prod.ext_iff.1 this).2
    have hz' : z ∈ ({x, y, w} : Finset (Fin v)) := hs ▸ by simp
    simp only [coe_compl, Set.mem_compl_iff, mem_coe, mem_insert, mem_singleton, not_or] at hz
    simp only [mem_insert, mem_singleton] at hz'
    tauto
  · intro K hK
    obtain ⟨⟨D, t⟩, ⟨h1, h2, h4, h5⟩, -⟩ := (h.1 K hK).2 x y hxy
    simp only at h1 h2 h4 h5
    have hq : ((t.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, h5⟩), card_erase_of_mem h4, ((h.1 K hK).1 D h1).1 t h2]
    obtain ⟨z, hz⟩ := card_eq_one.1 hq
    have hzm : z ∈ (t.erase x).erase y := hz ▸ mem_singleton_self z
    simp only [mem_erase] at hzm
    have ht : t = {x, y, z} := by
      rw [← insert_erase h4, ← insert_erase (mem_erase.2 ⟨hxy.symm, h5⟩), hz]
    have hz' : z ∈ (({x, y}ᶜ : Finset (Fin v)) : Set (Fin v)) := by
      simp only [mem_coe, mem_compl, mem_insert, mem_singleton, not_or]; exact ⟨hzm.2.1, hzm.1⟩
    refine ⟨z, hz', ?_⟩
    exact (h.2 {x, y, z} (h3 z (mem_coe.1 hz'))).unique (h.2 {x, y, z} (h3 z (mem_coe.1 hz'))).choose_spec.1
      ⟨hK, D, h1, ht ▸ h2⟩

end Kirk.Facts
