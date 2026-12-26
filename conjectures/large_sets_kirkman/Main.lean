import conjectures.large_sets_kirkman.Rec
import Mathlib.FieldTheory.Cardinality

/-! The recursion as a statement about numbers. -/
namespace Kirk

theorem mas_exists (m : ℕ) : ∀ ps : List ℕ, ps.Pairwise (· ≥ ·) → (∀ p ∈ ps, IsPrimePow p ∧ m ≤ p) →
    ∃ (A : Type) (_ : Finite A) (lin : Set (Fin m → A)) (blk : Set (Set (A × Fin m))), Nat.card A = ps.prod ∧ Mas A (Fin m) lin blk ps := by
  intro ps
  induction ps with
  | nil => exact fun _ _ => ⟨PUnit, inferInstance, _, _, by simp, mas_one _⟩
  | cons p ps ih =>
    intro hs hp
    obtain ⟨A, _, lin, blk, hA, M⟩ := ih (List.pairwise_cons.mp hs).2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    obtain ⟨h1, h2⟩ := hp p List.mem_cons_self
    obtain ⟨_⟩ : Nonempty (Field (Fin p)) := Fintype.nonempty_field_iff.mpr (by simpa using h1)
    obtain ⟨c, hc⟩ := exists_noRoot (F := Fin p)
    have he : Function.Injective (Fin.castLE h2) := Fin.castLE_injective h2
    have : ∀ B, ∃ φ : A × Fin m → Option (Fin p), B ∈ blk → Set.InjOn φ B := by
      intro B
      by_cases hB : B ∈ blk
      · obtain ⟨t, ht, h3, _⟩ := M.size hB
        have h4 : p ≥ t := (List.pairwise_cons.mp hs).1 t ht
        obtain ⟨φ, _, hφ⟩ := (Set.toFinite B).exists_injOn_of_encard_le (t := (Set.univ : Set (Option (Fin p)))) (by
          rw [← (Set.toFinite B).cast_ncard_eq, ← (Set.toFinite (Set.univ : Set (Option (Fin p)))).cast_ncard_eq, Set.ncard_univ, Finite.card_option]
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
          exact_mod_cast (by omega : B.ncard ≤ p + 1))
        exact ⟨φ, fun _ => hφ⟩
      · exact ⟨fun _ => none, fun h => absurd h hB⟩
    choose φ hφ using this
    refine ⟨A × Fin p, inferInstance, _, _, ?_, by simpa using mas_step M he hc hφ⟩
    rw [Nat.card_prod, hA, List.prod_cons, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]

/-- layers added as blocks -/
theorem Des.full {ι κ : Type*} {part : ι → κ} {D : Set (Set (Option ι))} (H : Des part D) :
    Des (id : ι → ι) (D ∪ {X | ∃ i, X = {o | ∀ a, o = some a → part a = i}}) where
  un := by
    have mix : ∀ {B i u v w}, B ∈ D → u ≠ v → u ≠ w → v ≠ w → u ∈ B → v ∈ B → w ∈ B → u ∈ {o : Option ι | ∀ a, o = some a → part a = i} →
        v ∈ {o : Option ι | ∀ a, o = some a → part a = i} → w ∈ {o : Option ι | ∀ a, o = some a → part a = i} → False := by
      intro B i u v w hB h1 h2 h3 a b c a' b' c'
      obtain ⟨p, q, _, hp, _⟩ := two_some h1 h2 h3
      have key : ∀ b, (u = some b ∨ v = some b ∨ w = some b) → part b = i := by
        rintro b (h | h | h)
        exacts [a' b h, b' b h, c' b h]
      exact H.nf hB h1 h2 h3 a b c ⟨p, fun b hb => (key b hb).trans (key p hp).symm⟩
    rintro B B' u v w (hB | ⟨i, rfl⟩) (hB' | ⟨j, rfl⟩) h1 h2 h3 a b c a' b' c'
    · exact H.un hB hB' h1 h2 h3 a b c a' b' c'
    · exact (mix hB h1 h2 h3 a b c a' b' c').elim
    · exact (mix hB' h1 h2 h3 a' b' c' a b c).elim
    · obtain ⟨p, q, _, hp, _⟩ := two_some h1 h2 h3
      have : i = j := by
        rcases hp with h | h | h
        exacts [(a p h).symm.trans (a' p h), (b p h).symm.trans (b' p h), (c p h).symm.trans (c' p h)]
      rw [this]
  ex := by
    intro u v w h1 h2 h3 _
    by_cases h : Flat part u v w
    · obtain ⟨a, ha⟩ := h
      exact ⟨_, .inr ⟨part a, rfl⟩, fun b hb => ha b (.inl hb), fun b hb => ha b (.inr (.inl hb)), fun b hb => ha b (.inr (.inr hb))⟩
    · obtain ⟨B, hB, h⟩ := H.ex h1 h2 h3 h
      exact ⟨B, .inl hB, h⟩
  nf := by
    rintro B u v w _ h1 h2 h3 _ _ _ ⟨a, ha⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := two_some h1 h2 h3
    exact hpq ((ha p hp).trans (ha q hq).symm)

theorem low_layer {ι κ : Type*} (part : ι → κ) (i : κ) : low {o : Option ι | ∀ a, o = some a → part a = i} = lay part i := by
  ext a; exact ⟨fun h => h a rfl, fun h b hb => by cases hb; exact h⟩

theorem ncard_low {ι : Type*} [Finite ι] {B : Set (Option ι)} (h : none ∈ B) : B.ncard = (low B).ncard + 1 := by
  have : B = insert none (some '' low B) := by
    ext o; rcases o with _ | a
    · simp [h]
    · simp [low]
  conv_lhs => rw [this]
  rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_image_of_injective _ (Option.some_injective _)]
theorem ncard_low' {ι : Type*} {B : Set (Option ι)} (h : none ∉ B) : B.ncard = (low B).ncard := by
  have : B = some '' low B := by
    ext o; rcases o with _ | a
    · simp [h]
    · simp [low]
  conv_lhs => rw [this]
  rw [Set.ncard_image_of_injective _ (Option.some_injective _)]

section
variable (m : ℕ) (r : Fin m → ℕ) (ps : List ℕ)

/-- the design of the recursion: sizes of its blocks and layers -/
theorem design (hs : ps.Pairwise (· ≥ ·)) (hp : ∀ p ∈ ps, IsPrimePow p ∧ m ≤ p) (hr : ∀ y, r y ≤ ps.prod) :
    ∃ (ι : Type) (_ : Finite ι) (part : ι → Fin m) (D : Set (Set (Option ι))), Des part D ∧ Nat.card ι = ∑ y, r y ∧ (∀ y, (lay part y).ncard = r y) ∧
      (∀ B ∈ D, none ∈ B → (low B).ncard ≤ m ∧ m ≤ (low B).ncard + (Finset.univ.filter fun y => r y < ps.prod).card) ∧
      (∀ B ∈ D, none ∉ B → ∃ p ∈ ps, (low B).ncard ≤ p + 1 ∧ 2 * m + 1 ≤ (low B).ncard + p + ∑ y, min 2 (ps.prod - r y)) := by
  classical
  obtain ⟨A, _, lin, blk, hA, M⟩ := mas_exists m ps hs hp
  let f : A ≃ Fin ps.prod := (Finite.equivFin A).trans (finCongr hA)
  let S : Set (A × Fin m) := {q | (f q.1).1 < r q.2}
  have layer : ∀ y, {a | (a, y) ∈ S}.ncard = r y := by
    intro y
    have : {a | (a, y) ∈ S}.ncard = (Set.univ : Set (Fin (r y))).ncard := by
      refine Set.ncard_congr (fun a ha => ⟨(f a).1, ha⟩) (fun _ _ => trivial) (fun a b _ _ h => f.injective (Fin.ext (by simpa using h))) ?_
      intro i _
      have : (f (f.symm ⟨i.1, i.2.trans_le (hr y)⟩)).1 = i.1 := by rw [Equiv.apply_symm_apply]
      exact ⟨f.symm ⟨i.1, i.2.trans_le (hr y)⟩, by simp only [S, Set.mem_ofPred_eq]; rw [this]; exact i.2, Fin.ext this⟩
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have layS : ∀ y, (lay (fun q : S => q.1.2) y).ncard = r y := by
    intro y
    rw [← layer y]
    refine Set.ncard_congr (fun q _ => q.1.1) ?_ ?_ ?_
    · rintro ⟨⟨a, y'⟩, h⟩ rfl; exact h
    · rintro ⟨⟨a, y'⟩, h⟩ ⟨⟨a', y''⟩, h'⟩ h1 h2 h3
      cases h1; cases h2; cases h3; rfl
    · intro a ha; exact ⟨⟨(a, y), ha⟩, rfl, rfl⟩
  refine ⟨S, inferInstance, fun q => q.1.2, MD S lin blk, md_des M, ?_, layS, ?_, ?_⟩
  · have := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun q : S => q.1.2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← layS y, Set.ncard_eq_toFinset_card']
    congr 1; ext q; rw [Finset.mem_filter, Set.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  · rintro _ (⟨l, hl, rfl⟩ | ⟨B, hB, rfl⟩) h0
    · have := low_ln (S := S) l {y | r y < ps.prod} (fun a y hy => by
        simp only [Set.mem_ofPred_eq, not_lt] at hy
        exact (f a).2.trans_le hy)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      have e : {y | r y < ps.prod}.ncard = (Finset.univ.filter fun y => r y < ps.prod).card := by rw [← Set.ncard_coe_finset]; simp
      rw [e] at this
      exact this
    · exact absurd h0 (none_cb B)
  · rintro _ (⟨l, hl, rfl⟩ | ⟨B, hB, rfl⟩) h0
    · exact absurd (none_ln l) h0
    · obtain ⟨p, hp, h1, h2⟩ := M.size hB
      have h3 := low_cb (S := S) B
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      refine ⟨p, hp, by omega, ?_⟩
      suffices (B \ S).ncard ≤ ∑ y, min 2 (ps.prod - r y) by omega
      have := Fintype.ofFinite A
      rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun y _ => le_min ?_ ?_
      · by_contra h
        push Not at h
        obtain ⟨a, ha, b, hb, c, hc, k1, k2, k3⟩ := Finset.two_lt_card.mp h
        rw [Finset.mem_filter, Set.mem_toFinset] at ha hb hc
        exact M.lay hB k1 k2 k3 ha.1.1 hb.1.1 hc.1.1 ⟨ha.2.trans hb.2.symm, ha.2.trans hc.2.symm⟩
      · have k := Set.ncard_add_ncard_compl {a | (a, y) ∈ S}
        rw [layer y, hA] at k
        refine le_trans ?_ (by omega : {a | (a, y) ∈ S}ᶜ.ncard ≤ _)
        rw [Set.ncard_eq_toFinset_card']
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · rintro ⟨a, y'⟩ h
          rw [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset] at h
          obtain ⟨h4, h5⟩ := h
          change y' = y at h5
          subst h5
          simpa using h4.2
        · rintro ⟨a, y'⟩ h ⟨a', y''⟩ h' h6
          rw [Finset.mem_coe, Finset.mem_filter] at h h'
          exact Prod.ext h6 (h.2.trans h'.2.symm)

/-- the conics have good sizes -/
def Good : Prop := ps.Pairwise (· ≥ ·) ∧ (∀ p ∈ ps, IsPrimePow p ∧ m ≤ p) ∧ (∀ y, r y ≤ ps.prod) ∧
  ∀ p ∈ ps, ∀ k, k ≤ p + 1 → 2 * m + 1 ≤ k + p + ∑ y, min 2 (ps.prod - r y) → F1 k
/-- number of layers that are not full -/
def part' : ℕ := (Finset.univ.filter fun y => r y < ps.prod).card

variable {m r ps}

theorem rec_L (h : Good m r ps) (h2 : ∀ k, k ≤ m → m ≤ k + part' m r ps → F2 k) (hL : ∀ y, L (r y)) (y0 : Fin m) : L (∑ y, r y) := by
  obtain ⟨ι, _, part, D, hD, hc, hl, k1, k2⟩ := design m r ps h.1 h.2.1 h.2.2.1
  obtain ⟨R, hR⟩ := glue_sizes hD (fun B hB h0 => by obtain ⟨p, hp, a, b⟩ := k2 B hB h0; exact h.2.2.2 p hp _ a b) (fun B hB h0 => h2 _ (k1 B hB h0).1 (k1 B hB h0).2)
  rw [← hc]
  exact fill_sizes hR y0 (fun y => (hl y).symm ▸ hL y)

theorem rec_F2 (h : Good m r ps) (h2 : ∀ k, k ≤ m → m ≤ k + part' m r ps → F2 k) (hL : ∀ y, F2 (r y)) : F2 (∑ y, r y) := by
  obtain ⟨ι, _, part, D, hD, hc, hl, k1, k2⟩ := design m r ps h.1 h.2.1 h.2.2.1
  obtain ⟨R, hR⟩ := glue_sizes hD.full (fun B hB h0 => by
      rcases hB with hB | ⟨i, rfl⟩
      · obtain ⟨p, hp, a, b⟩ := k2 B hB h0; exact h.2.2.2 p hp _ a b
      · exact absurd (fun a ha => by cases ha) h0) (fun B hB h0 => by
      rcases hB with hB | ⟨i, rfl⟩
      · exact h2 _ (k1 B hB h0).1 (k1 B hB h0).2
      · rw [low_layer, hl]; exact hL i)
  rw [← hc]
  exact F2.of hR

theorem rec_F1 (h : Good m r ps) (h2 : ∀ k, k ≤ m → m ≤ k + part' m r ps → F1 k) (hL : ∀ y, F1 (r y)) : F1 (∑ y, r y) := by
  obtain ⟨ι, _, part, D, hD, hc, hl, k1, k2⟩ := design m r ps h.1 h.2.1 h.2.2.1
  rw [← hc]
  refine glueO_sizes hD.full fun B hB => ?_
  rcases hB with hB | ⟨i, rfl⟩
  · by_cases h0 : none ∈ B
    · exact h2 _ (k1 B hB h0).1 (k1 B hB h0).2
    · obtain ⟨p, hp, a, b⟩ := k2 B hB h0; exact h.2.2.2 p hp _ a b
  · rw [low_layer, hl]; exact hL i

theorem rec_F1' (h : Good m r ps) (h2 : ∀ k, k ≤ m → m ≤ k + part' m r ps → F1 (k + 1)) (hL : ∀ y, F1 (r y + 1)) : F1 (∑ y, r y + 1) := by
  obtain ⟨ι, _, part, D, hD, hc, hl, k1, k2⟩ := design m r ps h.1 h.2.1 h.2.2.1
  rw [← hc]
  refine glueO_sizes' hD.full fun B hB => ?_
  rcases hB with hB | ⟨i, rfl⟩
  · by_cases h0 : none ∈ B
    · rw [ncard_low h0]; exact h2 _ (k1 B hB h0).1 (k1 B hB h0).2
    · obtain ⟨p, hp, a, b⟩ := k2 B hB h0; rw [ncard_low' h0]; exact h.2.2.2 p hp _ a b
  · rw [ncard_low (fun a ha => by cases ha), low_layer, hl]; exact hL i

end
end Kirk
