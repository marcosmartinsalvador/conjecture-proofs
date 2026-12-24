import conjectures.short_cycles_forbidden_patterns.Chain

/-! The count along the chain, by induction on the number of points. -/

namespace SCF

variable {V : Type} {l : ℕ} {A : V → V → Prop}

/-- The arcs of `A` between points of `S`. -/
def sub (A : V → V → Prop) (S : Finset V) : S → S → Prop := fun a b => A a.1 b.1

theorem W_sub {S : Finset V} {m : ℕ} {a b : S} (h : W (sub A S) m a b) : W A m a.1 b.1 := by
  induction m generalizing b with
  | zero => exact congrArg Subtype.val h
  | succ m ih =>
    obtain ⟨z, hz, h⟩ := h
    exact ⟨z.1, ih hz, h⟩

theorem Good.sub (hG : Good l A) (S : Finset V) : Good l (sub A S) where
  cyc m h1 h2 x h := hG.cyc m h1 h2 x.1 (W_sub h)
  inp a b c p h1 h2 h3 h4 h5 h6 := hG.inp a.1 b.1 c.1 p.1 h1 h2 h3 h4
    (fun e => h5 (Subtype.ext e)) (fun e => h6 (Subtype.ext e))
  twi M h1 h2 c h3 h4 h5 := hG.twi M h1 h2 (fun i => (c i).1) h3 h4 h5

theorem Extra.sub (hE : Extra A) (S : Finset V) : Extra (sub A S) := by
  rcases hE with h | h | h
  · exact Or.inl fun a b c p h1 h2 h3 h4 h5 h6 => h a.1 b.1 c.1 p.1 h1 h2 h3 h4
      (fun e => h5 (Subtype.ext e)) (fun e => h6 (Subtype.ext e))
  · exact Or.inr (Or.inl fun a b c d => h a.1 b.1 c.1 d.1)
  · exact Or.inr (Or.inr fun a b c d => h a.1 b.1 c.1 d.1)

open Classical in
/-- A smallest nonempty closed subset. -/
theorem exists_min_closed (A : V → V → Prop) (B : Finset V) (hB : B.Nonempty) :
    ∃ S ⊆ B, S.Nonempty ∧ (∀ s ∈ S, ∀ t ∈ B, A s t → t ∈ S) ∧
      ∀ T ⊆ S, T.Nonempty → (∀ s ∈ T, ∀ t ∈ S, A s t → t ∈ T) → T = S := by
  have hne : (B.powerset.filter fun S => S.Nonempty ∧ ∀ s ∈ S, ∀ t ∈ B, A s t → t ∈ S).Nonempty :=
    ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset_self B, hB, fun _ _ t ht _ => ht⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hSB, hS1, hS2⟩ := Finset.mem_filter.1 hS
  refine ⟨S, Finset.mem_powerset.1 hSB, hS1, hS2, fun T hT hT1 hT2 => ?_⟩
  refine Finset.eq_of_subset_of_card_le hT (hmin T (Finset.mem_filter.2 ⟨?_, hT1, ?_⟩))
  · exact Finset.mem_powerset.2 (hT.trans (Finset.mem_powerset.1 hSB))
  · exact fun s hs t ht h => hT2 s hs t (hS2 s (hT hs) t ht h) h

open Classical in
theorem main (l : ℕ) (hl : 3 ≤ l) (n : ℕ) : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop),
    Fintype.card V = n → Good l A → Extra A →
    ∃ x, l * (Finset.univ.filter fun t => A x t).card < Fintype.card V := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ A hn hG hE
  by_contra hcon
  push Not at hcon
  -- inside a proper subset the statement is known
  have inside : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, l * (S.filter fun t => A x t).card < S.card := by
    intro S hS hSu
    have hlt : S.card < n := hn ▸ Finset.card_lt_univ_of_notMem
      (Classical.choose_spec (not_forall.1 fun h => hSu (Finset.eq_univ_iff_forall.2 h)))
    have : Nonempty S := hS.to_subtype
    obtain ⟨x, hx⟩ := ih S.card hlt S (sub A S) (Fintype.card_coe S) (hG.sub S) (hE.sub S)
    refine ⟨x.1, x.2, ?_⟩
    rw [Fintype.card_coe] at hx
    refine lt_of_le_of_lt (Nat.mul_le_mul_left l ?_) hx
    refine Finset.card_le_card_of_injOn (fun t => if h : t ∈ S then ⟨t, h⟩ else x) ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      simp only [h1, dite_eq_left]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    · intro t ht t' ht' h
      have h1 := (Finset.mem_filter.1 ht).1
      have h2 := (Finset.mem_filter.1 ht').1
      simp only [h1, h2, dite_eq_left] at h
      exact congrArg Subtype.val h
  -- the state: a point and its set
  let St := {s : V × Finset V // s.1 ∈ s.2 ∧ l * (s.2.filter fun t => A s.1 t).card < s.2.card}
  have step : ∀ s : St, ∃ s' : St, (∀ t ∈ s'.1.2, A s.1.1 t ∧ t ∉ s.1.2) ∧
      (∀ a ∈ s'.1.2, ∀ t, A a t → A s.1.1 t → t ∉ s.1.2 → t ∈ s'.1.2) ∧
      (∀ T ⊆ s'.1.2, T.Nonempty → (∀ a ∈ T, ∀ t ∈ s'.1.2, A a t → t ∈ T) → T = s'.1.2) := by
    rintro ⟨⟨x, S⟩, hx, hS⟩
    have hB : (Finset.univ.filter fun t => A x t ∧ t ∉ S).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hle : (Finset.univ.filter fun t => A x t).card ≤ (S.filter fun t => A x t).card := by
        refine Finset.card_le_card fun t ht => ?_
        have ht := (Finset.mem_filter.1 ht).2
        refine Finset.mem_filter.2 ⟨by_contra fun h' => ?_, ht⟩
        have : t ∈ (Finset.univ.filter fun t => A x t ∧ t ∉ S) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, h'⟩
        rw [h] at this
        exact absurd this (Finset.notMem_empty t)
      have h1 := hcon x
      have h2 := Nat.mul_le_mul_left l hle
      have h3 := Finset.card_le_univ S
      dsimp only at hS
      omega
    obtain ⟨K, hK1, hK2, hK3, hK4⟩ := exists_min_closed A _ hB
    have hKu : K ≠ Finset.univ := fun h => by
      have := hK1 (h ▸ Finset.mem_univ x)
      exact hG.irr hl x (Finset.mem_filter.1 this).2.1
    obtain ⟨z, hz, hz'⟩ := inside K hK2 hKu
    refine ⟨⟨⟨z, K⟩, hz, hz'⟩, fun t ht => (Finset.mem_filter.1 (hK1 ht)).2, ?_, hK4⟩
    exact fun a ha t hat h1 h2 => hK3 a ha t (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩) hat
  choose next hnext using step
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : l * (({v} : Finset V).filter fun t => A v t).card < ({v} : Finset V).card := by
    have : ({v} : Finset V).filter (fun t => A v t) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun t ht => ?_
      rw [Finset.mem_singleton.1 ht]
      exact hG.irr hl v
    rw [this]
    simp
  obtain ⟨y, K, hC, hK⟩ : ∃ (y : ℕ → V) (K : ℕ → Finset V), Chain A y K ∧
      ∀ p, l * ((K p).filter fun t => A (y p) t).card < (K p).card := by
    let s : ℕ → St := fun p =>
      Nat.rec ⟨⟨v, {v}⟩, Finset.mem_singleton_self v, hv⟩ (fun _ s => next s) p
    exact ⟨fun p => (s p).1.1, fun p => (s p).1.2,
      { hy := fun p => (s p).2.1
        h0 := rfl
        sub := fun p => (hnext (s p)).1
        cl := fun p => (hnext (s p)).2.1
        mn := fun p => (hnext (s p)).2.2 }, fun p => (s p).2.2⟩
  clear hnext next
  -- the largest of the sets
  obtain ⟨i, hi⟩ : ∃ i, ∀ p, (K (p + 1)).card ≤ (K (i + 1)).card := by
    have hbd : BddAbove (Set.range fun p => (K (p + 1)).card) :=
      ⟨Fintype.card V, by rintro _ ⟨p, rfl⟩; exact Finset.card_le_univ _⟩
    obtain ⟨i, hi⟩ := Nat.sSup_mem (Set.range_nonempty _) hbd
    exact ⟨i, fun p => (le_csSup hbd ⟨p, rfl⟩).trans_eq hi.symm⟩
  obtain ⟨B, memB⟩ : ∃ B : ℕ → Finset V, ∀ p t, t ∈ B p ↔ A (y p) t ∧ t ∉ K p :=
    ⟨fun p => Finset.univ.filter fun t => A (y p) t ∧ t ∉ K p, fun p t => by simp⟩
  have hBcard : ∀ p, Fintype.card V + 1 ≤ l * (B p).card + (K p).card := by
    intro p
    have h1 := hcon (y p)
    have h2 : (Finset.univ.filter fun t => A (y p) t).card ≤
        (B p).card + ((K p).filter fun t => A (y p) t).card := by
      refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_union_le _ _)
      have ht := (Finset.mem_filter.1 ht).2
      by_cases h : t ∈ K p
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, ht⟩)
      · exact Finset.mem_union_left _ ((memB p t).2 ⟨ht, h⟩)
    have h3 : l * ((K p).filter fun t => A (y p) t).card < (K p).card := hK p
    have h4 := Nat.mul_le_mul_left l h2
    rw [Nat.mul_add] at h4
    omega
  have hBB : ∀ p q, p < q → q + 1 ≤ p + l → Disjoint (B p) (B q) := by
    intro p q hpq hql
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    rw [memB] at h1
    rw [memB, show p + m + 1 = p + (m + 1) by omega] at h2
    exact hC.P hG hl (m + 1) (by omega) (by omega) p t h1.1 h1.2 h2.1 h2.2
  have hKB : ∀ a < l, Disjoint (K (i + 1)) (B (i + 1 + a)) := by
    intro a ha
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · exact ((memB _ t).1 h2).2 h1
    · rw [show i + 1 + a = i + (a + 1) by omega, memB] at h2
      rcases Nat.lt_or_ge (a + 1) l with h | h
      · exact hC.P hG hl (a + 1) (by omega) (by omega) i t (hC.sub i t h1).1 (hC.sub i t h1).2
          h2.1 h2.2
      · rw [show a + 1 = l by omega] at h2
        exact hC.Q hG hl hE i t h1 h2.1 h2.2
  have hU : ((Finset.range l).biUnion fun a => B (i + 1 + a)).card =
      ∑ a ∈ Finset.range l, (B (i + 1 + a)).card := by
    refine Finset.card_biUnion fun a ha b hb hab => ?_
    have ha := Finset.mem_range.1 ha
    have hb := Finset.mem_range.1 hb
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact hBB _ _ (by omega) (by omega)
    · exact (hBB _ _ (by omega) (by omega)).symm
  have hT : (K (i + 1)).card + ∑ a ∈ Finset.range l, (B (i + 1 + a)).card ≤ Fintype.card V := by
    rw [← hU, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · exact (Finset.disjoint_biUnion_right _ _ _).2 fun a ha => hKB a (Finset.mem_range.1 ha)
  have hS : l * (Fintype.card V + 1) ≤
      l * ∑ a ∈ Finset.range l, (B (i + 1 + a)).card + l * (K (i + 1)).card := by
    have : ∑ _a ∈ Finset.range l, (Fintype.card V + 1) ≤
        ∑ a ∈ Finset.range l, (l * (B (i + 1 + a)).card + (K (i + 1)).card) := by
      refine Finset.sum_le_sum fun a _ => (hBcard (i + 1 + a)).trans ?_
      have := hi (i + a)
      rw [show i + a + 1 = i + 1 + a by omega] at this
      omega
    rwa [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, smul_eq_mul, smul_eq_mul] at this
  have := Nat.mul_le_mul_left l hT
  rw [Nat.mul_add] at this hS
  omega

end SCF
