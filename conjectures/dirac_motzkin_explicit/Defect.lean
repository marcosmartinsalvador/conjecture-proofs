import conjectures.dirac_motzkin_explicit.Near

/-! How many lines are not full, not full twice, and how many cubics a point has. -/

namespace DME

open Classical

variable {P : Finset V}

lemma rel_count {α β : Type*} {s : Finset α} {t : Finset β} {r : α → β → Prop} (h1 : ∀ a ∈ s, ∃ b ∈ t, r a b)
    (h2 : ∀ b ∈ t, ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') : s.card ≤ t.card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
  · simp
  obtain ⟨b0, -, -⟩ := h1 a0 ha0
  haveI : Nonempty β := ⟨b0⟩
  choose! f hf using h1
  apply Finset.card_le_card_of_injOn f
  · intro a ha; exact (hf a ha).1
  · intro a ha a' ha' e
    exact h2 (f a) (hf a ha).1 a ha a' ha' (hf a ha).2 (e ▸ (hf a' ha').2)

lemma Cor.compl {A : Finset V} {x y : V} (c : Cor P A x y) : Cor P (P \ A) x y where
  cut := c.cut.compl
  hx := by rw [hull_compl c.cut.1]; exact c.hx
  hy := by rw [hull_compl c.cut.1]; exact c.hy
  ne := c.ne
  side := by
    obtain ⟨k, k0, hk⟩ := c.side
    refine ⟨-k, neg_ne_zero.mpr k0, fun p hp => ?_⟩
    rw [sg_sdiff hp]; have := hk p hp; linarith

/-- the lines with three points and a face that is not a triangle -/
noncomputable def Wb (P : Finset V) : Finset (Finset V) :=
  (Ls P).filter (fun u => u.card = 3 ∧ ∃ A x y, Cor P A x y ∧ ln P x y = u ∧ (hull P A).card ≠ 3)

/-- the lines with three points that are not full -/
noncomputable def Ws (P : Finset V) : Finset (Finset V) := (Ls P).filter (fun u => u.card = 3 ∧ ¬ Full P u)

/-- the full lines that are not full twice -/
noncomputable def Us (P : Finset V) : Finset (Finset V) := (Ls P).filter (fun u => Full P u ∧ ¬ Full2 P u)

lemma ln_fib (h : Cfg P) {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hne : y ≠ x) :
    ln P x y = P.filter (fun p => p = x ∨ sl x p = sl x y) := by
  ext p
  rw [mem_ln, Finset.mem_filter]
  refine and_congr_right (fun hp => ?_)
  by_cases hpx : p = x
  · subst hpx; simp [D_left]
  · rw [h.sl_eq_iff hx hy hp hne hpx]; simp [hpx]

lemma Wb_count (h : Cfg P) : 2 * (Wb P).card ≤ ∑ A ∈ (Cu P).filter (fun A => (hull P A).card ≠ 3), (hull P A).card := by
  set t : Finset (Σ _ : Finset V, V) := ((Cu P).filter (fun A => (hull P A).card ≠ 3)).sigma (fun A => hull P A) with ht
  have h1 : (Wb P).card * 4 ≤ t.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun u (q : Σ _ : Finset V, V) => ∃ y, Cor P q.1 q.2 y ∧ ln P q.2 y = u)
    · intro u hu
      obtain ⟨-, -, A, x, y, c, rfl, h3⟩ := Finset.mem_filter.mp hu
      have hx := hull_sub c.hx
      have hne : A ≠ P \ A := by
        intro e
        by_cases hxA : x ∈ A
        · have := hxA; rw [e] at this; exact (Finset.mem_sdiff.mp this).2 hxA
        · exact hxA (by rw [e]; exact Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
      have h4 : ({⟨A, x⟩, ⟨A, y⟩, ⟨P \ A, x⟩, ⟨P \ A, y⟩} : Finset (Σ _ : Finset V, V)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [c.ne]
        · simp [hne]
        · simp [hne, c.ne]
      rw [← h4]
      apply Finset.card_le_card
      intro q hq
      have k1 := c.compl
      have h3' : (hull P (P \ A)).card ≠ 3 := by rw [hull_compl c.cut.1]; exact h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_bipartiteAbove, ht, Finset.mem_sigma, Finset.mem_filter, mem_Cu]
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨⟨⟨c.cut, h3⟩, c.hx⟩, y, c, rfl⟩
      · exact ⟨⟨⟨c.cut, h3⟩, c.hy⟩, x, c.symm, ln_comm _ _⟩
      · exact ⟨⟨⟨k1.cut, h3'⟩, k1.hx⟩, y, k1, rfl⟩
      · exact ⟨⟨⟨k1.cut, h3'⟩, k1.hy⟩, x, k1.symm, ln_comm _ _⟩
    · rintro ⟨A, x⟩ hq
      obtain ⟨hA, hx⟩ := Finset.mem_sigma.mp hq
      have hA' := mem_Cu.mp (Finset.mem_filter.mp hA).1
      dsimp only at hx
      obtain ⟨m, hm⟩ := exists_gap h hA' hx (exists_ne h hA' x)
      refine le_trans (Finset.card_le_card (t := {P.filter (fun p => p = x ∨ sl x p = m),
        P.filter (fun p => p = x ∨ sl x p = nx (Sl P x) m)}) ?_) Finset.card_le_two
      intro u hu
      obtain ⟨-, y, c, rfl⟩ := (Finset.mem_bipartiteBelow _).mp hu
      dsimp only at c ⊢
      have hxP := hull_sub hx
      have hyP := hull_sub c.hy
      rw [ln_fib h hxP hyP c.ne.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases gap_ends h hxP hyP c.ne.symm hm c.side with e | e
      · left; rw [e]
      · right; rw [e]
  rw [ht, Finset.card_sigma] at h1
  omega

lemma tri_of_card {A : Finset V} {x y z : V} (c : Cor P A x y) (h3 : (hull P A).card = 3) (hz : z ∈ hull P A)
    (hzx : z ≠ x) (hzy : z ≠ y) : Tri P A x y z := by
  refine ⟨c.cut, ?_, c.ne, hzx.symm, hzy.symm⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact c.hx
    · exact c.hy
    · exact hz
  · rw [h3, Finset.card_eq_three.mpr ⟨x, y, z, c.ne, hzx.symm, hzy.symm, rfl⟩]

/-- why a line with three points is not full -/
lemma not_full {u : Finset V} (h3 : u.card = 3) (hF : ¬ Full P u) :
    ∃ A x y, Cor P A x y ∧ ln P x y = u ∧ ((hull P A).card ≠ 3 ∨ ∃ z, Tri P A x y z ∧
      ((ln P x z).card ≠ 3 ∨ (ln P y z).card ≠ 3)) := by
  unfold Full at hF
  push Not at hF
  obtain ⟨A, x, y, c, e, hc⟩ := hF h3
  refine ⟨A, x, y, c, e, ?_⟩
  by_cases h4 : (hull P A).card = 3
  · right
    obtain ⟨z, hz, h5, h6, h7⟩ := hc h4
    refine ⟨z, tri_of_card c h4 hz h5 h6, ?_⟩
    by_cases h8 : (ln P x z).card = 3
    · exact Or.inr (h7 h8)
    · exact Or.inl h8
  · exact Or.inl h4

lemma Ws_count (h : Cfg P) :
    2 * (Ws P).card ≤ ∑ A ∈ (Cu P).filter (fun A => (hull P A).card ≠ 3), (hull P A).card +
      4 * ∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), v.card := by
  have h1 := Wb_count h
  have h2 : ((Ws P) \ (Wb P)).card ≤ 2 * ∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), v.card := by
    set t : Finset (Σ _ : Finset V, V × Bool) := ((Ls P).filter (fun v => v.card ≠ 3)).sigma
      (fun v => v ×ˢ Finset.univ) with ht
    have ht' : t.card = 2 * ∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), v.card := by
      rw [ht, Finset.card_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_product]; simp [mul_comm]
    rw [← ht']
    apply rel_count (r := fun u (q : Σ _ : Finset V, V × Bool) => Nd P q.2.2 q.2.1 q.1 u)
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hl, h3, hF⟩ := Finset.mem_filter.mp hu1
      obtain ⟨A, x, y, c, e, h4 | ⟨z, T, h4 | h4⟩⟩ := not_full h3 hF
      · exact absurd (Finset.mem_filter.mpr ⟨hl, h3, A, x, y, c, e, h4⟩) hu2
      · obtain ⟨b, n⟩ := T.flp.nd h
        rw [e] at n
        refine ⟨⟨ln P x z, x, b⟩, ?_, n⟩
        rw [ht, Finset.mem_sigma, Finset.mem_filter]
        exact ⟨⟨ln_Ls T.mem.1 T.mem.2.2 T.xz, h4⟩, Finset.mem_product.mpr ⟨ln_self_left T.mem.1, Finset.mem_univ _⟩⟩
      · obtain ⟨b, n⟩ := T.swap.flp.nd h
        rw [ln_comm y x, e] at n
        refine ⟨⟨ln P y z, y, b⟩, ?_, n⟩
        rw [ht, Finset.mem_sigma, Finset.mem_filter]
        exact ⟨⟨ln_Ls T.mem.2.1 T.mem.2.2 T.yz, h4⟩, Finset.mem_product.mpr ⟨ln_self_left T.mem.2.1, Finset.mem_univ _⟩⟩
    · rintro ⟨v, x, b⟩ hq a - a' - n n'
      rw [ht, Finset.mem_sigma, Finset.mem_filter] at hq
      exact Nd.uniq h (Ls_sub hq.1.1 (Finset.mem_product.mp hq.2).1) n n'
  have h3 : (Ws P).card ≤ (Wb P).card + ((Ws P) \ (Wb P)).card := by
    have := Finset.card_le_card (Finset.subset_union_right.trans_eq (Finset.union_sdiff_self_eq_union (s := Wb P) (t := Ws P)).symm)
    exact this.trans (Finset.card_union_le _ _)
  omega

/-- two of the six neighbours are not full -/
lemma bad_slots (h : Cfg P) {w : Finset V} (h3 : w.card = 3) (hF : ¬ Full P w) :
    ∃ x ∈ w, ∃ y ∈ w, ∃ b b', x ≠ y ∧ x ∈ P ∧ y ∈ P ∧ (∀ v, Nd P b x w v → ¬ Full P v) ∧ (∀ v, Nd P b' y w v → ¬ Full P v) := by
  obtain ⟨A, x, y, c, rfl, hc⟩ := not_full h3 hF
  have hx := hull_sub c.hx
  have hy := hull_sub c.hy
  refine ⟨x, ln_self_left hx, y, ln_self_right hy, ?_⟩
  rcases hc with h4 | ⟨z, T, h4⟩
  · obtain ⟨b, z, n, c1⟩ := other h c
    obtain ⟨b', z', n', c1'⟩ := other h c.symm
    rw [ln_comm y x] at n'
    refine ⟨b, b', c.ne, hx, hy, ?_, ?_⟩
    · intro v nv F
      rw [Nd.uniq h hx nv n] at F
      exact h4 (F.2 A x z c1 rfl).1
    · intro v nv F
      rw [Nd.uniq h hy nv n'] at F
      exact h4 (F.2 A y z' c1' rfl).1
  · obtain ⟨b, n⟩ := T.nd h
    obtain ⟨b', n'⟩ := T.swap.nd h
    rw [ln_comm y x] at n'
    refine ⟨b, b', c.ne, hx, hy, ?_, ?_⟩
    · intro v nv F
      rw [Nd.uniq h hx nv n] at F
      have := (F.2 A x z (T.flp.cor h) rfl).2 y c.hy c.ne.symm T.yz
      rw [ln_comm z y] at this
      rcases h4 with h4 | h4
      · exact h4 F.1
      · exact h4 this.2
    · intro v nv F
      rw [Nd.uniq h hy nv n'] at F
      have := (F.2 A y z (T.swap.flp.cor h) rfl).2 x c.hx c.ne T.xz
      rw [ln_comm z x] at this
      rcases h4 with h4 | h4
      · exact h4 this.2
      · exact h4 F.1

lemma Us_count (h : Cfg P) : (Us P).card ≤ 4 * (Ws P).card := by
  set t : Finset (Σ _ : Finset V, V × Bool) := (Ws P).sigma
      (fun w => (w ×ˢ Finset.univ).filter (fun q => ∃ v, Nd P q.2 q.1 w v ∧ Full P v)) with ht
  have ht' : t.card ≤ 4 * (Ws P).card := by
    rw [ht, Finset.card_sigma, mul_comm]
    refine Finset.sum_le_card_nsmul _ _ 4 (fun w hw => ?_)
    obtain ⟨hl, h3, hF⟩ := Finset.mem_filter.mp hw
    obtain ⟨x, hx, y, hy, b, b', hne, hxP, hyP, h1, h2⟩ := bad_slots h h3 hF
    have hsub : (w ×ˢ (Finset.univ : Finset Bool)).filter (fun q => ∃ v, Nd P q.2 q.1 w v ∧ Full P v) ⊆
        (w ×ˢ (Finset.univ : Finset Bool)) \ {(x, b), (y, b')} := by
      intro q hq
      obtain ⟨hq1, v, n, F⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_sdiff.mpr ⟨hq1, ?_⟩
      intro hq2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq2
      rcases hq2 with rfl | rfl
      · exact h1 v n F
      · exact h2 v n F
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_sdiff_of_subset, Finset.card_product, h3, Finset.card_pair]
    · simp
    · intro e; exact hne (Prod.ext_iff.mp e).1
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp [hx, hy]
  refine le_trans ?_ ht'
  apply rel_count (r := fun u (q : Σ _ : Finset V, V × Bool) => Nd P q.2.2 q.2.1 q.1 u)
  · intro u hu
    obtain ⟨hl, F, hF⟩ := Finset.mem_filter.mp hu
    have hF' : ∃ A x y, Cor P A x y ∧ ln P x y = u ∧ ∃ z ∈ hull P A, z ≠ x ∧ z ≠ y ∧
        (¬ Full P (ln P x z) ∨ ¬ Full P (ln P y z)) := by
      by_contra hc
      push Not at hc
      exact hF ⟨F, fun A x y c e z hz h1 h2 => by have := hc A x y c e z hz h1 h2; exact this⟩
    obtain ⟨A, x, y, c, e, z, hz, h1, h2, h3⟩ := hF'
    obtain ⟨g1, g2⟩ := F.2 A x y c e
    have T := tri_of_card c g1 hz h1 h2
    obtain ⟨g3, g4⟩ := g2 z hz h1 h2
    rcases h3 with h3 | h3
    · obtain ⟨b, n⟩ := T.flp.nd h
      rw [e] at n
      refine ⟨⟨ln P x z, x, b⟩, ?_, n⟩
      rw [ht, Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨ln_Ls T.mem.1 T.mem.2.2 T.xz, g3, h3⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ln_self_left T.mem.1, Finset.mem_univ _⟩, u, n, F⟩⟩
    · obtain ⟨b, n⟩ := T.swap.flp.nd h
      rw [ln_comm y x, e] at n
      refine ⟨⟨ln P y z, y, b⟩, ?_, n⟩
      rw [ht, Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨ln_Ls T.mem.2.1 T.mem.2.2 T.yz, g4, h3⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ln_self_left T.mem.2.1, Finset.mem_univ _⟩, u, n, F⟩⟩
  · rintro ⟨w, x, b⟩ hq a - a' - n n'
    rw [ht, Finset.mem_sigma, Finset.mem_filter] at hq
    exact Nd.uniq h (Ls_sub (Finset.mem_filter.mp hq.1).1 (Finset.mem_product.mp hq.2.1).1) n n'

end DME
