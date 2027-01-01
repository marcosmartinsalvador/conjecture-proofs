import conjectures.dirac_motzkin_explicit.Same

/-! Melchior's count, on the side of the points: cuts, walls and lines. -/

namespace DME

open Classical

variable {P : Finset V}

lemma card_image_le_of_ker {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α} {f : α → β} {g : α → γ}
    (H : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) : (s.image f).card ≤ (s.image g).card := by
  have hk : ∀ y ∈ s.image f, ∃ a ∈ s, f a = y := fun y hy => Finset.mem_image.mp hy
  rcases s.eq_empty_or_nonempty with rfl | ⟨a0, -⟩
  · simp
  haveI : Nonempty α := ⟨a0⟩
  choose! k hk using hk
  apply Finset.card_le_card_of_injOn (fun y => g (k y))
  · intro y hy; exact Finset.mem_image_of_mem _ (hk y hy).1
  · intro y hy z hz e
    have := H _ (hk y hy).1 _ (hk z hz).1 e
    rw [(hk y hy).2, (hk z hz).2] at this; exact this

/-- all lines through two points -/
noncomputable def Ls (P : Finset V) : Finset (Finset V) := P.offDiag.image (fun q => ln P q.1 q.2)

lemma mem_Ls {l : Finset V} : l ∈ Ls P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ ln P x y = l := by
  unfold Ls; simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hne⟩, e⟩; exact ⟨x, hx, y, hy, hne, e⟩
  · rintro ⟨x, hx, y, hy, hne, e⟩; exact ⟨x, y, ⟨hx, hy, hne⟩, e⟩

lemma ln_Ls {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : ln P x y ∈ Ls P := mem_Ls.mpr ⟨x, hx, y, hy, hne, rfl⟩

lemma ln_sub {x y : V} : ln P x y ⊆ P := Finset.filter_subset _ _

lemma Ls_sub {l : Finset V} (hl : l ∈ Ls P) : l ⊆ P := by
  obtain ⟨x, -, y, -, -, rfl⟩ := mem_Ls.mp hl; exact ln_sub

/-- a line is given by any two of its points -/
lemma Ls_eq (h : Cfg P) {l : Finset V} (hl : l ∈ Ls P) {x y : V} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    ln P x y = l := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_Ls.mp hl
  have hxP := ln_sub hx
  have hyP := ln_sub hy
  by_cases hxp : x = p
  · subst hxp; exact ln_eq h hp hq hpq hy hne.symm
  · have e1 := ln_eq h hp hq hpq hx hxp
    rw [← e1, ln_comm] at hy
    rw [ln_eq h hxP hp hxp hy hne.symm, ln_comm, e1]

lemma Ls_two {l : Finset V} (hl : l ∈ Ls P) : 2 ≤ l.card := by
  obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_Ls.mp hl
  exact Finset.one_lt_card.mpr ⟨x, ln_self_left hx, y, ln_self_right hy, hne⟩

/-- the lines through a point -/
noncomputable def At (P : Finset V) (x : V) : Finset (Finset V) := (Ls P).filter (fun l => x ∈ l)

lemma At_eq (h : Cfg P) {x : V} (hx : x ∈ P) : At P x = (P.erase x).image (ln P x) := by
  ext l
  unfold At
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨hl, hxl⟩
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by have := Ls_two hl; omega : 1 < l.card) x
    exact ⟨y, ⟨hne, Ls_sub hl hy⟩, Ls_eq h hl hxl hy hne.symm⟩
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    exact ⟨ln_Ls hx hy hne.symm, ln_self_left hx⟩

lemma At_card (h : Cfg P) {x : V} (hx : x ∈ P) : (At P x).card = (Sl P x).card := by
  rw [At_eq h hx]
  unfold Sl
  apply le_antisymm
  · apply card_image_le_of_ker
    intro a ha b hb e
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp ha
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp hb
    exact (ln_eq_iff h hx h4 h2 h3 h1).mpr e
  · apply card_image_le_of_ker
    intro a ha b hb e
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp ha
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp hb
    exact (ln_eq_iff h hx h4 h2 h3 h1).mp e

lemma swap_sum {f : Finset V → ℕ} : ∑ x ∈ P, ∑ l ∈ At P x, f l = ∑ l ∈ Ls P, l.card * f l := by
  unfold At
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Ls_sub hl), Finset.sum_const,
    smul_eq_mul]

lemma sum_At : ∑ x ∈ P, (At P x).card = ∑ l ∈ Ls P, l.card := by
  have := swap_sum (P := P) (f := fun _ => 1)
  simpa using this

/-! ### Cuts -/

/-- all cuts -/
noncomputable def Cu (P : Finset V) : Finset (Finset V) := P.powerset.filter (IsCut P)

lemma mem_Cu {A : Finset V} : A ∈ Cu P ↔ IsCut P A := by
  unfold Cu; rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma exists_ne (h : Cfg P) {A : Finset V} (hA : IsCut P A) (x : V) : ∃ p ∈ P, p ≠ x := by
  have h3 := three_walls h hA
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (hull P A).card) x
  exact ⟨y, hull_sub hy, hne⟩

/-- the cuts with a given wall and a given gap -/
lemma gap_four (h : Cfg P) {x : V} (hx : x ∈ P) (m : ℝ) :
    ((Cu P).filter (fun A => x ∈ hull P A ∧ Gap P x A m)).card ≤ 4 := by
  by_cases hne : ((Cu P).filter (fun A => x ∈ hull P A ∧ Gap P x A m)).Nonempty
  · obtain ⟨B, hB⟩ := hne
    obtain ⟨hB1, -, hB2⟩ := Finset.mem_filter.mp hB
    refine le_trans (Finset.card_le_card (t := {B, flip B x, P \ B, P \ flip B x}) ?_) Finset.card_le_four
    intro A hA
    obtain ⟨hA1, -, hA2⟩ := Finset.mem_filter.mp hA
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact sg_eq_compl hx (mem_Cu.mp hA1).1 (mem_Cu.mp hB1).1 (gap_same h hx hA2 hB2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp

lemma walls_at (h : Cfg P) {x : V} (hx : x ∈ P) :
    ((Cu P).filter (fun A => x ∈ hull P A)).card ≤ 4 * (Sl P x).card := by
  have hsub : (Cu P).filter (fun A => x ∈ hull P A) ⊆
      (Sl P x).biUnion (fun m => (Cu P).filter (fun A => x ∈ hull P A ∧ Gap P x A m)) := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
    obtain ⟨m, hm⟩ := exists_gap h (mem_Cu.mp hA1) hA2 (exists_ne h (mem_Cu.mp hA1) x)
    exact Finset.mem_biUnion.mpr ⟨m, hm.1, Finset.mem_filter.mpr ⟨hA1, hA2, hm⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 4 (fun m _ => gap_four h hx m)).trans ?_
  rw [smul_eq_mul, mul_comm]

lemma sum_walls (h : Cfg P) : ∑ A ∈ Cu P, (hull P A).card ≤ 4 * ∑ l ∈ Ls P, l.card := by
  have e : ∑ A ∈ Cu P, (hull P A).card = ∑ x ∈ P, ((Cu P).filter (fun A => x ∈ hull P A)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hull_sub]
  rw [e, ← sum_At, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x hx => by rw [At_card h hx]; exact walls_at h hx)

/-- the pairs of neighbours on a line -/
lemma adj_line (h : Cfg P) {l : Finset V} (hl : l ∈ Ls P) :
    2 * (l.card - 1) ≤ (P.offDiag.filter (fun q => Adj P q.1 q.2 ∧ ln P q.1 q.2 = l)).card := by
  have hne : l.Nonempty := Finset.card_pos.mp (by have := Ls_two hl; omega)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image l (fun p => p 0) hne
  -- the next point on the line
  have nxt : ∀ p ∈ l.erase m, ∃ q ∈ l, p 0 < q 0 ∧ ∀ r ∈ l, p 0 < r 0 → q 0 ≤ r 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hp
    have h3 : p 0 < m 0 := lt_of_le_of_ne (hmax p h2) (fun e => h1 (h.inj p (Ls_sub hl h2) m (Ls_sub hl hm) e))
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (l.filter (fun r => p 0 < r 0)) (fun p => p 0)
      ⟨m, Finset.mem_filter.mpr ⟨hm, h3⟩⟩
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hq
    exact ⟨q, h4, h5, fun r hr hpr => hmin r (Finset.mem_filter.mpr ⟨hr, hpr⟩)⟩
  choose! s hs using nxt
  have mem1 : ∀ p ∈ l.erase m, (p, s p) ∈ P.offDiag.filter (fun q => Adj P q.1 q.2 ∧ ln P q.1 q.2 = l) ∧
      (s p, p) ∈ P.offDiag.filter (fun q => Adj P q.1 q.2 ∧ ln P q.1 q.2 = l) := by
    intro p hp
    obtain ⟨-, h2⟩ := Finset.mem_erase.mp hp
    obtain ⟨h4, h5, h6⟩ := hs p hp
    have hpP := Ls_sub hl h2
    have hsP := Ls_sub hl h4
    have hne : p ≠ s p := fun e => by rw [← e] at h5; exact lt_irrefl _ h5
    have e1 := Ls_eq h hl h2 h4 hne
    have e2 : ln P (s p) p = l := by rw [ln_comm]; exact e1
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpP, hsP, hne⟩, ?_, e1⟩
      intro x hx hx0
      have hxl : x ∈ l := by rw [← e1]; exact mem_ln.mpr ⟨hx, hx0⟩
      dsimp only
      rcases le_or_gt (x 0) (p 0) with h7 | h7
      · left; nlinarith
      · right; have := h6 x hxl h7; nlinarith
    · refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hsP, hpP, hne.symm⟩, ?_, e2⟩
      intro x hx hx0
      have hxl : x ∈ l := by rw [← e2]; exact mem_ln.mpr ⟨hx, hx0⟩
      dsimp only
      rcases le_or_gt (x 0) (p 0) with h7 | h7
      · right; nlinarith
      · left; have := h6 x hxl h7; nlinarith
  have hsub : (l.erase m).image (fun p => (p, s p)) ∪ (l.erase m).image (fun p => (s p, p)) ⊆
      P.offDiag.filter (fun q => Adj P q.1 q.2 ∧ ln P q.1 q.2 = l) := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact (mem1 p hp).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact (mem1 p hp).2
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective,
    Finset.card_erase_of_mem hm]
  · omega
  · intro p q e; exact (Prod.ext_iff.mp e).2
  · intro p q e; exact (Prod.ext_iff.mp e).1
  · rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p', hp', e⟩ := Finset.mem_image.mp hq'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
    dsimp only at e1 e2
    have h1 := (hs p hp).2.1
    have h2 := (hs p' hp').2.1
    rw [e1, e2] at h2; linarith

lemma num_cuts (h : Cfg P) : 2 + ∑ l ∈ Ls P, 2 * (l.card - 1) ≤ (Cu P).card := by
  set S := P.offDiag.filter (fun q => Adj P q.1 q.2) with hS
  have h1 : ∑ l ∈ Ls P, 2 * (l.card - 1) ≤ S.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => ln P q.1 q.2) (t := Ls P)]
    · refine Finset.sum_le_sum (fun l hl => (adj_line h hl).trans (le_of_eq ?_))
      rw [hS, Finset.filter_filter]
    · intro q hq
      have := (Finset.mem_offDiag.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1)
      exact Finset.mem_coe.mpr (ln_Ls this.1 this.2.1 this.2.2)
  have h2 : S.card = (S.image (fun q => side P q.1 q.2)).card := by
    rw [Finset.card_image_of_injOn]
    intro q hq q' hq' e
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    rw [Finset.mem_offDiag] at h1 h3
    have := side_inj h h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2 h3.2.2 h2 h4 e
    exact Prod.ext this.1 this.2
  have hP : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    obtain ⟨p, hp, -⟩ := h.nc ![0, 0, 1] (by intro e; have := congrFun e 2; simp at this)
    simp at hp
  have c1 : IsCut P P := by
    refine ⟨Finset.Subset.refl _, ![0, 0, 1], fun p hp => ?_⟩
    rw [sg_mem hp]; simp [lin, h.one p hp]
  have c0 : IsCut P ∅ := by have := c1.compl; rwa [Finset.sdiff_self] at this
  have h3 : insert P (insert ∅ (S.image (fun q => side P q.1 q.2))) ⊆ Cu P := by
    intro A hA
    rw [mem_Cu]
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact c1
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact c0
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_offDiag] at h1
    exact side_cut h h1.1 h1.2.1 h1.2.2 h2
  have n0 : ∅ ∉ S.image (fun q => side P q.1 q.2) := by
    intro hA
    obtain ⟨q, hq, e⟩ := Finset.mem_image.mp hA
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_offDiag] at h1
    have := side_left (q := q.2) h1.1
    rw [e] at this; simp at this
  have n1 : P ∉ insert ∅ (S.image (fun q => side P q.1 q.2)) := by
    intro hA
    rcases Finset.mem_insert.mp hA with e | hA
    · exact hP.ne_empty e
    obtain ⟨q, hq, e⟩ := Finset.mem_image.mp hA
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_offDiag] at h1
    have := side_right h h1.1 h1.2.1 h1.2.2
    rw [e] at this; exact this h1.2.1
  have h4 := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n0] at h4
  omega

/-- **(M)**, Melchior's count, doubled. -/
theorem melchior (h : Cfg P) :
    ∑ A ∈ Cu P, (((hull P A).card : ℤ) - 3) + 2 * ∑ l ∈ Ls P, ((l.card : ℤ) - 3) ≤ -6 := by
  have h1 := sum_walls h
  have h2 := num_cuts h
  have h3 : (∑ l ∈ Ls P, 2 * (l.card - 1) : ℕ) = (∑ l ∈ Ls P, 2 * ((l.card : ℤ) - 1) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have := Ls_two hl
    push_cast [Nat.cast_sub (by omega : 1 ≤ l.card)]; ring
  have h1' : (∑ A ∈ Cu P, ((hull P A).card : ℤ)) ≤ 4 * ∑ l ∈ Ls P, (l.card : ℤ) := by exact_mod_cast h1
  have h2' : 2 + (∑ l ∈ Ls P, 2 * ((l.card : ℤ) - 1) : ℤ) ≤ ((Cu P).card : ℤ) := by
    rw [← h3]; exact_mod_cast h2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2' ⊢
  linarith

end DME
