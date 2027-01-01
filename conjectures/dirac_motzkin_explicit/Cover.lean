import conjectures.dirac_motzkin_explicit.Slots

/-! The numbers, and how a point sees a set. -/

namespace DME

open Classical

variable {P : Finset V}

/-- the lines with at least four points -/
noncomputable def Rich (P : Finset V) : Finset (Finset V) := (Ls P).filter (fun l => 4 ≤ l.card)
/-- the lines with two points -/
noncomputable def Two (P : Finset V) : Finset (Finset V) := (Ls P).filter (fun l => l.card = 2)
/-- the points beyond four on the rich lines -/
noncomputable def Ex (P : Finset V) : ℕ := ∑ l ∈ Rich P, (l.card - 4)

/-- the number of rich lines at a point -/
noncomputable def ri (P : Finset V) (y : V) : ℕ := ((At P y).filter (fun l => 4 ≤ l.card)).card
/-- the points on small lines at `y` that are not full twice -/
noncomputable def sm (P : Finset V) (y : V) : ℕ :=
  ∑ l ∈ (At P y).filter (fun l => l.card ≤ 3 ∧ ¬ Full2 P l), (l.card - 1)

lemma sum_ri : ∑ y ∈ P, ri P y = ∑ l ∈ Rich P, l.card := by
  have h1 : ∀ y ∈ P, ri P y = ∑ l ∈ At P y, if 4 ≤ l.card then 1 else 0 := by
    intro y _; unfold ri; rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, swap_sum]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]; rfl

lemma sum_sm : ∑ y ∈ P, sm P y = 2 * (Two P).card + 6 * ((Ws P).card + (Us P).card) := by
  have h1 : ∀ y ∈ P, sm P y = ∑ l ∈ At P y, if l.card ≤ 3 ∧ ¬ Full2 P l then (l.card - 1) else 0 := by
    intro y _; unfold sm; rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, swap_sum]
  have h2 : ∀ l ∈ Ls P, l.card * (if l.card ≤ 3 ∧ ¬ Full2 P l then (l.card - 1) else 0) =
      (if l.card = 2 then 2 else 0) + ((if l.card = 3 ∧ ¬ Full P l then 6 else 0) +
        (if Full P l ∧ ¬ Full2 P l then 6 else 0)) := by
    intro l hl
    have h2 := Ls_two hl
    by_cases h3 : l.card = 2
    · have h4 : ¬ Full P l := fun F => by have := F.1; omega
      have h5 : ¬ Full2 P l := fun F => h4 F.1
      simp [h3, h4, h5]
    by_cases h4 : l.card = 3
    · by_cases h5 : Full P l
      · by_cases h6 : Full2 P l <;> simp [h4, h5, h6]
      · have h6 : ¬ Full2 P l := fun F => h5 F.1
        simp [h4, h5, h6]
    · have h5 : ¬ Full P l := fun F => h4 F.1
      have h6 : ¬ l.card ≤ 3 := by omega
      simp [h3, h4, h5, h6]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const]
  simp only [smul_eq_mul]
  unfold Two Ws Us; ring

/-- with few ordinary lines, every point has at least three lines -/
lemma three_lines (h : Cfg P) (hP : 16 ≤ P.card) (hT : 2 * (Two P).card < P.card) : ∀ x ∈ P, 3 ≤ (Sl P x).card := by
  intro x hx
  by_contra hc
  push Not at hc
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) x
  obtain ⟨p, hp, hpD⟩ := h.nc (cr x y) (h.cr_ne hx hy hyx.symm)
  rw [lin_cr] at hpD
  have hpx : p ≠ x := by rintro rfl; exact hpD (D_left _ _)
  have hs : sl x p ≠ sl x y := fun e => hpD ((h.sl_eq_iff hx hy hp hyx hpx).mp e)
  have two : ∀ r ∈ P, r ≠ x → sl x r = sl x y ∨ sl x r = sl x p := by
    intro r hr hrx
    by_contra hc'
    push Not at hc'
    have h3 : ({sl x r, sl x y, sl x p} : Finset ℝ) ⊆ Sl P x := by
      intro s hs'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with rfl | rfl | rfl
      · exact mem_Sl hr hrx
      · exact mem_Sl hy hyx
      · exact mem_Sl hp hpx
    have := Finset.card_le_card h3
    rw [Finset.card_eq_three.mpr ⟨_, _, _, hc'.1, hc'.2, hs.symm, rfl⟩] at this
    omega
  have pair : ∀ r ∈ P, ∀ t ∈ P, r ≠ x → t ≠ x → sl x r = sl x y → sl x t = sl x p → ({r, t} : Finset V) ∈ Two P := by
    intro r hr t ht hrx htx e1 e2
    have hrt : r ≠ t := by rintro rfl; exact hs (e2.symm.trans e1)
    have hno : x ∉ ln P r t := by
      intro hm
      have h1 : D x r t = 0 := by have := (mem_ln.mp hm).2; rwa [D_rot] at this
      exact hs (e2.symm.trans (((h.sl_eq_iff hx hr ht hrx htx).mpr h1).trans e1))
    have hl := ln_Ls hr ht hrt
    have hr' : r ∈ ln P r t := ln_self_left hr
    have ht' : t ∈ ln P r t := ln_self_right ht
    have e : ln P r t = {r, t} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        have hzP := (mem_ln.mp hz).1
        by_contra hc'
        push Not at hc'
        have hzx : z ≠ x := by rintro rfl; exact hno hz
        rcases two z hzP hzx with e3 | e3
        · have h1 : ln P x z = ln P x r := (ln_eq_iff h hx hr hzP hrx hzx).mpr (e3.trans e1.symm)
          have h2 : ln P z r = ln P r t := Ls_eq h hl hz hr' hc'.1
          have h3 : ln P z r = ln P x r := Ls_eq h (ln_Ls hx hr hrx.symm) (by rw [← h1]; exact ln_self_right hzP) (ln_self_right hr) hc'.1
          exact hno (by rw [← h2, h3]; exact ln_self_left hx)
        · have h1 : ln P x z = ln P x t := (ln_eq_iff h hx ht hzP htx hzx).mpr (e3.trans e2.symm)
          have h2 : ln P z t = ln P r t := Ls_eq h hl hz ht' hc'.2
          have h3 : ln P z t = ln P x t := Ls_eq h (ln_Ls hx ht htx.symm) (by rw [← h1]; exact ln_self_right hzP) (ln_self_right ht) hc'.2
          exact hno (by rw [← h2, h3]; exact ln_self_left hx)
      · rintro (rfl | rfl)
        · exact hr'
        · exact ht'
    unfold Two
    rw [← e]
    exact Finset.mem_filter.mpr ⟨hl, by rw [e, Finset.card_pair hrt]⟩
  have key : ((P.erase x).erase y).card ≤ (Two P).card := by
    refine Finset.card_le_card_of_injOn (fun r => if sl x r = sl x y then ({r, p} : Finset V) else {y, r}) ?_ ?_
    · intro r hr
      obtain ⟨-, hr2⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hr)
      obtain ⟨hrx, hrP⟩ := Finset.mem_erase.mp hr2
      dsimp only
      split_ifs with e
      · exact pair r hrP p hp hrx hpx e rfl
      · exact pair y hy r hrP hyx hrx rfl ((two r hrP hrx).resolve_left e)
    · intro r hr r' hr' e
      obtain ⟨hry, -⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hr)
      obtain ⟨hry', -⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hr')
      dsimp only at e
      have hyp : y ≠ p := by rintro rfl; exact hs rfl
      split_ifs at e with e1 e2 e2
      · have : r ∈ ({r', p} : Finset V) := by rw [← e]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · exact absurd e1 hs
      · exfalso
        have : y ∈ ({r, p} : Finset V) := by rw [e]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h1
        · exact hry h1.symm
        · exact hyp h1
      · exfalso
        have : y ∈ ({r', p} : Finset V) := by rw [← e]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h1
        · exact hry' h1.symm
        · exact hyp h1
      · have : r ∈ ({y, r'} : Finset V) := by rw [← e]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left hry
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩), Finset.card_erase_of_mem hx] at key
  omega

/-- all the numbers -/
structure Nums (P : Finset V) (r : ℕ) : Prop where
  w : (Ws P).card + 6 * Ex P + 24 ≤ 12 * (Two P).card
  u : (Us P).card + 12 * Ex P + 48 ≤ 24 * (Two P).card
  r : r + 15 * Ex P + 60 ≤ P.card + 30 * (Two P).card
  g : (∑ l ∈ Rich P, l.card) + 3 * Ex P + 12 ≤ 4 * (Two P).card
  e : Ex P + 3 ≤ (Two P).card

theorem nums (h : Cfg P) (hP : 16 ≤ P.card) (hT : 2 * (Two P).card < P.card) : Nums P (∑ x ∈ P, (Lab h x).card) := by
  have hM := melchior h
  have hW := Ws_count h
  have h3 := three_lines h hP hT
  have hU := Us_fine h h3
  have hr := (sum_lab2 h hP).trans (Nat.add_le_add_left (nd2_fine h h3) _)
  have hWa := Wa_count h
  have hWb := (Nat.mul_le_mul_left 2 (Finset.card_le_card (Wab h))).trans (Wb_count h)
  -- the walls
  have a1 : (∑ A ∈ (Cu P).filter (fun A => (hull P A).card ≠ 3), ((hull P A).card : ℤ)) ≤
      4 * ∑ A ∈ Cu P, (((hull P A).card : ℤ) - 3) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum (fun A hA => ?_)
    have := three_walls h (mem_Cu.mp hA)
    split_ifs with h3 <;> omega
  -- the lines
  have b1 : ∑ l ∈ Ls P, ((l.card : ℤ) - 3) = -((Two P).card : ℤ) + ∑ l ∈ Rich P, ((l.card : ℤ) - 3) := by
    unfold Two Rich
    rw [Finset.card_filter, Finset.sum_filter]
    push_cast
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have := Ls_two hl
    split_ifs <;> omega
  have b2 : (∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), (v.card : ℤ)) =
      2 * ((Two P).card : ℤ) + ∑ l ∈ Rich P, (l.card : ℤ) := by
    unfold Two Rich
    rw [Finset.card_filter, Finset.sum_filter, Finset.sum_filter]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have := Ls_two hl
    split_ifs <;> omega
  have b3 : (Ex P : ℤ) = ∑ l ∈ Rich P, ((l.card : ℤ) - 4) := by
    unfold Ex
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have := (Finset.mem_filter.mp hl).2
    omega
  have b4 : ∑ l ∈ Rich P, ((l.card : ℤ) - 3) = ∑ l ∈ Rich P, (l.card : ℤ) - 3 * (Rich P).card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have b5 : ∑ l ∈ Rich P, ((l.card : ℤ) - 4) = ∑ l ∈ Rich P, (l.card : ℤ) - 4 * (Rich P).card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have a0 : 0 ≤ ∑ A ∈ Cu P, (((hull P A).card : ℤ) - 3) := by
    refine Finset.sum_nonneg (fun A hA => ?_)
    have := three_walls h (mem_Cu.mp hA); omega
  have hW' : 2 * ((Ws P).card : ℤ) ≤ ∑ A ∈ (Cu P).filter (fun A => (hull P A).card ≠ 3), ((hull P A).card : ℤ) +
      4 * ∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), (v.card : ℤ) := by exact_mod_cast hW
  have hS : ((∑ l ∈ Rich P, l.card : ℕ) : ℤ) = ∑ l ∈ Rich P, (l.card : ℤ) := by push_cast; rfl
  have hWa' : ((Wa P).card : ℤ) ≤ 2 * ∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), (v.card : ℤ) := by exact_mod_cast hWa
  have hWb' : 2 * ((Ws P \ Wa P).card : ℤ) ≤ ∑ A ∈ (Cu P).filter (fun A => (hull P A).card ≠ 3), ((hull P A).card : ℤ) := by
    exact_mod_cast hWb
  constructor
  · zify; linarith
  · zify at hU ⊢; linarith
  · zify at hr ⊢; linarith
  · zify; linarith
  · zify; linarith

/-- **How `y` sees a set.** -/
lemma cover (h : Cfg P) {y : V} (hy : y ∈ P) {S : Finset V} (hS : S ⊆ P) {c1 c2 : ℕ}
    (h1 : ∀ u ∈ At2 P y, ((S.erase y).filter (fun p => Full2 P (ln P y p) ∧ Zs h (ln P y p) = Zs h u)).card ≤ c1)
    (h2 : ∀ l ∈ At P y, 4 ≤ l.card → ((S.erase y).filter (fun p => p ∈ l)).card ≤ c2) :
    (S.erase y).card ≤ c1 * (Lab h y).card + c2 * ri P y + sm P y := by
  have hsub : S.erase y ⊆
      ((Lab h y).biUnion (fun L => (S.erase y).filter (fun p => Full2 P (ln P y p) ∧ Zs h (ln P y p) = L)) ∪
        ((At P y).filter (fun l => 4 ≤ l.card)).biUnion (fun l => (S.erase y).filter (fun p => p ∈ l))) ∪
        ((At P y).filter (fun l => l.card ≤ 3 ∧ ¬ Full2 P l)).biUnion (fun l => l.erase y) := by
    intro p hp
    obtain ⟨hpy, hpS⟩ := Finset.mem_erase.mp hp
    have hpP := hS hpS
    have hA : ln P y p ∈ At P y := mem_At.mpr ⟨ln_Ls hy hpP hpy.symm, ln_self_left hy⟩
    have hpl : p ∈ ln P y p := ln_self_right hpP
    simp only [Finset.mem_union, Finset.mem_biUnion]
    by_cases h3 : 4 ≤ (ln P y p).card
    · exact Or.inl (Or.inr ⟨_, Finset.mem_filter.mpr ⟨hA, h3⟩, Finset.mem_filter.mpr ⟨hp, hpl⟩⟩)
    by_cases h4 : Full2 P (ln P y p)
    · exact Or.inl (Or.inl ⟨Zs h (ln P y p), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hA, h4⟩),
        Finset.mem_filter.mpr ⟨hp, h4, rfl⟩⟩)
    · exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨hA, by omega, h4⟩, Finset.mem_erase.mpr ⟨hpy, hpl⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
  · rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun L hL => ?_)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hL
    exact h1 u hu
  · rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun l hl => ?_)
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hl
    exact h2 l h3 h4
  · refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    unfold sm
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [Finset.card_erase_of_mem (mem_At.mp (Finset.mem_filter.mp hl).1).2]

end DME
