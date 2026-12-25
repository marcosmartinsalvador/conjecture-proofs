import conjectures.posa_square_cycle.Full

/-!
The gaps between the two windows, and the longer square cycle.
-/

namespace Posa

open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}
variable [Fintype V] {k : ℕ} {H : Finset V}

/-- how many points of `H` see place `i` -/
noncomputable def col (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (i : ℕ) : ℕ :=
  ∑ w ∈ H, row G f w i

omit [Fintype V] in
theorem col_le (i : ℕ) : col G f H i ≤ #H := by
  have := sum_le_sum (s := H) (fun w _ => row_le (G := G) (f := f) w i)
  simpa [col] using this

omit [Fintype V] in
theorem col_full {i : ℕ} (h : col G f H i = #H) : ∀ w ∈ H, G.Adj w (f i) := by
  intro w hw
  by_contra hcon
  have := sum_lt_sum (s := H) (fun w _ => row_le (G := G) (f := f) w i)
    ⟨w, hw, by rw [row_zero.2 hcon]; omega⟩
  simp only [sum_const, smul_eq_mul, mul_one] at this
  rw [col] at h; omega

omit [Fintype V] in
theorem col_all {i : ℕ} (h : ∀ w ∈ H, G.Adj w (f i)) : col G f H i = #H := by
  rw [col, sum_congr rfl (fun w hw => row_one.2 (h w hw))]; simp

omit [Fintype V] in
theorem col_none {i : ℕ} (h : ∀ w ∈ H, ¬ G.Adj w (f i)) : col G f H i = 0 := by
  rw [col, sum_congr rfl (fun w hw => row_zero.2 (h w hw))]; simp

/-- one gap -/
theorem Ctx.gap (h : Ctx G k c f H) (h4 : 4 ≤ #H) (hc : c = 2 * #H + 6)
    (hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) {q : ℕ}
    (hq : ∀ w ∈ H, ∀ j ∈ ({0, 1, 2, #H + 3, #H + 4, #H + 5} : Finset ℕ), G.Adj w (f (q + j))) :
    (∑ i ∈ range (#H + 3), col G f H (q + i)
      = 3 * #H + ∑ j ∈ range (#H - 2), col G f H (q + 4 + j)) ∧
    ∀ j, j + 1 < #H - 2 → col G f H (q + 4 + j) + col G f H (q + 4 + (j + 1)) ≤ #H := by
  have hO := h.opt
  have w0 := fun w hw => hq w hw 0 (by simp)
  have w1 := fun w hw => hq w hw 1 (by simp)
  have w2 := fun w hw => hq w hw 2 (by simp)
  have v0 := fun w hw => hq w hw (#H + 3) (by simp)
  have v1 := fun w hw => hq w hw (#H + 4) (by simp)
  have v2 := fun w hw => hq w hw (#H + 5) (by simp)
  constructor
  · have e3 : col G f H (q + 3) = 0 := col_none fun w hw h3 =>
      hO.no_four (h.out hw) q (w0 w hw) (w1 w hw) (w2 w hw) h3
    have e4 : col G f H (q + (#H + 2)) = 0 := col_none fun w hw h3 =>
      hO.no_four (h.out hw) (q + (#H + 2)) h3 (v0 w hw) (v1 w hw) (v2 w hw)
    obtain ⟨n, hn⟩ : ∃ n, #H = n + 2 := ⟨#H - 2, by omega⟩
    have e : range (#H + 3) = range (n + 4 + 1) := by rw [hn]
    rw [e, sum_range_succ, show q + (n + 4) = q + (#H + 2) by omega, e4, sum_range_succ',
      sum_range_succ', sum_range_succ', sum_range_succ', show #H - 2 = n by omega]
    have a0 := col_all w0
    have a1 := col_all w1
    have a2 := col_all w2
    simp only [Nat.zero_add] at *
    rw [a0, a1, a2, e3]
    have : ∑ j ∈ range n, col G f H (q + (j + 1 + 1 + 1 + 1)) = ∑ j ∈ range n, col G f H (q + 4 + j) :=
      sum_congr rfl fun j _ => by congr 1; ring
    rw [this]; ring
  · intro j hj
    by_cases hex : ∃ w ∈ H, G.Adj w (f (q + 4 + j)) ∧ G.Adj w (f (q + 4 + (j + 1)))
    · obtain ⟨w, hw, a1, a2⟩ := hex
      -- nobody else sees either place
      have pick : ∀ v ∈ H, v ≠ w → ∃ p ∈ H, ∃ p' ∈ H, p ≠ v ∧ p ≠ w ∧ p' ≠ v ∧ p' ≠ w ∧ p ≠ p' := by
        intro v hv hvw
        obtain ⟨p, hp, e1⟩ := exists_other (H := H) (F := {v, w}) (by
          have := card_le_two (a := v) (b := w); omega)
        obtain ⟨p', hp', e2⟩ := exists_other (H := H) (F := {v, w, p}) (by
          have := card_le_three (a := v) (b := w) (c := p); omega)
        simp only [mem_insert, mem_singleton, not_or] at e1 e2
        exact ⟨p, hp, p', hp', e1.1, e1.2, e2.1, e2.2.1, Ne.symm e2.2.2⟩
      have o1 : ∀ v ∈ H, v ≠ w → ¬ G.Adj v (f (q + 4 + (j + 1))) := by
        intro v hv hvw hadj
        obtain ⟨p, hp, p', hp', n1, n2, n3, n4, n5⟩ := pick v hv hvw
        obtain ⟨P, hP, hl, _⟩ := h.fullPath hK hw hv hp hp'
          (by simp [hvw.symm, n1.symm, n2.symm, n3.symm, n4.symm, n5])
        have := hO.link hP (t := q + 4 + j) (s := q + (#H + 3)) (by omega) (by omega) a1 a2 hadj
          (v0 p hp) (v0 p' hp') (v1 p' hp')
        omega
      have o2 : ∀ v ∈ H, v ≠ w → ¬ G.Adj v (f (q + 4 + j)) := by
        intro v hv hvw hadj
        obtain ⟨p, hp, p', hp', n1, n2, n3, n4, n5⟩ := pick v hv hvw
        obtain ⟨P, hP, hl, _⟩ := h.fullPath hK hp hp' hv hw
          (by simp [hvw, n1, n2, n3, n4, n5])
        have := hO.link hP (t := q + 1) (s := q + 4 + j) (by omega) (by omega) (w1 p hp) (w2 p hp)
          (w2 p' hp') hadj a1 a2
        omega
      have s1 : ∀ i, (∀ v ∈ H, v ≠ w → ¬ G.Adj v (f i)) → col G f H i ≤ 1 := by
        intro i hi
        rw [col, sum_eq_single w (fun v hv hvw => row_zero.2 (hi v hv hvw))
          (fun hw' => absurd hw hw')]
        exact row_le w i
      have := s1 _ o1
      have := s1 _ o2
      omega
    · push Not at hex
      rw [col, col, ← sum_add_distrib]
      have : ∀ w ∈ H, row G f w (q + 4 + j) + row G f w (q + 4 + (j + 1)) ≤ 1 := by
        intro w hw
        have r1 := row_le (G := G) (f := f) w (q + 4 + j)
        have r2 := row_le (G := G) (f := f) w (q + 4 + (j + 1))
        by_contra hcon
        exact hex w hw (row_one.1 (by omega)) (row_one.1 (by omega))
      simpa using sum_le_sum this

/-- places 4 and 6 after the window are full, and the rest has an odd number of points -/
theorem Ctx.full_gap (h : Ctx G k c f H) (h4 : 4 ≤ #H)
    (hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) {q : ℕ}
    (hq : ∀ w ∈ H, ∀ j ∈ ({0, 1, 2, #H + 3, #H + 4, #H + 5} : Finset ℕ), G.Adj w (f (q + j))) :
    5 ≤ #H ∧ (∀ w ∈ H, G.Adj w (f (q + 4))) ∧ (∀ w ∈ H, G.Adj w (f (q + 6))) ∧
      ∀ w ∈ H, ¬ G.Adj w (f (q + 5)) := by
  obtain ⟨hk, hd⟩ := h.full_size h4 hK
  have hcc := h.card
  have hO := h.opt
  have hc : c = 2 * #H + 6 := by omega
  have hq' : ∀ w ∈ H, ∀ j ∈ ({0, 1, 2, #H + 3, #H + 4, #H + 5} : Finset ℕ),
      G.Adj w (f (q + (#H + 3) + j)) := by
    intro w hw j hj
    have g0 := hq w hw 0 (by simp)
    have g1 := hq w hw 1 (by simp)
    have g2 := hq w hw 2 (by simp)
    have g3 := hq w hw (#H + 3) (by simp)
    have g4 := hq w hw (#H + 4) (by simp)
    have g5 := hq w hw (#H + 5) (by simp)
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g3
    · exact g4
    · exact g5
    · rw [show q + (#H + 3) + (#H + 3) = q + 0 + c by omega, hO.per]; exact g0
    · rw [show q + (#H + 3) + (#H + 4) = q + 1 + c by omega, hO.per]; exact g1
    · rw [show q + (#H + 3) + (#H + 5) = q + 2 + c by omega, hO.per]; exact g2
  obtain ⟨s1, t1⟩ := h.gap h4 hc hK hq
  obtain ⟨s2, t2⟩ := h.gap h4 hc hK hq'
  have total : ∑ i ∈ range c, col G f H (q + i) = #H * (#H + 5) := by
    simp only [col]
    rw [sum_comm]
    have : ∀ w ∈ H, ∑ i ∈ range c, row G f w (q + i) = #H + 5 := by
      intro w hw
      rw [sum_period (row_per hO.toCycF w) q]; exact hd w hw
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  have hsplit : ∑ i ∈ range c, col G f H (q + i) = ∑ i ∈ range (#H + 3), col G f H (q + i) +
      ∑ i ∈ range (#H + 3), col G f H (q + (#H + 3) + i) := by
    rw [show c = (#H + 3) + (#H + 3) by omega, sum_range_add]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← add_assoc]
  have b1 := pair_sum #H (#H - 2) (fun j => col G f H (q + 4 + j)) t1 (fun j _ => col_le _)
  have b2 := pair_sum #H (#H - 2) (fun j => col G f H (q + (#H + 3) + 4 + j)) t2
    (fun j _ => col_le _)
  rw [hsplit, s1, s2] at total
  set S1 := ∑ j ∈ range (#H - 2), col G f H (q + 4 + j) with hS1
  set S2 := ∑ j ∈ range (#H - 2), col G f H (q + (#H + 3) + 4 + j) with hS2
  obtain ⟨m, hm⟩ : ∃ m, #H = 2 * m + 3 ∨ #H = 2 * m + 2 := ⟨(#H - 2) / 2, by omega⟩
  rcases hm with hm | hm
  swap
  · exfalso
    have e : (#H - 2 + 1) / 2 = m := by omega
    rw [e] at b1 b2
    rw [hm] at b1 b2 total
    nlinarith
  · have e : (#H - 2 + 1) / 2 = m + 1 := by omega
    rw [e] at b1 b2
    have hS : (m + 1) * #H ≤ S1 := by
      rw [hm] at b1 b2 total ⊢
      nlinarith
    have hr : #H - 2 = 2 * m + 1 := by omega
    rw [hr] at t1
    rw [hS1, hr] at hS
    have := pair_sum_eq (by omega) (fun j => col G f H (q + 4 + j)) t1 (fun j _ => col_le _) hS
    refine ⟨by omega, col_full this.1, col_full this.2, fun w hw hadj => ?_⟩
    have h1 := t1 0 (by omega)
    have h2 : col G f H (q + 4 + 0) = #H := this.1
    have h3 : 1 ≤ col G f H (q + 4 + (0 + 1)) := by
      have := single_le_sum (f := fun w => row G f w (q + 5)) (fun _ _ => Nat.zero_le _) hw
      simp only [row_one.2 hadj] at this
      exact this
    omega

/-- **`H` complete with at least 4 points.** -/
theorem Ctx.full (h : Ctx G k c f H) (h4 : 4 ≤ #H)
    (hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) : False := by
  obtain ⟨hk, hd⟩ := h.full_size h4 hK
  have hcc := h.card
  have hO := h.opt
  have hc : c = 2 * #H + 6 := by omega
  obtain ⟨q, hq⟩ := h.full_windows h4 hK
  obtain ⟨h5, f4, f6, e5⟩ := h.full_gap h4 hK hq
  have w1 := fun w hw => hq w hw 1 (by simp)
  have w2 := fun w hw => hq w hw 2 (by simp)
  have v0 := fun w hw => hq w hw (#H + 3) (by simp)
  have v1 := fun w hw => hq w hw (#H + 4) (by simp)
  -- place 5 has a chord to place 2 or 8
  have chord : G.Adj (f (q + 5)) (f (q + 8)) ∨ G.Adj (f (q + 5)) (f (q + 2)) := by
    by_contra hcon
    push Not at hcon
    have hsub : ({y | G.Adj (f (q + 5)) y} : Finset V) ⊆
        Finset.univ \ (H ∪ {f (q + 5), f (q + 8), f (q + 2)}) := by
      intro y hy
      have hy : G.Adj (f (q + 5)) y := (mem_filter.1 hy).2
      rw [mem_sdiff]
      refine ⟨mem_univ _, fun hy' => ?_⟩
      simp only [mem_union, mem_insert, mem_singleton] at hy'
      rcases hy' with h1 | rfl | rfl | rfl
      · exact e5 y h1 hy.symm
      · exact G.loopless.irrefl _ hy
      · exact hcon.1 hy
      · exact hcon.2 hy
    have h1 := card_le_card hsub
    have h2 := h.min (f (q + 5))
    have h3 := card_sdiff_add_card_eq_card (subset_univ (H ∪ {f (q + 5), f (q + 8), f (q + 2)}))
    rw [card_union_of_disjoint, card_univ, h.univ] at h3
    · have h6 : #({f (q + 5), f (q + 8), f (q + 2)} : Finset V) = 3 := by
        rw [card_eq_three]
        exact ⟨_, _, _, hO.inj _ _ (by omega) (by omega), (hO.inj _ _ (by omega) (by omega)).symm,
          (hO.inj _ _ (by omega) (by omega)).symm, rfl⟩
      omega
    · rw [disjoint_right]
      intro y hy hyH
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact h.out hyH _ rfl
  -- a square path through `H`
  obtain ⟨p, hp, _⟩ := exists_other (H := H) (F := ∅) (by rw [card_empty]; omega)
  obtain ⟨r, hr, r1⟩ := exists_other (H := H) (F := {p}) (by rw [card_singleton]; omega)
  obtain ⟨r', hr', r2⟩ := exists_other (H := H) (F := {p, r}) (by
    have := card_le_two (a := p) (b := r); omega)
  obtain ⟨p', hp', r3⟩ := exists_other (H := H) (F := {p, r, r'}) (by
    have := card_le_three (a := p) (b := r) (c := r'); omega)
  simp only [mem_insert, mem_singleton, not_or] at r1 r2 r3
  obtain ⟨P, hP, hPl, hPH⟩ := h.fullPath hK hp hr hr' hp'
    (by simp [Ne.symm r1, Ne.symm r2.1, Ne.symm r2.2, Ne.symm r3.1, Ne.symm r3.2.1, Ne.symm r3.2.2])
  obtain ⟨M, hM⟩ := hP.start
  obtain ⟨M', hM'⟩ := hP.fin
  have hPp := hP.path
  -- the end of `P` can be extended by two places seen by all of `H`
  have ext : ∀ i j, (∀ w ∈ H, G.Adj w (f i)) → (∀ w ∈ H, G.Adj w (f j)) → G.Adj (f i) (f j) →
      SqP G ((M' ++ [r', p']) ++ [f i, f j]) := by
    intro i j hi hj hij
    rw [hM'] at hPp
    have s1 := sqP_snoc hPp (hi r' hr') (hi p' hp')
    have s2 : SqP G ((M' ++ [r']) ++ [p', f i]) := by simpa using s1
    have s3 := sqP_snoc s2 (hj p' hp') hij
    simpa using s3
  have a3 := hO.adj1 (q + 3)
  have a3' := hO.adj2 (q + 3)
  have a4 := hO.adj1 (q + 4)
  have a4' := hO.adj2 (q + 4)
  have a5 := hO.adj1 (q + 5)
  have a5' := hO.adj2 (q + 5)
  have a6 := hO.adj1 (q + 6)
  have a7 := hO.adj1 (q + 7)
  have a1 := hO.adj1 (q + 1)
  have a2 := hO.adj1 (q + 2)
  simp only [add_assoc, Nat.reduceAdd] at a3 a3' a4 a4' a5 a5' a6 a7 a1 a2
  rcases chord with hch | hch
  · -- `c₁ c₂ | H | c₄ c₆ c₅ c₇ c₈`
    have s0 := ext (q + 4) (q + 6) f4 f6 a4'
    have s1 := sqP_snoc s0 a4 a5.symm
    have s1' : SqP G (((M' ++ [r', p']) ++ [f (q + 4)]) ++ [f (q + 6), f (q + 5)]) := by
      simpa using s1
    have s2 := sqP_snoc s1' a6 a5'
    have s2' : SqP G (((M' ++ [r', p']) ++ [f (q + 4), f (q + 6)]) ++ [f (q + 5), f (q + 7)]) := by
      simpa using s2
    have s3 := sqP_snoc s2' hch a7
    have s4 : SqP G (P ++ [f (q + 4), f (q + 6), f (q + 5), f (q + 7), f (q + 8)]) := by
      rw [hM']; simpa using s3
    have := hO.no_move_perm (t := q + 1) (s := q + 7) (by omega) (by omega)
      (P ++ [f (q + 4), f (q + 6), f (q + 5)]) P (q + 4) 3
      (List.Perm.append_left _ (by perm_tac)) hP.nodup hP.out (by omega) (by omega) (by
        rw [hM] at s4 ⊢
        have e : p :: r :: M ++ [f (q + 4), f (q + 6), f (q + 5)] ++ [f (q + 7), f (q + 7 + 1)]
            = p :: r :: (M ++ [f (q + 4), f (q + 6), f (q + 5), f (q + 7), f (q + 8)]) := by simp
        rw [e]
        exact ⟨a1, (w1 p hp).symm, (w2 p hp).symm, (w2 r hr).symm, s4⟩)
    omega
  · -- `c₂ c₃ c₅ c₄ c₆ | H | c_{h+3} c_{h+4}`
    have s0 := ext (q + (#H + 3)) (q + (#H + 4)) v0 v1 (hO.adj1 _)
    rw [← hM'] at s0
    have := hO.no_move_perm (t := q + 2) (s := q + (#H + 3)) (by omega) (by omega)
      ([f (q + 5), f (q + 4), f (q + 6)] ++ P) P (q + 4) 3
      (List.perm_append_comm.trans (List.Perm.append_left _ (by perm_tac))) hP.nodup hP.out
      (by omega) (by omega) (by
        rw [hM] at s0 ⊢
        have e : [f (q + 5), f (q + 4), f (q + 6)] ++ p :: r :: M ++
            [f (q + (#H + 3)), f (q + (#H + 3) + 1)] = f (q + 5) :: f (q + 4) :: f (q + 6) ::
              p :: r :: (M ++ [f (q + (#H + 3)), f (q + (#H + 4))]) := by simp [add_assoc]
        rw [e]
        exact ⟨a2, hch.symm, a3', a3, a4.symm, a5, a4', (f4 p hp).symm, (f6 p hp).symm,
          (f6 r hr).symm, s0⟩)
    omega

end Posa
