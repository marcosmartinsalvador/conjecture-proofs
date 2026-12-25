import conjectures.posa_square_cycle.Light

/-!
`H` has a triangle of heavy points: contradiction.
-/

namespace Posa

open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {f : ℕ → V}

theorem path5 {p q m q' p' : V} (o : ∀ v ∈ [p, q, m, q', p'], ∀ t, f t ≠ v)
    (a1 : G.Adj p q) (a2 : G.Adj p m) (a3 : G.Adj q m) (a4 : G.Adj q q') (a5 : G.Adj m q')
    (a6 : G.Adj m p') (a7 : G.Adj q' p') (n1 : p ≠ q') (n2 : p ≠ p') (n3 : q ≠ p') :
    ∃ P, Path G f p q q' p' P ∧ 5 ≤ P.length :=
  ⟨[p, q, m, q', p'], ⟨⟨_, rfl⟩, ⟨[p, q, m], rfl⟩,
    by simp [a1.ne, a2.ne, a3.ne, a4.ne, a5.ne, a6.ne, a7.ne, n1, n2, n3], o,
    by simp [a1, a2, a3, a4, a5, a6, a7]⟩, by simp⟩

theorem path6 {p q u v q' p' : V} (o : ∀ w ∈ [p, q, u, v, q', p'], ∀ t, f t ≠ w)
    (a1 : G.Adj p q) (a2 : G.Adj p u) (a3 : G.Adj q u) (a4 : G.Adj q v) (a5 : G.Adj u v)
    (a6 : G.Adj u q') (a7 : G.Adj v q') (a8 : G.Adj v p') (a9 : G.Adj q' p')
    (n1 : p ≠ v) (n2 : p ≠ q') (n3 : p ≠ p') (n4 : q ≠ q') (n5 : q ≠ p') (n6 : u ≠ p') :
    ∃ P, Path G f p q q' p' P ∧ 6 ≤ P.length :=
  ⟨[p, q, u, v, q', p'], ⟨⟨_, rfl⟩, ⟨[p, q, u, v], rfl⟩,
    by simp [a1.ne, a2.ne, a3.ne, a4.ne, a5.ne, a6.ne, a7.ne, a8.ne, a9.ne, n1, n2, n3, n4, n5, n6],
    o, by simp [a1, a2, a3, a4, a5, a6, a7, a8, a9]⟩, by simp⟩

variable [Fintype V] {k c : ℕ} {H : Finset V}

/-- six points with all pairs joined but two disjoint ones -/
theorem Ctx.k22 (h : Ctx G k c f H) (h5 : 5 ≤ #H) {i j u u' a b : V} (hi : i ∈ H) (hj : j ∈ H)
    (hu : u ∈ H) (hu' : u' ∈ H) (ha : a ∈ H) (hb : b ∈ H) (a1 : G.Adj i j) (a2 : G.Adj i u)
    (a3 : G.Adj i u') (a4 : G.Adj j u) (a5 : G.Adj j u') (a6 : G.Adj u u') (b1 : G.Adj a j)
    (b2 : G.Adj a u) (b3 : G.Adj a u') (d1 : G.Adj b i) (d2 : G.Adj b u) (d3 : G.Adj b u')
    (hab : G.Adj a b) (n1 : i ≠ a) (n2 : j ≠ b) :
    5 + mu G H i + mu G H j + mu G H u + mu G H a ≤ #H := by
  have out : ∀ l : List V, (∀ v ∈ l, v ∈ H) → ∀ v ∈ l, ∀ t, f t ≠ v := fun l hl v hv =>
    h.out (hl v hv)
  refine h.edges (L := 5) le_rfl h5 hi hj hu ha ?_
  intro p q p' q' h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact path5 (m := u') (out _ (by simp [*])) a1 a3 a5 b1.symm b3.symm a6.symm b2 n1 a2.ne a4.ne
  · exact path5 (m := u') (out _ (by simp [*])) a1 a3 a5 a4 a6.symm b3.symm b2.symm a2.ne n1 b1.ne'
  · obtain ⟨P, hP, hl⟩ := path6 (f := f) (G := G) (p := p) (q := q) (u := u') (v := b) (q' := q')
      (p' := p') (out _ (by simp [*])) a1.symm a5 a3 d1.symm d3.symm b3.symm hab.symm d2 b2 n2
      b1.ne' a4.ne n1 a2.ne a6.ne'
    exact ⟨P, hP, by omega⟩
  · exact path5 (m := u') (out _ (by simp [*])) a1.symm a5 a3 a2 a6.symm b3.symm b2.symm a4.ne
      b1.ne' n1

/-- classes without edges between them are small -/
theorem Ctx.classes (h : Ctx G k c f H) (Q : Fin 4 → Finset V) (x : Fin 4 → V) (I : Finset (Fin 4))
    (hx : ∀ i, x i ∈ H) (hQ : ∀ i, Q i ⊆ H) (h1 : ∀ i, ∀ v ∈ Q i, v ≠ x i ∧ ¬ G.Adj v (x i))
    (h2 : ∀ i j, i ≠ j → ∀ v ∈ Q i, v ≠ x j ∧ G.Adj v (x j))
    (hno : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v ∈ Q i, ∀ w ∈ Q j, ¬ G.Adj v w) :
    3 * (∑ i ∈ I, #(Q i)) + 10 ≤ 2 * #H ∨ 3 * (∑ i ∈ I, #(Q i)) + 2 ≤ #H := by
  have hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j) := by
    intro i j hij; rw [disjoint_left]; intro v hv hv'
    exact (h1 j v hv').2 (h2 i j hij v hv).2
  have hU : #(I.biUnion Q) = ∑ i ∈ I, #(Q i) :=
    card_biUnion (fun i _ j _ hij => hd i j hij)
  have big : ∀ i ∈ I, ∀ v ∈ Q i, #(I.biUnion Q) + 1 ≤ mu G H v + #(Q i) := by
    intro i hi v hv
    have : insert (x i) (I.biUnion Q \ Q i) ⊆ {w ∈ H | w ≠ v ∧ ¬ G.Adj v w} := by
      intro w hw
      rw [mem_insert] at hw
      rcases hw with rfl | hw
      · exact mem_filter.2 ⟨hx i, (h1 i v hv).1.symm, (h1 i v hv).2⟩
      · rw [mem_sdiff, mem_biUnion] at hw
        obtain ⟨⟨j, hj, hw⟩, hwi⟩ := hw
        have hij : i ≠ j := fun e => hwi (e ▸ hw)
        exact mem_filter.2 ⟨hQ j hw, fun e => hwi (e ▸ hv), hno i hi j hj hij v hv w hw⟩
    have h3 := card_le_card this
    rw [card_insert_of_notMem] at h3
    · have h4 := card_sdiff_add_card_eq_card (subset_biUnion_of_mem Q hi)
      rw [mu]; omega
    · rw [mem_sdiff, mem_biUnion]
      rintro ⟨⟨j, _, hj⟩, hi'⟩
      by_cases hij : j = i
      · exact hi' (hij ▸ hj)
      · exact (h2 j i hij _ hj).1 rfl
  by_cases hex : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ (Q i).Nonempty ∧ (Q j).Nonempty
  · left
    obtain ⟨i, hi, j, hj, hij, ⟨v, hv⟩, ⟨w, hw⟩⟩ := hex
    have b1 := big i hi v hv
    have b2 := big j hj w hw
    have m1 := h.mu_le (hQ i hv)
    have m2 := h.mu_le (hQ j hw)
    have : #(Q i) + #(Q j) ≤ #(I.biUnion Q) := by
      rw [← card_union_of_disjoint (hd i j hij)]
      exact card_le_card (union_subset (subset_biUnion_of_mem Q hi) (subset_biUnion_of_mem Q hj))
    rw [← hU]; omega
  · right
    push Not at hex
    by_cases h0 : ∃ i ∈ I, (Q i).Nonempty
    · obtain ⟨i, hi, hne⟩ := h0
      have : ∑ j ∈ I, #(Q j) = #(Q i) := by
        refine sum_eq_single i (fun j hj hji => ?_) (fun h => absurd hi h)
        rw [card_eq_zero]
        exact hex i hi j hj (Ne.symm hji) hne
      have h3 : #(Q i) ≤ mu G H (x i) := by
        refine card_le_card fun v hv => mem_filter.2 ⟨hQ i hv, (h1 i v hv).1, fun e => ?_⟩
        exact (h1 i v hv).2 e.symm
      have := h.mu_le (hx i)
      omega
    · push Not at h0
      have : ∑ j ∈ I, #(Q j) = 0 := sum_eq_zero fun i hi => by
        rw [card_eq_zero]; exact h0 i hi
      have := h.mu_le (hx 0)
      omega

theorem four_bool : ∀ b : Fin 4 → Bool, (∃ i, b i = false) →
    2 ≤ ∑ i, ((if b i = true then 0 else 1) +
      (if (¬ b i = true ∧ ∀ j, i ≠ j → b j = true) then 1 else 0)) := by decide

theorem four_prop (A : Fin 4 → Prop) (h : ∃ i, ¬ A i) :
    2 ≤ ∑ i, ((if A i then 0 else 1) + (if (¬ A i ∧ ∀ j, i ≠ j → A j) then 1 else 0)) := by
  have := four_bool (fun i => decide (A i)) (by simpa using h)
  simpa only [decide_eq_true_eq] using this

theorem Ctx.heavy (h : Ctx G k c f H) (h6 : 6 ≤ #H)
    (tri : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, G.Adj x y → G.Adj x z → G.Adj y z →
      mu G H x + mu G H y + mu G H z + 4 ≤ #H)
    {a₁ a₂ a₃ : V} (h1 : a₁ ∈ H) (h2 : a₂ ∈ H) (h3 : a₃ ∈ H) (w1 : #H ≤ 3 * mu G H a₁ + 5)
    (w2 : #H ≤ 3 * mu G H a₂ + 5) (w3 : #H ≤ 3 * mu G H a₃ + 5) (a12 : G.Adj a₁ a₂)
    (a13 : G.Adj a₁ a₃) (a23 : G.Adj a₂ a₃) : False := by
  have hT := tri a₁ h1 a₂ h2 a₃ h3 a12 a13 a23
  have out : ∀ l : List V, (∀ v ∈ l, v ∈ H) → ∀ v ∈ l, ∀ t, f t ≠ v := fun l hl v hv =>
    h.out (hl v hv)
  -- few points missed by three given points
  have cover : ∀ (R : Finset V) (x y z : V), R ⊆ H → x ∉ R → y ∉ R → z ∉ R →
      (∀ v ∈ R, ¬ G.Adj x v ∨ ¬ G.Adj y v ∨ ¬ G.Adj z v) →
      #R ≤ mu G H x + mu G H y + mu G H z := by
    intro R x y z hR nx ny nz hv
    have : R ⊆ ({v ∈ H | v ≠ x ∧ ¬ G.Adj x v} ∪ {v ∈ H | v ≠ y ∧ ¬ G.Adj y v}) ∪
        {v ∈ H | v ≠ z ∧ ¬ G.Adj z v} := by
      intro v hvR
      have e1 : v ≠ x := fun e => nx (e ▸ hvR)
      have e2 : v ≠ y := fun e => ny (e ▸ hvR)
      have e3 : v ≠ z := fun e => nz (e ▸ hvR)
      have := hv v hvR
      have := hR hvR
      simp only [mem_union, mem_filter]; tauto
    refine (card_le_card this).trans ?_
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have hsub : ∀ s : Finset V, #H ≤ #(H \ s) + #s := fun s => by
    have := le_card_sdiff s H; omega
  obtain ⟨p, hp, p1, p2, p3⟩ : ∃ p ∈ H, G.Adj a₁ p ∧ G.Adj a₂ p ∧ G.Adj a₃ p := by
    by_contra hcon
    push Not at hcon
    have := cover (H \ {a₁, a₂, a₃}) a₁ a₂ a₃ sdiff_subset (by simp) (by simp) (by simp)
      (fun v hv => by have := hcon v (mem_sdiff.1 hv).1; tauto)
    have := hsub {a₁, a₂, a₃}
    have := card_le_three (a := a₁) (b := a₂) (c := a₃)
    omega
  by_cases hZ : ∃ p ∈ H, ∃ p' ∈ H, G.Adj a₁ p ∧ G.Adj a₂ p ∧ G.Adj a₃ p ∧ G.Adj a₁ p' ∧
      G.Adj a₂ p' ∧ G.Adj a₃ p' ∧ G.Adj p p'
  · clear p hp p1 p2 p3
    obtain ⟨p, hp, p', hp', p1, p2, p3, q1, q2, q3, pq⟩ := hZ
    -- links with five points
    have five : ∀ p ∈ H, ∀ p' ∈ H, G.Adj a₁ p → G.Adj a₂ p → G.Adj a₃ p → G.Adj a₁ p' →
        G.Adj a₂ p' → G.Adj a₃ p' → G.Adj p p' →
        5 + mu G H a₁ + mu G H a₂ + mu G H a₃ + mu G H p ≤ #H := by
      intro p hp p' hp' p1 p2 p3 q1 q2 q3 pq
      refine h.edges (L := 5) le_rfl (by omega) h1 h2 h3 hp ?_
      intro s t s' t' e1 e2
      rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact path5 (m := p') (out _ (by simp [*])) a12 q1 q2 p2 pq.symm q3.symm p3.symm p1.ne
          a13.ne a23.ne
      · exact path5 (m := p') (out _ (by simp [*])) a12 q1 q2 a23 q3.symm pq.symm p3 a13.ne
          p1.ne p2.ne
      · exact path5 (m := p') (out _ (by simp [*])) a12.symm q2 q1 p1 pq.symm q3.symm p3.symm p2.ne
          a23.ne a13.ne
      · exact path5 (m := p') (out _ (by simp [*])) a12.symm q2 q1 a13 q3.symm pq.symm p3 a23.ne
          p2.ne p1.ne
    have f1 := five p hp p' hp' p1 p2 p3 q1 q2 q3 pq
    have f2 := five p' hp' p hp q1 q2 q3 p1 p2 p3 pq.symm
    have u1 : mu G H p = 0 := by omega
    have u2 : mu G H p' = 0 := by omega
    have univ : ∀ p, mu G H p = 0 → ∀ v ∈ H, v ≠ p → G.Adj p v := by
      intro p hp0 v hv hne
      by_contra hcon
      have := mu_pos (G := G) hv hne hcon
      omega
    -- a point that sees `x`, `a₃`
    have get : ∀ x y : V, x ∈ H → mu G H x + mu G H a₃ + 6 ≤ #H →
        ∃ v ∈ H, G.Adj x v ∧ G.Adj a₃ v ∧ v ≠ y ∧ v ≠ p ∧ v ≠ p' := by
      intro x y hx hm
      by_contra hcon
      push Not at hcon
      have h7 := cover (H \ {x, a₃, y, p, p'}) x a₃ p sdiff_subset (by simp) (by simp) (by simp)
        (fun v hv => by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv
          have := hcon v hv.1
          tauto)
      have := hsub {x, a₃, y, p, p'}
      have := card_le_five (a := x) (b := a₃) (c := y) (d := p) (e := p')
      omega
    obtain ⟨v₁, hv₁, b1, b2, b3, b4, b5⟩ := get a₁ a₂ h1 (by omega)
    obtain ⟨v₂, hv₂, d1, d2, d3, d4, d5⟩ := get a₂ a₁ h2 (by omega)
    have r1 := univ p u1 v₁ hv₁ b4
    have r2 := univ p u1 v₂ hv₂ d4
    have s1 := univ p' u2 v₁ hv₁ b5
    have s2 := univ p' u2 v₂ hv₂ d5
    have := h.edges (L := 6) (by omega) h6 h1 h2 h3 hp (by
      intro s t s' t' e1 e2
      rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact path6 (u := p') (v := v₂) (out _ (by simp [*])) a12 q1 q2 d1 s2 pq.symm r2.symm
          d2.symm p3.symm d3.symm p1.ne a13.ne p2.ne a23.ne q3.ne'
      · exact path6 (u := p') (v := v₂) (out _ (by simp [*])) a12 q1 q2 d1 s2 q3.symm d2.symm
          r2.symm p3 d3.symm a13.ne p1.ne a23.ne p2.ne pq.ne'
      · exact path6 (u := p') (v := v₁) (out _ (by simp [*])) a12.symm q2 q1 b1 s1 pq.symm r1.symm
          b2.symm p3.symm b3.symm p2.ne a23.ne p1.ne a13.ne q3.ne'
      · exact path6 (u := p') (v := v₁) (out _ (by simp [*])) a12.symm q2 q1 b1 s1 q3.symm b2.symm
          r1.symm p3 b3.symm a23.ne p2.ne a13.ne p1.ne pq.ne')
    omega
  · -- common neighbours of the triangle are not joined
    push Not at hZ
    set x : Fin 4 → V := ![a₁, a₂, a₃, p] with hx
    have x0 : x 0 = a₁ := rfl
    have x1 : x 1 = a₂ := rfl
    have x2 : x 2 = a₃ := rfl
    have x3 : x 3 = p := rfl
    have hxH : ∀ i, x i ∈ H := by intro i; fin_cases i <;> assumption
    have hxx : ∀ i j, i ≠ j → G.Adj (x i) (x j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact a12 | exact a13 | exact a23 | exact p1 | exact p2 | exact p3
        | exact a12.symm | exact a13.symm | exact a23.symm | exact p1.symm | exact p2.symm
        | exact p3.symm
    set Q : Fin 4 → Finset V := fun i =>
      {v ∈ H | (∀ j, v ≠ x j) ∧ ¬ G.Adj v (x i) ∧ ∀ j, i ≠ j → G.Adj v (x j)} with hQ
    have hQ1 : ∀ i, ∀ v ∈ Q i, v ∈ H ∧ (∀ j, v ≠ x j) ∧ ¬ G.Adj v (x i) ∧
        ∀ j, i ≠ j → G.Adj v (x j) := fun i v hv => mem_filter.1 hv
    have hmu : ∀ i, 1 ≤ mu G H (x i) ∨ Q i = ∅ := by
      intro i
      by_cases h0 : (Q i).Nonempty
      · obtain ⟨v, hv⟩ := h0
        have := hQ1 i v hv
        exact Or.inl (mu_pos this.1 (this.2.1 i) (fun e => this.2.2.1 e.symm))
      · exact Or.inr (not_nonempty_iff_eq_empty.1 h0)
    -- the count
    have hR4 : #({a₁, a₂, a₃, p} : Finset V) ≤ 4 := card_le_four
    set R := H \ {a₁, a₂, a₃, p} with hR
    have hRc : #H ≤ #R + 4 := (hsub {a₁, a₂, a₃, p}).trans (Nat.add_le_add_left hR4 _)
    have hRx : ∀ v ∈ R, v ∈ H ∧ ∀ j, v ≠ x j := by
      intro v hv
      simp only [hR, mem_sdiff, mem_insert, mem_singleton, not_or] at hv
      refine ⟨hv.1, fun j => ?_⟩
      fin_cases j
      · exact hv.2.1
      · exact hv.2.2.1
      · exact hv.2.2.2.1
      · exact hv.2.2.2.2
    have cnt : 2 * #R ≤ ∑ i, mu G H (x i) + ∑ i, #(Q i) := by
      have e1 : ∀ i, ∑ v ∈ R, (if G.Adj v (x i) then 0 else 1) ≤ mu G H (x i) := by
        intro i
        have : ∑ v ∈ R, (if G.Adj v (x i) then 0 else 1) = #{v ∈ R | ¬ G.Adj v (x i)} := by
          rw [card_filter]; refine sum_congr rfl fun v _ => ?_
          by_cases e : G.Adj v (x i) <;> simp [e]
        rw [this]
        refine card_le_card fun v hv => ?_
        rw [mem_filter] at hv
        exact mem_filter.2 ⟨(hRx v hv.1).1, (hRx v hv.1).2 i, fun e => hv.2 e.symm⟩
      have e2 : ∀ i, ∑ v ∈ R, (if v ∈ Q i then 1 else 0) ≤ #(Q i) := by
        intro i
        rw [← card_filter]
        exact card_le_card fun v hv => (mem_filter.1 hv).2
      have e3 : ∀ v ∈ R, 2 ≤ ∑ i, ((if G.Adj v (x i) then 0 else 1) + (if v ∈ Q i then 1 else 0)) := by
        intro v hv
        have hv' := hRx v hv
        have hmem : ∀ i, v ∈ Q i ↔ ¬ G.Adj v (x i) ∧ ∀ j, i ≠ j → G.Adj v (x j) := by
          intro i; simp only [hQ, mem_filter]; tauto
        have h0 : ∃ i, ¬ G.Adj v (x i) := by
          by_contra hcon; push Not at hcon
          exact hZ v hv'.1 p hp (hcon 0).symm (hcon 1).symm (hcon 2).symm p1 p2 p3 (hcon 3)
        have h1 := four_prop (fun i => G.Adj v (x i)) h0
        simp only [← hmem] at h1
        exact h1
      calc 2 * #R = ∑ v ∈ R, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ R, ∑ i, ((if G.Adj v (x i) then 0 else 1) + (if v ∈ Q i then 1 else 0)) :=
            sum_le_sum e3
        _ = ∑ i, (∑ v ∈ R, (if G.Adj v (x i) then 0 else 1) + ∑ v ∈ R, (if v ∈ Q i then 1 else 0)) := by
            rw [sum_comm]; exact sum_congr rfl fun i _ => sum_add_distrib
        _ ≤ ∑ i, (mu G H (x i) + #(Q i)) := sum_le_sum fun i _ => add_le_add (e1 i) (e2 i)
        _ = _ := sum_add_distrib
    have hsum4 : ∀ g : Fin 4 → ℕ, ∀ i j u u' : Fin 4, i ≠ j → i ≠ u → i ≠ u' → j ≠ u → j ≠ u' →
        u ≠ u' → g i + g j + g u + g u' = ∑ i, g i := by
      intro g i j u u' n1 n2 n3 n4 n5 n6
      have : (Finset.univ : Finset (Fin 4)) = {i, j, u, u'} := by
        clear g; revert i j u u'; decide
      rw [this, sum_insert (by simp [n1, n2, n3]), sum_insert (by simp [n4, n5]),
        sum_insert (by simp [n6]), sum_singleton]; ring
    -- the six points
    have six : ∀ i j u u' : Fin 4, i ≠ j → i ≠ u → i ≠ u' → j ≠ u → j ≠ u' → u ≠ u' →
        ∀ v ∈ Q i, ∀ w ∈ Q j, G.Adj v w →
        5 + mu G H (x i) + mu G H (x j) + mu G H (x u) + mu G H v ≤ #H := by
      intro i j u u' n1 n2 n3 n4 n5 n6 v hv w hw hvw
      obtain ⟨v1, v2, v3, v4⟩ := hQ1 i v hv
      obtain ⟨w1, w2, w3, w4⟩ := hQ1 j w hw
      exact h.k22 (by omega) (hxH i) (hxH j) (hxH u) (hxH u') v1 w1 (hxx _ _ n1) (hxx _ _ n2)
        (hxx _ _ n3) (hxx _ _ n4) (hxx _ _ n5) (hxx _ _ n6) (v4 j n1) (v4 u n2) (v4 u' n3)
        (w4 i n1.symm) (w4 u n4) (w4 u' n5) hvw (v2 i).symm (w2 j).symm
    have t1 := tri a₁ h1 a₂ h2 p hp a12 p1 p2
    have t2 := tri a₁ h1 a₃ h3 p hp a13 p1 p3
    have t3 := tri a₂ h2 a₃ h3 p hp a23 p2 p3
    have hmX : ∑ i, mu G H (x i) = mu G H a₁ + mu G H a₂ + mu G H a₃ + mu G H p := by
      rw [Fin.sum_univ_four]; rfl
    have cl := fun I hI => h.classes Q x I hxH (fun i v hv => (hQ1 i v hv).1)
      (fun i v hv => ⟨(hQ1 i v hv).2.1 i, (hQ1 i v hv).2.2.1⟩)
      (fun i j hij v hv => ⟨(hQ1 i v hv).2.1 j, (hQ1 i v hv).2.2.2 j hij⟩) hI
    have hsmall : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)), i ≠ j →
        ∀ v ∈ Q i, ∀ w ∈ Q j, ¬ G.Adj v w := by
      intro i hi j hj hij v hv w hw hvw
      obtain ⟨u, u1, u2, u3⟩ : ∃ u : Fin 4, i ≠ u ∧ j ≠ u ∧ u ≠ 3 :=
        (by decide : ∀ i j : Fin 4, ∃ u : Fin 4, i ≠ u ∧ j ≠ u ∧ u ≠ 3) i j
      have i3 : i ≠ 3 := by rintro rfl; simp at hi
      have j3 : j ≠ 3 := by rintro rfl; simp at hj
      have h7 := six i j u 3 hij u1 i3 u2 j3 u3 v hv w hw hvw
      have h8 := hsum4 (fun i => mu G H (x i)) i j u 3 hij u1 i3 u2 j3 u3
      have h9 : 1 ≤ mu G H v := mu_pos (hxH i) ((hQ1 i v hv).2.1 i).symm (hQ1 i v hv).2.2.1
      simp only [hmX, x3] at h8
      omega
    have c3 := cl {0, 1, 2} hsmall
    have h012 : ∀ i : Fin 4, i ≠ 3 → i ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
    have hs3 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), #(Q i) + #(Q 3) = ∑ i, #(Q i) := by
      rw [Fin.sum_univ_four, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
    by_cases hall : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)), i ≠ j →
        ∀ v ∈ Q i, ∀ w ∈ Q j, ¬ G.Adj v w
    · have := cl Finset.univ hall
      omega
    · push Not at hall
      -- an edge between class 3 and another one
      obtain ⟨j, j3, v, hv, w, hw, hvw⟩ : ∃ j : Fin 4, j ≠ 3 ∧ ∃ v ∈ Q 3, ∃ w ∈ Q j, G.Adj v w := by
        obtain ⟨i, _, j, _, hij, v, hv, w, hw, hvw⟩ := hall
        by_cases i3 : i = 3
        · subst i3; exact ⟨j, hij.symm, v, hv, w, hw, hvw⟩
        by_cases j3 : j = 3
        · subst j3; exact ⟨i, i3, w, hw, v, hv, hvw.symm⟩
        · exact absurd hvw (hsmall i (h012 i i3) j (h012 j j3)
            hij v hv w hw)
      obtain ⟨u, u', n1, n2, n3, n4, n5⟩ : ∃ u u' : Fin 4, 3 ≠ u ∧ 3 ≠ u' ∧ j ≠ u ∧ j ≠ u' ∧ u ≠ u' :=
        (by decide : ∀ j : Fin 4, ∃ u u' : Fin 4, 3 ≠ u ∧ 3 ≠ u' ∧ j ≠ u ∧ j ≠ u' ∧ u ≠ u') j
      have h7 := six 3 j u u' j3.symm n1 n2 n3 n4 n5 v hv w hw hvw
      have h8 := hsum4 (fun i => mu G H (x i)) 3 j u u' j3.symm n1 n2 n3 n4 n5
      have h10 := h.mu_le (hxH u')
      have h9 : #(Q 3) ≤ mu G H v := by
        have hsubs : insert p ((Q 3).erase v) ⊆ {w ∈ H | w ≠ v ∧ ¬ G.Adj v w} := by
          intro z hz
          rw [mem_insert, mem_erase] at hz
          obtain ⟨v1, v2, v3, v4⟩ := hQ1 3 v hv
          rcases hz with rfl | ⟨hzv, hz⟩
          · exact mem_filter.2 ⟨hp, (v2 3).symm, v3⟩
          · obtain ⟨z1, z2, z3, z4⟩ := hQ1 3 z hz
            refine mem_filter.2 ⟨z1, hzv, ?_⟩
            exact hZ v v1 z z1 (v4 0 (by decide)).symm (v4 1 (by decide)).symm
              (v4 2 (by decide)).symm (z4 0 (by decide)).symm (z4 1 (by decide)).symm
              (z4 2 (by decide)).symm
        have := card_le_card hsubs
        rw [card_insert_of_notMem, card_erase_of_mem hv] at this
        · have h0 : 0 < #(Q 3) := card_pos.2 ⟨v, hv⟩
          rw [mu]; omega
        · rw [mem_erase]; rintro ⟨_, hz⟩
          exact (hQ1 3 p hz).2.1 3 rfl
      omega

end Posa
