import conjectures.queue_paper.Lemma14
import conjectures.queue_paper.Theorem16

/-! The equivalence of Katheder, Kaufmann, Pupyrev and Ueckerdt behind Corollary 1.2: bounding
queue-number by the mixed number, by the stack-number, or on the graphs with a mixed 1-stack
1-queue layout, is the same.

Two subdivisions are used. In the first one, every edge in a queue gets one new vertex and all
queues become stacks. In the second one, the edges are moved, one block at a time and all in one
queue, to a block where the edges of one stack or of one queue can be drawn in one stack. -/

namespace QueuePaper

open SimpleGraph Three

variable {V : Type} {G : SimpleGraph V}

/-- A mixed layout, with the vertices numbered from `0` to `n - 1`. -/
theorem mixed_numbered [Finite V] {s q : ℕ} (H : HasMixedLayout G s q) :
    ∃ (n : ℕ) (rk : V → ℕ) (col : V → V → Fin s ⊕ Fin q), Function.Injective rk ∧
      (∀ v, rk v < n) ∧ (∀ v w, col v w = col w v) ∧
      (∀ v w v' w' i, G.Adj v w → G.Adj v' w' → col v w = .inl i → col v' w' = .inl i →
        ¬ (rk v < rk v' ∧ rk v' < rk w ∧ rk w < rk w')) ∧
      (∀ v w v' w' j, G.Adj v w → G.Adj v' w' → col v w = .inr j → col v' w' = .inr j →
        ¬ (rk v < rk v' ∧ rk v' < rk w' ∧ rk w' < rk w)) := by
  classical
  obtain ⟨o, col, hs, hq⟩ := H
  have : Fintype V := Fintype.ofFinite _
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  have le : ∀ v w, (e v : ℕ) < e w → v < w := fun v w h => e.lt_iff_lt.mp h
  refine ⟨Fintype.card V, fun v => (e v : ℕ), fun v w => col s(v, w), ?_, fun v => (e v).2,
    fun v w => congrArg col Sym2.eq_swap, ?_, ?_⟩
  · exact fun v w h => e.injective (Fin.ext h)
  · rintro v w v' w' i a a' c c' ⟨h1, h2, h3⟩
    exact hs i v w v' w' ⟨a, c⟩ ⟨a', c'⟩ ⟨le _ _ h1, le _ _ h2, le _ _ h3⟩
  · rintro v w v' w' i a a' c c' ⟨h1, h2, h3⟩
    exact hq i v w v' w' ⟨a, c⟩ ⟨a', c'⟩ ⟨le _ _ h1, le _ _ h2, le _ _ h3⟩

theorem tie_range {n x y : ℤ} (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n) (ne : x ≠ y) :
    0 < tie n x y ∧ tie n x y < n := by
  unfold tie; split_ifs <;> omega

theorem tie_inj {n x y y' : ℤ} (hy : 0 ≤ y ∧ y < n) (hy' : 0 ≤ y' ∧ y' < n) (h : tie n x y = tie n x y') :
    y = y' := by
  unfold tie at h; split_ifs at h <;> omega

/-! ### All queues become stacks -/

/-- A graph with a mixed layout of `s` stacks and `q` queues has a subdivision with at most one
subdivision vertex on each edge and an `(s + 2q)`-stack layout. -/
theorem queues_to_stacks [Finite V] {s q : ℕ} (hsq : 1 ≤ s + q) (H : HasMixedLayout G s q) :
    ∃ (V' : Type) (_ : Finite V') (G' : SimpleGraph V') (S : Subdivision G G'),
      (∀ {v w : V} (h : G.Adj v w), S.count h ≤ 1) ∧ HasStackLayout G' (s + 2 * q) := by
  classical
  obtain ⟨n, rk, col, inj, hn, csymm, nc, nq⟩ := mixed_numbered H
  -- the number of the queue plus one, and `0` for the stacks
  let qb (v w : V) : ℕ := (col v w).elim (fun _ => 0) (fun j => j.1 + 1)
  let h (v w : V) : ℕ := if qb v w ≠ 0 ∧ rk w < rk v then 1 else 0
  let pos : SubV G h → Key
    | .inl v => mk 0 0 (rk v) 0
    | .inr x => mk (qb x.1.1 x.1.2.1) 0 (-(rk x.1.1 : ℤ)) (-(rk x.1.2.1 : ℤ))
  have one : ∀ {v w}, h v w ≤ 1 := by intro v w; simp only [h]; split_ifs <;> omega
  have pinj : Function.Injective pos := by
    rintro (v | ⟨⟨v, w, i⟩, a, h1, h2⟩) (v' | ⟨⟨v', w', i'⟩, a', h1', h2'⟩) e
    · have := (mk_inj e).2.2.1
      exact congrArg _ (inj (by exact_mod_cast this))
    · have := (mk_inj e).1
      simp only [h] at this h1' h2'
      split_ifs at h2' <;> omega
    · have := (mk_inj e).1
      simp only [h] at this h1 h2
      split_ifs at h2 <;> omega
    · obtain ⟨_, _, e3, e4⟩ := mk_inj e
      simp only at e3 e4 h1 h2 h1' h2'
      obtain rfl : v = v' := inj (by omega)
      obtain rfl : w = w' := inj (by omega)
      have := one (v := v) (w := w)
      obtain rfl : i = i' := by omega
      rfl
  have p0 : ∀ {v w} (a : G.Adj v w), pos (hp h a 0) = mk 0 0 (rk v) 0 := by
    intro v w a; rw [hp_zero]
  have p1 : ∀ {v w} (a : G.Adj v w), h v w = 1 →
      pos (hp h a 1) = mk (qb v w) 0 (-(rk v : ℤ)) (-(rk w : ℤ)) := by
    intro v w a h1; rw [hp_pos h a le_rfl h1.ge]
  have qsymm : ∀ v w, qb v w = qb w v := by intro v w; simp only [qb, csymm v w]
  let ι := Fin s ⊕ (Fin q × Bool)
  have : Nonempty ι := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact ⟨.inr (⟨0, by omega⟩, true)⟩
    · exact ⟨.inl ⟨0, hs⟩⟩
  let C : ι → SubV G h → SubV G h → Prop
    | .inl i, x, y => ∃ (v w : V) (a : G.Adj v w), col v w = .inl i ∧ x = hp h a 0 ∧
        y = hp h a.symm 0
    | .inr (j, true), x, y => ∃ (v w : V) (a : G.Adj v w), col v w = .inr j ∧ rk v < rk w ∧
        ((x = hp h a 0 ∧ y = hp h a.symm 1) ∨ (x = hp h a.symm 1 ∧ y = hp h a 0))
    | .inr (j, false), x, y => ∃ (v w : V) (a : G.Adj v w), col v w = .inr j ∧ rk w < rk v ∧
        ((x = hp h a 0 ∧ y = hp h a 1) ∨ (x = hp h a 1 ∧ y = hp h a 0))
  have Csymm : ∀ i x y, C i x y → C i y x := by
    rintro (i | ⟨j, _ | _⟩) x y ⟨v, w, a, hc, H⟩
    · exact ⟨w, v, a.symm, by rw [csymm]; exact hc, H.2, H.1⟩
    · exact ⟨v, w, a, hc, H.1, H.2.symm.imp And.symm And.symm⟩
    · exact ⟨v, w, a, hc, H.1, H.2.symm.imp And.symm And.symm⟩
  have qbr : ∀ {v w j}, col v w = .inr j → qb v w = j.1 + 1 := by
    intro v w j hc; simp only [qb, hc, Sum.elim_inr]
  have h1 : ∀ {v w j}, col v w = .inr j → rk w < rk v → h v w = 1 := by
    intro v w j hc hr
    simp only [h, qbr hc]
    exact ite_eq_left ⟨by omega, hr⟩
  have h0 : ∀ {v w}, rk v < rk w → h v w = 0 := by
    intro v w hr
    simp only [h]
    exact ite_eq_right (by omega)
  have h0' : ∀ {v w i}, col v w = .inl i → h v w = 0 := by
    intro v w i hc
    simp only [h, qb, hc, Sum.elim_inl]
    exact ite_eq_right (by omega)
  have cover : ∀ x y, (halfSub G h).Adj x y → ∃ k, C k x y := by
    intro x y H
    obtain ⟨v, w, a, H⟩ := halfSub_cases h H
    rcases hc : col v w with i | j
    · rcases H with ⟨i', hi, _⟩ | ⟨rfl, rfl⟩
      · rw [h0' hc] at hi; omega
      · refine ⟨.inl i, v, w, a, hc, ?_, ?_⟩
        · rw [h0' hc]
        · rw [h0' (by rw [csymm]; exact hc)]
    · have hc' : col w v = .inr j := by rw [csymm]; exact hc
      rcases lt_or_gt_of_ne (inj.ne a.ne) with lt | lt
      · rcases H with ⟨i', hi, _⟩ | ⟨rfl, rfl⟩
        · rw [h0 lt] at hi; omega
        · refine ⟨.inr (j, true), v, w, a, hc, lt, .inl ⟨?_, ?_⟩⟩
          · rw [h0 lt]
          · rw [h1 hc' lt]
      · rcases H with ⟨i', hi, H⟩ | ⟨rfl, rfl⟩
        · rw [h1 hc lt] at hi
          obtain rfl : i' = 0 := by omega
          exact ⟨.inr (j, false), v, w, a, hc, lt, H⟩
        · refine ⟨.inr (j, true), w, v, a.symm, hc', lt, .inr ⟨?_, ?_⟩⟩
          · rw [h1 hc lt]
          · rw [h0 lt]
  refine ⟨SubV G h, inferInstance, halfSub G h, halfSubdivision G h, fun {v w} a => ?_, ?_⟩
  · rw [halfSubdivision_count]
    simp only [h]
    split_ifs <;> omega
  have := HasStackLayout.of_rel (G := halfSub G h) pos pinj C Csymm cover ?_
  · simpa [ι, mul_comm] using this
  rintro (i | ⟨j, _ | _⟩) x y x' y' ⟨v, w, a, hc, H⟩ ⟨v', w', a', hc', H'⟩ ⟨l1, l2, l3⟩
  · obtain ⟨rfl, rfl⟩ := H
    obtain ⟨rfl, rfl⟩ := H'
    have := nc v w v' w' i a a' hc hc'
    rw [p0, p0, mk_lt] at l1 l2 l3
    omega
  · obtain ⟨lt, H⟩ := H
    obtain ⟨lt', H'⟩ := H'
    have e := p1 a (h1 hc lt)
    have e' := p1 a' (h1 hc' lt')
    rw [qbr hc] at e
    rw [qbr hc'] at e'
    rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases H' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [p0, e, e', mk_lt] at l1 l2 l3 <;> omega
  · obtain ⟨lt, H⟩ := H
    obtain ⟨lt', H'⟩ := H'
    have hcs : col w v = .inr j := by rw [csymm]; exact hc
    have hcs' : col w' v' = .inr j := by rw [csymm]; exact hc'
    have e := p1 a.symm (h1 hcs lt)
    have e' := p1 a'.symm (h1 hcs' lt')
    rw [qbr hcs] at e
    rw [qbr hcs'] at e'
    have := nq v w v' w' j a a' hc hc'
    rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases H' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [p0, e, e', mk_lt] at l1 l2 l3 <;> omega

/-! ### One stack and one queue -/

/-- A graph with a mixed layout of `s` stacks and `q` queues has a subdivision with at most
`2 (s + 2q)` subdivision vertices on each edge and a mixed 1-stack 1-queue layout. -/
theorem to_one_one [Finite V] {s q : ℕ} (H : HasMixedLayout G s q) :
    ∃ (V' : Type) (_ : Finite V') (G' : SimpleGraph V') (S : Subdivision G G'),
      (∀ {v w : V} (h : G.Adj v w), S.count h ≤ 2 * (s + 2 * q)) ∧ HasMixedLayout G' 1 1 := by
  classical
  obtain ⟨n, rk, col, inj, hn, csymm, nc, nq⟩ := mixed_numbered H
  -- for a stack: its number, which is the block where its edges are drawn
  let st (v w : V) : ℕ := (col v w).elim (fun i => i.1) (fun _ => 0)
  -- for a queue: the block where its edges are drawn; `0` for the stacks
  let qb (v w : V) : ℕ := (col v w).elim (fun _ => 0) (fun j => s + 2 * j.1 + 1)
  let h (v w : V) : ℕ :=
    if qb v w = 0 then st v w else if rk v < rk w then qb v w else qb v w + 1
  let r (v w : V) : ℤ := if qb v w = 0 then tie n (rk v) (rk w) else n + rk w
  -- the points in the reversed part of a block
  let rev (v w : V) (i : ℕ) : Prop := qb v w ≠ 0 ∧ rk w < rk v ∧ qb v w ≤ i
  let pos : SubV G h → Key
    | .inl v => mk 0 0 (rk v) 0
    | .inr x => if rev x.1.1 x.1.2.1 x.1.2.2
        then mk (x.1.2.2 - 1) 1 (-(rk x.1.1 : ℤ)) (-(r x.1.1 x.1.2.1))
        else mk x.1.2.2 0 (rk x.1.1) (r x.1.1 x.1.2.1)
  have qsymm : ∀ v w, qb v w = qb w v := by intro v w; simp only [qb, csymm v w]
  have ssymm : ∀ v w, st v w = st w v := by intro v w; simp only [st, csymm v w]
  have hne : ∀ {v w}, G.Adj v w → rk v ≠ rk w := fun a => inj.ne a.ne
  have rpos : ∀ {v w}, G.Adj v w → 0 < r v w := by
    intro v w a
    have := tie_range (n := n) (x := rk v) (y := rk w) (by have := hn v; omega)
      (by have := hn w; omega) (by have := hne a; omega)
    have := hn v
    simp only [r]; split_ifs <;> omega
  have rinj : ∀ {v w w'}, G.Adj v w → G.Adj v w' → r v w = r v w' → w = w' := by
    intro v w w' a a' e
    have b1 := hn v
    have b2 := hn w
    have b3 := hn w'
    have n1 := hne a
    have n2 := hne a'
    have t1 := tie_range (n := n) (x := rk v) (y := rk w) (by omega) (by omega) (by omega)
    have t2 := tie_range (n := n) (x := rk v) (y := rk w') (by omega) (by omega) (by omega)
    have t3 := tie_inj (n := n) (x := rk v) (y := rk w) (y' := rk w') (by omega) (by omega)
    refine inj ?_
    simp only [r] at e
    split_ifs at e
    · have := t3 e; omega
    · omega
    · omega
    · omega
  have pinj : Function.Injective pos := by
    rintro (v | ⟨⟨v, w, i⟩, a, h1, h2⟩) (v' | ⟨⟨v', w', i'⟩, a', h1', h2'⟩) e
    · have := (mk_inj e).2.2.1
      exact congrArg _ (inj (by exact_mod_cast this))
    · have rp := rpos a'
      simp only [pos] at e
      split_ifs at e <;> have e := mk_inj e <;> simp only at e rp <;> omega
    · have rp := rpos a
      simp only [pos] at e
      split_ifs at e <;> have e := mk_inj e <;> simp only at e rp <;> omega
    · simp only at h1 h1' a a'
      have fin : i = i' → rk v = rk v' → r v w = r v' w' →
          (Sum.inr ⟨(v, w, i), a, h1, h2⟩ : SubV G h) = .inr ⟨(v', w', i'), a', h1', h2'⟩ := by
        intro e1 e2 e3
        subst e1
        obtain rfl := inj e2
        obtain rfl := rinj a a' e3
        rfl
      simp only [pos] at e
      split_ifs at e <;> have e := mk_inj e
      · exact fin (by omega) (by omega) (by omega)
      · omega
      · omega
      · exact fin (by omega) (by omega) (by omega)
  -- the position of the `i`-th point on a half-edge
  have ph : ∀ {v w : V} (a : G.Adj v w) (i : ℕ), i ≤ h v w → pos (hp h a i) =
      if rev v w i then mk (i - 1) 1 (-(rk v : ℤ)) (-(r v w))
      else mk i 0 (rk v) (if i = 0 then 0 else r v w) := by
    intro v w a i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [hp_zero, ite_eq_right (by simp only [rev]; omega)]
      simp only [pos, ite_true]
    · rw [hp_pos h a h0 hi, ite_eq_right (show ¬ i = 0 by omega)]
  -- stack edges: the edges drawn inside a block, and the edges that reverse the later ends
  let CS (x y : SubV G h) : Prop := ∃ (v w : V) (a : G.Adj v w),
    (x = hp h a (h v w) ∧ y = hp h a.symm (h w v)) ∨
    (qb v w ≠ 0 ∧ rk w < rk v ∧
      ((x = hp h a (qb v w - 1) ∧ y = hp h a (qb v w)) ∨
        (x = hp h a (qb v w) ∧ y = hp h a (qb v w - 1))))
  -- queue edges: the edges from one block to the next one
  let CQ (x y : SubV G h) : Prop := ∃ (v w : V) (a : G.Adj v w) (i : ℕ), i < h v w ∧
    ¬ (qb v w ≠ 0 ∧ rk w < rk v ∧ i + 1 = qb v w) ∧
    ((x = hp h a i ∧ y = hp h a (i + 1)) ∨ (x = hp h a (i + 1) ∧ y = hp h a i))
  have CSs : ∀ {x y}, CS x y → CS y x := by
    rintro x y ⟨v, w, a, H | ⟨h1, h2, H⟩⟩
    · exact ⟨w, v, a.symm, .inl ⟨H.2, H.1⟩⟩
    · exact ⟨v, w, a, .inr ⟨h1, h2, H.symm.imp And.symm And.symm⟩⟩
  have CQs : ∀ {x y}, CQ x y → CQ y x := by
    rintro x y ⟨v, w, a, i, h1, h2, H⟩
    exact ⟨v, w, a, i, h1, h2, H.symm.imp And.symm And.symm⟩
  have stlt : ∀ {v w}, qb v w = 0 → st v w < s := by
    intro v w hq
    rcases hc : col v w with i | j
    · simp only [st, hc, Sum.elim_inl]; exact i.2
    · simp only [qb, hc, Sum.elim_inr] at hq; omega
  have qbd : ∀ {v w}, qb v w ≠ 0 → ∃ j : Fin q, col v w = .inr j ∧ qb v w = s + 2 * j.1 + 1 := by
    intro v w hq
    rcases hc : col v w with i | j
    · simp only [qb, hc, Sum.elim_inl] at hq; omega
    · exact ⟨j, rfl, by simp only [qb, hc, Sum.elim_inr]⟩
  -- the positions of the ends of a stack edge, earlier end first
  have shape : ∀ {x y}, CS x y → pos x < pos y → ∃ (v w : V), G.Adj v w ∧
      ((qb v w = 0 ∧ pos x = mk (st v w) 0 (rk v) (if st v w = 0 then 0 else tie n (rk v) (rk w)) ∧
        pos y = mk (st v w) 0 (rk w) (if st v w = 0 then 0 else tie n (rk w) (rk v))) ∨
      (qb v w ≠ 0 ∧ rk w < rk v ∧
        pos x = mk (qb v w - 1) 0 (rk v) (if qb v w - 1 = 0 then 0 else n + rk w) ∧
        pos y = mk (qb v w - 1) 1 (-(rk v : ℤ)) (-(n + rk w : ℤ))) ∨
      (qb v w ≠ 0 ∧ rk v < rk w ∧ pos x = mk (qb v w) 0 (rk v) (n + rk w) ∧
        pos y = mk (qb v w) 1 (-(rk w : ℤ)) (-(n + rk v : ℤ)))) := by
    have mid : ∀ {v w : V} (a : G.Adj v w), qb v w ≠ 0 → rk v < rk w →
        pos (hp h a (h v w)) = mk (qb v w) 0 (rk v) (n + rk w) ∧
        pos (hp h a.symm (h w v)) = mk (qb v w) 1 (-(rk w : ℤ)) (-(n + rk v : ℤ)) := by
      intro v w a hq lt
      have hs := qsymm v w
      have e1 : h v w = qb v w := by
        simp only [h]; rw [ite_eq_right hq, ite_eq_left lt]
      have e2 : h w v = qb v w + 1 := by
        simp only [h]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hs]
      constructor
      · rw [ph a _ le_rfl, e1, ite_eq_right (by simp only [rev]; omega), ite_eq_right hq]
        simp only [r]; rw [ite_eq_right hq]
      · rw [ph a.symm _ le_rfl, e2, ite_eq_left (by simp only [rev]; omega)]
        simp only [r]; rw [ite_eq_right (by omega)]; rfl
    rintro x y ⟨v, w, a, ⟨rfl, rfl⟩ | ⟨hq, lt, H⟩⟩ hlt
    · by_cases hq : qb v w = 0
      · refine ⟨v, w, a, .inl ⟨hq, ?_, ?_⟩⟩
        · have e : h v w = st v w := by simp only [h]; rw [ite_eq_left hq]
          rw [ph a _ le_rfl, e, ite_eq_right (by simp only [rev]; omega)]
          simp only [r]; rw [ite_eq_left hq]
        · have hs := qsymm v w
          have e : h w v = st v w := by
            simp only [h]; rw [ite_eq_left (by omega), ssymm w v]
          rw [ph a.symm _ le_rfl, e, ite_eq_right (by simp only [rev]; omega)]
          simp only [r]; rw [ite_eq_left (show qb w v = 0 by omega)]
      · rcases lt_or_gt_of_ne (hne a) with lt | lt
        · exact ⟨v, w, a, .inr (.inr ⟨hq, lt, mid a hq lt⟩)⟩
        · have hs := qsymm v w
          obtain ⟨e1, e2⟩ := mid a.symm (by omega) lt
          rw [e1, e2, mk_lt] at hlt
          omega
    · have e : h v w = qb v w + 1 := by
        simp only [h]; rw [ite_eq_right hq, ite_eq_right (by omega)]
      have e1 : pos (hp h a (qb v w - 1)) =
          mk (qb v w - 1) 0 (rk v) (if qb v w - 1 = 0 then 0 else n + rk w) := by
        rw [ph a _ (by omega), ite_eq_right (by simp only [rev]; omega)]
        simp only [r]; rw [ite_eq_right hq]
      have e2 : pos (hp h a (qb v w)) =
          mk (qb v w - 1) 1 (-(rk v : ℤ)) (-(n + rk w : ℤ)) := by
        rw [ph a _ (by omega), ite_eq_left (by simp only [rev]; omega)]
        simp only [r]; rw [ite_eq_right hq]
      rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨v, w, a, .inr (.inl ⟨hq, lt, e1, e2⟩)⟩
      · rw [e1, e2, mk_lt] at hlt
        omega
  -- the positions of the ends of a queue edge: equal places in consecutive blocks
  have shapeQ : ∀ {x y}, CQ x y → pos x < pos y → ∃ (b σ : ℕ) (X R R' : ℤ),
      pos x = mk b σ X R ∧ pos y = mk (b + 1) σ X R' ∧ 
        ((R = R' ∧ (b ≠ 0 ∨ σ ≠ 0)) ∨ (b = 0 ∧ σ = 0 ∧ R = 0)) := by
    rintro x y ⟨v, w, a, i, hi, hT, H⟩ hlt
    have e1 := ph a i hi.le
    have e2 := ph a (i + 1) hi
    by_cases hr : rev v w i
    · have hr' : rev v w (i + 1) := ⟨hr.1, hr.2.1, by have := hr.2.2; omega⟩
      have i0 : i - 1 + 1 = i := by have := hr.1; have := hr.2.2; omega
      rw [ite_eq_left hr] at e1
      rw [ite_eq_left hr', show i + 1 - 1 = i - 1 + 1 by omega] at e2
      rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, _, _, _, e1, e2, .inl ⟨rfl, .inr one_ne_zero⟩⟩
      · rw [e1, e2, mk_lt] at hlt; omega
    · have hr' : ¬ rev v w (i + 1) := by simp only [rev] at hr ⊢; omega
      rw [ite_eq_right hr] at e1
      rw [ite_eq_right hr', ite_eq_right (show ¬ i + 1 = 0 by omega)] at e2
      rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨_, _, _, _, _, e1, e2, ?_⟩
        by_cases i0 : i = 0
        · exact .inr ⟨i0, rfl, by rw [ite_eq_left i0]⟩
        · exact .inl ⟨by rw [ite_eq_right i0], .inl i0⟩
      · rw [e1, e2, mk_lt] at hlt; omega
  refine ⟨SubV G h, inferInstance, halfSub G h, halfSubdivision G h, fun {v w} a => ?_, ?_⟩
  · rw [halfSubdivision_count]
    have hs := qsymm v w
    have ht := ssymm v w
    by_cases hq : qb v w = 0
    · have := stlt hq
      simp only [h]; rw [ite_eq_left hq, ite_eq_left (by omega)]; omega
    · obtain ⟨j, _, hj⟩ := qbd hq
      have := j.2
      have := hne a
      simp only [h]; rw [ite_eq_right hq, ite_eq_right (show ¬ qb w v = 0 by omega)]
      split_ifs <;> omega
  refine HasMixedLayout.of_rel pos pinj (by omega)
    (Sum.elim (fun _ => CS) (fun _ => CQ)) ?_ ?_ ?_ ?_
  · rintro (i | i) x y H
    · exact CSs H
    · exact CQs H
  · intro x y H
    obtain ⟨v, w, a, ⟨i, hi, H⟩ | H⟩ := halfSub_cases h H
    · by_cases hT : qb v w ≠ 0 ∧ rk w < rk v ∧ i + 1 = qb v w
      · refine ⟨.inl 0, v, w, a, .inr ⟨hT.1, hT.2.1, ?_⟩⟩
        rw [← hT.2.2, Nat.add_sub_cancel]
        exact H
      · exact ⟨.inr 0, v, w, a, i, hi, hT, H⟩
    · exact ⟨.inl 0, v, w, a, .inl H⟩
  · rintro _ x y x' y' H H' ⟨l1, l2, l3⟩
    obtain ⟨v, w, a, S⟩ := shape H (l1.trans l2)
    obtain ⟨v', w', a', S'⟩ := shape H' (l2.trans l3)
    have b1 := hn v
    have b2 := hn w
    have b3 := hn v'
    have b4 := hn w'
    have n1 := hne a
    have n2 := hne a'
    rcases S with ⟨hq, e1, e2⟩ | ⟨hq, lt, e1, e2⟩ | ⟨hq, lt, e1, e2⟩ <;>
      rcases S' with ⟨hq', e1', e2'⟩ | ⟨hq', lt', e1', e2'⟩ | ⟨hq', lt', e1', e2'⟩ <;>
      rw [e1, e1', mk_lt] at l1 <;> rw [e1', e2, mk_lt] at l2 <;> rw [e2, e2', mk_lt] at l3
    · -- two edges of a stack
      have es : st v w = st v' w' := by omega
      have : ¬ (rk v < rk v' ∧ rk v' < rk w ∧ rk w < rk w') := by
        rcases hc : col v w with i | j
        · rcases hc' : col v' w' with i' | j'
          · simp only [st, hc, hc', Sum.elim_inl] at es
            exact nc v w v' w' i a a' hc (by rw [hc', Fin.ext es])
          · simp only [qb, hc', Sum.elim_inr] at hq'; omega
        · simp only [qb, hc, Sum.elim_inr] at hq; omega
      rw [← es] at l1 l2 l3
      by_cases h0 : st v w = 0
      · simp only [h0, ite_true] at l1 l2 l3
        omega
      · simp only [h0, ite_false] at l1 l2 l3
        exact tie_noncross (n := n) (x := rk v) (y := rk w) (x' := rk v') (y' := rk w')
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have := stlt hq
      obtain ⟨j, _, hj⟩ := qbd hq'
      omega
    · have := stlt hq
      obtain ⟨j, _, hj⟩ := qbd hq'
      omega
    · have := stlt hq'
      obtain ⟨j, _, hj⟩ := qbd hq
      omega
    · -- two edges that reverse later ends
      have eq : qb v w = qb v' w' := by omega
      rw [← eq] at l1 l2 l3
      split_ifs at l1 l2 l3 <;> omega
    · obtain ⟨j, _, hj⟩ := qbd hq
      obtain ⟨j', _, hj'⟩ := qbd hq'
      omega
    · have := stlt hq'
      obtain ⟨j, _, hj⟩ := qbd hq
      omega
    · obtain ⟨j, _, hj⟩ := qbd hq
      obtain ⟨j', _, hj'⟩ := qbd hq'
      omega
    · -- two edges of a queue
      obtain ⟨j, hc, hj⟩ := qbd hq
      obtain ⟨j', hc', hj'⟩ := qbd hq'
      have : ¬ (rk v < rk v' ∧ rk v' < rk w' ∧ rk w' < rk w) :=
        nq v w v' w' j a a' hc (by rw [hc']; congr 1; exact Fin.ext (by omega))
      omega
  · rintro _ x y x' y' H H' ⟨l1, l2, l3⟩
    obtain ⟨b, σ, X, R, R', e1, e2, e3⟩ := shapeQ H (l1.trans (l2.trans l3))
    obtain ⟨b', σ', X', S, S', e1', e2', e3'⟩ := shapeQ H' l2
    rw [e1, e1', mk_lt] at l1
    rw [e2, e2', mk_lt] at l3
    omega

/-! ### The equivalence -/

theorem lemma_1_4_nat [Finite V] {V' : Type} [Finite V'] {G' : SimpleGraph V'}
    (S : Subdivision G G') {t : ℕ} (ht : 1 ≤ t)
    (hS : ∀ {v w : V} (h : G.Adj v w), S.count h ≤ t) :
    queueNumber G ≤ (2 * queueNumber G' + 2) ^ (2 * t) := by
  have h := lemma_1_4 S ht hS
  have pos : (0 : ℝ) ≤ (2 * queueNumber G' + 2) ^ (2 * t) := by positivity
  have : (queueNumber G : ℝ) ≤ (2 * queueNumber G' + 2) ^ (2 * t) := by linarith
  exact_mod_cast this

theorem le_sup_range (f : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : f i ≤ (Finset.range (n + 1)).sup f :=
  Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))

/-- **The equivalence of Katheder, Kaufmann, Pupyrev and Ueckerdt** (their Theorem 4). -/
theorem mixed_equivalence : List.TFAE [
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), queueNumber G ≤ f (mixedNumber G),
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), queueNumber G ≤ f (stackNumber G),
    ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), HasMixedLayout G 1 1 →
      queueNumber G ≤ c] := by
  tfae_have 1 → 2 := by
    rintro ⟨f, hf⟩
    exact ⟨fun n => (Finset.range (n + 1)).sup f, fun V _ G =>
      (hf V G).trans (le_sup_range f (mixedNumber_le_stackNumber G))⟩
  tfae_have 1 → 3 := by
    rintro ⟨f, hf⟩
    exact ⟨(Finset.range (2 + 1)).sup f, fun V _ G h =>
      (hf V G).trans (le_sup_range f (mixedNumber_le (by omega) h))⟩
  tfae_have 2 → 1 := by
    rintro ⟨f, hf⟩
    refine ⟨fun m => (2 * (Finset.range (2 * m + 1)).sup f + 2) ^ (2 * 1), fun V _ G => ?_⟩
    obtain ⟨h1, s, q, hsq, H⟩ := mixedNumber_spec G
    obtain ⟨V', _, G', S, hS, hG'⟩ := queues_to_stacks (by omega) H
    refine (lemma_1_4_nat S le_rfl hS).trans (Nat.pow_le_pow_left ?_ _)
    have := (hf V' G').trans (le_sup_range f (n := 2 * mixedNumber G)
      ((stackNumber_le (by omega) hG').trans (by omega)))
    omega
  tfae_have 3 → 1 := by
    rintro ⟨c, hc⟩
    refine ⟨fun m => (2 * c + 2) ^ (2 * (4 * m)), fun V _ G => ?_⟩
    obtain ⟨h1, s, q, hsq, H⟩ := mixedNumber_spec G
    obtain ⟨V', _, G', S, hS, hG'⟩ := to_one_one H
    refine (lemma_1_4_nat S (t := 4 * mixedNumber G) (by omega)
      (fun h => (hS h).trans (by omega))).trans (Nat.pow_le_pow_left ?_ _)
    have := hc V' G' hG'
    omega
  tfae_finish

end QueuePaper
