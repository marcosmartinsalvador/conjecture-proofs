import conjectures.queue_paper.HalfSub

/-! Theorem 1.6 (Dujmović and Wood): a graph with stack-number `s ≥ 2` has a 3-stack
subdivision with exactly `2 ⌈log₂ s⌉ - 2` subdivision vertices on each edge.

Write `s ≤ 2 ^ (d + 1)` and give each edge a class below `2 ^ (d + 1)`, its stack. The new
vertices are placed in blocks, one block for each node of the binary tree of depth `d`. The
vertices of `G` are the root block. The `i`-th vertex on a half of an edge lies in the block of
the first `i` binary digits of the class of the edge. Blocks follow the depth-first order of the
binary tree, and each block lists its vertices in the opposite direction to its parent block, so
the edges between two blocks do not cross. The three stacks are a proper colouring of the edges
of the binary tree, extended by one more digit for the edges inside the last blocks. -/

namespace QueuePaper

open SimpleGraph

namespace Three

/-! ### Blocks -/

/-- The first `i` of the `e` binary digits of `c`. -/
def pf (e i c : ℕ) : ℕ := c / 2 ^ (e - i)

/-- The first number whose first `i` digits are those of `c`. -/
def fl (e i c : ℕ) : ℕ := pf e i c * 2 ^ (e - i)

/-- The stack of the edges into the block with digits `p` at depth `i`. -/
def colr : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, p => (colr i (p / 2) + 1 + p % 2) % 3

theorem colr_lt (i p : ℕ) : colr (i + 1) p < 3 := Nat.mod_lt _ (by omega)

theorem pf_half {e i : ℕ} (hi : i < e) (c : ℕ) : pf e (i + 1) c / 2 = pf e i c := by
  unfold pf
  rw [Nat.div_div_eq_div_mul, ← pow_succ]
  congr 2; omega

theorem pf_self (e c : ℕ) : pf e e c = c := by simp [pf]

theorem pf_zero {e c : ℕ} (h : c < 2 ^ e) : pf e 0 c = 0 := by
  unfold pf; exact Nat.div_eq_of_lt (by simpa using h)

theorem fl_zero {e c : ℕ} (h : c < 2 ^ e) : fl e 0 c = 0 := by simp [fl, pf_zero h]

theorem fl_inj {e i c c' : ℕ} (h : fl e i c = fl e i c') : pf e i c = pf e i c' :=
  Nat.eq_of_mul_eq_mul_right (by positivity) h

theorem colr_step {e i : ℕ} (hi : i < e) (c : ℕ) :
    colr (i + 1) (pf e (i + 1) c) = (colr i (pf e i c) + 1 + pf e (i + 1) c % 2) % 3 := by
  rw [colr, pf_half hi]

/-- Blocks with the same parent and the same stack to the parent are equal. -/
theorem pf_step {e i c c' : ℕ} (hi : i < e) (h : pf e i c = pf e i c')
    (hc : colr (i + 1) (pf e (i + 1) c) = colr (i + 1) (pf e (i + 1) c')) :
    pf e (i + 1) c = pf e (i + 1) c' := by
  rw [colr_step hi, colr_step hi, h] at hc
  have h1 := pf_half hi c
  have h2 := pf_half hi c'
  omega

/-- The depth-first order: if two edges of the binary tree cross weakly, then they have the same
upper end, or the lower end of the first one is the upper end of the second one. -/
theorem blocks {e i j c c' : ℕ} (hi : i < e) (hj : j < e)
    (h1 : fl e i c < fl e j c' ∨ fl e i c = fl e j c' ∧ i ≤ j)
    (h2 : fl e j c' < fl e (i + 1) c ∨ fl e j c' = fl e (i + 1) c ∧ j ≤ i + 1)
    (h3 : fl e (i + 1) c ≤ fl e (j + 1) c') :
    (i = j ∧ pf e i c = pf e i c') ∨ (j = i + 1 ∧ pf e j c = pf e j c') := by
  have hc := pf_half hi c
  have hc' := pf_half hj c'
  have ei : 2 ^ (e - i) = 2 * 2 ^ (e - (i + 1)) := by rw [← pow_succ']; congr 1; omega
  have ej : 2 ^ (e - j) = 2 * 2 ^ (e - (j + 1)) := by rw [← pow_succ']; congr 1; omega
  have pi : 0 < 2 ^ (e - (i + 1)) := by positivity
  have pj : 0 < 2 ^ (e - (j + 1)) := by positivity
  rcases lt_trichotomy j i with hij | hij | hij
  · exfalso
    -- the block of `c'` at depth `j` starts strictly inside the block of `c` at depth `i`
    have em : 2 ^ (e - j) = 2 ^ (e - i) * 2 ^ (i - j) := by rw [← pow_add]; congr 1; omega
    have l1 : fl e i c < fl e j c' := by omega
    have l2 : fl e j c' ≤ fl e (i + 1) c := by omega
    unfold fl at l1 l2
    rw [em, ← mul_assoc, mul_comm (pf e j c'), mul_assoc, mul_comm (2 ^ (e - i))] at l1 l2
    have l3 := Nat.lt_of_mul_lt_mul_right l1
    have l4 : (pf e i c + 1) * 2 ^ (e - i) ≤ pf e (i + 1) c * 2 ^ (e - (i + 1)) :=
      (Nat.mul_le_mul_right _ l3).trans l2
    rw [ei, ← mul_assoc] at l4
    have := Nat.le_of_mul_le_mul_right l4 pi
    omega
  · subst hij
    refine .inl ⟨rfl, ?_⟩
    have l1 : fl e j c ≤ fl e j c' := by omega
    have l2 : fl e j c' ≤ fl e (j + 1) c := by omega
    have l3 := Nat.le_of_mul_le_mul_right l1 (by positivity)
    unfold fl at l2
    rw [ei, ← mul_assoc] at l2
    have := Nat.le_of_mul_le_mul_right l2 pi
    omega
  · by_cases hj1 : j = i + 1 ∧ fl e j c' = fl e (i + 1) c
    · obtain ⟨rfl, h⟩ := hj1
      exact .inr ⟨rfl, (fl_inj h).symm⟩
    exfalso
    have l1 : fl e j c' < fl e (i + 1) c := by omega
    have em : 2 ^ (e - (i + 1)) = 2 ^ (e - j) * 2 ^ (j - (i + 1)) := by
      rw [← pow_add]; congr 1; omega
    unfold fl at l1 h3
    rw [em, ← mul_assoc, mul_comm (pf e (i + 1) c), mul_assoc, mul_comm (2 ^ (e - j))] at l1 h3
    have l2 := Nat.lt_of_mul_lt_mul_right l1
    have l3 : (pf e j c' + 1) * 2 ^ (e - j) ≤ pf e (j + 1) c' * 2 ^ (e - (j + 1)) :=
      (Nat.mul_le_mul_right _ l2).trans h3
    rw [ej, ← mul_assoc] at l3
    have := Nat.le_of_mul_le_mul_right l3 pj
    omega

/-! ### The order inside a block -/

/-- The order of the half-edges at one vertex `x`: first the edges to earlier vertices, nearest
first, then the edges to later vertices, farthest first. -/
def tie (n x y : ℤ) : ℤ := if y < x then x - y else n + x - y

/-- Edges that do not cross still do not cross after each vertex is replaced by its half-edges. -/
theorem tie_noncross {n x y x' y' : ℤ} (hx : 0 ≤ x ∧ x < n)
    (hx' : 0 ≤ x' ∧ x' < n) (hy' : 0 ≤ y' ∧ y' < n)
    (nc : ¬ (x < x' ∧ x' < y ∧ y < y'))
    (h1 : x < x' ∨ x = x' ∧ tie n x y < tie n x' y')
    (h2 : x' < y ∨ x' = y ∧ tie n x' y' < tie n y x)
    (h3 : y < y' ∨ y = y' ∧ tie n y x < tie n y' x') : False := by
  unfold tie at h1 h2 h3
  split_ifs at h1 h2 h3 <;> omega

/-- The sign of a block at depth `i`. -/
def sg (i : ℕ) (x : ℤ) : ℤ := if i % 2 = 0 then x else -x

theorem sg_succ (i : ℕ) (x : ℤ) : sg (i + 1) x = - sg i x := by
  unfold sg; split_ifs <;> omega

abbrev Key := ℕ ×ₗ ℕ ×ₗ ℤ ×ₗ ℤ

def mk (a b : ℕ) (x y : ℤ) : Key := toLex (a, toLex (b, toLex (x, y)))

theorem mk_lt {a b a' b' : ℕ} {x y x' y' : ℤ} : mk a b x y < mk a' b' x' y' ↔
    a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (x < x' ∨ x = x' ∧ y < y')) := by
  simp [mk, Prod.Lex.lt_iff]

theorem mk_inj {a b a' b' : ℕ} {x y x' y' : ℤ} (h : mk a b x y = mk a' b' x' y') :
    a = a' ∧ b = b' ∧ x = x' ∧ y = y' := by
  simpa [mk] using h

end Three

open Three

variable {V : Type} {G : SimpleGraph V}

/-- The construction: an assignment of classes below `2 ^ (d + 1)` to the edges such that edges of
one class do not cross gives a 3-stack layout after `d` subdivisions on each half of each edge. -/
theorem three_stacks (rk : V → ℕ) (n d : ℕ) (inj : Function.Injective rk) (hn : ∀ v, rk v < n)
    (c : V → V → ℕ) (csymm : ∀ v w, c v w = c w v)
    (hc : ∀ v w, G.Adj v w → c v w < 2 ^ (d + 1))
    (nc : ∀ v w v' w', G.Adj v w → G.Adj v' w' → c v w = c v' w' →
      ¬ (rk v < rk v' ∧ rk v' < rk w ∧ rk w < rk w')) :
    HasStackLayout (halfSub G fun _ _ => d) 3 := by
  let h : V → V → ℕ := fun _ _ => d
  let r (v w : V) : ℤ := tie n (rk v) (rk w)
  let pos : SubV G h → Key
    | .inl v => mk 0 0 (rk v) 0
    | .inr x => mk (fl (d + 1) x.1.2.2 (c x.1.1 x.1.2.1)) x.1.2.2 (sg x.1.2.2 (rk x.1.1))
        (sg x.1.2.2 (r x.1.1 x.1.2.1))
  -- the position of the `i`-th point on a half-edge
  have ph : ∀ {v w : V} (a : G.Adj v w) (i : ℕ), i ≤ d → pos (hp h a i) =
      mk (fl (d + 1) i (c v w)) i (sg i (rk v)) (if i = 0 then 0 else sg i (r v w)) := by
    intro v w a i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [hp_zero, fl_zero (hc v w a)]; simp [pos, sg]
    · rw [hp_pos h a h0 hi, ite_eq_right (by omega)]
  have pinj : Function.Injective pos := by
    rintro (v | ⟨⟨v, w, i⟩, a, h1, h2⟩) (v' | ⟨⟨v', w', i'⟩, a', h1', h2'⟩) e
    · have := (mk_inj e).2.2.1
      exact congrArg _ (inj (by exact_mod_cast this))
    · have := (mk_inj e).2.1
      simp only at this h1'
      omega
    · have := (mk_inj e).2.1
      simp only at this h1
      omega
    · obtain ⟨_, e2, e3, e4⟩ := mk_inj e
      simp only at e2 e3 e4
      subst e2
      have e3 : (rk v : ℤ) = rk v' := by unfold sg at e3; split_ifs at e3 <;> omega
      have e3 : v = v' := inj (by exact_mod_cast e3)
      subst e3
      have e4 : r v w = r v w' := by unfold sg at e4; split_ifs at e4 <;> omega
      have e5 : (rk w : ℤ) = rk w' := by
        have := hn v; have := hn w; have := hn w'
        have : rk v ≠ rk w := inj.ne a.ne
        have : rk v ≠ rk w' := inj.ne a'.ne
        simp only [r, tie] at e4
        split_ifs at e4 <;> omega
      have e5 : w = w' := inj (by exact_mod_cast e5)
      subst e5
      rfl
  -- a point on a half-edge comes before the next one
  have up : ∀ {v w : V} (a : G.Adj v w) (i : ℕ), i < d →
      pos (hp h a i) < pos (hp h a (i + 1)) := by
    intro v w a i hi
    rw [ph a i hi.le, ph a (i + 1) hi, mk_lt]
    have h1 := pf_half (show i < d + 1 by omega) (c v w)
    have h2 : 2 ^ (d + 1 - i) = 2 * 2 ^ (d + 1 - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have : fl (d + 1) i (c v w) ≤ fl (d + 1) (i + 1) (c v w) := by
      unfold fl
      rw [h2, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  let C : Fin 3 → SubV G h → SubV G h → Prop := fun k x y => ∃ (v w : V) (a : G.Adj v w),
    (∃ i < d, colr (i + 1) (pf (d + 1) (i + 1) (c v w)) = k ∧
      ((x = hp h a i ∧ y = hp h a (i + 1)) ∨ (x = hp h a (i + 1) ∧ y = hp h a i))) ∨
    (colr (d + 1) (pf (d + 1) (d + 1) (c v w)) = k ∧ x = hp h a d ∧ y = hp h a.symm d)
  have csymm' : ∀ k x y, C k x y → C k y x := by
    rintro k x y ⟨v, w, a, ⟨i, hi, hk, H⟩ | ⟨hk, rfl, rfl⟩⟩
    · exact ⟨v, w, a, .inl ⟨i, hi, hk, H.symm.imp And.symm And.symm⟩⟩
    · exact ⟨w, v, a.symm, .inr ⟨by rw [csymm]; exact hk, rfl, rfl⟩⟩
  have cover : ∀ x y, (halfSub G h).Adj x y → ∃ k, C k x y := by
    intro x y H
    obtain ⟨v, w, a, ⟨i, hi, H⟩ | H⟩ := halfSub_cases h H
    · exact ⟨⟨_, colr_lt i _⟩, v, w, a, .inl ⟨i, hi, rfl, H⟩⟩
    · exact ⟨⟨_, colr_lt d _⟩, v, w, a, .inr ⟨rfl, H⟩⟩
  -- the block part of the order
  have blk : ∀ {a b a' b' : ℕ} {x y x' y' : ℤ}, mk a b x y < mk a' b' x' y' →
      a < a' ∨ a = a' ∧ b ≤ b' := by
    intro a b a' b' x y x' y' h
    rw [mk_lt] at h
    omega
  have := HasStackLayout.of_rel (G := halfSub G h) pos pinj C csymm' cover ?_
  · simpa using this
  rintro k x y x' y' ⟨v, w, a, H⟩ ⟨v', w', a', H'⟩ ⟨l1, l2, l3⟩
  have hD : d < d + 1 := by omega
  rcases H with ⟨i, hi, hk, H⟩ | ⟨hk, rfl, rfl⟩ <;> rcases H' with ⟨j, hj, hk', H'⟩ | ⟨hk', rfl, rfl⟩
  · -- two edges between blocks
    rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exact lt_asymm (up a i hi) (l1.trans l2)
    rcases H' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exact lt_asymm (up a' j hj) (l2.trans l3)
    rw [ph a i hi.le, ph a' j hj.le] at l1
    rw [ph a' j hj.le, ph a (i + 1) hi] at l2
    rw [ph a (i + 1) hi, ph a' (j + 1) hj] at l3
    have b3 := blk l3
    rcases blocks (show i < d + 1 by omega) (show j < d + 1 by omega) (blk l1) (blk l2)
      (by omega) with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · have hp' := pf_step (show i < d + 1 by omega) hp (hk.trans hk'.symm)
      have f1 : fl (d + 1) i (c v w) = fl (d + 1) i (c v' w') := by unfold fl; rw [hp]
      have f2 : fl (d + 1) (i + 1) (c v w) = fl (d + 1) (i + 1) (c v' w') := by
        unfold fl; rw [hp']
      rw [mk_lt, f1] at l1
      rw [mk_lt, f2, sg_succ, sg_succ, ite_eq_right (by omega), ite_eq_right (by omega),
        sg_succ, sg_succ] at l3
      split_ifs at l1 <;> omega
    · have e1 := colr_step (show i + 1 < d + 1 by omega) (c v' w')
      rw [← hp] at e1
      omega
  · -- an edge between blocks and an edge inside a last block
    rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exact lt_asymm (up a i hi) (l1.trans l2)
    rw [ph a' d le_rfl, ph a (i + 1) hi] at l2
    rw [ph a (i + 1) hi, ph a'.symm d le_rfl, csymm w' v'] at l3
    have b2 := blk l2
    have b3 := blk l3
    obtain ⟨rfl, f⟩ : i + 1 = d ∧ fl (d + 1) (i + 1) (c v w) = fl (d + 1) d (c v' w') := by omega
    have e1 := colr_step hD (c v' w')
    rw [← fl_inj f] at e1
    omega
  · rcases H' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exact lt_asymm (up a' j hj) (l2.trans l3)
    rw [ph a d le_rfl, ph a' j hj.le] at l1
    rw [ph a' j hj.le, ph a.symm d le_rfl, csymm w v] at l2
    have b1 := blk l1
    have b2 := blk l2
    omega
  · -- two edges inside last blocks
    rw [ph a d le_rfl, ph a' d le_rfl] at l1
    rw [ph a' d le_rfl, ph a.symm d le_rfl, csymm w v] at l2
    rw [ph a.symm d le_rfl, ph a'.symm d le_rfl, csymm w v, csymm w' v'] at l3
    have f : fl (d + 1) d (c v w) = fl (d + 1) d (c v' w') := by
      have b1 := blk l1
      have b2 := blk l2
      omega
    have e := pf_step hD (fl_inj f) (hk.trans hk'.symm)
    rw [pf_self, pf_self] at e
    rw [mk_lt, f] at l1 l2 l3
    have n1 := nc v w v' w' a a' e
    have n2 := nc w' v' w v a'.symm a.symm (by rw [csymm w' v', csymm w v, e])
    have ne1 : rk v ≠ rk w := inj.ne a.ne
    have ne2 : rk v' ≠ rk w' := inj.ne a'.ne
    have b1 := hn v
    have b2 := hn w
    have b3 := hn v'
    have b4 := hn w'
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · simp only [sg] at l1 l2 l3
      simp at l1 l2 l3
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at l1 l2 l3
      unfold sg at l1 l2 l3
      split_ifs at l1 l2 l3 with hd
      · exact tie_noncross (n := n) (x := rk v) (y := rk w) (x' := rk v') (y' := rk w')
          (by omega) (by omega) (by omega) (by omega)
          (by simp only [r] at l1; omega) (by simp only [r] at l2; omega)
          (by simp only [r] at l3; omega)
      · exact tie_noncross (n := n) (x := rk w') (y := rk v') (x' := rk w) (y' := rk v)
          (by omega) (by omega) (by omega) (by omega)
          (by simp only [r] at l3; omega) (by simp only [r] at l2; omega)
          (by simp only [r] at l1; omega)

/-- **Theorem 1.6** (Dujmović and Wood). Every graph `G` with `sn(G) ≥ 2` has a 3-stack
subdivision with exactly `2 ⌈log₂ sn(G)⌉ - 2` subdivision vertices on each edge. -/
theorem theorem_1_6 [Finite V] (G : SimpleGraph V) (hs : 2 ≤ stackNumber G) :
    ∃ (V' : Type) (_ : Finite V') (G' : SimpleGraph V') (S : Subdivision G G'),
      (∀ {v w : V} (h : G.Adj v w), S.count h = 2 * Nat.clog 2 (stackNumber G) - 2) ∧
      HasStackLayout G' 3 := by
  classical
  obtain ⟨_, o, col, hcol⟩ := stackNumber_spec G
  have : Fintype V := Fintype.ofFinite _
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  obtain ⟨d, hd⟩ : ∃ d, Nat.clog 2 (stackNumber G) = d + 1 :=
    ⟨Nat.clog 2 (stackNumber G) - 1, by
      have := Nat.clog_pos (b := 2) (by omega) hs; omega⟩
  have hsd : stackNumber G ≤ 2 ^ (d + 1) := hd ▸ Nat.le_pow_clog (by omega) _
  refine ⟨SubV G fun _ _ => d, inferInstance, halfSub G fun _ _ => d,
    halfSubdivision G fun _ _ => d, fun h => ?_, ?_⟩
  · rw [halfSubdivision_count, hd]; omega
  · refine three_stacks (fun v => (e v : ℕ)) (Fintype.card V) d ?_ (fun v => (e v).2)
      (fun v w => (col s(v, w) : ℕ)) (fun v w => by rw [Sym2.eq_swap])
      (fun v w _ => lt_of_lt_of_le (col s(v, w)).2 hsd) ?_
    · intro v w h
      exact e.injective (Fin.ext h)
    · rintro v w v' w' h h' hc ⟨h1, h2, h3⟩
      refine hcol (col s(v, w)) v w v' w' ⟨h, rfl⟩ ⟨h', (Fin.ext hc).symm⟩ ⟨?_, ?_, ?_⟩
      · exact e.lt_iff_lt.mp h1
      · exact e.lt_iff_lt.mp h2
      · exact e.lt_iff_lt.mp h3

end QueuePaper
