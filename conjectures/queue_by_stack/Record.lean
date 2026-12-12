import conjectures.queue_by_stack.Defs

/-!
# Paths with equal records preserve order (the graph half of the written proof)

For a page edge `{u, v}` at the leaf of the page `p`, the path goes from the root copy of `u`
down the tree to the leaf, across the page edge, and back up to the root copy of `v`. It has
`2 h + 1` edges. Its record lists, for each of these edges in turn, its queue and whether the
path runs forwards or backwards along it in the layout.
-/

namespace QueueByStack

namespace Record

variable {B P : Type}

lemma ite_t {α : Type} {c : Prop} [Decidable c] (hc : c) (a b : α) : (if c then a else b) = a := by
  simp [hc]

lemma ite_f {α : Type} {c : Prop} [Decidable c] (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  simp [hc]

/-- The node of the tree at depth `n` (capped at `h`) on the way to the leaf of `p`. -/
def node (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P) (n : ℕ) :
    {ν : List Bool // ν.length ≤ h} :=
  ⟨(leaf p).take n, by rw [List.length_take, hlen]; omega⟩

lemma node_length (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P)
    (n : ℕ) : (node h leaf hlen p n).1.length = min n h := by
  simp [node, hlen]

/-- The path of the page edge `(u, v)` of page `p`, indexed by `0, …, 2h+1`. -/
def path (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P) (u v : B)
    (k : ℕ) : TVert h B :=
  if k ≤ h then (node h leaf hlen p k, u) else (node h leaf hlen p (2 * h + 1 - k), v)

lemma path_base (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P)
    (u v : B) (k : ℕ) : (path h leaf hlen p u v k).2 = u ∨ (path h leaf hlen p u v k).2 = v := by
  unfold path; split_ifs <;> simp

lemma path_zero (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P)
    (u v : B) : path h leaf hlen p u v 0 = rootCopy h u := by
  simp [path, node, rootCopy]

lemma path_last (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P)
    (u v : B) : path h leaf hlen p u v (2 * h + 1) = rootCopy h v := by
  have h1 : ¬ (2 * h + 1 ≤ h) := by omega
  simp [path, node, rootCopy, h1]

lemma path_rev (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P)
    (u v : B) (k : ℕ) (hk : k ≤ 2 * h + 1) :
    path h leaf hlen p v u k = path h leaf hlen p u v (2 * h + 1 - k) := by
  unfold path
  by_cases h1 : k ≤ h
  · have h2 : ¬ (2 * h + 1 - k ≤ h) := by omega
    have h3 : 2 * h + 1 - (2 * h + 1 - k) = k := by omega
    rw [Record.ite_t h1, Record.ite_f h2, h3]
  · have h2 : 2 * h + 1 - k ≤ h := by omega
    rw [Record.ite_f h1, Record.ite_t h2]

lemma path_ne_succ (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P)
    (u v : B) (huv : u ≠ v) (k : ℕ) (hk : k ≤ 2 * h) :
    path h leaf hlen p u v k ≠ path h leaf hlen p u v (k + 1) := by
  intro heq
  have hb := congrArg (fun w : TVert h B => w.2) heq
  have hl := congrArg (fun w : TVert h B => w.1.1.length) heq
  simp only [path] at hb hl
  rcases lt_trichotomy k h with h1 | h1 | h1
  · rw [Record.ite_t h1.le, Record.ite_t (by omega : k + 1 ≤ h), node_length, node_length] at hl
    omega
  · subst h1
    rw [Record.ite_t le_rfl, Record.ite_f (by omega : ¬ (k + 1 ≤ k))] at hb
    exact huv hb
  · rw [Record.ite_f (by omega : ¬ (k ≤ h)), Record.ite_f (by omega : ¬ (k + 1 ≤ h)), node_length,
      node_length] at hl
    omega

lemma path_ne_cross (h : ℕ) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (p : P)
    (u v u' v' : B) (h1 : u ≠ u') (h2 : u ≠ v') (h3 : v ≠ u') (h4 : v ≠ v') (i j : ℕ) :
    path h leaf hlen p u v i ≠ path h leaf hlen p u' v' j := by
  intro heq
  have hb := congrArg (fun w : TVert h B => w.2) heq
  rcases path_base h leaf hlen p u v i with ha | ha <;>
    rcases path_base h leaf hlen p u' v' j with hc | hc <;>
    rw [ha, hc] at hb <;> contradiction

lemma take_step (l : List Bool) (n : ℕ) (hn : n < l.length) :
    ∃ x : Bool, l.take (n + 1) = l.take n ++ [x] :=
  ⟨l[n], List.take_succ_eq_append_getElem hn⟩

lemma path_adj (h : ℕ) (E : P → B → B → Prop) (leaf : P → List Bool)
    (hlen : ∀ p, (leaf p).length = h) (p : P) (u v : B) (hE : E p u v ∨ E p v u) (huv : u ≠ v)
    (k : ℕ) (hk : k ≤ 2 * h) :
    (treeGraph h E leaf).Adj (path h leaf hlen p u v k) (path h leaf hlen p u v (k + 1)) := by
  rw [treeGraph, SimpleGraph.fromRel_adj]
  refine ⟨path_ne_succ h leaf hlen p u v huv k hk, ?_⟩
  rcases lt_trichotomy k h with h1 | h1 | h1
  · left
    rw [path, path, Record.ite_t h1.le, Record.ite_t (by omega : k + 1 ≤ h)]
    refine Or.inl ⟨rfl, ?_⟩
    exact take_step (leaf p) k (by rw [hlen]; exact h1)
  · subst h1
    have e2 : 2 * k + 1 - (k + 1) = k := by omega
    rw [path, path, Record.ite_t le_rfl, Record.ite_f (by omega : ¬ (k + 1 ≤ k)), e2]
    have hl : leaf p = (node k leaf hlen p k).1 := by
      simp only [node]; rw [List.take_of_length_le (by rw [hlen])]
    rcases hE with hE | hE
    · exact Or.inl (Or.inr ⟨rfl, p, hl, hE⟩)
    · exact Or.inr (Or.inr ⟨rfl, p, hl, hE⟩)
  · right
    rw [path, path, Record.ite_f (by omega : ¬ (k ≤ h)), Record.ite_f (by omega : ¬ (k + 1 ≤ h))]
    refine Or.inl ⟨rfl, ?_⟩
    have e : 2 * h + 1 - k = (2 * h + 1 - (k + 1)) + 1 := by omega
    simp only [node]
    rw [e]
    exact take_step (leaf p) _ (by rw [hlen]; omega)

lemma chain (R : ℕ → Prop) (n : ℕ) (hstep : ∀ k < n, (R k ↔ R (k + 1))) :
    ∀ k ≤ n, (R 0 ↔ R k) := by
  intro k
  induction k with
  | zero => intro _; exact Iff.rfl
  | succ k ih => intro hk; exact (ih (by omega)).trans (hstep k (by omega))

lemma order_step (pa pb pc pd : ℕ) (hab : pa ≠ pb) (hac : pa ≠ pc) (had : pa ≠ pd)
    (hbc : pb ≠ pc) (hbd : pb ≠ pd) (hcd : pc ≠ pd)
    (hdir : pa < pb ↔ pc < pd)
    (n1 : ¬ (pa < pc ∧ pc < pd ∧ pd < pb)) (n2 : ¬ (pc < pa ∧ pa < pb ∧ pb < pd))
    (n3 : ¬ (pb < pd ∧ pd < pc ∧ pc < pa)) (n4 : ¬ (pd < pb ∧ pb < pa ∧ pa < pc)) :
    (pa < pc ↔ pb < pd) := by
  constructor <;> intro H <;> by_cases hx : pa < pb
  · have := hdir.1 hx; omega
  · have : ¬ pc < pd := fun h' => hx (hdir.2 h'); omega
  · have := hdir.1 hx; omega
  · have : ¬ pc < pd := fun h' => hx (hdir.2 h'); omega

/-- The record of the page edge `(u, v)` of page `p`: for each step of its path, the queue
(colour reduced mod `q`) and whether the step goes forwards in the layout. -/
def recd (h q : ℕ) (hq : 0 < q) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h)
    (pos : TVert h B → ℕ) (col : Sym2 (TVert h B) → ℕ) (p : P) (u v : B) :
    Fin (2 * h + 1) → Fin q × Bool := fun k =>
  (⟨col s(path h leaf hlen p u v k.1, path h leaf hlen p u v (k.1 + 1)) % q, Nat.mod_lt _ hq⟩,
    decide (pos (path h leaf hlen p u v k.1) < pos (path h leaf hlen p u v (k.1 + 1))))

lemma recd_swap (h q : ℕ) (hq : 0 < q) (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h)
    (pos : TVert h B → ℕ) (col : Sym2 (TVert h B) → ℕ) (hpos : Function.Injective pos)
    (p : P) (u v : B) (huv : u ≠ v) (k : Fin (2 * h + 1)) :
    recd h q hq leaf hlen pos col p v u k =
      ((recd h q hq leaf hlen pos col p u v (Fin.rev k)).1,
        !(recd h q hq leaf hlen pos col p u v (Fin.rev k)).2) := by
  have hk := k.2
  have hr : (Fin.rev k).1 = 2 * h - k.1 := by rw [Fin.val_rev]; omega
  have e1 : path h leaf hlen p v u k.1 = path h leaf hlen p u v ((2 * h - k.1) + 1) := by
    rw [path_rev h leaf hlen p u v k.1 (by omega)]
    congr 1; omega
  have e2 : path h leaf hlen p v u (k.1 + 1) = path h leaf hlen p u v (2 * h - k.1) := by
    rw [path_rev h leaf hlen p u v (k.1 + 1) (by omega)]
    congr 1
  have hne := path_ne_succ h leaf hlen p u v huv (2 * h - k.1) (by omega)
  have hpne : pos (path h leaf hlen p u v (2 * h - k.1)) ≠
      pos (path h leaf hlen p u v (2 * h - k.1 + 1)) := fun e => hne (hpos e)
  simp only [recd, hr, e1, e2]
  refine Prod.ext ?_ ?_
  · exact Fin.ext (by simp only; rw [Sym2.eq_swap])
  · simp only
    rcases Nat.lt_or_gt_of_ne hpne with hl | hl
    · simp [hl, Nat.lt_asymm hl]
    · simp [hl, Nat.lt_asymm hl]

end Record


/-- In a `q`-queue layout of the tree of copies there is a record `rec p u v` such that
* two vertex-disjoint paths of the same page with the same record have their starts and their
  ends in the same order;
* the two directions of one page edge have different records;
* the record of the reversed path is determined by the record of the path. -/
theorem record_lemma {B P : Type} (h q : ℕ) (hq : 0 < q) (E : P → B → B → Prop)
    (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h)
    (pos : TVert h B → ℕ) (col : Sym2 (TVert h B) → ℕ) (hpos : Function.Injective pos)
    (hcol : ∀ e ∈ (treeGraph h E leaf).edgeSet, col e < q)
    (hnest : ∀ a b c d, (treeGraph h E leaf).Adj a b → (treeGraph h E leaf).Adj c d →
      col s(a, b) = col s(c, d) → ¬ (pos a < pos c ∧ pos c < pos d ∧ pos d < pos b)) :
    ∃ rec : P → B → B → (Fin (2 * h + 1) → Fin q × Bool),
      (∀ p u v u' v', (E p u v ∨ E p v u) → (E p u' v' ∨ E p v' u') → u ≠ v → u' ≠ v' →
        u ≠ u' → u ≠ v' → v ≠ u' → v ≠ v' → rec p u v = rec p u' v' →
        (pos (rootCopy h u) < pos (rootCopy h u') ↔
          pos (rootCopy h v) < pos (rootCopy h v'))) ∧
      (∀ p u v, (E p u v ∨ E p v u) → u ≠ v → rec p u v ≠ rec p v u) ∧
      (∀ p u v u' v', u ≠ v → u' ≠ v' → rec p u v = rec p u' v' → rec p v u = rec p v' u') := by
  refine ⟨Record.recd h q hq leaf hlen pos col, ?_, ?_, ?_⟩
  · intro p u v u' v' hE hE' huv hu'v' h1 h2 h3 h4 H
    rw [← Record.path_zero h leaf hlen p u v, ← Record.path_zero h leaf hlen p u' v',
      ← Record.path_last h leaf hlen p u v, ← Record.path_last h leaf hlen p u' v']
    refine Record.chain (fun k => pos (Record.path h leaf hlen p u v k) <
      pos (Record.path h leaf hlen p u' v' k)) (2 * h + 1) ?_ (2 * h + 1) le_rfl
    intro k hk
    have hR := congrFun H ⟨k, hk⟩
    simp only [Record.recd, Prod.mk.injEq, Fin.mk.injEq] at hR
    obtain ⟨hR1, hR2⟩ := hR
    have ha := Record.path_adj h E leaf hlen p u v hE huv k (by omega)
    have hc := Record.path_adj h E leaf hlen p u' v' hE' hu'v' k (by omega)
    rw [Nat.mod_eq_of_lt (hcol _ ((SimpleGraph.mem_edgeSet _).2 ha)),
      Nat.mod_eq_of_lt (hcol _ ((SimpleGraph.mem_edgeSet _).2 hc))] at hR1
    rw [decide_eq_decide] at hR2
    have hne : ∀ x y : TVert h B, x ≠ y → pos x ≠ pos y := fun x y hxy e => hxy (hpos e)
    have cr := Record.path_ne_cross h leaf hlen p u v u' v' h1 h2 h3 h4
    exact Record.order_step _ _ _ _
      (hne _ _ (Record.path_ne_succ h leaf hlen p u v huv k (by omega)))
      (hne _ _ (cr _ _)) (hne _ _ (cr _ _)) (hne _ _ (cr _ _)) (hne _ _ (cr _ _))
      (hne _ _ (Record.path_ne_succ h leaf hlen p u' v' hu'v' k (by omega)))
      hR2
      (hnest _ _ _ _ ha hc hR1)
      (hnest _ _ _ _ hc ha hR1.symm)
      (hnest _ _ _ _ ha.symm hc.symm (by rw [Sym2.eq_swap, hR1, Sym2.eq_swap]))
      (hnest _ _ _ _ hc.symm ha.symm (by rw [Sym2.eq_swap, ← hR1, Sym2.eq_swap]))
  · intro p u v _ huv H
    have H2 := congrArg Prod.snd (congrFun H ⟨h, by omega⟩)
    rw [Record.recd_swap h q hq leaf hlen pos col hpos p u v huv] at H2
    have hrv : Fin.rev (⟨h, by omega⟩ : Fin (2 * h + 1)) = ⟨h, by omega⟩ :=
      Fin.ext (by rw [Fin.val_rev]; show 2 * h + 1 - (h + 1) = h; omega)
    rw [hrv] at H2
    revert H2
    cases (Record.recd h q hq leaf hlen pos col p u v ⟨h, by omega⟩).2 <;> simp
  · intro p u v u' v' huv hu'v' H
    funext k
    rw [Record.recd_swap h q hq leaf hlen pos col hpos p u v huv,
      Record.recd_swap h q hq leaf hlen pos col hpos p u' v' hu'v', H]

end QueueByStack
