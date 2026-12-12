import conjectures.queue_by_stack.Defs

/-!
# The tree of copies has a three-stack layout (the graph half of the written proof)

Nodes are laid out in preorder; the node `ν` gets the block `[pre ν * N, pre ν * N + N)`, in
which the base vertices are placed in the order `ℓ` (even depth) or its reversal (odd depth).
The tree edges are properly coloured with three colours (`cl`), and the page edges at a leaf get
a colour different from that of the parent edge of the leaf.
-/

namespace QueueByStack.TreeStack

/-! ## Preorder indices -/

/-- Number of nodes of a complete binary tree of height `k`. -/
def sz : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * sz k + 1

/-- Preorder index of a node in the complete binary tree of height `h`. -/
def pre : ℕ → List Bool → ℕ
  | _, [] => 0
  | h, x :: ν => 1 + (if x then sz (h - 1) else 0) + pre (h - 1) ν

lemma sz_pos (k : ℕ) : 1 ≤ sz k := by cases k <;> simp [sz]

lemma pre_add_sz_le : ∀ (ν : List Bool) (h : ℕ), ν.length ≤ h →
    pre h ν + sz (h - ν.length) ≤ sz h
  | [], h, _ => by simp [pre]
  | x :: ν, h, hl => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by simp at hl; omega⟩
    have ih := pre_add_sz_le ν k (by simp at hl; omega)
    have e : k + 1 - (x :: ν).length = k - ν.length := by simp
    rw [e]
    simp only [pre, sz, Nat.add_sub_cancel]
    cases x <;> simp <;> omega

lemma prefix_iff : ∀ (ν κ : List Bool) (h : ℕ), ν.length ≤ h → κ.length ≤ h →
    (ν <+: κ ↔ pre h ν ≤ pre h κ ∧ pre h κ < pre h ν + sz (h - ν.length))
  | [], κ, h, _, hκ => by
    have := pre_add_sz_le κ h hκ
    have := sz_pos (h - κ.length)
    simp only [List.nil_prefix, pre, true_iff, Nat.sub_zero, List.length_nil, zero_add]
    omega
  | x :: ν, [], h, hν, _ => by
    simp only [pre]
    constructor
    · intro hp; simp at hp
    · rintro ⟨h1, _⟩; omega
  | x :: ν, y :: κ, h, hν, hκ => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by simp at hν; omega⟩
    simp only [List.length_cons] at hν hκ
    have ih := prefix_iff ν κ k (by omega) (by omega)
    have c1 := pre_add_sz_le ν k (by omega)
    have c2 := pre_add_sz_le κ k (by omega)
    have c3 := sz_pos (k - κ.length)
    have c4 := sz_pos (k - ν.length)
    have e : k + 1 - (x :: ν).length = k - ν.length := by simp
    rw [e, List.cons_prefix_cons, ih]
    simp only [pre, Nat.add_sub_cancel]
    cases x <;> cases y <;> simp <;> omega

lemma pre_concat : ∀ (ν : List Bool) (h : ℕ) (x : Bool), ν.length < h →
    pre h (ν ++ [x]) = pre h ν + 1 + (if x then sz (h - ν.length - 1) else 0)
  | [], h, x, _ => by cases x <;> simp [pre]
  | y :: ν, h, x, hl => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by simp at hl; omega⟩
    simp only [List.length_cons] at hl
    have ih := pre_concat ν k x (by omega)
    simp only [List.cons_append, pre, Nat.add_sub_cancel, ih, List.length_cons]
    have e : k + 1 - (ν.length + 1) - 1 = k - ν.length - 1 := by omega
    rw [e]; omega

lemma pre_inj {h : ℕ} {ν κ : List Bool} (hν : ν.length ≤ h) (hκ : κ.length ≤ h)
    (he : pre h ν = pre h κ) : ν = κ := by
  have s1 := sz_pos (h - ν.length)
  have s2 := sz_pos (h - κ.length)
  have p1 : ν <+: κ := (prefix_iff ν κ h hν hκ).2 ⟨by omega, by omega⟩
  have p2 : κ <+: ν := (prefix_iff κ ν h hκ hν).2 ⟨by omega, by omega⟩
  exact p1.eq_of_length (le_antisymm p1.length_le p2.length_le)

/-! ## Colours of the tree edges -/

/-- Colour of the tree edge entering the node `ν` (for `ν = []` a dummy value). -/
def cl (ν : List Bool) : ℕ := (2 + ν.length + ν.count true) % 3

lemma cl_lt (ν : List Bool) : cl ν < 3 := Nat.mod_lt _ (by norm_num)

lemma cl_concat (ν : List Bool) (x : Bool) :
    cl (ν ++ [x]) = (cl ν + 1 + if x then 1 else 0) % 3 := by
  unfold cl; cases x <;> simp [List.count_append] <;> omega

lemma cl_concat_ne (ν : List Bool) (x : Bool) : cl (ν ++ [x]) ≠ cl ν := by
  have := cl_lt ν
  rw [cl_concat]; cases x <;> simp <;> omega

lemma tt_nodes {h : ℕ} (ν μ : List Bool) (x y : Bool) (hν : (ν ++ [x]).length ≤ h)
    (hμ : (μ ++ [y]).length ≤ h) (hc : cl (μ ++ [y]) = cl (ν ++ [x]))
    (hne : ¬ (μ = ν ∧ y = x)) :
    pre h μ ≠ pre h ν ∧ pre h μ ≠ pre h (ν ++ [x]) ∧ pre h (μ ++ [y]) ≠ pre h ν ∧
    pre h (μ ++ [y]) ≠ pre h (ν ++ [x]) ∧
    (pre h ν < pre h μ ∧ pre h μ < pre h (ν ++ [x]) ↔
      pre h ν < pre h (μ ++ [y]) ∧ pre h (μ ++ [y]) < pre h (ν ++ [x])) := by
  have hν' := hν
  have hμ' := hμ
  simp only [List.length_append, List.length_singleton] at hν' hμ'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have := pre_inj (by omega) (by omega) he
    subst this
    apply hne
    refine ⟨rfl, ?_⟩
    have hc' := hc
    have := cl_lt μ
    rw [cl_concat, cl_concat] at hc'
    cases x <;> cases y <;> simp at hc' ⊢ <;> omega
  · intro he
    have := pre_inj (by omega) hν he
    subst this
    exact cl_concat_ne _ _ hc
  · intro he
    have := pre_inj hμ (by omega) he
    subst this
    exact cl_concat_ne _ _ hc.symm
  · intro he
    have := pre_inj hμ hν he
    obtain ⟨h1, h2⟩ := List.append_inj' this rfl
    simp at h2
    exact hne ⟨h1, h2⟩
  · have hl : ν.length < h := by omega
    cases x
    · rw [pre_concat ν h false hl]; simp; omega
    · rw [pre_concat ν h true hl]
      have hf := pre_concat ν h false hl
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hf ⊢
      have A := prefix_iff (ν ++ [false]) μ h (by simp; omega) (by omega)
      have Bq := prefix_iff (ν ++ [false]) (μ ++ [y]) h (by simp; omega) hμ
      simp only [List.length_append, List.length_singleton, hf] at A Bq
      have e : h - (ν.length + 1) = h - ν.length - 1 := by omega
      rw [e] at A Bq
      have key : ν ++ [false] <+: μ ↔ ν ++ [false] <+: μ ++ [y] := by
        rw [List.prefix_concat_iff]
        constructor
        · exact Or.inr
        · rintro (he | he)
          · obtain ⟨h1, h2⟩ := List.append_inj' he rfl
            subst h1
            simp at h2
            subst h2
            rw [cl_concat, cl_concat] at hc
            simp at hc
            omega
          · exact he
      rw [A, Bq] at key
      constructor
      · intro hh; have := key.1 ⟨by omega, by omega⟩; omega
      · intro hh; have := key.2 ⟨by omega, by omega⟩; omega

/-! ## Positions -/

lemma lex_lt {P Q o o' N : ℕ} (ho : o < N) (ho' : o' < N) :
    P * N + o < Q * N + o' ↔ P < Q ∨ (P = Q ∧ o < o') := by
  constructor
  · intro hlt
    rcases lt_trichotomy P Q with hpq | rfl | hpq
    · exact Or.inl hpq
    · right; exact ⟨rfl, by omega⟩
    · exfalso
      have : (Q + 1) * N ≤ P * N := Nat.mul_le_mul_right _ hpq
      rw [add_mul] at this; omega
  · rintro (hpq | ⟨rfl, h⟩)
    · have : (P + 1) * N ≤ Q * N := Nat.mul_le_mul_right _ hpq
      rw [add_mul] at this; omega
    · omega

section
variable {B : Type} (h : ℕ) (ℓ : B → ℕ) (N : ℕ)

def blk (v : TVert h B) : ℕ := pre h v.1.1

def off (v : TVert h B) : ℕ := if v.1.1.length % 2 = 0 then ℓ v.2 else N - 1 - ℓ v.2

def pos (v : TVert h B) : ℕ := blk h v * N + off h ℓ N v

variable {h ℓ N}

lemma off_lt (hN : ∀ b, ℓ b < N) (v : TVert h B) : off h ℓ N v < N := by
  have := hN v.2
  unfold off; split_ifs <;> omega

lemma pos_lt_iff (hN : ∀ b, ℓ b < N) (v w : TVert h B) :
    pos h ℓ N v < pos h ℓ N w ↔
      blk h v < blk h w ∨ (blk h v = blk h w ∧ off h ℓ N v < off h ℓ N w) :=
  lex_lt (off_lt hN v) (off_lt hN w)

lemma blk_inj {v w : TVert h B} (he : blk h v = blk h w) : v.1 = w.1 :=
  Subtype.ext (pre_inj v.1.2 w.1.2 he)

lemma pos_inj (hℓ : Function.Injective ℓ) (hN : ∀ b, ℓ b < N) :
    Function.Injective (pos h ℓ N) := by
  intro v w he
  have h1 := pos_lt_iff hN v w
  have h2 := pos_lt_iff hN w v
  have hb : blk h v = blk h w := by omega
  have ho : off h ℓ N v = off h ℓ N w := by omega
  have e1 := blk_inj hb
  have := hN v.2
  have := hN w.2
  unfold off at ho
  rw [e1] at ho
  have e2 : ℓ v.2 = ℓ w.2 := by split_ifs at ho <;> omega
  exact Prod.ext e1 (hℓ e2)

/-! ## Edges -/

def IsTree (a b : TVert h B) : Prop := a.2 = b.2 ∧ ∃ x, b.1.1 = a.1.1 ++ [x]

def IsPage {P : Type} (E : P → B → B → Prop) (leaf : P → List Bool) (a b : TVert h B) : Prop :=
  a.1 = b.1 ∧ ∃ p, leaf p = a.1.1 ∧ (E p a.2 b.2 ∨ E p b.2 a.2)

lemma adj_cases {P : Type} (E : P → B → B → Prop) (leaf : P → List Bool) {a b : TVert h B}
    (hab : (treeGraph h E leaf).Adj a b) :
    IsTree a b ∨ IsTree b a ∨ IsPage E leaf a b := by
  rw [treeGraph, SimpleGraph.fromRel_adj] at hab
  obtain ⟨_, hr | hr⟩ := hab
  · rcases hr with hr | ⟨h1, p, hp, he⟩
    · exact Or.inl hr
    · exact Or.inr (Or.inr ⟨h1, p, hp, Or.inl he⟩)
  · rcases hr with hr | ⟨h1, p, hp, he⟩
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨h1.symm, p, by rw [hp, h1], Or.inr he⟩)

/-- The colour of the pair `{v, w}`. -/
def gc (v w : TVert h B) : ℕ :=
  if v.1 = w.1 then (cl v.1.1 + 1) % 3
  else if w.1.1.length < v.1.1.length then cl v.1.1
  else if v.1.1.length < w.1.1.length then cl w.1.1 else 0

lemma gc_symm (v w : TVert h B) : gc v w = gc w v := by
  unfold gc
  by_cases h1 : v.1 = w.1
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Ne.symm h1, ↓reduceIte]
    split_ifs <;> omega

lemma gc_lt (v w : TVert h B) : gc v w < 3 := by
  unfold gc
  have := cl_lt v.1.1
  have := cl_lt w.1.1
  split_ifs <;> omega

lemma gc_tree {a b : TVert h B} (ht : IsTree a b) : gc a b = cl b.1.1 := by
  obtain ⟨_, x, hx⟩ := ht
  have hl : b.1.1.length = a.1.1.length + 1 := by rw [hx]; simp
  have hne : a.1 ≠ b.1 := fun he => by rw [he] at hl; omega
  unfold gc
  have h3 : ¬ a.1.1.length > b.1.1.length := by omega
  have h4 : a.1.1.length < b.1.1.length := by omega
  simp only [hne, h3, h4, ↓reduceIte]

lemma gc_page {P : Type} {E : P → B → B → Prop} {leaf : P → List Bool} {a b : TVert h B}
    (hp : IsPage E leaf a b) : gc a b = (cl a.1.1 + 1) % 3 := by
  unfold gc; simp only [hp.1, ↓reduceIte]

/-! ## Separation -/

/-- `c` lies strictly between `a` and `b` and `d` strictly outside. -/
def Bad (a b c d : TVert h B) : Prop :=
  ((pos h ℓ N a < pos h ℓ N c ∧ pos h ℓ N c < pos h ℓ N b) ∨
    (pos h ℓ N b < pos h ℓ N c ∧ pos h ℓ N c < pos h ℓ N a)) ∧
  ((pos h ℓ N d < pos h ℓ N a ∧ pos h ℓ N d < pos h ℓ N b) ∨
    (pos h ℓ N a < pos h ℓ N d ∧ pos h ℓ N b < pos h ℓ N d))

def Sep (a b c d : TVert h B) : Prop :=
  ¬ Bad (ℓ := ℓ) (N := N) a b c d ∧ ¬ Bad (ℓ := ℓ) (N := N) a b d c

lemma sep_swap1 {a b c d : TVert h B} (hs : Sep (ℓ := ℓ) (N := N) b a c d) :
    Sep (ℓ := ℓ) (N := N) a b c d := by
  unfold Sep Bad at *; omega

lemma sep_swap2 {a b c d : TVert h B} (hs : Sep (ℓ := ℓ) (N := N) a b d c) :
    Sep (ℓ := ℓ) (N := N) a b c d := ⟨hs.2, hs.1⟩

lemma tree_off (hN : ∀ b, ℓ b < N) {a b : TVert h B} (ht : IsTree a b) :
    off h ℓ N b = N - 1 - off h ℓ N a := by
  obtain ⟨h2, x, hx⟩ := ht
  have := hN a.2
  unfold off; rw [hx, ← h2]; simp only [List.length_append, List.length_singleton]
  split_ifs <;> omega

lemma tree_blk {a b : TVert h B} (ht : IsTree a b) : blk h a < blk h b := by
  obtain ⟨_, x, hx⟩ := ht
  have hb := b.1.2
  rw [hx] at hb
  simp only [List.length_append, List.length_singleton] at hb
  unfold blk; rw [hx, pre_concat _ _ _ (by omega)]; omega

lemma sep_TT (hN : ∀ b, ℓ b < N) {a b c d : TVert h B} (h1 : IsTree a b) (h2 : IsTree c d)
    (hc : cl b.1.1 = cl d.1.1) : Sep (ℓ := ℓ) (N := N) a b c d := by
  have o1 := tree_off hN h1
  have o2 := tree_off hN h2
  have b1 := tree_blk h1
  have b2 := tree_blk h2
  have := off_lt hN a; have := off_lt hN b; have := off_lt hN c; have := off_lt hN d
  obtain ⟨_, x, hx⟩ := h1
  obtain ⟨_, y, hy⟩ := h2
  unfold Sep Bad
  simp only [pos_lt_iff hN]
  by_cases hs : c.1.1 = a.1.1 ∧ y = x
  · have e1 : blk h c = blk h a := by unfold blk; rw [hs.1]
    have e2 : blk h d = blk h b := by unfold blk; rw [hy, hx, hs.1, hs.2]
    omega
  · have hb := b.1.2
    have hd := d.1.2
    rw [hx] at hb hc
    rw [hy] at hd hc
    have := tt_nodes (h := h) a.1.1 c.1.1 x y hb hd hc.symm hs
    have e1 : blk h a = pre h a.1.1 := rfl
    have e2 : blk h b = pre h (a.1.1 ++ [x]) := by unfold blk; rw [hx]
    have e3 : blk h c = pre h c.1.1 := rfl
    have e4 : blk h d = pre h (c.1.1 ++ [y]) := by unfold blk; rw [hy]
    omega

lemma sep_TP {P : Type} {E : P → B → B → Prop} {leaf : P → List Bool}
    (hlen : ∀ p, (leaf p).length = h) (hN : ∀ b, ℓ b < N) {a b c d : TVert h B}
    (h1 : IsTree a b) (h2 : IsPage E leaf c d)
    (hc : cl b.1.1 = (cl c.1.1 + 1) % 3) : Sep (ℓ := ℓ) (N := N) a b c d := by
  have b1 := tree_blk h1
  obtain ⟨hcd, p, hp, _⟩ := h2
  have e1 : blk h c = blk h d := by unfold blk; rw [hcd]
  have hlc : c.1.1.length = h := by rw [← hp, hlen]
  obtain ⟨_, x, hx⟩ := h1
  have hb := b.1.2
  rw [hx] at hb
  simp only [List.length_append, List.length_singleton] at hb
  have n1 : blk h c ≠ blk h a := fun he => by
    have := congrArg (fun v => v.1.length) (blk_inj he); omega
  have n2 : blk h c ≠ blk h b := fun he => by
    have := blk_inj he
    rw [this] at hc
    have := cl_lt b.1.1
    omega
  unfold Sep Bad
  simp only [pos_lt_iff hN]
  omega

lemma sep_PT {P : Type} {E : P → B → B → Prop} {leaf : P → List Bool}
    (hlen : ∀ p, (leaf p).length = h) (hN : ∀ b, ℓ b < N) {a b c d : TVert h B}
    (h1 : IsPage E leaf a b) (h2 : IsTree c d)
    (hc : (cl a.1.1 + 1) % 3 = cl d.1.1) : Sep (ℓ := ℓ) (N := N) a b c d := by
  obtain ⟨hab, p, hp, _⟩ := h1
  have e1 : blk h a = blk h b := by unfold blk; rw [hab]
  have hla : a.1.1.length = h := by rw [← hp, hlen]
  obtain ⟨_, x, hx⟩ := h2
  have hd := d.1.2
  rw [hx] at hd
  simp only [List.length_append, List.length_singleton] at hd
  have n1 : blk h c ≠ blk h a := fun he => by
    have := congrArg (fun v => v.1.length) (blk_inj he); omega
  have n2 : blk h d ≠ blk h a := fun he => by
    have := blk_inj he
    rw [this] at hc
    have := cl_lt a.1.1
    omega
  unfold Sep Bad
  simp only [pos_lt_iff hN]
  omega

lemma page_sep {P : Type} {E : P → B → B → Prop}
    (hpage : ∀ p a b c d, (E p a b ∨ E p b a) → (E p c d ∨ E p d c) →
      ¬ (ℓ a < ℓ c ∧ ℓ c < ℓ b ∧ ℓ b < ℓ d))
    (p : P) {a b c d : B} (hab : E p a b ∨ E p b a) (hcd : E p c d ∨ E p d c) :
    ¬ ((ℓ a < ℓ c ∧ ℓ c < ℓ b ∨ ℓ b < ℓ c ∧ ℓ c < ℓ a) ∧
      (ℓ d < ℓ a ∧ ℓ d < ℓ b ∨ ℓ a < ℓ d ∧ ℓ b < ℓ d)) := by
  rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
  · exact hpage p d c a b hcd.symm hab ⟨h3, h1, h2⟩
  · exact hpage p a b c d hab hcd ⟨h1, h2, h4⟩
  · exact hpage p d c b a hcd.symm hab.symm ⟨h4, h1, h2⟩
  · exact hpage p b a c d hab.symm hcd ⟨h1, h2, h3⟩

lemma sep_PP {P : Type} {E : P → B → B → Prop} {leaf : P → List Bool}
    (hinj : Function.Injective leaf)
    (hpage : ∀ p a b c d, (E p a b ∨ E p b a) → (E p c d ∨ E p d c) →
      ¬ (ℓ a < ℓ c ∧ ℓ c < ℓ b ∧ ℓ b < ℓ d))
    (hN : ∀ b, ℓ b < N) {a b c d : TVert h B}
    (h1 : IsPage E leaf a b) (h2 : IsPage E leaf c d) : Sep (ℓ := ℓ) (N := N) a b c d := by
  obtain ⟨hab, p, hp, ep⟩ := h1
  obtain ⟨hcd, q, hq, eq⟩ := h2
  have e1 : blk h a = blk h b := by unfold blk; rw [hab]
  have e2 : blk h c = blk h d := by unfold blk; rw [hcd]
  unfold Sep Bad
  simp only [pos_lt_iff hN]
  by_cases hl : a.1.1 = c.1.1
  · have hpq : p = q := hinj (by rw [hp, hq, hl])
    subst hpq
    have e3 : blk h a = blk h c := by unfold blk; rw [hl]
    have s1 := page_sep hpage p ep eq
    have s2 := page_sep hpage p ep eq.symm
    have := hN a.2; have := hN b.2; have := hN c.2; have := hN d.2
    have lb : b.1.1.length = a.1.1.length := by rw [hab]
    have lc : c.1.1.length = a.1.1.length := by rw [hl]
    have ld : d.1.1.length = a.1.1.length := by rw [← hcd, hl]
    unfold off
    rw [lb, lc, ld]
    split_ifs <;> omega
  · have n : blk h a ≠ blk h c := fun he => hl (congrArg Subtype.val (blk_inj he))
    omega

end

end QueueByStack.TreeStack

namespace QueueByStack

open TreeStack in
/-- If every page is non-crossing in the base order `ℓ`, and the pages sit at distinct leaves
of the binary tree of height `h`, then the tree of copies has a 3-stack layout. -/
theorem treeGraph_hasStackLayout {B P : Type} (h : ℕ) (E : P → B → B → Prop)
    (leaf : P → List Bool) (hlen : ∀ p, (leaf p).length = h) (hinj : Function.Injective leaf)
    (ℓ : B → ℕ) (hℓ : Function.Injective ℓ) (N : ℕ) (hN : ∀ b, ℓ b < N)
    (hpage : ∀ p a b c d, (E p a b ∨ E p b a) → (E p c d ∨ E p d c) →
      ¬ (ℓ a < ℓ c ∧ ℓ c < ℓ b ∧ ℓ b < ℓ d)) :
    HasStackLayout (treeGraph h E leaf) 3 := by
  have key : ∀ a b c d : TVert h B, (treeGraph h E leaf).Adj a b →
      (treeGraph h E leaf).Adj c d → gc a b = gc c d → Sep (ℓ := ℓ) (N := N) a b c d := by
    intro a b c d hab hcd hcol
    rcases adj_cases E leaf hab with t1 | t1 | t1 <;>
      rcases adj_cases E leaf hcd with t2 | t2 | t2
    · rw [gc_tree t1, gc_tree t2] at hcol
      exact sep_TT hN t1 t2 hcol
    · rw [gc_tree t1, gc_symm c d, gc_tree t2] at hcol
      exact sep_swap2 (sep_TT hN t1 t2 hcol)
    · rw [gc_tree t1, gc_page t2] at hcol
      exact sep_TP hlen hN t1 t2 hcol
    · rw [gc_symm a b, gc_tree t1, gc_tree t2] at hcol
      exact sep_swap1 (sep_TT hN t1 t2 hcol)
    · rw [gc_symm a b, gc_tree t1, gc_symm c d, gc_tree t2] at hcol
      exact sep_swap1 (sep_swap2 (sep_TT hN t1 t2 hcol))
    · rw [gc_symm a b, gc_tree t1, gc_page t2] at hcol
      exact sep_swap1 (sep_TP hlen hN t1 t2 hcol)
    · rw [gc_page t1, gc_tree t2] at hcol
      exact sep_PT hlen hN t1 t2 hcol
    · rw [gc_page t1, gc_symm c d, gc_tree t2] at hcol
      exact sep_swap2 (sep_PT hlen hN t1 t2 hcol)
    · exact sep_PP hinj hpage hN t1 t2
  refine ⟨pos h ℓ N, Sym2.lift ⟨gc, gc_symm⟩, pos_inj hℓ hN, ?_, ?_⟩
  · intro e _
    induction e using Sym2.ind with
    | _ v w => simp only [Sym2.lift_mk]; exact gc_lt v w
  · intro a b c d hab hcd hcol hx
    simp only [Sym2.lift_mk] at hcol
    exact (key a b c d hab hcd hcol).1 ⟨Or.inl ⟨hx.1, hx.2.1⟩, Or.inr ⟨by omega, hx.2.2⟩⟩

end QueueByStack
