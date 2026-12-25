import conjectures.infinite_chess_undecidable.Rules

/-!
# The game of the tower, without chess

The tower is a list of slabs. A king walks down the strip (`.s`) and changes two counters; at some slabs he
may go over to a lane: `.a` leads back to the start of a loop, `.b` past a block, `.r` back to the start.
-/

namespace InfiniteChess
open Relation

/-- The two counters. -/
abbrev Cnt := ℕ × ℕ

/-- The kinds of slabs. -/
inductive Slab
  | xm | yp | xz | xp | ym | yz | mate | loopS | loopE | blockS | blockE | last
  deriving DecidableEq

/-- What the strip of a slab does with the counters. -/
def eff : Slab → Cnt → Cnt → Prop
  | .xm, v, v' => v.1 = v'.1 + 1 ∧ v'.2 = v.2
  | .xp, v, v' => v'.1 = v.1 + 1 ∧ v'.2 = v.2
  | .ym, v, v' => v.2 = v'.2 + 1 ∧ v'.1 = v.1
  | .yp, v, v' => v'.2 = v.2 + 1 ∧ v'.1 = v.1
  | .xz, v, v' => v.1 = 0 ∧ v' = v
  | .yz, v, v' => v.2 = 0 ∧ v' = v
  | .mate, _, _ => False
  | .last, _, _ => False
  | _, v, v' => v' = v

inductive Port
  | s | a | b | r
  deriving DecidableEq

/-- The king stands between the slabs `i - 1` and `i` of a tower, in the strip or in a lane. -/
structure Mac where
  i : ℕ
  p : Port
  v : Cnt

/-- One step in the tower `tw`. -/
inductive Go (tw : List Slab) : Mac → Mac → Prop
  | strip (i k v v') : tw[i]? = some k → eff k v v' → Go tw ⟨i, .s, v⟩ ⟨i + 1, .s, v'⟩
  | up (i k v) : tw[i]? = some k → k ≠ .loopS → k ≠ .loopE → Go tw ⟨i + 1, .a, v⟩ ⟨i, .a, v⟩
  | again (i v) : tw[i]? = some .loopS → Go tw ⟨i + 1, .a, v⟩ ⟨i + 1, .s, v⟩
  | back (i v) : tw[i]? = some .loopE → Go tw ⟨i, .s, v⟩ ⟨i, .a, v⟩
  | past (i k v) : tw[i]? = some k → k ≠ .blockS → k ≠ .blockE → Go tw ⟨i, .b, v⟩ ⟨i + 1, .b, v⟩
  | skip (i v) : tw[i]? = some .blockS → Go tw ⟨i, .s, v⟩ ⟨i + 1, .b, v⟩
  | join (i v) : tw[i]? = some .blockE → Go tw ⟨i, .b, v⟩ ⟨i + 1, .s, v⟩
  | home (i k v) : tw[i]? = some k → k ≠ .last → Go tw ⟨i + 1, .r, v⟩ ⟨i, .r, v⟩
  | turn (i v) : tw[i]? = some .last → Go tw ⟨i, .s, v⟩ ⟨i, .r, v⟩

/-! ### Programs for the strip -/

inductive Pr
  | op (k : Slab)
  | seq (p q : Pr)
  | loop (p : Pr)
  | opt (p : Pr)

def Pr.code : Pr → List Slab
  | .op k => [k]
  | .seq p q => p.code ++ q.code
  | .loop p => .loopS :: (p.code ++ [.loopE])
  | .opt p => .blockS :: (p.code ++ [.blockE])

/-- What a program does with the counters. -/
def Pr.rel : Pr → Cnt → Cnt → Prop
  | .op k => eff k
  | .seq p q => fun v v' => ∃ u, p.rel v u ∧ q.rel u v'
  | .loop p => TransGen p.rel
  | .opt p => fun v v' => v' = v ∨ p.rel v v'

/-- Only slabs that change counters are used as `op`; no loop in a loop, no block in a block. -/
def Pr.plain : Pr → Prop
  | .op k => k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last]
  | .seq p q => p.plain ∧ q.plain
  | _ => False

def Pr.ok : Pr → Prop
  | .op k => k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last]
  | .seq p q => p.ok ∧ q.ok
  | .loop p => p.plain
  | .opt _ => False

def Pr.good : Pr → Prop
  | .op k => k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last]
  | .seq p q => p.good ∧ q.good
  | .loop p => p.plain
  | .opt p => p.ok

theorem Pr.plain_code {p : Pr} (h : p.plain) :
    ∀ k ∈ p.code, k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last] := by
  induction p with
  | op k => intro k' hk'; rw [Pr.code, List.mem_singleton] at hk'; subst hk'; exact h
  | seq p q hp hq =>
    intro k hk
    rw [Pr.code, List.mem_append] at hk
    exact hk.elim (hp h.1 k) (hq h.2 k)
  | loop p => exact absurd h (by simp [Pr.plain])
  | opt p => exact absurd h (by simp [Pr.plain])

theorem Pr.ok_code {p : Pr} (h : p.ok) : ∀ k ∈ p.code, k ∉ [Slab.blockS, .blockE, .last] := by
  induction p with
  | op k =>
    intro k' hk'; rw [Pr.code, List.mem_singleton] at hk'; subst hk'
    simp only [Pr.ok, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    tauto
  | seq p q hp hq =>
    intro k hk
    rw [Pr.code, List.mem_append] at hk
    exact hk.elim (hp h.1 k) (hq h.2 k)
  | loop p =>
    intro k hk
    rw [Pr.code, List.mem_cons, List.mem_append, List.mem_singleton] at hk
    rcases hk with rfl | hk | rfl
    · decide
    · have := Pr.plain_code h k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
      tauto
    · decide
  | opt p => exact absurd h (by simp [Pr.ok])

theorem Pr.good_code {p : Pr} (h : p.good) : Slab.last ∉ p.code := by
  induction p with
  | op k =>
    rw [Pr.code, List.mem_singleton]; rintro rfl; simp [Pr.good] at h
  | seq p q hp hq => rw [Pr.code, List.mem_append]; exact fun hk => hk.elim (hp h.1) (hq h.2)
  | loop p =>
    rw [Pr.code, List.mem_cons, List.mem_append, List.mem_singleton]
    rintro (hk | hk | hk)
    · simp at hk
    · exact Pr.plain_code h _ hk (by simp)
    · simp at hk
  | opt p =>
    rw [Pr.code, List.mem_cons, List.mem_append, List.mem_singleton]
    rintro (hk | hk | hk)
    · simp at hk
    · exact Pr.ok_code h _ hk (by simp)
    · simp at hk

/-- The code `l` stands in the tower `tw` from the slab `i` on. -/
def Sits (tw l : List Slab) (i : ℕ) : Prop := ∀ j k, l[j]? = some k → tw[i + j]? = some k

theorem Sits.left {tw l l' : List Slab} {i : ℕ} (h : Sits tw (l ++ l') i) : Sits tw l i := by
  intro j k hj
  refine h j k ?_
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]

theorem Sits.right {tw l l' : List Slab} {i : ℕ} (h : Sits tw (l ++ l') i) : Sits tw l' (i + l.length) := by
  intro j k hj
  rw [add_assoc]
  refine h _ k ?_
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj]

theorem Sits.head {tw l : List Slab} {k : Slab} {i : ℕ} (h : Sits tw (k :: l) i) : tw[i]? = some k := h 0 k rfl

theorem Sits.tail {tw l : List Slab} {k : Slab} {i : ℕ} (h : Sits tw (k :: l) i) : Sits tw l (i + 1) := by
  intro j k' hj
  rw [add_assoc, add_comm 1 j]
  exact h (j + 1) k' (by simpa using hj)

/-! ### What the program does, White can do -/

theorem up_lane {tw l : List Slab} {i : ℕ} (h : Sits tw l i) (hl : ∀ k ∈ l, k ≠ .loopS ∧ k ≠ .loopE) (v : Cnt) :
    ReflTransGen (Go tw) ⟨i + l.length, .a, v⟩ ⟨i, .a, v⟩ := by
  induction l using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton l k ih =>
    have h1 := h.right.head
    have h2 := hl k (by simp)
    rw [List.length_append, List.length_singleton, ← add_assoc]
    exact .head (.up _ k v h1 h2.1 h2.2) (ih h.left fun k' hk' => hl k' (by simp [hk']))

theorem past_lane {tw l : List Slab} : ∀ {i : ℕ}, Sits tw l i → (∀ k ∈ l, k ≠ .blockS ∧ k ≠ .blockE) → ∀ v : Cnt,
    ReflTransGen (Go tw) ⟨i, .b, v⟩ ⟨i + l.length, .b, v⟩ := by
  induction l with
  | nil => intro i _ _ v; exact .refl
  | cons k l ih =>
    intro i h hl v
    have h2 := hl k (by simp)
    have := ih h.tail (fun k' hk' => hl k' (by simp [hk'])) v
    rw [List.length_cons, show i + (l.length + 1) = i + 1 + l.length by omega]
    exact .head (.past _ k v h.head h2.1 h2.2) this

theorem home_lane {tw : List Slab} : ∀ i, (∀ j < i, ∃ k, tw[j]? = some k ∧ k ≠ .last) → ∀ v : Cnt,
    ReflTransGen (Go tw) ⟨i, .r, v⟩ ⟨0, .r, v⟩ := by
  intro i
  induction i with
  | zero => intro _ v; exact .refl
  | succ i ih =>
    intro h v
    obtain ⟨k, h1, h2⟩ := h i (by omega)
    exact .head (.home _ k v h1 h2) (ih (fun j hj => h j (by omega)) v)

theorem Pr.run {tw : List Slab} : ∀ {p : Pr} {i : ℕ} {v v' : Cnt}, p.good → Sits tw p.code i → p.rel v v' →
    ReflTransGen (Go tw) ⟨i, .s, v⟩ ⟨i + p.code.length, .s, v'⟩ := by
  intro p
  induction p with
  | op k => intro i v v' _ h hr; exact .single (.strip _ k _ _ h.head hr)
  | seq p q hp hq =>
    intro i v v' hg h ⟨u, h1, h2⟩
    rw [Pr.code, List.length_append, ← add_assoc]
    exact (hp hg.1 h.left h1).trans (hq hg.2 h.right h2)
  | loop p ih =>
    intro i v v' hg h hr
    have hpl := Pr.plain_code hg
    have hg' : p.good := by
      clear ih h hr hpl
      induction p with
      | op k => exact hg
      | seq p q hp hq => exact ⟨hp hg.1, hq hg.2⟩
      | loop p => simp [Pr.good, Pr.plain] at hg
      | opt p => simp [Pr.good, Pr.plain] at hg
    have hE : tw[i + 1 + p.code.length]? = some .loopE := h.tail.right.head
    have body : ∀ u u', p.rel u u' → ReflTransGen (Go tw) ⟨i + 1, .s, u⟩ ⟨i + 1 + p.code.length, .s, u'⟩ :=
      fun u u' hu => ih hg' h.tail.left hu
    have start : ReflTransGen (Go tw) ⟨i, .s, v⟩ ⟨i + 1, .s, v⟩ := .single (.strip _ _ _ _ h.head rfl)
    have round : ReflTransGen (Go tw) ⟨i + 1, .s, v⟩ ⟨i + 1 + p.code.length, .s, v'⟩ := by
      have hr' : TransGen p.rel v v' := hr
      clear hr
      induction hr' with
      | single h1 => exact body _ _ h1
      | tail _ h2 ih' =>
        refine ih'.trans (.head (.back _ _ hE) ?_)
        refine (up_lane h.tail.left (fun k hk => ?_) _).trans (.head (.again _ _ h.head) (body _ _ h2))
        have := hpl k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
        exact ⟨this.1, this.2.1⟩
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton,
      show i + (p.code.length + 1 + 1) = i + 1 + p.code.length + 1 by omega]
    exact (start.trans round).tail (.strip _ _ _ _ hE rfl)
  | opt p ih =>
    intro i v v' hg h hr
    have hpl := Pr.ok_code hg
    have hg' : p.good := by
      clear ih h hr hpl
      induction p with
      | op k => exact hg
      | seq p q hp hq => exact ⟨hp hg.1, hq hg.2⟩
      | loop p => exact hg
      | opt p => simp [Pr.good, Pr.ok] at hg
    have hE : tw[i + 1 + p.code.length]? = some .blockE := h.tail.right.head
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton,
      show i + (p.code.length + 1 + 1) = i + 1 + p.code.length + 1 by omega]
    rcases hr with rfl | hr
    · refine .head (.skip _ _ h.head) ((past_lane h.tail.left (fun k hk => ?_) _).tail (.join _ _ hE))
      have := hpl k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      exact ⟨this.1, this.2.1⟩
    · exact .head (.strip _ _ _ _ h.head rfl) ((ih hg' h.tail.left hr).tail (.strip _ _ _ _ hE rfl))

/-! ### White can do nothing else -/

def Pr.post (p : Pr) (E : Cnt → Prop) (v' : Cnt) : Prop := ∃ v, E v ∧ p.rel v v'

def Pr.again (p : Pr) (E : Cnt → Prop) (v : Cnt) : Prop := ∃ u, E u ∧ ReflTransGen p.rel u v

/-- Where the king can be inside the program, and with which counters, if he comes in with counters in `E`. -/
def Pr.At : Pr → (Cnt → Prop) → ℕ → Port → Cnt → Prop
  | .op _, E, j, q, v => j = 0 ∧ q = .s ∧ E v
  | .seq p p', E, j, q, v => p.At E j q v ∨ ∃ j', j = p.code.length + j' ∧ p'.At (p.post E) j' q v
  | .loop p, E, j, q, v => (j = 0 ∧ q = .s ∧ E v) ∨ (∃ j', j = j' + 1 ∧ p.At (p.again E) j' q v) ∨
      (j = p.code.length + 1 ∧ q = .s ∧ p.post (p.again E) v) ∨
      (0 < j ∧ j ≤ p.code.length + 1 ∧ q = .a ∧ p.post (p.again E) v)
  | .opt p, E, j, q, v => (j = 0 ∧ q = .s ∧ E v) ∨ (∃ j', j = j' + 1 ∧ p.At E j' q v) ∨
      (j = p.code.length + 1 ∧ q = .s ∧ p.post E v) ∨ (0 < j ∧ j ≤ p.code.length + 1 ∧ q = .b ∧ E v)

theorem Pr.at_start {p : Pr} : ∀ {E : Cnt → Prop} {v : Cnt}, E v → p.At E 0 .s v := by
  induction p with
  | op k => intro E v h; exact ⟨rfl, rfl, h⟩
  | seq p q hp hq => intro E v h; exact Or.inl (hp h)
  | loop p ih => intro E v h; exact Or.inl ⟨rfl, rfl, h⟩
  | opt p ih => intro E v h; exact Or.inl ⟨rfl, rfl, h⟩

theorem Pr.at_le {p : Pr} : ∀ {E : Cnt → Prop} {j : ℕ} {q : Port} {v : Cnt}, p.At E j q v →
    j ≤ p.code.length ∧ q ≠ .r := by
  induction p with
  | op k => rintro E j q v ⟨rfl, rfl, -⟩; simp [Pr.code]
  | seq p p' hp hq =>
    rintro E j q v (h | ⟨j', rfl, h⟩)
    · have := hp h; rw [Pr.code, List.length_append]; exact ⟨by omega, this.2⟩
    · have := hq h; rw [Pr.code, List.length_append]; exact ⟨by omega, this.2⟩
  | loop p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j q v (⟨rfl, rfl, -⟩ | ⟨j', rfl, h⟩ | ⟨rfl, rfl, -⟩ | ⟨-, h, rfl, -⟩)
    · simp
    · have := ih h; exact ⟨by omega, this.2⟩
    · simp
    · exact ⟨by omega, by simp⟩
  | opt p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j q v (⟨rfl, rfl, -⟩ | ⟨j', rfl, h⟩ | ⟨rfl, rfl, -⟩ | ⟨-, h, rfl, -⟩)
    · simp
    · have := ih h; exact ⟨by omega, this.2⟩
    · simp
    · exact ⟨by omega, by simp⟩

theorem Pr.again_of_post {p : Pr} {E : Cnt → Prop} {v : Cnt} (h : p.post (p.again E) v) : p.again E v := by
  obtain ⟨u, ⟨w, h1, h2⟩, h3⟩ := h
  exact ⟨w, h1, h2.tail h3⟩

theorem Pr.loop_post {p : Pr} {E : Cnt → Prop} {v : Cnt} (h : p.post (p.again E) v) : (Pr.loop p).post E v := by
  obtain ⟨u, ⟨w, h1, h2⟩, h3⟩ := h
  exact ⟨w, h1, TransGen.tail' h2 h3⟩

theorem Go.strip_inv {tw : List Slab} {i : ℕ} {v : Cnt} {m : Mac} {k : Slab} (h : Go tw ⟨i, .s, v⟩ m)
    (hk : tw[i]? = some k) (h1 : k ≠ .loopE) (h2 : k ≠ .blockS) (h3 : k ≠ .last) :
    ∃ v', m = ⟨i + 1, .s, v'⟩ ∧ eff k v v' := by
  cases h with
  | strip _ k' _ v' h4 h5 => rw [hk] at h4; obtain rfl := Option.some.inj h4; exact ⟨v', rfl, h5⟩
  | back _ _ h4 => rw [hk] at h4; exact absurd (Option.some.inj h4) h1
  | skip _ _ h4 => rw [hk] at h4; exact absurd (Option.some.inj h4) h2
  | turn _ _ h4 => rw [hk] at h4; exact absurd (Option.some.inj h4) h3

theorem Pr.stay {tw : List Slab} : ∀ {p : Pr} {i j : ℕ} {E : Cnt → Prop} {q : Port} {v : Cnt} {m : Mac},
    p.good → Sits tw p.code i → p.At E j q v → Go tw ⟨i + j, q, v⟩ m →
    (∃ j' q' v', m = ⟨i + j', q', v'⟩ ∧ p.At E j' q' v') ∨
      ∃ v', m = ⟨i + p.code.length, .s, v'⟩ ∧ p.post E v' := by
  intro p
  induction p with
  | op k =>
    rintro i j E q v m hg h ⟨rfl, rfl, hE⟩ hm
    have hg' : k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last] := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
    obtain ⟨v', rfl, h2⟩ := hm.strip_inv h.head hg'.2.1 hg'.2.2.1 hg'.2.2.2.2
    exact Or.inr ⟨v', rfl, v, hE, h2⟩
  | seq p p' hp hq =>
    rintro i j E q v m hg h (h1 | ⟨j', rfl, h1⟩) hm
    · rcases hp hg.1 h.left h1 hm with ⟨j', q', v', rfl, h2⟩ | ⟨v', rfl, h2⟩
      · exact Or.inl ⟨j', q', v', rfl, Or.inl h2⟩
      · exact Or.inl ⟨p.code.length, .s, v', rfl, Or.inr ⟨0, rfl, Pr.at_start h2⟩⟩
    · rw [← add_assoc] at hm
      rcases hq hg.2 h.right h1 hm with ⟨j'', q', v', rfl, h2⟩ | ⟨v', rfl, h2⟩
      · exact Or.inl ⟨p.code.length + j'', q', v', by rw [add_assoc], Or.inr ⟨j'', rfl, h2⟩⟩
      · refine Or.inr ⟨v', by rw [Pr.code, List.length_append, add_assoc], ?_⟩
        obtain ⟨u, ⟨w, h3, h4⟩, h5⟩ := h2
        exact ⟨w, h3, u, h4, h5⟩
  | loop p ih =>
    intro i j E q v m hg h h1 hm
    have hpl := Pr.plain_code hg
    have hg' : p.good := by
      clear ih h h1 hm hpl
      induction p with
      | op k => exact hg
      | seq p q hp hq => exact ⟨hp hg.1, hq hg.2⟩
      | loop p => simp [Pr.good, Pr.plain] at hg
      | opt p => simp [Pr.good, Pr.plain] at hg
    have hE : tw[i + 1 + p.code.length]? = some .loopE := h.tail.right.head
    have hlen : (Pr.loop p).code.length = p.code.length + 1 + 1 := by
      rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rcases h1 with ⟨rfl, rfl, h1⟩ | ⟨j', rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨h1, h2, rfl, h3⟩
    · obtain ⟨v', rfl, h2⟩ := hm.strip_inv h.head (by decide) (by decide) (by decide)
      obtain rfl : v' = v := h2
      exact Or.inl ⟨1, .s, v', rfl, Or.inr (Or.inl ⟨0, rfl, Pr.at_start ⟨v', h1, .refl⟩⟩)⟩
    · rw [show i + (j' + 1) = i + 1 + j' by omega] at hm
      rcases ih hg' h.tail.left h1 hm with ⟨j'', q', v', rfl, h2⟩ | ⟨v', rfl, h2⟩
      · exact Or.inl ⟨j'' + 1, q', v', by rw [show i + (j'' + 1) = i + 1 + j'' by omega], Or.inr (Or.inl ⟨j'', rfl, h2⟩)⟩
      · exact Or.inl ⟨p.code.length + 1, .s, v', by rw [show i + (p.code.length + 1) = i + 1 + p.code.length by omega],
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h2⟩))⟩
    · have hE' : tw[i + (p.code.length + 1)]? = some .loopE := by
        rw [show i + (p.code.length + 1) = i + 1 + p.code.length by omega]; exact hE
      cases hm with
      | strip _ k' _ v' h4 h5 =>
        rw [hE'] at h4; obtain rfl := Option.some.inj h4
        obtain rfl : v' = v := h5
        exact Or.inr ⟨v', by rw [hlen]; rfl, Pr.loop_post h1⟩
      | back _ _ h4 =>
        exact Or.inl ⟨p.code.length + 1, .a, v, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, le_rfl, rfl, h1⟩))⟩
      | skip _ _ h4 => rw [hE'] at h4; simp at h4
      | turn _ _ h4 => rw [hE'] at h4; simp at h4
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show i + (j + 1) = i + j + 1 by omega] at hm
      cases hm with
      | up _ k' _ h4 h5 h6 =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have := h.head; rw [add_zero, this] at h4; exact absurd (Option.some.inj h4).symm h5
        · exact Or.inl ⟨j, .a, v, rfl, Or.inr (Or.inr (Or.inr ⟨hj, by omega, rfl, h3⟩))⟩
      | again _ _ h4 =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact Or.inl ⟨1, .s, v, rfl, Or.inr (Or.inl ⟨0, rfl, Pr.at_start (Pr.again_of_post h3)⟩)⟩
        · exfalso
          have h5 : j - 1 < p.code.length := by omega
          have h6 := h.tail.left (j - 1) _ (List.getElem?_eq_getElem h5)
          rw [show i + 1 + (j - 1) = i + j by omega, h4] at h6
          exact hpl _ (List.getElem_mem h5) (by rw [← Option.some.inj h6]; simp)
  | opt p ih =>
    intro i j E q v m hg h h1 hm
    have hpl := Pr.ok_code hg
    have hg' : p.good := by
      clear ih h h1 hm hpl
      induction p with
      | op k => exact hg
      | seq p q hp hq => exact ⟨hp hg.1, hq hg.2⟩
      | loop p => exact hg
      | opt p => simp [Pr.good, Pr.ok] at hg
    have hE : tw[i + 1 + p.code.length]? = some .blockE := h.tail.right.head
    have hlen : (Pr.opt p).code.length = p.code.length + 1 + 1 := by
      rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rcases h1 with ⟨rfl, rfl, h1⟩ | ⟨j', rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨h1, h2, rfl, h3⟩
    · have hS : tw[i + 0]? = some .blockS := h.head
      cases hm with
      | strip _ k' _ v' h4 h5 =>
        rw [hS] at h4; obtain rfl := Option.some.inj h4
        obtain rfl : v' = v := h5
        exact Or.inl ⟨1, .s, v', rfl, Or.inr (Or.inl ⟨0, rfl, Pr.at_start h1⟩)⟩
      | skip _ _ h4 => exact Or.inl ⟨1, .b, v, rfl, Or.inr (Or.inr (Or.inr ⟨one_pos, by omega, rfl, h1⟩))⟩
      | back _ _ h4 => rw [hS] at h4; simp at h4
      | turn _ _ h4 => rw [hS] at h4; simp at h4
    · rw [show i + (j' + 1) = i + 1 + j' by omega] at hm
      rcases ih hg' h.tail.left h1 hm with ⟨j'', q', v', rfl, h2⟩ | ⟨v', rfl, h2⟩
      · exact Or.inl ⟨j'' + 1, q', v', by rw [show i + (j'' + 1) = i + 1 + j'' by omega], Or.inr (Or.inl ⟨j'', rfl, h2⟩)⟩
      · exact Or.inl ⟨p.code.length + 1, .s, v', by rw [show i + (p.code.length + 1) = i + 1 + p.code.length by omega],
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h2⟩))⟩
    · have hE' : tw[i + (p.code.length + 1)]? = some .blockE := by
        rw [show i + (p.code.length + 1) = i + 1 + p.code.length by omega]; exact hE
      obtain ⟨v', rfl, h2⟩ := hm.strip_inv hE' (by decide) (by decide) (by decide)
      obtain rfl : v' = v := h2
      obtain ⟨u, h4, h5⟩ := h1
      exact Or.inr ⟨v', by rw [hlen]; rfl, u, h4, Or.inr h5⟩
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h7 : j < p.code.length → ∃ k ∈ p.code, tw[i + (j + 1)]? = some k := fun h5 =>
        ⟨_, List.getElem_mem h5, by
          have := h.tail.left j _ (List.getElem?_eq_getElem h5)
          rwa [show i + 1 + j = i + (j + 1) by omega] at this⟩
      cases hm with
      | past _ k' _ h4 h5 h6 =>
        rcases (show j ≤ p.code.length by omega).lt_or_eq with hj | rfl
        · exact Or.inl ⟨j + 1 + 1, .b, v, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl, h3⟩))⟩
        · rw [show i + (p.code.length + 1) = i + 1 + p.code.length by omega, hE] at h4
          exact absurd (Option.some.inj h4).symm h6
      | join _ _ h4 =>
        rcases (show j ≤ p.code.length by omega).lt_or_eq with hj | rfl
        · obtain ⟨k, h8, h9⟩ := h7 hj
          rw [h9] at h4
          exact absurd (by rw [Option.some.inj h4]; simp) (hpl k h8)
        · exact Or.inr ⟨v, by rw [hlen]; rfl, v, h3, Or.inl rfl⟩

/-! ### Rows of operations -/

def effs : List Slab → Cnt → Cnt → Prop
  | [], v, v' => v' = v
  | k :: l, v, v' => ∃ u, eff k v u ∧ effs l u v'

theorem effs_append {l l' : List Slab} : ∀ {v v' : Cnt},
    effs (l ++ l') v v' ↔ ∃ u, effs l v u ∧ effs l' u v' := by
  induction l with
  | nil => intro v v'; simp [effs]
  | cons k l ih =>
    intro v v'
    simp only [List.cons_append, effs, ih]
    constructor
    · rintro ⟨u, h1, w, h2, h3⟩; exact ⟨w, ⟨u, h1, h2⟩, h3⟩
    · rintro ⟨w, ⟨u, h1, h2⟩, h3⟩; exact ⟨u, h1, w, h2, h3⟩

theorem effs_xm {r : ℕ} : ∀ {v v' : Cnt}, effs (List.replicate r .xm) v v' ↔ v.1 = v'.1 + r ∧ v'.2 = v.2 := by
  induction r with
  | zero => rintro ⟨x, y⟩ ⟨x', y'⟩; simp only [List.replicate, effs, Prod.mk.injEq, add_zero]; exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
  | succ r ih =>
    rintro ⟨x, y⟩ ⟨x', y'⟩
    simp only [List.replicate, effs, ih, eff, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, h3, h4⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨x' + r, y, ⟨by omega, rfl⟩, rfl, h2⟩

theorem effs_yp {r : ℕ} : ∀ {v v' : Cnt}, effs (List.replicate r .yp) v v' ↔ v'.2 = v.2 + r ∧ v'.1 = v.1 := by
  induction r with
  | zero => rintro ⟨x, y⟩ ⟨x', y'⟩; simp only [List.replicate, effs, Prod.mk.injEq, add_zero]; exact And.comm
  | succ r ih =>
    rintro ⟨x, y⟩ ⟨x', y'⟩
    simp only [List.replicate, effs, ih, eff, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, h3, h4⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨x, y + 1, ⟨rfl, rfl⟩, by omega, h2⟩

/-- Operations one after the other (at least one). -/
def line : List Slab → Pr
  | [] => .op .mate
  | [k] => .op k
  | k :: l => .seq (.op k) (line l)

theorem line_rel {l : List Slab} (h : l ≠ []) : ∀ {v v' : Cnt}, (line l).rel v v' ↔ effs l v v' := by
  induction l with
  | nil => exact absurd rfl h
  | cons k l ih =>
    intro v v'
    cases l with
    | nil => simp [line, Pr.rel, effs]
    | cons k' l => simp only [line, Pr.rel, ih (by simp)]; rfl

theorem line_code {l : List Slab} (h : l ≠ []) : (line l).code = l := by
  induction l with
  | nil => exact absurd rfl h
  | cons k l ih =>
    cases l with
    | nil => rfl
    | cons k' l => simp only [line, Pr.code, ih (by simp)]; rfl

/-- The operations that change counters. -/
def Simple (l : List Slab) : Prop := ∀ k ∈ l, k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last]

theorem line_plain {l : List Slab} (h : Simple l) : (line l).plain := by
  induction l with
  | nil => simp [line, Pr.plain]
  | cons k l ih =>
    cases l with
    | nil => exact h k (by simp)
    | cons k' l => exact ⟨h k (by simp), ih fun k hk => h k (by simp [hk])⟩

theorem Pr.ok_of_plain {p : Pr} (h : p.plain) : p.ok := by
  induction p with
  | op k => exact h
  | seq p q hp hq => exact ⟨hp h.1, hq h.2⟩
  | loop p => simp [Pr.plain] at h
  | opt p => simp [Pr.plain] at h

theorem Pr.good_of_ok {p : Pr} (h : p.ok) : p.good := by
  induction p with
  | op k => exact h
  | seq p q hp hq => exact ⟨hp h.1, hq h.2⟩
  | loop p => exact h
  | opt p => simp [Pr.ok] at h

/-! ### The two towers -/

/-- The way up: everything goes from the second counter to the first. -/
def progA : Pr := .seq (.loop (line [.ym, .xp])) (.op .yz)

/-- The heart of a rule: `b` off the first counter, `a` on the second. -/
def heart (ρ : Rule) : Pr := .loop (line (List.replicate ρ.b .xm ++ List.replicate ρ.a .yp))

def rest (ρ : Rule) : Pr := .seq (heart ρ) (line (.xz :: List.replicate ρ.s .yp))

/-- The block of a rule `b q + r -> a q + s`. -/
def block (ρ : Rule) : Pr := if ρ.r = 0 then rest ρ else .seq (line (List.replicate ρ.r .xm)) (rest ρ)

/-- The last block: is the first counter a multiple of `h`? -/
def final (h : ℕ) : Pr := .seq (.loop (line (List.replicate h .xm))) (line [.xz, .mate])

/-- The way down: one block after the other. -/
def progB (h : ℕ) : List Rule → Pr
  | [] => .opt (final h)
  | ρ :: R => .seq (.opt (block ρ)) (progB h R)

theorem simple_rep {r : ℕ} {k : Slab} (hk : k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last]) :
    Simple (List.replicate r k) := fun k' h => by rw [(List.mem_replicate.1 h).2]; exact hk

theorem Simple.append {l l' : List Slab} (h : Simple l) (h' : Simple l') : Simple (l ++ l') := fun k hk =>
  (List.mem_append.1 hk).elim (h k) (h' k)

theorem Simple.cons {l : List Slab} {k : Slab} (hk : k ∉ [Slab.loopS, .loopE, .blockS, .blockE, .last])
    (h : Simple l) : Simple (k :: l) := fun k' hk' => (List.mem_cons.1 hk').elim (fun e => e ▸ hk) (h k')

theorem good_A : progA.good :=
  ⟨line_plain (Simple.cons (by decide) (Simple.cons (by decide) fun k h => by simp at h)), by simp [Pr.good]⟩

theorem ok_rest (ρ : Rule) : (rest ρ).ok :=
  ⟨line_plain ((simple_rep (by decide)).append (simple_rep (by decide))),
    Pr.ok_of_plain (line_plain (Simple.cons (by decide) (simple_rep (by decide))))⟩

theorem ok_block (ρ : Rule) : (block ρ).ok := by
  unfold block
  split_ifs
  · exact ok_rest ρ
  · exact ⟨Pr.ok_of_plain (line_plain (simple_rep (by decide))), ok_rest ρ⟩

theorem ok_final (h : ℕ) : (final h).ok :=
  ⟨line_plain (simple_rep (by decide)),
    Pr.ok_of_plain (line_plain (Simple.cons (by decide) (Simple.cons (by decide) fun k h => by simp at h)))⟩

theorem good_B (h : ℕ) (R : List Rule) : (progB h R).good := by
  induction R with
  | nil => exact ok_final h
  | cons ρ R ih => exact ⟨ok_block ρ, ih⟩

theorem rel_A {v v' : Cnt} : progA.rel v v' ↔ 0 < v.2 ∧ v' = (v.1 + v.2, 0) := by
  have one : ∀ {u u' : Cnt}, (line [.ym, .xp]).rel u u' ↔ u.2 = u'.2 + 1 ∧ u'.1 = u.1 + 1 := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    rw [line_rel (by simp)]
    simp only [effs, eff, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, c, d, ⟨h3, h4⟩, h5, h6⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x, y', ⟨h1, rfl⟩, x', y', ⟨h2, rfl⟩, rfl, rfl⟩
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    have key : ∀ {w}, TransGen (line [.ym, .xp]).rel v w → 0 < v.2 ∧ w.1 + w.2 = v.1 + v.2 := by
      intro w h
      induction h with
      | single h => have := one.1 h; omega
      | tail _ h ih => have := one.1 h; omega
    have h4 := key h1
    refine ⟨h4.1, ?_⟩
    rw [h3]
    ext <;> simp only [] <;> omega
  · rintro ⟨h1, rfl⟩
    refine ⟨(v.1 + v.2, 0), ?_, rfl, rfl⟩
    obtain ⟨x, y⟩ := v
    simp only at h1 ⊢
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    clear h1
    induction y generalizing x with
    | zero => exact .single (one.2 ⟨rfl, rfl⟩)
    | succ y ih =>
      have := ih (x + 1)
      rw [show x + 1 + (y + 1) = x + (y + 1 + 1) by omega] at this
      exact .head (one.2 ⟨rfl, rfl⟩) this

theorem rel_heart {ρ : Rule} (hb : 0 < ρ.b) {v v' : Cnt} :
    (heart ρ).rel v v' ↔ ∃ q, 0 < q ∧ v.1 = v'.1 + ρ.b * q ∧ v'.2 = v.2 + ρ.a * q := by
  have one : ∀ {u u' : Cnt}, (line (List.replicate ρ.b .xm ++ List.replicate ρ.a .yp)).rel u u' ↔
      u.1 = u'.1 + ρ.b ∧ u'.2 = u.2 + ρ.a := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    rw [line_rel (by simp; omega), effs_append]
    simp only [effs_xm, effs_yp, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, h3, h4⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x', y, ⟨h1, rfl⟩, h2, rfl⟩
  constructor
  · intro h
    change TransGen _ v v' at h
    induction h with
    | single h => have := one.1 h; exact ⟨1, one_pos, by omega, by omega⟩
    | tail _ h ih =>
      obtain ⟨q, h1, h2, h3⟩ := ih
      have := one.1 h
      exact ⟨q + 1, by omega, by rw [mul_add, h2]; omega, by rw [mul_add]; omega⟩
  · rintro ⟨q, h1, h2, h3⟩
    change TransGen _ v v'
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    clear h1
    induction q generalizing v with
    | zero => exact .single (one.2 ⟨by omega, by omega⟩)
    | succ q ih =>
      rw [mul_add] at h2 h3
      have h4 : (line (List.replicate ρ.b .xm ++ List.replicate ρ.a .yp)).rel v (v'.1 + ρ.b * (q + 1), v.2 + ρ.a) :=
        one.2 ⟨by simp only []; rw [h2]; ring, rfl⟩
      exact .head h4 (ih rfl (by simp only []; rw [h3]; ring))

theorem rel_block {ρ : Rule} (hb : 0 < ρ.b) {v v' : Cnt} : (block ρ).rel v v' ↔
    ∃ q, 0 < q ∧ v.1 = ρ.b * q + ρ.r ∧ v' = (0, v.2 + (ρ.a * q + ρ.s)) := by
  have hr : ∀ {u}, (rest ρ).rel u v' ↔ ∃ q, 0 < q ∧ u.1 = ρ.b * q ∧ v' = (0, u.2 + (ρ.a * q + ρ.s)) := by
    intro u
    constructor
    · rintro ⟨w, h1, h2⟩
      obtain ⟨q, h3, h4, h5⟩ := (rel_heart hb).1 h1
      rw [line_rel (by simp)] at h2
      obtain ⟨w', ⟨h6, rfl⟩, h7⟩ := h2
      rw [effs_yp] at h7
      refine ⟨q, h3, by omega, ?_⟩
      ext <;> simp only [] <;> omega
    · rintro ⟨q, h1, h2, rfl⟩
      refine ⟨(0, u.2 + ρ.a * q), (rel_heart hb).2 ⟨q, h1, by simp only []; omega, rfl⟩, ?_⟩
      rw [line_rel (by simp)]
      exact ⟨_, ⟨rfl, rfl⟩, effs_yp.2 ⟨by simp only []; omega, rfl⟩⟩
  unfold block
  split_ifs with h0
  · rw [hr, h0]; rfl
  · have h1 : List.replicate ρ.r Slab.xm ≠ [] := by simp [h0]
    constructor
    · rintro ⟨u, h2, h3⟩
      rw [line_rel h1, effs_xm] at h2
      obtain ⟨q, h4, h5, h6⟩ := hr.1 h3
      exact ⟨q, h4, by omega, by rw [h6, h2.2]⟩
    · rintro ⟨q, h2, h3, h4⟩
      refine ⟨(ρ.b * q, v.2), ?_, hr.2 ⟨q, h2, rfl, h4⟩⟩
      rw [line_rel h1, effs_xm]
      exact ⟨h3, rfl⟩

/-! ### The whole game -/

/-- The king stands at the meeting place, or in the tower going up (`true`) or down (`false`). -/
inductive Big
  | meet (v : Cnt)
  | tow (up : Bool) (m : Mac)

/-- The two towers of a program. -/
def towers (h : ℕ) (R : List Rule) : Bool → List Slab
  | true => progA.code ++ [.last]
  | false => (progB h R).code ++ [.last]

inductive BigStep (tw : Bool → List Slab) : Big → Big → Prop
  | enter (up v) : BigStep tw (.meet v) (.tow up ⟨0, .s, v⟩)
  | go (up m m') : Go (tw up) m m' → BigStep tw (.tow up m) (.tow up m')
  | leave (up v) : BigStep tw (.tow up ⟨0, .r, v⟩) (.meet v)

/-- The king stands before the slab where he is mated. -/
def Mate (tw : Bool → List Slab) (x : Big) : Prop :=
  ∃ up i v, x = .tow up ⟨i, .s, v⟩ ∧ (tw up)[i]? = some .mate

theorem rel_final {h : ℕ} {v v' : Cnt} : ¬ (final h).rel v v' := by
  rintro ⟨u, h1, h2⟩
  rw [line_rel (by simp)] at h2
  obtain ⟨w, -, w', h3, -⟩ := h2
  exact h3

theorem step_iff {R : List Rule} {n n' : ℕ} : Step R n n' ↔
    ∃ ρ ∈ R, ∃ q, 0 < q ∧ n = ρ.b * q + ρ.r ∧ n' = ρ.a * q + ρ.s := Iff.rfl

theorem rel_B {h : ℕ} : ∀ {R : List Rule}, (∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) → ∀ {v v' : Cnt},
    (progB h R).rel v v' → v' = v ∨ ∃ n', Step R v.1 n' ∧ v' = (0, v.2 + n') := by
  intro R
  induction R with
  | nil =>
    rintro _ v v' (h1 | h1)
    · exact Or.inl h1
    · exact absurd h1 rel_final
  | cons ρ R ih =>
    rintro hR v v' ⟨u, h1, h2⟩
    have h3 := ih (fun ρ' h => hR ρ' (by simp [h])) h2
    have hb := (hR ρ (by simp)).1
    rcases h1 with rfl | h1
    · rcases h3 with h3 | ⟨n', ⟨ρ', h4, h5⟩, h6⟩
      · exact Or.inl h3
      · exact Or.inr ⟨n', ⟨ρ', by simp [h4], h5⟩, h6⟩
    · obtain ⟨q, h4, h5, rfl⟩ := (rel_block hb).1 h1
      rcases h3 with rfl | ⟨n', ⟨ρ', h6, q', h7, h8, h9⟩, h10⟩
      · exact Or.inr ⟨_, ⟨ρ, by simp, q, h4, h5, rfl⟩, rfl⟩
      · exfalso
        have h11 : 0 < ρ'.b * q' := Nat.mul_pos (hR ρ' (by simp [h6])).1 h7
        simp only at h8; omega

theorem rel_B_step {h : ℕ} {R : List Rule} (hR : ∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) {x y n' : ℕ} (hs : Step R x n') :
    (progB h R).rel (x, y) (0, y + n') := by
  have skip : ∀ (R : List Rule) v, (progB h R).rel v v := by
    intro R
    induction R with
    | nil => intro v; exact Or.inl rfl
    | cons ρ R ih => intro v; exact ⟨v, Or.inl rfl, ih v⟩
  induction R with
  | nil => obtain ⟨ρ, h1, -⟩ := hs; simp at h1
  | cons ρ R ih =>
    obtain ⟨ρ', h1, q, h2, h3, h4⟩ := hs
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact ⟨_, Or.inr ((rel_block (hR ρ' (by simp)).1).2 ⟨q, h2, h3, by rw [h4]⟩), skip R _⟩
    · exact ⟨_, Or.inl rfl, ih (fun ρ' h => hR ρ' (by simp [h])) ⟨ρ', h1, q, h2, h3, h4⟩⟩

theorem last_only {p : Pr} (hp : p.good) {i : ℕ} (h : (p.code ++ [.last])[i]? = some .last) : i = p.code.length := by
  rcases lt_trichotomy i p.code.length with h1 | h1 | h1
  · rw [List.getElem?_append_left h1] at h
    exact absurd (List.mem_of_getElem? h) (Pr.good_code hp)
  · exact h1
  · rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h

theorem sits_left (l l' : List Slab) : Sits (l ++ l') l 0 := by
  intro j k hj
  rw [zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]

/-- What the king does in one tower: he comes back with counters that the program allows. -/
def InTower (p : Pr) (E : Cnt → Prop) (m : Mac) : Prop :=
  p.At E m.i m.p m.v ∨ (m.i = p.code.length ∧ m.p = .s ∧ p.post E m.v) ∨
    (m.i ≤ p.code.length ∧ m.p = .r ∧ p.post E m.v)

theorem InTower.step {p : Pr} (hp : p.good) {E : Cnt → Prop} {m m' : Mac} (h : InTower p E m)
    (hm : Go (p.code ++ [.last]) m m') : InTower p E m' := by
  have hL : (p.code ++ [Slab.last])[p.code.length]? = some .last := by simp
  obtain ⟨i, q, v⟩ := m
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hm' : Go (p.code ++ [.last]) ⟨0 + i, q, v⟩ m' := by rw [zero_add]; exact hm
    rcases Pr.stay hp (sits_left _ _) h hm' with ⟨j', q', v', rfl, h4⟩ | ⟨v', rfl, h4⟩
    · left; simp only [zero_add]; exact h4
    · right; left; exact ⟨by simp, rfl, h4⟩
  · simp only at h1 h2 h3
    subst h2
    rw [← h1] at hL
    cases hm with
    | strip _ k' _ v' h4 h5 => rw [hL] at h4; obtain rfl := Option.some.inj h4; exact absurd h5 (by simp [eff])
    | back _ _ h4 => rw [hL] at h4; simp at h4
    | skip _ _ h4 => rw [hL] at h4; simp at h4
    | turn _ _ h4 => exact Or.inr (Or.inr ⟨h1.le, rfl, h3⟩)
  · simp only at h1 h2 h3
    subst h2
    cases hm with
    | home i k _ h4 h5 => exact Or.inr (Or.inr ⟨by simp only at h1 ⊢; omega, rfl, h3⟩)

/-- The counters at the meeting place: one of them is 0, the other a number that the rules reach. -/
def Fair (R : List Rule) (n : ℕ) (v : Cnt) : Prop :=
  ∃ m, ReflTransGen (Step R) n m ∧ (v = (m, 0) ∨ v = (0, m))

def prog (h : ℕ) (R : List Rule) : Bool → Pr
  | true => progA
  | false => progB h R

theorem towers_eq (h : ℕ) (R : List Rule) (up : Bool) : towers h R up = (prog h R up).code ++ [.last] := by
  cases up <;> rfl

theorem good_prog (h : ℕ) (R : List Rule) (up : Bool) : (prog h R up).good := by
  cases up
  · exact good_B h R
  · exact good_A

theorem Fair.post {h : ℕ} {R : List Rule} (hR : ∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) {n : ℕ} {up : Bool}
    {v : Cnt} (hv : (prog h R up).post (Fair R n) v) : Fair R n v := by
  obtain ⟨u, ⟨m, h1, h2⟩, h3⟩ := hv
  cases up with
  | true =>
    obtain ⟨h4, rfl⟩ := rel_A.1 h3
    rcases h2 with rfl | rfl
    · simp at h4
    · exact ⟨m, h1, Or.inl (by simp)⟩
  | false =>
    rcases rel_B hR h3 with rfl | ⟨n', h4, rfl⟩
    · exact ⟨m, h1, h2⟩
    · rcases h2 with rfl | rfl
      · exact ⟨n', h1.tail h4, Or.inr (by simp)⟩
      · obtain ⟨ρ, h5, q, h6, h7, h8⟩ := h4
        have : 0 < ρ.b * q := Nat.mul_pos (hR ρ h5).1 h6
        simp only at h7; omega

theorem Pr.at_lt {p : Pr} : ∀ {E : Cnt → Prop} {j : ℕ} {v : Cnt}, p.At E j .s v → j < p.code.length := by
  induction p with
  | op k => rintro E j v ⟨rfl, -, -⟩; simp [Pr.code]
  | seq p p' hp hq =>
    rintro E j v (h | ⟨j', rfl, h⟩)
    · have := hp h; rw [Pr.code, List.length_append]; omega
    · have := hq h; rw [Pr.code, List.length_append]; omega
  | loop p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j v (⟨rfl, -, -⟩ | ⟨j', rfl, h⟩ | ⟨rfl, -, -⟩ | ⟨-, h, h', -⟩)
    · omega
    · have := ih h; omega
    · omega
    · simp at h'
  | opt p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j v (⟨rfl, -, -⟩ | ⟨j', rfl, h⟩ | ⟨rfl, -, -⟩ | ⟨-, h, h', -⟩)
    · omega
    · have := ih h; omega
    · omega
    · simp at h'

theorem mate_line {l : List Slab} (h : l ≠ []) (hl : Slab.mate ∉ l) : Slab.mate ∉ (line l).code := by
  rwa [line_code h]

theorem mate_heart {ρ : Rule} (hb : 0 < ρ.b) : Slab.mate ∉ (heart ρ).code := by
  have h1 : Slab.mate ∉ List.replicate ρ.b Slab.xm ++ List.replicate ρ.a Slab.yp := by simp
  have h2 := mate_line (by simp; omega) h1
  simp only [heart, Pr.code, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
  exact ⟨by decide, h2, by decide⟩

theorem mate_block {ρ : Rule} (hb : 0 < ρ.b) : Slab.mate ∉ (block ρ).code := by
  have h1 : Slab.mate ∉ (rest ρ).code := by
    rw [rest, Pr.code, List.mem_append, not_or]
    exact ⟨mate_heart hb, mate_line (by simp) (by simp)⟩
  unfold block
  split_ifs with h0
  · exact h1
  · rw [Pr.code, List.mem_append, not_or]
    exact ⟨mate_line (by simp [h0]) (by simp), h1⟩

/-- The slab where White mates is reached only with counters that a multiple of `h` allows. -/
theorem at_mate {h : ℕ} (hh : 0 < h) {R₀ : List Rule} (hR₀ : ∀ ρ ∈ R₀, 0 < ρ.b ∧ 0 < ρ.a) {n : ℕ} :
    ∀ {R : List Rule}, (∀ ρ ∈ R, ρ ∈ R₀) → ∀ {E : Cnt → Prop}, (∀ v, E v → Fair R₀ n v) → ∀ {j : ℕ} {v : Cnt},
    (progB h R).At E j .s v → (progB h R).code[j]? = some .mate → ∃ m, ReflTransGen (Step R₀) n m ∧ h ∣ m := by
  intro R
  induction R with
  | cons ρ R ih =>
    intro hR E hE j v hat hj
    have hρ := hR₀ ρ (hR ρ (by simp))
    rw [progB, Pr.code] at hj
    rcases hat with h1 | ⟨j', rfl, h1⟩
    · exfalso
      rw [List.getElem?_append_left (Pr.at_lt h1)] at hj
      have h2 := List.mem_of_getElem? hj
      simp only [Pr.code, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2
      · simp at h2
      · exact mate_block hρ.1 h2
      · simp at h2
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hj
      refine ih (fun ρ' h => hR ρ' (by simp [h])) ?_ h1 hj
      rintro w ⟨u, hu, h2⟩
      have h3 := hE u hu
      rcases h2 with rfl | h2
      · exact h3
      · obtain ⟨q, h4, h5, rfl⟩ := (rel_block hρ.1).1 h2
        obtain ⟨m, h6, rfl | rfl⟩ := h3
        · exact ⟨_, h6.tail ⟨ρ, hR ρ (by simp), q, h4, h5, rfl⟩, Or.inr (by simp)⟩
        · have : 0 < ρ.b * q := Nat.mul_pos hρ.1 h4
          simp only at h5; omega
  | nil =>
    intro _ E hE j v hat hj
    have hx : (Pr.loop (line (List.replicate h .xm))) = heart ⟨h, 0, 0, 0⟩ := by simp [heart]
    have hc : (progB h []).code = .blockS :: ((heart ⟨h, 0, 0, 0⟩).code ++ ([.xz, .mate] ++ [.blockE])) := by
      rw [progB, Pr.code, final, Pr.code, hx, line_code (by simp), List.append_assoc]
    rw [hc] at hj
    rcases hat with ⟨rfl, -, -⟩ | ⟨j', rfl, h1⟩ | ⟨rfl, -, -⟩ | ⟨-, -, h', -⟩
    · simp at hj
    · rw [List.getElem?_cons_succ] at hj
      rw [final, hx] at h1
      rcases h1 with h1 | ⟨j'', rfl, h1⟩
      · rw [List.getElem?_append_left (Pr.at_lt h1)] at hj
        exact absurd (List.mem_of_getElem? hj) (mate_heart (ρ := ⟨h, 0, 0, 0⟩) hh)
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hj
        rcases h1 with ⟨rfl, -, -⟩ | ⟨i, rfl, rfl, -, w, ⟨u, hu, h2⟩, h3, -⟩
        · simp at hj
        · obtain ⟨q, h4, h5, -⟩ := (rel_heart (ρ := ⟨h, 0, 0, 0⟩) hh).1 h2
          simp only at h5
          have h6 : 0 < h * q := Nat.mul_pos hh h4
          obtain ⟨m, h7, rfl | rfl⟩ := hE u hu
          · exact ⟨m, h7, q, by simp only at h5; omega⟩
          · simp only at h5; omega
    · have h2 : (Pr.code (final h)).length = (heart ⟨h, 0, 0, 0⟩).code.length + 2 := by
        rw [final, Pr.code, hx, line_code (by simp), List.length_append]; rfl
      rw [h2, List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hj
      simp at hj
    · simp at h'

theorem reach_mate {h : ℕ} (hh : 0 < h) {q : ℕ} (hq : 0 < q) {tw : List Slab} : ∀ {R : List Rule} {i : ℕ},
    Sits tw (progB h R).code i →
    ∃ j v, ReflTransGen (Go tw) ⟨i, .s, (h * q, 0)⟩ ⟨j, .s, v⟩ ∧ tw[j]? = some .mate := by
  intro R
  induction R with
  | cons ρ R ih =>
    intro i hs
    obtain ⟨j, v, h1, h2⟩ := ih hs.right
    exact ⟨j, v, (Pr.run (p := .opt (block ρ)) (ok_block ρ) hs.left (Or.inl rfl)).trans h1, h2⟩
  | nil =>
    intro i hs
    have h1 := hs.tail.left
    have h2 : (Pr.loop (line (List.replicate h .xm))).rel (h * q, 0) (0, 0) := by
      have := (rel_heart (ρ := ⟨h, 0, 0, 0⟩) hh (v := (h * q, 0)) (v' := (0, 0))).2 ⟨q, hq, by simp, by simp⟩
      simpa [heart] using this
    have h3 := Pr.run (Pr.good_of_ok (ok_final h).1) h1.left h2
    have h4 := h1.right
    rw [line_code (by simp)] at h4
    exact ⟨_, _, .head (.strip _ _ _ _ hs.head rfl) (h3.tail (.strip _ _ _ _ h4.head ⟨rfl, rfl⟩)), h4.tail.head⟩

theorem round {h : ℕ} {R : List Rule} (up : Bool) {v v' : Cnt} (hv : (prog h R up).rel v v') :
    ReflTransGen (BigStep (towers h R)) (.meet v) (.meet v') := by
  have h1 : ReflTransGen (Go (towers h R up)) ⟨0, .s, v⟩ ⟨0, .r, v'⟩ := by
    rw [towers_eq]
    have h2 := Pr.run (good_prog h R up) (sits_left (prog h R up).code [.last]) hv
    rw [zero_add] at h2
    refine (h2.tail (.turn _ _ (by simp))).trans (home_lane _ (fun j hj => ?_) _)
    refine ⟨(prog h R up).code[j], ?_, fun e => Pr.good_code (good_prog h R up) (e ▸ List.getElem_mem hj)⟩
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  exact .head (.enter up v) ((ReflTransGen.lift (Big.tow up) (fun a b h => BigStep.go up a b h) _ _ h1).tail (.leave up v'))

/-- **The game on the tower is the game with the rules.** The king can be brought to the slab where he is
mated exactly if the rules lead from `n` to a multiple of `h`. -/
theorem mate_iff {h : ℕ} (hh : 0 < h) {R : List Rule} (hR : ∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) {n : ℕ} (hn : 0 < n) :
    (∃ x, Mate (towers h R) x ∧ ReflTransGen (BigStep (towers h R)) (.meet (n, 0)) x) ↔
      ∃ m, ReflTransGen (Step R) n m ∧ h ∣ m := by
  constructor
  · rintro ⟨x, ⟨up, i, v, rfl, hi⟩, hx⟩
    have inv : ∀ y, ReflTransGen (BigStep (towers h R)) (.meet (n, 0)) y → match y with
        | .meet v => Fair R n v
        | .tow up m => InTower (prog h R up) (Fair R n) m := by
      intro y hy
      induction hy with
      | refl => exact ⟨n, .refl, Or.inl rfl⟩
      | tail _ h1 ih =>
        cases h1 with
        | enter up v => exact Or.inl (Pr.at_start ih)
        | go up m m' hm => rw [towers_eq] at hm; exact InTower.step (good_prog h R up) ih hm
        | leave up v =>
          rcases ih with ih | ⟨-, ih, -⟩ | ⟨-, -, ih⟩
          · exact absurd rfl (Pr.at_le ih).2
          · simp at ih
          · exact Fair.post hR ih
    have h1 : InTower (prog h R up) (Fair R n) ⟨i, .s, v⟩ := inv _ hx
    rw [towers_eq] at hi
    rcases h1 with h1 | ⟨h1, -, -⟩ | ⟨-, h1, -⟩
    · rw [List.getElem?_append_left (Pr.at_lt h1)] at hi
      cases up with
      | true =>
        exfalso
        have := List.mem_of_getElem? hi
        simp [prog, progA, Pr.code, line] at this
      | false => exact at_mate hh hR (fun ρ h => h) (fun v h => h) h1 hi
    · simp only at h1; rw [h1] at hi; simp at hi
    · simp at h1
  · rintro ⟨m, h1, hm⟩
    have key : ReflTransGen (BigStep (towers h R)) (.meet (n, 0)) (.meet (m, 0)) ∧ 0 < m := by
      clear hm
      induction h1 with
      | refl => exact ⟨.refl, hn⟩
      | @tail m m' _ h2 ih =>
        have h3 : (prog h R false).rel (m, 0) (0, 0 + m') := rel_B_step hR h2
        obtain ⟨ρ, h4, q, h5, -, h6⟩ := h2
        have h7 : 0 < ρ.a * q := Nat.mul_pos (hR ρ h4).2 h5
        have h8 : (prog h R true).rel (0, 0 + m') (m', 0) := rel_A.2 ⟨by simp only []; omega, by simp⟩
        exact ⟨(ih.1.trans (round false h3)).trans (round true h8), by omega⟩
    obtain ⟨q, rfl⟩ := hm
    have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at key)
    have h2 : Sits (towers h R false) (progB h R).code 0 := sits_left _ _
    obtain ⟨j, v, h3, h4⟩ := reach_mate hh hq h2
    exact ⟨_, ⟨false, j, v, rfl, h4⟩, key.1.trans (.head (.enter false _)
      (ReflTransGen.lift (Big.tow false) (fun a b h => BigStep.go false a b h) _ _ h3))⟩

end InfiniteChess
