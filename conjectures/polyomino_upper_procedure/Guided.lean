import conjectures.polyomino_upper_procedure.Forest

/-! Every connected set that contains the root and avoids its L-context comes from a twig without open cells. -/

namespace KlarnerRivest

/-- The cells that are dead at the end, `D` at the start. -/
def deadAfter : Twig → Finset Cell → List L → Finset Cell
  | _, D, [] => D
  | T, D, x :: w =>
    match T.openCells, step T x with
    | a :: _, some T' => deadAfter T' (insert a.pos D) w
    | _, _ => D

/-- Every cell in the queue will know the three cells behind it that matter when its turn comes. -/
def Ok : List OpenCell → Finset Cell → Prop
  | [], _ => True
  | a :: q, K => (a.pos - a.dir ∈ K ∧ a.pos + a.side ∈ K ∧ a.pos - a.side - a.dir ∈ K) ∧
      Ok q (K ∪ {a.pos + a.dir, a.pos - a.side})

theorem Ok.mono {q : List OpenCell} : ∀ {K K' : Finset Cell}, K ⊆ K' → Ok q K → Ok q K' := by
  induction q with
  | nil => intros; trivial
  | cons a q ih =>
    intro K K' h hk
    exact ⟨⟨h hk.1.1, h hk.1.2.1, h hk.1.2.2⟩, ih (Finset.union_subset_union_left h) hk.2⟩

theorem Ok.append {q r : List OpenCell} : ∀ {K : Finset Cell}, Ok q K → Ok r K → Ok (q ++ r) K := by
  induction q with
  | nil => intro K _ h; exact h
  | cons a q ih =>
    intro K h1 h2
    exact ⟨h1.1, ih h1.2 (h2.mono Finset.subset_union_left)⟩

/-- A unit step. -/
def Unit4 (v : Cell) : Prop := v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1)

/-- `dir` and `side` are unit steps at a right angle. -/
def Fr (a : OpenCell) : Prop :=
  (Unit4 a.dir ∧ (a.side = (1, 0) ∨ a.side = (-1, 0)) ∧ a.dir.1 = 0) ∨
  (Unit4 a.dir ∧ (a.side = (0, 1) ∨ a.side = (0, -1)) ∧ a.dir.2 = 0)

theorem adj_cases {u v : Cell} (h : Adj u v) :
    v = u + (1, 0) ∨ v = u + (-1, 0) ∨ v = u + (0, 1) ∨ v = u + (0, -1) := by
  unfold Adj at h
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at *
  rcases abs_cases (u1 - v1) with h1 | h1 <;> rcases abs_cases (u2 - v2) with h2 | h2 <;> omega

theorem fr_nbr {a : OpenCell} (h : Fr a) {v : Cell} (hv : Adj a.pos v) :
    v = a.pos + a.dir ∨ v = a.pos - a.dir ∨ v = a.pos + a.side ∨ v = a.pos - a.side := by
  obtain ⟨p, d, s⟩ := a
  have hv := adj_cases hv
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h1 with h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 <;> simp only at h1 h2 h3 <;> subst h1 <;> subst h2 <;>
    simp at h3 <;> rcases hv with hv | hv | hv | hv <;> subst hv <;> simp [sub_eq_add_neg]

theorem fr_new {a : OpenCell} (h : Fr a) {x : L} {b : OpenCell} (hb : b ∈ newOpen a x) : Fr b := by
  have h1 : Fr ⟨a.pos + a.dir, a.dir, -a.side⟩ := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; refine ⟨h1, ?_, h3⟩; rcases h2 with h2 | h2 <;> simp [h2]
    · right; refine ⟨h1, ?_, h3⟩; rcases h2 with h2 | h2 <;> simp [h2]
  have h2 : ∀ p, Fr ⟨p, -a.side, -a.dir⟩ := by
    intro p
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right
      refine ⟨?_, ?_, ?_⟩
      · rcases h2 with h2 | h2 <;> simp [h2, Unit4]
      · rcases h1 with h1 | h1 | h1 | h1 <;> simp [h1] at h3 ⊢
      · rcases h2 with h2 | h2 <;> simp [h2]
    · left
      refine ⟨?_, ?_, ?_⟩
      · rcases h2 with h2 | h2 <;> simp [h2, Unit4]
      · rcases h1 with h1 | h1 | h1 | h1 <;> simp [h1] at h3 ⊢
      · rcases h2 with h2 | h2 <;> simp [h2]
  cases x <;> simp only [newOpen, List.not_mem_nil, List.mem_cons, or_false] at hb
  · subst hb; exact h1
  · rcases hb with hb | hb <;> subst hb
    · exact h1
    · exact h2 _
  · subst hb; exact h2 _
  · rcases hb with hb | hb <;> subst hb
    · exact h2 _
    · exact h1

/-- What holds while `X` is followed: `D` are the dead cells. -/
structure Inv (X : Finset Cell) (T : Twig) (D : Finset Cell) : Prop where
  known : ∀ c ∈ X, c ∈ T.known ↔ c ∈ D ∨ c ∈ T.openCells.map OpenCell.pos
  dead : D ⊆ X
  opn : ∀ a ∈ T.openCells, a.pos ∈ X ∧ a.pos ∉ D
  nodup : (T.openCells.map OpenCell.pos).Nodup
  closed : ∀ c ∈ D, ∀ d, Adj c d → d ∈ T.known
  ok : Ok T.openCells T.known
  fr : ∀ a ∈ T.openCells, Fr a

theorem ok_new {a : OpenCell} {K : Finset Cell} (h0 : a.pos ∈ K) (h1 : a.pos + a.side ∈ K)
    (h2 : a.pos - a.side - a.dir ∈ K) (x : L) : Ok (newOpen a x) (K ∪ settled a x) := by
  have e1 : a.pos + a.dir - a.dir = a.pos := by abel
  have e2 : a.pos + a.dir + -a.side = a.pos + a.dir - a.side := by abel
  have e3 : a.pos + a.dir - -a.side - a.dir = a.pos + a.side := by abel
  have e4 : a.pos + a.dir - a.side - -a.side = a.pos + a.dir := by abel
  have e5 : a.pos + a.dir - a.side + -a.dir = a.pos - a.side := by abel
  have e6 : a.pos + a.dir - a.side - -a.dir - -a.side = a.pos + a.dir + a.dir := by abel
  have e7 : a.pos - a.side - -a.side = a.pos := by abel
  have e8 : a.pos - a.side + -a.dir = a.pos - a.side - a.dir := by abel
  have e9 : a.pos - a.side - -a.dir - -a.side = a.pos + a.dir := by abel
  have e10 : a.pos - a.side - -a.dir = a.pos + a.dir - a.side := by abel
  cases x <;> simp only [newOpen, settled, Ok, and_true] <;>
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, h0, h1, h2, true_or, or_true, and_self, true_and]

theorem inv_next {X : Finset Cell} {a : OpenCell} {q : List OpenCell} {K D : Finset Cell}
    (h : Inv X ⟨a :: q, K⟩ D) (x : L) (n1 : ∀ b ∈ newOpen a x, b.pos ∈ X ∧ b.pos ∉ K)
    (n2 : ((newOpen a x).map OpenCell.pos).Nodup)
    (n3 : ∀ c ∈ X, c ∈ settled a x → c ∈ K ∨ c ∈ (newOpen a x).map OpenCell.pos)
    (n4 : ∀ b ∈ newOpen a x, b.pos ∈ settled a x) :
    ∃ T', step ⟨a :: q, K⟩ x = some T' ∧ Inv X T' (insert a.pos D) := by
  have ha := h.opn a (by simp)
  have haK : a.pos ∈ K := (h.known _ ha.1).2 (Or.inr (by simp))
  have hyw : ({a.pos + a.dir, a.pos - a.side} : Finset Cell) ⊆ settled a x := by
    cases x <;> simp [settled, Finset.insert_subset_iff]
  have hnd := h.nodup
  simp only [List.map_cons, List.nodup_cons] at hnd
  have hqK : ∀ b ∈ q, b.pos ∈ K := fun b hb =>
    (h.known _ (h.opn b (by simp [hb])).1).2 (Or.inr (by simp; right; exact ⟨b, hb, rfl⟩))
  refine ⟨⟨q ++ newOpen a x, K ∪ settled a x⟩, ?_, ?_⟩
  · simp only [step]; rw [if_pos fun b hb => (n1 b hb).2]
  constructor
  · intro c hc
    have hk := h.known c hc
    simp only [List.map_cons, List.mem_cons] at hk
    simp only [Finset.mem_union, Finset.mem_insert, List.map_append, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · rcases hk.1 h1 with h2 | h2 | h2 <;> tauto
      · rcases n3 c hc h1 with h2 | h2
        · rcases hk.1 h2 with h2 | h2 | h2 <;> tauto
        · tauto
    · rintro ((h1 | h1) | h1 | h1)
      · subst h1; exact Or.inl haK
      · exact Or.inl (hk.2 (Or.inl h1))
      · exact Or.inl (hk.2 (Or.inr (Or.inr h1)))
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1
        exact Or.inr (n4 b hb)
  · exact Finset.insert_subset ha.1 h.dead
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · have := h.opn b (by simp [hb])
      refine ⟨this.1, ?_⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hnd.1 (e ▸ List.mem_map_of_mem hb), this.2⟩
    · refine ⟨(n1 b hb).1, ?_⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => (n1 b hb).2 (e ▸ haK), fun e => (n1 b hb).2 ((h.known _ (n1 b hb).1).2 (Or.inl e))⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hnd.2, n2, ?_⟩
    intro c hc d hd e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hd
    exact (n1 b' hb').2 (e ▸ hqK b hb)
  · intro c hc d hd
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have ho := h.ok.1
      rcases fr_nbr (h.fr a (by simp)) hd with e | e | e | e <;> subst e
      · exact Finset.mem_union_right _ (hyw (by simp))
      · exact Finset.mem_union_left _ ho.1
      · exact Finset.mem_union_left _ ho.2.1
      · exact Finset.mem_union_right _ (hyw (by simp))
    · exact Finset.mem_union_left _ (h.closed c hc d hd)
  · exact (h.ok.2.mono (Finset.union_subset_union_right hyw)).append (ok_new haK h.ok.1.2.1 h.ok.1.2.2 x)
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact h.fr b (by simp [hb])
    · exact fr_new (h.fr a (by simp)) hb

theorem fr_ne {a : OpenCell} (h : Fr a) :
    a.pos + a.dir ≠ a.pos - a.side ∧ a.pos + a.dir ≠ a.pos + a.dir - a.side ∧
      a.pos - a.side ≠ a.pos + a.dir := by
  obtain ⟨p, d, s⟩ := a
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h1 with h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 <;> simp only at h1 h2 h3 <;> subst h1 <;> subst h2 <;>
    simp at h3 <;> simp [Prod.ext_iff] <;> omega

theorem inv_step {X : Finset Cell} {a : OpenCell} {q : List OpenCell} {K D : Finset Cell}
    (h : Inv X ⟨a :: q, K⟩ D) : ∃ x T', step ⟨a :: q, K⟩ x = some T' ∧ Inv X T' (insert a.pos D) := by
  obtain ⟨d1, d2, d3⟩ := fr_ne (h.fr a (by simp))
  by_cases hw : a.pos - a.side ∈ X ∧ a.pos - a.side ∉ K
  · by_cases hy : a.pos + a.dir ∈ X ∧ a.pos + a.dir ∉ K
    · refine ⟨.L5, inv_next h _ ?_ ?_ ?_ ?_⟩
      · simp [newOpen, hw, hy]
      · simpa [newOpen] using d3
      · intro c _ hs; simp [settled] at hs; simp [newOpen]; tauto
      · simp [newOpen, settled]
    · refine ⟨.L4, inv_next h _ ?_ ?_ ?_ ?_⟩
      · simp [newOpen, hw]
      · simp [newOpen]
      · intro c hc hs; simp [settled] at hs; simp [newOpen]
        rcases hs with rfl | rfl <;> tauto
      · simp [newOpen, settled]
  · by_cases hy : a.pos + a.dir ∈ X ∧ a.pos + a.dir ∉ K
    · by_cases hz : a.pos + a.dir - a.side ∈ X ∧ a.pos + a.dir - a.side ∉ K
      · refine ⟨.L3, inv_next h _ ?_ ?_ ?_ ?_⟩
        · simp [newOpen, hz, hy]
        · simpa [newOpen] using d2
        · intro c hc hs; simp [settled] at hs; simp [newOpen]
          rcases hs with rfl | rfl | rfl <;> tauto
        · simp [newOpen, settled]
      · refine ⟨.L2, inv_next h _ ?_ ?_ ?_ ?_⟩
        · simp [newOpen, hy]
        · simp [newOpen]
        · intro c hc hs; simp [settled] at hs; simp [newOpen]
          rcases hs with rfl | rfl | rfl <;> tauto
        · simp [newOpen, settled]
    · refine ⟨.L1, inv_next h _ ?_ ?_ ?_ ?_⟩
      · simp [newOpen]
      · simp [newOpen]
      · intro c hc hs; simp [settled] at hs; simp [newOpen]
        rcases hs with rfl | rfl <;> tauto
      · simp [newOpen]

/-- Follow `X` to the end. -/
theorem guided {X : Finset Cell} (hX : Connected X) : ∀ (n : ℕ) (T : Twig) (D : Finset Cell),
    Inv X T D → X.card = D.card + n → (∃ c ∈ X, c ∈ T.known) →
    ∃ w K', run T w = some ⟨[], K'⟩ ∧ w.length = n ∧ deadAfter T D w = X := by
  intro n
  induction n with
  | zero =>
    intro T D h hn hne
    have hD : D = X := Finset.eq_of_subset_of_card_le h.dead (by omega)
    obtain ⟨q, K⟩ := T
    have : q = [] := by
      rcases q with _ | ⟨a, q⟩
      · rfl
      · exact absurd (hD ▸ (h.opn a (by simp)).1) (h.opn a (by simp)).2
    subst this
    exact ⟨[], K, rfl, rfl, hD⟩
  | succ n ih =>
    intro T D h hn hne
    obtain ⟨q, K⟩ := T
    rcases q with _ | ⟨a, q⟩
    · exfalso
      obtain ⟨c, hc, hcK⟩ := hne
      have key : ∀ d, Relation.ReflTransGen (fun u v => Adj u v ∧ v ∈ X) c d → d ∈ D := by
        intro d hd
        induction hd with
        | refl => simpa using (h.known c hc).1 hcK
        | tail _ h2 ih2 => simpa using (h.known _ h2.2).1 (h.closed _ ih2 _ h2.1)
      have : X ⊆ D := fun d hd => key d (hX c hc d hd)
      have := Finset.card_le_card this
      omega
    · obtain ⟨x, T', h1, h2⟩ := inv_step h
      have ha := h.opn a (by simp)
      obtain ⟨w, K', e1, e2, e3⟩ := ih T' (insert a.pos D) h2
        (by rw [Finset.card_insert_of_notMem ha.2]; omega)
        ⟨a.pos, ha.1, by
          exact (h2.known _ ha.1).2 (Or.inl (Finset.mem_insert_self _ _))⟩
      refine ⟨x :: w, K', ?_, by simp [e2], ?_⟩
      · rw [run_cons h1, e1]
      · simp only [deadAfter, h1]; exact e3

/-- The connected sets that contain the root and avoid its L-context. -/
def Rooted (X : Finset Cell) : Prop :=
  Connected X ∧ (0, 0) ∈ X ∧ (-1, 0) ∉ X ∧ (-1, -1) ∉ X ∧ (0, -1) ∉ X ∧ (1, -1) ∉ X

/-- The words without open cells. -/
def Closed (w : List L) : Prop := HasOpen w 0

/-- **Twigs without open cells are at least as many as rooted sets.** -/
theorem rooted_word {X : Finset Cell} (h : Rooted X) :
    ∃ w, Closed w ∧ w.length = X.card ∧ deadAfter start ∅ w = X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hi : Inv X start ∅ := by
    constructor
    · intro c hc
      simp only [start, Finset.mem_insert, Finset.mem_singleton, List.map_cons, List.map_nil,
        List.mem_singleton, Finset.notMem_empty, false_or]
      constructor
      · rintro (h | h | h | h | h)
        · exact h
        all_goals subst h; contradiction
      · exact Or.inl
    · simp
    · simp [start, h2]
    · simp [start]
    · simp
    · simp [start, Ok]
    · simp [start, Fr, Unit4]
  obtain ⟨w, K', e1, e2, e3⟩ := guided h1 X.card start ∅ hi (by simp) ⟨(0, 0), h2, by simp [start]⟩
  exact ⟨w, ⟨_, e1, rfl⟩, e2, e3⟩

end KlarnerRivest
