import conjectures.polyomino_upper_procedure.Statement

/-! Plans: trees that tell every open cell what to do. If the cells of a plan keep out of each other's
way, the procedure can carry it out. -/

namespace KlarnerRivest

/-- Go on from the twig `T` with the word `w`. -/
def run (T : Twig) (w : List L) : Option Twig := w.foldlM step T

theorem run_nil (T : Twig) : run T [] = some T := rfl

theorem run_cons {T T' : Twig} {x : L} {w : List L} (h : step T x = some T') :
    run T (x :: w) = run T' w := by simp [run, h]

theorem run_append {T T' : Twig} {v w : List L} (h : run T v = some T') :
    run T (v ++ w) = run T' w := by
  unfold run at *
  rw [List.foldlM_append, h]; rfl

inductive Tree
  | leaf
  | st (t : Tree)
  | tn (t : Tree)
  | br (t1 t2 : Tree)

/-- From the frame of the cell in front to that of the open cell. -/
def S (c : Cell) : Cell := (c.1 + 1, -c.2)
/-- From the frame of the cell on the unknown side to that of the open cell. -/
def R (c : Cell) : Cell := (-c.2, -1 - c.1)

namespace Tree

/-- The cells that are opened (in the frame of the root). -/
def New : Tree → Set Cell
  | leaf => ∅
  | st t => {(1, 0)} ∪ S '' New t
  | tn t => {(0, -1)} ∪ R '' New t
  | br t1 t2 => {(0, -1), (1, 0)} ∪ (R '' New t1 ∪ S '' New t2)

/-- The cells that become known. -/
def Touch : Tree → Set Cell
  | leaf => ∅
  | st t => {(1, 0), (0, -1), (1, -1)} ∪ S '' Touch t
  | tn t => {(1, 0), (0, -1)} ∪ R '' Touch t
  | br t1 t2 => {(1, 0), (0, -1)} ∪ (R '' Touch t1 ∪ S '' Touch t2)

def Valid : Tree → Prop
  | leaf => True
  | st t => Valid t ∧ ∀ c ∈ New t, S c ∉ ({(1, 0), (0, -1), (1, -1)} : Set Cell)
  | tn t => Valid t ∧ ∀ c ∈ New t, R c ∉ ({(1, 0), (0, -1)} : Set Cell)
  | br t1 t2 => Valid t1 ∧ Valid t2 ∧ (∀ c ∈ New t1, R c ∉ ({(1, 0), (0, -1)} : Set Cell)) ∧
      (∀ c ∈ New t2, S c ∉ ({(1, 0), (0, -1)} : Set Cell)) ∧
      (∀ c ∈ New t1, ∀ d ∈ Touch t2, R c ≠ S d) ∧ (∀ c ∈ Touch t1, ∀ d ∈ New t2, R c ≠ S d)

/-- All leaves have depth `n`. -/
def Dep : Tree → ℕ → Prop
  | leaf, n => n = 0
  | st t, n => ∃ m, n = m + 1 ∧ Dep t m
  | tn t, n => ∃ m, n = m + 1 ∧ Dep t m
  | br t1 t2, n => ∃ m, n = m + 1 ∧ Dep t1 m ∧ Dep t2 m

def nodes : Tree → ℕ
  | leaf => 0
  | st t => nodes t + 1
  | tn t => nodes t + 1
  | br t1 t2 => nodes t1 + nodes t2 + 1

def leaves : Tree → ℕ
  | leaf => 1
  | st t => leaves t
  | tn t => leaves t
  | br t1 t2 => leaves t1 + leaves t2

def op : Tree → L
  | leaf => .L1
  | st _ => .L2
  | tn _ => .L4
  | br _ _ => .L5

def kids (a : OpenCell) : Tree → List (OpenCell × Tree)
  | leaf => []
  | st t => [(⟨a.pos + a.dir, a.dir, -a.side⟩, t)]
  | tn t => [(⟨a.pos - a.side, -a.side, -a.dir⟩, t)]
  | br t1 t2 => [(⟨a.pos - a.side, -a.side, -a.dir⟩, t1), (⟨a.pos + a.dir, a.dir, -a.side⟩, t2)]

end Tree

open Tree

/-- The place in the plane of the cell `c` in the frame of `a`. -/
def pl (a : OpenCell) (c : Cell) : Cell :=
  (a.pos.1 + c.1 * a.dir.1 + c.2 * a.side.1, a.pos.2 + c.1 * a.dir.2 + c.2 * a.side.2)

def Frame (a : OpenCell) : Prop :=
  a.dir.1 * a.side.2 - a.dir.2 * a.side.1 = 1 ∨ a.dir.1 * a.side.2 - a.dir.2 * a.side.1 = -1

theorem pl_S (a : OpenCell) (c : Cell) :
    pl ⟨a.pos + a.dir, a.dir, -a.side⟩ c = pl a (S c) := by
  ext <;> simp [pl, S] <;> ring

theorem pl_R (a : OpenCell) (c : Cell) :
    pl ⟨a.pos - a.side, -a.side, -a.dir⟩ c = pl a (R c) := by
  ext <;> simp [pl, R] <;> ring

theorem pl_inj {a : OpenCell} (h : Frame a) {c d : Cell} (e : pl a c = pl a d) : c = d := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [pl] at e1 e2
  have h1 : (c.1 - d.1) * (a.dir.1 * a.side.2 - a.dir.2 * a.side.1) = 0 := by linear_combination a.side.2 * e1 - a.side.1 * e2
  have h2 : (c.2 - d.2) * (a.dir.1 * a.side.2 - a.dir.2 * a.side.1) = 0 := by linear_combination a.dir.1 * e2 - a.dir.2 * e1
  rcases h with h | h <;> rw [h] at h1 h2 <;> ext <;> omega

theorem frame_S {a : OpenCell} (h : Frame a) : Frame ⟨a.pos + a.dir, a.dir, -a.side⟩ := by
  unfold Frame at *; simp only [Prod.fst_neg, Prod.snd_neg]
  rcases h with h | h
  · right; linarith
  · left; linarith

theorem frame_R {a : OpenCell} (h : Frame a) : Frame ⟨a.pos - a.side, -a.side, -a.dir⟩ := by
  unfold Frame at *; simp only [Prod.fst_neg, Prod.snd_neg]
  rcases h with h | h
  · right; linarith
  · left; linarith

/-- What is asked of the open cells `F`, each with its plan, when `K` is known. -/
structure Good (F : List (OpenCell × Tree)) (K : Finset Cell) : Prop where
  frame : ∀ p ∈ F, Frame p.1
  valid : ∀ p ∈ F, p.2.Valid
  fresh : ∀ p ∈ F, ∀ c ∈ p.2.New, pl p.1 c ∉ K
  apart : F.Pairwise fun p q => (∀ c ∈ p.2.New, ∀ d ∈ q.2.Touch, pl p.1 c ≠ pl q.1 d) ∧
    ∀ c ∈ p.2.Touch, ∀ d ∈ q.2.New, pl p.1 c ≠ pl q.1 d

theorem mem_settled {a : OpenCell} {t : Tree} (ht : t ≠ leaf) {c : Cell} (h : c ∈ settled a t.op) :
    ∃ d ∈ t.Touch, c = pl a d ∧ (∀ p ∈ t.kids a, ∀ e ∈ p.2.New, t.Valid → Frame a → pl p.1 e ≠ c) := by
  cases t with
  | leaf => exact absurd rfl ht
  | st t =>
    simp only [op, settled, Finset.mem_insert, Finset.mem_singleton] at h
    obtain ⟨d, hd, hc⟩ : ∃ d ∈ ({(1, 0), (0, -1), (1, -1)} : Set Cell), c = pl a d := by
      rcases h with h | h | h <;> subst h
      · exact ⟨(1, 0), by simp, by ext <;> simp [pl]⟩
      · exact ⟨(0, -1), by simp, by ext <;> simp [pl] <;> ring⟩
      · exact ⟨(1, -1), by simp, by ext <;> simp [pl] <;> ring⟩
    refine ⟨d, Or.inl hd, hc, ?_⟩
    intro p hp e he hv hf heq
    simp only [kids, List.mem_singleton] at hp; subst hp
    rw [pl_S, hc] at heq
    exact hv.2 e he (pl_inj hf heq ▸ hd)
  | tn t =>
    simp only [op, settled, Finset.mem_insert, Finset.mem_singleton] at h
    obtain ⟨d, hd, hc⟩ : ∃ d ∈ ({(1, 0), (0, -1)} : Set Cell), c = pl a d := by
      rcases h with h | h <;> subst h
      · exact ⟨(1, 0), by simp, by ext <;> simp [pl]⟩
      · exact ⟨(0, -1), by simp, by ext <;> simp [pl] <;> ring⟩
    refine ⟨d, Or.inl hd, hc, ?_⟩
    intro p hp e he hv hf heq
    simp only [kids, List.mem_singleton] at hp; subst hp
    rw [pl_R, hc] at heq
    exact hv.2 e he (pl_inj hf heq ▸ hd)
  | br t1 t2 =>
    simp only [op, settled, Finset.mem_insert, Finset.mem_singleton] at h
    obtain ⟨d, hd, hc⟩ : ∃ d ∈ ({(1, 0), (0, -1)} : Set Cell), c = pl a d := by
      rcases h with h | h <;> subst h
      · exact ⟨(1, 0), by simp, by ext <;> simp [pl]⟩
      · exact ⟨(0, -1), by simp, by ext <;> simp [pl] <;> ring⟩
    refine ⟨d, Or.inl hd, hc, ?_⟩
    intro p hp e he hv hf heq
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp <;> subst hp
    · rw [pl_R, hc] at heq
      exact hv.2.2.1 e he (pl_inj hf heq ▸ hd)
    · rw [pl_S, hc] at heq
      exact hv.2.2.2.1 e he (pl_inj hf heq ▸ hd)

/-- What a child opens or touches, its parent opens or touches. -/
theorem kids_sub {a : OpenCell} {t : Tree} {p : OpenCell × Tree} (hp : p ∈ t.kids a) :
    (∀ c ∈ p.2.New, ∃ d ∈ t.New, pl p.1 c = pl a d) ∧
      (∀ c ∈ p.2.Touch, ∃ d ∈ t.Touch, pl p.1 c = pl a d) := by
  cases t with
  | leaf => simp [kids] at hp
  | st t =>
    simp only [kids, List.mem_singleton] at hp; subst hp
    exact ⟨fun c hc => ⟨S c, Or.inr ⟨c, hc, rfl⟩, pl_S a c⟩, fun c hc => ⟨S c, Or.inr ⟨c, hc, rfl⟩, pl_S a c⟩⟩
  | tn t =>
    simp only [kids, List.mem_singleton] at hp; subst hp
    exact ⟨fun c hc => ⟨R c, Or.inr ⟨c, hc, rfl⟩, pl_R a c⟩, fun c hc => ⟨R c, Or.inr ⟨c, hc, rfl⟩, pl_R a c⟩⟩
  | br t1 t2 =>
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp <;> subst hp
    · exact ⟨fun c hc => ⟨R c, Or.inr (Or.inl ⟨c, hc, rfl⟩), pl_R a c⟩,
        fun c hc => ⟨R c, Or.inr (Or.inl ⟨c, hc, rfl⟩), pl_R a c⟩⟩
    · exact ⟨fun c hc => ⟨S c, Or.inr (Or.inr ⟨c, hc, rfl⟩), pl_S a c⟩,
        fun c hc => ⟨S c, Or.inr (Or.inr ⟨c, hc, rfl⟩), pl_S a c⟩⟩

theorem kids_fst {a : OpenCell} {t : Tree} : (t.kids a).map Prod.fst = newOpen a t.op := by
  cases t <;> rfl

theorem kids_frame {a : OpenCell} (h : Frame a) {t : Tree} (hv : t.Valid) {p : OpenCell × Tree}
    (hp : p ∈ t.kids a) : Frame p.1 ∧ p.2.Valid := by
  cases t with
  | leaf => simp [kids] at hp
  | st t => simp only [kids, List.mem_singleton] at hp; subst hp; exact ⟨frame_S h, hv.1⟩
  | tn t => simp only [kids, List.mem_singleton] at hp; subst hp; exact ⟨frame_R h, hv.1⟩
  | br t1 t2 =>
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp <;> subst hp
    · exact ⟨frame_R h, hv.1⟩
    · exact ⟨frame_S h, hv.2.1⟩

theorem newOpen_new {a : OpenCell} {t : Tree} {b : OpenCell} (hb : b ∈ newOpen a t.op) :
    ∃ d ∈ t.New, b.pos = pl a d := by
  have e1 : a.pos + a.dir = pl a (1, 0) := by ext <;> simp [pl]
  have e2 : a.pos - a.side = pl a (0, -1) := by ext <;> simp [pl] <;> ring
  cases t with
  | leaf => simp [op, newOpen] at hb
  | st t => simp only [op, newOpen, List.mem_singleton] at hb; subst hb; exact ⟨(1, 0), Or.inl rfl, e1⟩
  | tn t => simp only [op, newOpen, List.mem_singleton] at hb; subst hb; exact ⟨(0, -1), Or.inl rfl, e2⟩
  | br t1 t2 =>
    simp only [op, newOpen, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb <;> subst hb
    · exact ⟨(0, -1), Or.inl (by simp), e2⟩
    · exact ⟨(1, 0), Or.inl (by simp), e1⟩

theorem step_good {a : OpenCell} {t : Tree} {F : List (OpenCell × Tree)} {K : Finset Cell}
    (ht : t ≠ leaf) (h : Good ((a, t) :: F) K) :
    step ⟨a :: F.map Prod.fst, K⟩ t.op =
      some ⟨(F ++ t.kids a).map Prod.fst, K ∪ settled a t.op⟩ ∧
    Good (F ++ t.kids a) (K ∪ settled a t.op) := by
  have hfr : Frame a := h.frame (a, t) (by simp)
  have hva : t.Valid := h.valid (a, t) (by simp)
  have hnew := h.fresh (a, t) (by simp)
  have hap := List.pairwise_cons.1 h.apart
  constructor
  · have : ∀ b ∈ newOpen a t.op, b.pos ∉ K := by
      intro b hb
      obtain ⟨d, hd, e⟩ := newOpen_new hb
      rw [e]; exact hnew d hd
    simp only [step]
    rw [if_pos this, List.map_append, kids_fst]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h.frame p (by simp [hp])
      · exact (kids_frame hfr hva hp).1
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h.valid p (by simp [hp])
      · exact (kids_frame hfr hva hp).2
    · intro p hp c hc hk
      rcases List.mem_append.1 hp with hp | hp
      · rcases Finset.mem_union.1 hk with hk | hk
        · exact h.fresh p (by simp [hp]) c hc hk
        · obtain ⟨d, hd, e, -⟩ := mem_settled ht hk
          exact (hap.1 p hp).2 d hd c hc e.symm
      · rcases Finset.mem_union.1 hk with hk | hk
        · obtain ⟨d, hd, e⟩ := (kids_sub hp).1 c hc
          rw [e] at hk; exact hnew d hd hk
        · obtain ⟨d, hd, e, h2⟩ := mem_settled ht hk
          exact h2 p hp c hc hva hfr rfl
    · refine List.pairwise_append.2 ⟨hap.2, ?_, ?_⟩
      · cases t with
        | leaf => exact absurd rfl ht
        | st t => simp [kids]
        | tn t => simp [kids]
        | br t1 t2 =>
          simp only [kids, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
            false_imp_iff, implies_true, List.Pairwise.nil, and_true]
          constructor
          · intro c hc d hd e
            rw [pl_R, pl_S] at e
            exact hva.2.2.2.2.1 c hc d hd (pl_inj hfr e)
          · intro c hc d hd e
            rw [pl_R, pl_S] at e
            exact hva.2.2.2.2.2 c hc d hd (pl_inj hfr e)
      · intro p hp q hq
        constructor
        · intro c hc d hd e
          obtain ⟨d', hd', e'⟩ := (kids_sub hq).2 d hd
          exact (hap.1 p hp).2 d' hd' c hc (by rw [← e', e])
        · intro c hc d hd e
          obtain ⟨d', hd', e'⟩ := (kids_sub hq).1 d hd
          exact (hap.1 p hp).1 d' hd' c hc (by rw [← e', e])

def total (f : Tree → ℕ) (F : List (OpenCell × Tree)) : ℕ := (F.map fun p => f p.2).sum

theorem kids_total {a : OpenCell} {t : Tree} (ht : t ≠ leaf) :
    total nodes (t.kids a) + 1 = t.nodes ∧ total leaves (t.kids a) = t.leaves := by
  cases t <;> simp_all [total, kids, nodes, leaves]

theorem kids_dep {a : OpenCell} {t : Tree} {n : ℕ} (h : t.Dep (n + 1)) :
    t ≠ leaf ∧ ∀ p ∈ t.kids a, p.2.Dep n := by
  cases t with
  | leaf => simp [Dep] at h
  | st t => simpa [kids, Dep] using h
  | tn t => simpa [kids, Dep] using h
  | br t1 t2 => simpa [kids, Dep] using h

theorem total_append (f : Tree → ℕ) (F G : List (OpenCell × Tree)) :
    total f (F ++ G) = total f F + total f G := by simp [total]

theorem total_cons (f : Tree → ℕ) (p : OpenCell × Tree) (G : List (OpenCell × Tree)) :
    total f (p :: G) = f p.2 + total f G := by simp [total]

/-- One round. -/
theorem round (n : ℕ) : ∀ (F G : List (OpenCell × Tree)) (K : Finset Cell), Good (F ++ G) K →
    (∀ p ∈ F, p.2.Dep (n + 1)) → (∀ p ∈ G, p.2.Dep n) →
    ∃ w F' K', run ⟨(F ++ G).map Prod.fst, K⟩ w = some ⟨F'.map Prod.fst, K'⟩ ∧ Good F' K' ∧
      (∀ p ∈ F', p.2.Dep n) ∧ w.length + total nodes F' = total nodes F + total nodes G ∧
      total leaves F' = total leaves F + total leaves G := by
  intro F
  induction F with
  | nil => intro G K h _ hG; exact ⟨[], G, K, rfl, h, hG, by simp [total], by simp [total]⟩
  | cons p F ih =>
    intro G K h hF hG
    obtain ⟨a, t⟩ := p
    replace h : Good ((a, t) :: (F ++ G)) K := h
    obtain ⟨ht, hk⟩ : t ≠ leaf ∧ ∀ p ∈ t.kids a, p.2.Dep n := kids_dep (hF (a, t) (by simp))
    obtain ⟨h1, h2⟩ := step_good ht h
    rw [List.append_assoc] at h1 h2
    obtain ⟨w, F', K', e1, e2, e3, e4, e5⟩ := ih (G ++ t.kids a) _ h2
      (fun p hp => hF p (by simp [hp])) (by
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hG p hp
        · exact hk p hp)
    obtain ⟨k1, k2⟩ := kids_total (a := a) ht
    refine ⟨t.op :: w, F', K', ?_, e2, e3, ?_, ?_⟩
    · rw [← e1]; exact run_cons h1
    · rw [total_append] at e4; rw [total_cons, List.length_cons]; dsimp only; omega
    · rw [total_append] at e5; rw [total_cons]; dsimp only; omega

theorem forest (n : ℕ) : ∀ (F : List (OpenCell × Tree)) (K : Finset Cell), Good F K →
    (∀ p ∈ F, p.2.Dep n) → ∃ w q K', run ⟨F.map Prod.fst, K⟩ w = some ⟨q, K'⟩ ∧
      w.length = total nodes F ∧ q.length = total leaves F := by
  induction n with
  | zero =>
    intro F K _ h
    refine ⟨[], _, _, rfl, ?_, ?_⟩
    · have : ∀ p ∈ F, p.2.nodes = 0 := by
        intro p hp; have := h p hp
        rcases p with ⟨a, _ | _ | _ | _⟩ <;> simp_all [Dep, nodes]
      simp only [List.length_nil, total]
      symm; apply List.sum_eq_zero; simpa using fun x a b hb e => e ▸ this (a, b) hb
    · have : ∀ p ∈ F, p.2.leaves = 1 := by
        intro p hp; have := h p hp
        rcases p with ⟨a, _ | _ | _ | _⟩ <;> simp_all [Dep, leaves]
      rw [List.length_map, total, List.map_congr_left this]; simp
  | succ n ih =>
    intro F K h hF
    obtain ⟨w, F', K', e1, e2, e3, e4, e5⟩ := round n F [] K (by simpa using h) hF (by simp)
    obtain ⟨w', q, K'', f1, f2, f3⟩ := ih F' K' e2 e3
    refine ⟨w ++ w', q, K'', ?_, ?_, ?_⟩
    · rw [List.append_nil] at e1; rw [run_append e1, f1]
    · simp [total] at *; omega
    · simp [total] at *; omega

end KlarnerRivest
