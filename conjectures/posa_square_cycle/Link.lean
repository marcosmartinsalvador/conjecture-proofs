import conjectures.posa_square_cycle.Bound
import conjectures.posa_square_cycle.Interval

/-!
Links: a square path outside an optimal square cycle, from two places of the cycle to two others.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

theorem sqP_snoc {A : List V} {a b d : V} (h : SqP G (A ++ [a, b])) (h1 : G.Adj a d)
    (h2 : G.Adj b d) : SqP G (A ++ [a, b, d]) := by
  have h3 : G.Adj a b := by simpa using sqP_right A h
  exact sqP_glue A a b [d] h ⟨h3, h1, h2⟩

theorem sqP_reverse {l : List V} (h : SqP G l) : SqP G l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have h' := ih (sqP_tail h)
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simpa using (show G.Adj a b from h).symm
      | cons d l =>
        have e : (a :: b :: d :: l).reverse = l.reverse ++ [d, b, a] := by simp
        have e' : (b :: d :: l).reverse = l.reverse ++ [d, b] := by simp
        rw [e]; rw [e'] at h'
        exact sqP_snoc h' h.2.1.symm h.1.symm

/-- `P` is a square path with points outside the cycle that starts `p, q` and ends `q', p'`. -/
structure Path (G : SimpleGraph V) (f : ℕ → V) (p q q' p' : V) (P : List V) : Prop where
  start : ∃ M, P = p :: q :: M
  fin : ∃ M, P = M ++ [q', p']
  nodup : P.Nodup
  out : ∀ v ∈ P, ∀ t, f t ≠ v
  path : SqP G P

theorem Path.symm {p q q' p' : V} {P : List V} (h : Path G f p q q' p' P) :
    Path G f p' q' q p P.reverse := by
  obtain ⟨⟨M, h1⟩, ⟨M', h2⟩, h3, h4, h5⟩ := h
  exact ⟨⟨M'.reverse, by rw [h2]; simp⟩, ⟨M.reverse, by rw [h1]; simp⟩, List.nodup_reverse.2 h3,
    fun v hv => h4 v (List.mem_reverse.1 hv), sqP_reverse h5⟩

/-- **The link.** -/
theorem Opt.link (hC : Opt G c f) {p q q' p' : V} {P : List V} (hP : Path G f p q q' p' P)
    {t s : ℕ} (h1 : t + 2 ≤ s) (h2 : s ≤ t + c)
    (a1 : G.Adj p (f t)) (a2 : G.Adj p (f (t + 1))) (a3 : G.Adj q (f (t + 1)))
    (b1 : G.Adj q' (f s)) (b2 : G.Adj p' (f s)) (b3 : G.Adj p' (f (s + 1))) :
    P.length + t + 2 ≤ s := by
  refine hC.no_move h1 h2 P hP.nodup (fun v hv i _ _ => hP.out v hv i) ?_
  obtain ⟨M, h3⟩ := hP.start
  obtain ⟨M', h4⟩ := hP.fin
  have e1 : SqP G (P ++ [f s, f (s + 1)]) := by
    have h5 := hP.path
    rw [h4] at h5
    have h6 := sqP_snoc h5 b1 b2
    have h7 : SqP G ((M' ++ [q']) ++ [p', f s]) := by simpa using h6
    have h8 := sqP_snoc h7 b3 (hC.adj1 s)
    rw [h4]; simpa using h8
  rw [h3] at e1 ⊢
  exact ⟨hC.adj1 t, a1.symm, a2.symm, a3.symm, e1⟩

/-- The four orientations of two edges are linked by paths with at least `L` points. -/
def Linked (G : SimpleGraph V) (f : ℕ → V) (L : ℕ) (x y x' y' : V) : Prop :=
  ∀ p q p' q', ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) → ((p' = x' ∧ q' = y') ∨ (p' = y' ∧ q' = x')) →
    ∃ P, Path G f p q q' p' P ∧ L ≤ P.length

theorem Linked.symm {L : ℕ} {x y x' y' : V} (h : Linked G f L x y x' y') :
    Linked G f L x' y' x y := by
  intro p q p' q' h1 h2
  obtain ⟨P, hP, hL⟩ := h p' q' p q h2 h1
  exact ⟨P.reverse, hP.symm, by simpa using hL⟩

theorem row_four (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) (t : ℕ) :
    row G f x t + row G f x (t + 1) + row G f x (t + 2) + row G f x (t + 3) ≤ 3 := by
  by_contra h
  have h0 := row_le (G := G) (f := f) x t
  have h1 := row_le (G := G) (f := f) x (t + 1)
  have h2 := row_le (G := G) (f := f) x (t + 2)
  have h3 := row_le (G := G) (f := f) x (t + 3)
  exact hC.no_four hx t (row_one.1 (by omega)) (row_one.1 (by omega)) (row_one.1 (by omega))
    (row_one.1 (by omega))

/-- Between an end of an interval of `xy` and a later start of an interval of `x'y'` there are more
than `L` places. -/
theorem link_iv (hC : Opt G c f) {x y x' y' : V} {L r r' : ℕ} {a b a' b' : ℕ → ℕ}
    (hl : Linked G f L x y x' y') (hLc : L < c)
    (h1 : Iv (row G f x) (row G f y) c r a b) (h2 : Iv (row G f x') (row G f y') c r' a' b')
    {j k : ℕ} (hlt : b k < a' j) : b k + L < a' j := by
  by_contra hcon
  obtain ⟨t, ht⟩ : ∃ t, b k = t + 1 := ⟨b k - 1, by have := h1.lt k; omega⟩
  have hb := h1.vb k
  have ha := h2.va j
  have e1 : ∃ p q, ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) ∧ G.Adj p (f t) := by
    have h3 := h1.lt k
    by_cases h4 : a k = t
    · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, row_one.1 (h4 ▸ (h1.va k).1)⟩
    · have h5 := h1.mid k t (by omega) (by omega)
      have := row_le (G := G) (f := f) x t
      by_cases h6 : row G f x t = 1
      · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, row_one.1 h6⟩
      · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, row_one.1 (by omega)⟩
  have e2 : ∃ p q, ((p = x' ∧ q = y') ∨ (p = y' ∧ q = x')) ∧ G.Adj p (f (a' j + 1)) := by
    have h3 := h2.lt j
    by_cases h4 : b' j = a' j + 1
    · exact ⟨x', y', Or.inl ⟨rfl, rfl⟩, row_one.1 (h4 ▸ (h2.vb j).1)⟩
    · have h5 := h2.mid j (a' j + 1) (by omega) (by omega)
      have := row_le (G := G) (f := f) x' (a' j + 1)
      by_cases h6 : row G f x' (a' j + 1) = 1
      · exact ⟨x', y', Or.inl ⟨rfl, rfl⟩, row_one.1 h6⟩
      · exact ⟨y', x', Or.inr ⟨rfl, rfl⟩, row_one.1 (by omega)⟩
  obtain ⟨p, q, hpq, h3⟩ := e1
  obtain ⟨p', q', hpq', h4⟩ := e2
  obtain ⟨P, hP, hPL⟩ := hl p q p' q' hpq hpq'
  have h5 : G.Adj p (f (t + 1)) ∧ G.Adj q (f (t + 1)) := by
    rw [← ht]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨row_one.1 hb.1, row_one.1 hb.2⟩
    · exact ⟨row_one.1 hb.2, row_one.1 hb.1⟩
  have h6 : G.Adj p' (f (a' j)) ∧ G.Adj q' (f (a' j)) := by
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨row_one.1 ha.1, row_one.1 ha.2⟩
    · exact ⟨row_one.1 ha.2, row_one.1 ha.1⟩
  have := hC.link hP (t := t) (s := a' j) (by omega) (by omega) h3 h5.1 h5.2 h6.2 h6.1 h4
  omega

/-- The interval lemma for two linked edges. -/
theorem linked_two (hC : Opt G c f) {x y x' y' : V} {L r r' : ℕ}
    (hl : Linked G f L x y x' y') (hLc : L < c)
    (hx : ∀ t, f t ≠ x) (hy : ∀ t, f t ≠ y) (hx' : ∀ t, f t ≠ x') (hy' : ∀ t, f t ≠ y')
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (h1 : deg G c f x + deg G c f y = c + r)
    (h2 : deg G c f x' + deg G c f y' = c + r') : ∃ a b a' b' : ℕ → ℕ,
      Iv (row G f x) (row G f y) c r a b ∧ Iv (row G f x') (row G f y') c r' a' b' ∧
      Two c L r r' a b a' b' := by
  have hc : 0 < c := by have := hC.three; omega
  obtain ⟨a, b, i1⟩ := exists_iv hc hr (row_le (G := G) (f := f) x) (row_le y)
    (row_per hC.toCycF x) (row_per hC.toCycF y) (row_four hC hx) (row_four hC hy)
    (by rw [sum_add_distrib]; exact h1)
  obtain ⟨a', b', i2⟩ := exists_iv hc hr' (row_le (G := G) (f := f) x') (row_le y')
    (row_per hC.toCycF x') (row_per hC.toCycF y') (row_four hC hx') (row_four hC hy')
    (by rw [sum_add_distrib]; exact h2)
  exact ⟨a, b, a', b', i1, i2, i1.lt, i1.le, i1.pb, i1.span, i2.lt, i2.le, i2.pa, i2.span,
    fun j k h => link_iv hC hl hLc i1 i2 h, fun j k h => link_iv hC hl.symm hLc i2 i1 h⟩

end Posa
