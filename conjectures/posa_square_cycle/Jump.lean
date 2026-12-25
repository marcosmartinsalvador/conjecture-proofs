import conjectures.posa_square_cycle.Count
import conjectures.posa_square_cycle.Link

/-!
**Ways in and out with a jump.** In at place `i` with `c_{i-a-1} c_{i-a} c_i p q ..`, out at place `j`
with `.. q' p' c_j c_{j+b} c_{j+b+1}`: the places jumped over are at least as many as the points gained.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

/-- a square path from `p, q` to `q', p'` with `c_i` in front and `c_j`, `c_s`, `c_{s+1}` behind -/
theorem Path.wrap {p q q' p' : V} {P : List V} (hP : Path G f p q q' p' P)
    {u v w e z z' : V} (h1 : G.Adj u v) (h2 : G.Adj u w) (h3 : G.Adj v w) (h4 : G.Adj v p)
    (h5 : G.Adj w p) (h6 : G.Adj w q) (k1 : G.Adj q' e) (k2 : G.Adj p' e) (k3 : G.Adj p' z)
    (k4 : G.Adj e z) (k5 : G.Adj e z') (k6 : G.Adj z z') :
    SqP G (u :: v :: ((w :: (P ++ [e])) ++ [z, z'])) := by
  obtain ⟨M, m1⟩ := hP.start
  obtain ⟨M', m2⟩ := hP.fin
  have e1 : SqP G (P ++ [e, z, z']) := by
    have h5 := hP.path
    rw [m2] at h5
    have h6 := sqP_snoc h5 k1 k2
    have h7 : SqP G ((M' ++ [q']) ++ [p', e]) := by simpa using h6
    have h8 := sqP_snoc h7 k3 k4
    have h9 : SqP G ((M' ++ [q', p']) ++ [e, z]) := by simpa using h8
    have h10 := sqP_snoc h9 k5 k6
    rw [m2]; simpa using h10
  have e2 : u :: v :: ((w :: (P ++ [e])) ++ [z, z']) = u :: v :: w :: (P ++ [e, z, z']) := by simp
  rw [e2]
  rw [m1] at e1 ⊢
  exact ⟨h1, h2, h3, h4, h5, h6, e1⟩

theorem Behind.adj (hC : CycF G c f) {i a : ℕ} {x : V} (h : Behind G c f i x a) (h1 : 1 ≤ a)
    (hac : a + 1 ≤ c) : G.Adj (f (i + c - a - 1)) (f i) ∧ G.Adj (f (i + c - a)) (f i) := by
  rcases h.2 with rfl | h
  · have a1 := hC.adj1 (i + c - 1)
    have a2 := hC.adj2 (i + c - 1 - 1)
    rw [show i + c - 1 + 1 = i + c by omega, hC.per] at a1
    rw [show i + c - 1 - 1 + 2 = i + c by omega, hC.per] at a2
    exact ⟨a2, a1⟩
  · exact ⟨h.2.symm, h.1.symm⟩

theorem Ahead.adj (hC : CycF G c f) {i b : ℕ} {x : V} (h : Ahead G f i x b) :
    G.Adj (f i) (f (i + b)) ∧ G.Adj (f i) (f (i + b + 1)) := by
  rcases h.2 with rfl | h
  · exact ⟨hC.adj1 i, hC.adj2 i⟩
  · exact h

/-- **Join.** The two places may be in any order, as long as each jump goes over the other place. -/
theorem Opt.join (hC : Opt G c f) {p q q' p' : V} {P : List V} (hP : Path G f p q q' p' P)
    {i j a b : ℕ} (hij : i ≠ j) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hia : i < j + a)
    (hib : i < j + b) (hc : a + j + b + 1 ≤ c + i)
    (h1 : G.Adj p (f i))
    (h2 : G.Adj q (f i)) (ha : Behind G c f i p a)
    (k1 : G.Adj p' (f j)) (k2 : G.Adj q' (f j)) (hb : Ahead G f j p' b) :
    P.length + 3 + i ≤ a + j + b := by
  have hper := hC.per
  obtain ⟨a1, a2⟩ := ha.adj hC.toCycF ha1 (by omega)
  obtain ⟨b1, b2⟩ := hb.adj hC.toCycF
  have ne : ∀ r w, r < w → w < r + c → f r ≠ f w := hC.inj
  have hfij : f i ≠ f j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ne i j h (by omega)
    · exact (ne j i h (by omega)).symm
  have := hC.no_move (t := i + c - a - 1) (s := j + b + c) (by omega) (by omega)
    (f i :: (P ++ [f j])) ?_ ?_ ?_
  · simp only [List.length_cons, List.length_append, List.length_nil] at this
    omega
  · simp only [List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append,
      List.nodup_nil, List.not_mem_nil, not_false_iff, and_true, not_or, true_and]
    refine ⟨⟨fun h => hP.out _ h i rfl, hfij⟩, hP.nodup, ?_⟩
    rintro v hv _ rfl h
    exact hP.out v hv j h.symm
  · intro v hv r hr1 hr2 e
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv | rfl
    · refine ne (i + c) r (by omega) (by omega) ?_
      rw [hper, e]
    · exact hP.out v hv r e
    · refine ne (j + c) r (by omega) (by omega) ?_
      rw [hper, e]
  · rw [show i + c - a - 1 + 1 = i + c - a by omega, hper, show j + b + c + 1 = j + b + 1 + c by omega,
      hper]
    refine hP.wrap ?_ a1 a2 ha.1.symm h1.symm h2.symm k2 k1 hb.1 b1 b2 (hC.adj1 _)
    have := hC.adj1 (i + c - a - 1)
    rwa [show i + c - a - 1 + 1 = i + c - a by omega] at this

theorem first_way (P : ℕ → Prop) {c : ℕ} (hc : 1 ≤ c) :
    ∃ a, 1 ≤ a ∧ a ≤ c ∧ (∀ q, 1 ≤ q → q < a → ¬ P q) ∧ (a < c → P a) := by
  classical
  have h : ∃ a, 1 ≤ a ∧ (a = c ∨ P a) := ⟨c, hc, Or.inl rfl⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, Nat.find_min' h ⟨hc, Or.inl rfl⟩, fun q h1 h2 h3 =>
    Nat.find_min h h2 ⟨h1, Or.inr h3⟩, fun h1 => ?_⟩
  exact (Nat.find_spec h).2.resolve_left (by omega)

/-- the count with the first ways in and out at `a` behind and `b` ahead, also if they overlap -/
theorem Opt.count' (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) {i a b : ℕ} (hi : G.Adj x (f i))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : ∀ q, 1 ≤ q → q < b → ¬ Ahead G f i x q)
    (h2 : ∀ q, 1 ≤ q → q < a → ¬ Behind G c f i x q) :
    2 * deg G c f x ≤ 2 * nu G c f i + 2 * lam G c f x + 3 + max (c + 1 - a - b) 1 := by
  have h3 := hC.three
  by_cases hab : a + b ≤ c
  · have := hC.count hx hi ha hb hab h1 h2
    omega
  · obtain ⟨A, B, hA, hB, hA', hB', hAB⟩ : ∃ A B, 1 ≤ A ∧ 1 ≤ B ∧ A ≤ a ∧ B ≤ b ∧ A + B = c := by
      rcases le_or_gt c a with h | h
      · exact ⟨c - 1, 1, by omega, le_rfl, by omega, hb, by omega⟩
      · exact ⟨a, c - a, ha, by omega, le_rfl, by omega, by omega⟩
    have := hC.count hx hi hA hB hAB.le (fun q h h' => h1 q h (by omega))
      (fun q h h' => h2 q h (by omega))
    omega

/-- **Two neighbouring places.** `x` sees place `i` and not `i+1`, `x'` the other way round, each with
a neighbour that sees the same place. -/
theorem Opt.neighbours (hC : Opt G c f) {x y x' y' : V} {L i : ℕ} (hl : Linked G f L x y x' y')
    (hx : ∀ t, f t ≠ x) (hx' : ∀ t, f t ≠ x') (h1 : G.Adj x (f i)) (h2 : G.Adj y (f i))
    (h1' : G.Adj x' (f (i + 1))) (h2' : G.Adj y' (f (i + 1))) (n1 : ¬ G.Adj x (f (i + 1)))
    (n2 : ¬ G.Adj x' (f i)) :
    deg G c f x ≤ nu G c f i + lam G c f x + 2 ∨
    deg G c f x' ≤ nu G c f (i + 1) + lam G c f x' + 2 ∨
    L + deg G c f x + deg G c f x' ≤
      nu G c f i + nu G c f (i + 1) + lam G c f x + lam G c f x' + c + 1 := by
  have h3 := hC.three
  obtain ⟨a, a1, a2, a3, a4⟩ := first_way (Behind G c f i x) (c := c) (by omega)
  obtain ⟨b, b1, b2, b3, b4⟩ := first_way (Ahead G f i x) (c := c) (by omega)
  obtain ⟨a', a1', a2', a3', a4'⟩ := first_way (Behind G c f (i + 1) x') (c := c) (by omega)
  obtain ⟨b', b1', b2', b3', b4'⟩ := first_way (Ahead G f (i + 1) x') (c := c) (by omega)
  have hb : b ≠ 1 := by rintro rfl; exact n1 (b4 (by omega)).1
  have ha' : a' ≠ 1 := by
    rintro rfl
    have := (a4' (by omega)).1
    rw [show i + 1 + c - 1 = i + c by omega, hC.per] at this
    exact n2 this
  have k1 := hC.count' hx h1 a1 b1 b3 a3
  have k2 := hC.count' hx' h1' a1' b1' b3' a3'
  have j1 : a + b' + 2 ≤ c → L + 2 ≤ a + b' := fun h => by
    obtain ⟨P, hP, hPL⟩ := hl x y x' y' (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have := hC.join hP (i := i) (j := i + 1) (a := a) (b := b') (by omega) a1 b1' (by omega)
      (by omega) (by omega) h1 h2 (a4 (by omega)) h1' h2' (b4' (by omega))
    omega
  have j2 : a' + b ≤ c → L + 4 ≤ a' + b := fun h => by
    obtain ⟨P, hP, hPL⟩ := hl x y x' y' (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have := hC.join hP.symm (i := i + 1) (j := i) (a := a') (b := b) (by omega) a1' b1 (by omega)
      (by omega) (by omega) h1' h2' (a4' (by omega)) h1 h2 (b4 (by omega))
    rw [List.length_reverse] at this
    omega
  omega

end Posa
