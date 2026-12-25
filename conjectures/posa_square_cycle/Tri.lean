import conjectures.posa_square_cycle.Rows
import conjectures.posa_square_cycle.Heavy

/-!
A triangle `x, y, z` outside the cycle: `mu(x) + mu(y) + mu(z) <= h - 4`.
-/

namespace Posa

open Finset

/-- the window after `w` in one of the two periodic patterns -/
def compat (w w' : Nat) : Bool := (w' % 16 == w % 32 / 2) && (w' / 32 % 16 == w / 32 % 32 / 2) &&
  (w' / 1024 % 16 == w / 1024 / 2)

def nx (w : Nat) : Nat := (Fl.find? (compat w)).getD 0

theorem nx_step : ∀ w ∈ Fl, ∀ w' ∈ Fl, compat w w' = true → w' = nx w := by decide +kernel

/-- what a window of a periodic pattern leads to in fewer than six steps -/
def leads (w : Nat) : Bool := (List.range 6).any fun j =>
  let u := nx^[j] w
  let v := nx^[j + 2] w
  let r := nx^[j + 4] w
  ((u % 32 == 23) && (v % 32 == 29)) || ((u / 32 % 32 == 23) && (v / 32 % 32 == 29)) ||
    ((u / 1024 == 23) && (v / 1024 == 29)) || ((u == 24311) && (r == 30653))

theorem leads_true : ∀ w ∈ Fl, leads w = true := by decide +kernel

theorem patterns {X Y Z : ℕ → ℕ} (hX : ∀ t, X t ≤ 1) (hY : ∀ t, Y t ≤ 1) (hZ : ∀ t, Z t ≤ 1)
    (h : ∀ t, isF (code X t) (code Y t) (code Z t) = true) (t : ℕ) : ∃ s, t ≤ s ∧
      ((code X s = 23 ∧ code X (s + 2) = 29) ∨ (code Y s = 23 ∧ code Y (s + 2) = 29) ∨
        (code Z s = 23 ∧ code Z (s + 2) = 29) ∨
        (code X s = 23 ∧ code Y s = 23 ∧ code Z s = 23 ∧ code X (s + 4) = 29 ∧
          code Y (s + 4) = 29 ∧ code Z (s + 4) = 29)) := by
  set W : ℕ → ℕ := fun t => code X t + 32 * code Y t + 1024 * code Z t with hW
  have hmem : ∀ t, W t ∈ Fl := fun t => by
    have := h t; simpa [isF] using this
  have e : ∀ t, W t % 32 = code X t ∧ W t / 32 % 32 = code Y t ∧ W t / 1024 = code Z t := by
    intro t
    have := code_lt hX t
    have := code_lt hY t
    have := code_lt hZ t
    simp only [hW]; omega
  have hstep : ∀ t, W (t + 1) = nx (W t) := by
    intro t
    refine nx_step _ (hmem t) _ (hmem (t + 1)) ?_
    have half : ∀ {A : ℕ → ℕ}, (∀ t, A t ≤ 1) → code A (t + 1) % 16 = code A t / 2 := by
      intro A hA
      have h0 := hA t
      have h1 := hA (t + 1)
      have h2 := hA (t + 2)
      have h3 := hA (t + 3)
      have h4 := hA (t + 4)
      have h5 := hA (t + 5)
      simp only [code, add_assoc, Nat.reduceAdd]
      omega
    have a1 := half hX
    have a2 := half hY
    have a3 := half hZ
    have b1 := e t
    have b2 := e (t + 1)
    simp only [compat, Bool.and_eq_true, beq_iff_eq]
    omega
  have hit : ∀ j, W (t + j) = nx^[j] (W t) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ← ih, ← hstep]; rfl
  have := leads_true _ (hmem t)
  simp only [leads, List.any_eq_true, List.mem_range, ← hit, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at this
  obtain ⟨j, _, hj⟩ := this
  refine ⟨t + j, by omega, ?_⟩
  have b0 := e (t + j)
  have b2 := e (t + (j + 2))
  have b4 := e (t + (j + 4))
  rw [← add_assoc] at b2 b4
  simp only [← add_assoc] at hj
  rcases hj with ((h1 | h1) | h1) | h1
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

theorem swap_per (hper : ∀ t, f (t + c) = f t) (z : ℕ) (x : V) (t : ℕ) :
    swap c f z x (t + c) = swap c f z x t := by
  simp only [swap, Nat.add_mod_right, hper]

/-- three points in a row exchanged for a triangle -/
def swap3 (c : ℕ) (f : ℕ → V) (s : ℕ) (x y z : V) : ℕ → V :=
  swap c (swap c (swap c f (s + 3) x) (s + 4) y) (s + 5) z

theorem swap3_cycF (hC : CycF G c f) (hc : 9 ≤ c) {s : ℕ} {x y z : V} (hx : ∀ t, f t ≠ x)
    (hy : ∀ t, f t ≠ y) (hz : ∀ t, f t ≠ z) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (h1 : G.Adj x (f (s + 1))) (h2 : G.Adj x (f (s + 2))) (h3 : G.Adj y (f (s + 2)))
    (h4 : G.Adj y (f (s + 6))) (h5 : G.Adj z (f (s + 6))) (h6 : G.Adj z (f (s + 7))) :
    CycF G c (swap3 c f s x y z) := by
  set g := swap3 c f s x y z with hg
  have hper : ∀ t, g (t + c) = g t := swap_per (swap_per (swap_per hC.per _ _) _ _) _ _
  have g3 : g (s + 3) = x := by
    rw [hg, swap3, swap_ne z (by omega) (by omega) (by omega),
      swap_ne y (by omega) (by omega) (by omega), swap_self]
  have g4 : g (s + 4) = y := by
    rw [hg, swap3, swap_ne z (by omega) (by omega) (by omega), swap_self]
  have g5 : g (s + 5) = z := by rw [hg, swap3, swap_self]
  have gt : ∀ t, s + 1 ≤ t → t < s + 3 + c → t ≠ s + 3 → t ≠ s + 4 → t ≠ s + 5 → g t = f t := by
    intro t a1 a2 a3 a4 a5
    rw [hg, swap3, swap_ne z (by omega) (by omega) (by omega),
      swap_ne y (by omega) (by omega) (by omega), swap_ne x (by omega) (by omega) (by omega)]
  have hadj : ∀ i, i < c → G.Adj (g (s + 1 + i)) (g (s + 1 + i + 1)) ∧
      G.Adj (g (s + 1 + i)) (g (s + 1 + i + 2)) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i := by omega
    have f1 := gt (s + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f2 := gt (s + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f6 := gt (s + 6) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f7 := gt (s + 7) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases this with rfl | rfl | rfl | rfl | rfl | h
    · simp only [add_assoc, Nat.reduceAdd, f1, f2, g3]; exact ⟨hC.adj1 (s + 1), h1.symm⟩
    · simp only [add_assoc, Nat.reduceAdd, f2, g3, g4]; exact ⟨h2.symm, h3.symm⟩
    · simp only [add_assoc, Nat.reduceAdd, g3, g4, g5]; exact ⟨xy, xz⟩
    · simp only [add_assoc, Nat.reduceAdd, g4, g5, f6]; exact ⟨yz, h4⟩
    · simp only [add_assoc, Nat.reduceAdd, g5, f6, f7]; exact ⟨h5, h6⟩
    · rw [gt (s + 1 + i) (by omega) (by omega) (by omega) (by omega) (by omega),
        gt (s + 1 + i + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
        gt (s + 1 + i + 2) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ⟨hC.adj1 _, hC.adj2 _⟩
  have hall : ∀ t, G.Adj (g t) (g (t + 1)) ∧ G.Adj (g t) (g (t + 2)) := by
    intro t
    have hm : ∀ a b, a % c = b % c → g a = g b := by
      have hpm : ∀ t m, g (t + m * c) = g t := by
        intro t m
        induction m with
        | zero => simp
        | succ m ih => rw [show t + (m + 1) * c = t + m * c + c by ring, hper, ih]
      have : ∀ a, g (a % c) = g a := fun a => by
        conv_rhs => rw [← Nat.mod_add_div a c, mul_comm]
        rw [hpm]
      intro a b hab
      rw [← this a, ← this b, hab]
    have hle : s + 1 ≤ t + (s + 1) * c := by nlinarith
    have key : ∀ j, (s + 1 + (t + (s + 1) * c - (s + 1)) % c + j) % c = (t + j) % c := by
      intro j
      have e : (s + 1 + (t + (s + 1) * c - (s + 1)) % c) % c = t % c := by
        rw [Nat.add_mod_mod, Nat.add_sub_cancel' hle, Nat.add_mul_mod_self_right]
      rw [Nat.add_mod, e, ← Nat.add_mod]
    have := hadj _ (Nat.mod_lt (t + (s + 1) * c - (s + 1)) (show 0 < c by omega))
    have k0 := key 0
    simp only [Nat.add_zero] at k0
    rw [hm _ _ k0, hm _ _ (key 1), hm _ _ (key 2)] at this
    exact this
  refine ⟨hC.three, hper, ?_, fun t => (hall t).1, fun t => (hall t).2⟩
  intro a b hab hbc
  have n1 : ∀ e, ¬ (a % c = e % c ∧ b % c = e % c) := fun e he =>
    mod_ne (c := c) (s := a) (z := b) (by omega) (by omega) (by omega) (he.1.trans he.2.symm)
  have n3 := n1 (s + 3)
  have n4 := n1 (s + 4)
  have n5 := n1 (s + 5)
  simp only [hg, swap3, swap]
  split_ifs <;> first
    | exact absurd ⟨‹_›, ‹_›⟩ n3
    | exact absurd ⟨‹_›, ‹_›⟩ n4
    | exact absurd ⟨‹_›, ‹_›⟩ n5
    | exact xy.ne | exact xz.ne | exact yz.ne | exact xy.ne' | exact xz.ne' | exact yz.ne'
    | exact hx _ | exact hy _ | exact hz _ | exact (hx _).symm | exact (hy _).symm
    | exact (hz _).symm
    | exact hC.inj a b hab hbc

/-- The pattern 333 0 3 0 333 seen by a triangle gives a longer square cycle. -/
theorem Opt.no_333 (hC : Opt G c f) (hc : 9 ≤ c) {s : ℕ} {x y z : V} (hx : ∀ t, f t ≠ x)
    (hy : ∀ t, f t ≠ y) (hz : ∀ t, f t ≠ z) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (h : ∀ j ∈ ({0, 1, 2, 4, 6, 7, 8} : Finset ℕ), G.Adj x (f (s + j)) ∧ G.Adj y (f (s + j)) ∧
      G.Adj z (f (s + j))) : False := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h4 := h 4 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  rw [Nat.add_zero] at h0
  have hcyc := swap3_cycF hC.toCycF hc hx hy hz xy xz yz h1.1 h2.1 h2.2.1 h6.2.1 h6.2.2 h7.2.2
  have p1 := swap_per hC.per (s + 3) x
  have p2 := swap_per p1 (s + 4) y
  have c1 := chords_swap (G := G) (m := 3) (z := s) (x := x) hC.per
    (fun z x => swap_per hC.per z x) (by omega) (by omega)
  have c2 := chords_swap (G := G) (m := 3) (z := s + 1) (x := y) p1 (fun z x => swap_per p1 z x)
    (by omega) (by omega)
  have c3 := chords_swap (G := G) (m := 3) (z := s + 2) (x := z) p2 (fun z x => swap_per p2 z x)
    (by omega) (by omega)
  have hopt := (hC.opt _ hcyc).1
  simp only [add_assoc, Nat.reduceAdd, Nat.reduceMul] at c1 c2 c3
  have e1 : swap c f (s + 3) x (s + 1) = f (s + 1) := swap_ne x (by omega) (by omega) (by omega)
  have e7 : swap c f (s + 3) x (s + 7) = f (s + 7) := swap_ne x (by omega) (by omega) (by omega)
  have e2 : swap c (swap c f (s + 3) x) (s + 4) y (s + 2) = f (s + 2) := by
    rw [swap_ne y (by omega) (by omega) (by omega), swap_ne x (by omega) (by omega) (by omega)]
  have e8 : swap c (swap c f (s + 3) x) (s + 4) y (s + 8) = f (s + 8) := by
    rw [swap_ne y (by omega) (by omega) (by omega), swap_ne x (by omega) (by omega) (by omega)]
  have e5 : swap c (swap c f (s + 3) x) (s + 4) y (s + 5) = f (s + 5) := by
    rw [swap_ne y (by omega) (by omega) (by omega), swap_ne x (by omega) (by omega) (by omega)]
  rw [ite_eq_left h0.1.symm, ite_eq_left h6.1] at c1
  rw [e1, e7, ite_eq_left h1.2.1.symm, ite_eq_left h7.2.1] at c2
  rw [e2, e8, e5, ite_eq_left h2.2.2.symm, ite_eq_left h8.2.2] at c3
  rw [swap3] at hopt
  have hch : G.Adj (f (s + 5)) (f (s + 8)) := by
    classical
    by_contra hcon
    rw [ite_eq_right hcon] at c3
    have : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by split_ifs <;> omega
    have q1 := this (G.Adj (f s) (f (s + 3)))
    have q2 := this (G.Adj (f (s + 3)) (f (s + 6)))
    have q3 := this (G.Adj (f (s + 1)) (swap c f (s + 3) x (s + 4)))
    have q4 := this (G.Adj (swap c f (s + 3) x (s + 4)) (f (s + 7)))
    have q5 := this (G.Adj (f (s + 2)) (f (s + 5)))
    omega
  have a4 := hC.adj1 (s + 4)
  have a4' := hC.adj2 (s + 4)
  have a5 := hC.adj1 (s + 5)
  have a5' := hC.adj2 (s + 5)
  have a6 := hC.adj1 (s + 6)
  have a7 := hC.adj1 (s + 7)
  have a1 := hC.adj1 (s + 1)
  simp only [add_assoc, Nat.reduceAdd] at a4 a4' a5 a5' a6 a7 a1
  have := hC.no_move_perm (t := s + 1) (s := s + 7) (by omega) (by omega)
    [x, y, z, f (s + 4), f (s + 6), f (s + 5)] [x, y, z] (s + 4) 3 (by perm_tac)
    (by simp [xy.ne, xz.ne, yz.ne]) (by simp [hx, hy, hz]) (by omega) (by omega)
    (by simp [h1.1.symm, h2.1.symm, h2.2.1.symm, xy, xz, yz, h4.2.1, h4.2.2, h6.2.2, a4, a4', a5.symm,
      a5', a6, a7, a1, hch])
  simp at this
  omega

variable [Fintype V] {k : ℕ} {H : Finset V}

theorem Ctx.tri (h : Ctx G k c f H) (h3 : 3 ≤ #H) {x y z : V} (hx : x ∈ H) (hy : y ∈ H)
    (hz : z ∈ H) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    mu G H x + mu G H y + mu G H z + 4 ≤ #H := by
  by_contra hcon
  have d1 := h.deg_ge hx
  have d2 := h.deg_ge hy
  have d3 := h.deg_ge hz
  have hcc := h.card
  have hsm := h.small
  have hO := h.opt
  have ox := h.out hx
  have oy := h.out hy
  have oz := h.out hz
  have two : ∀ {a b : V}, (∀ t, f t ≠ a) → (∀ t, f t ≠ b) → G.Adj a b →
      NoP (row G f a) (row G f b) (row G f a) (row G f b) := by
    intro a b oa ob ab t s hs a1 a2 a3 a4 a5 a6
    have hP : Path G f a b a b [a, b] := ⟨⟨[], rfl⟩, ⟨[], rfl⟩, by simp [ab.ne],
      by simp only [List.mem_cons, List.not_mem_nil, or_false]
         rintro v (rfl | rfl) t
         · exact oa t
         · exact ob t, ab⟩
    have := hO.link hP (t := t) (s := s) (by omega) (by omega) (row_one.1 a1) (row_one.1 a2)
      (row_one.1 a3) (row_one.1 a4) (row_one.1 a5) (row_one.1 a6)
    simp at this; omega
  have three : ∀ {a b d : V}, (∀ t, f t ≠ a) → (∀ t, f t ≠ b) → (∀ t, f t ≠ d) → G.Adj a b →
      G.Adj a d → G.Adj b d → NoP (row G f a) (row G f b) (row G f b) (row G f d) := by
    intro a b d oa ob od ab ad bd t s hs a1 a2 a3 a4 a5 a6
    have hP : Path G f a b b d [a, b, d] := ⟨⟨[d], rfl⟩, ⟨[a], rfl⟩,
      by simp [ab.ne, ad.ne, bd.ne],
      by simp only [List.mem_cons, List.not_mem_nil, or_false]
         rintro v (rfl | rfl | rfl) t
         · exact oa t
         · exact ob t
         · exact od t, by simp [ab, ad, bd]⟩
    have := hO.link hP (t := t) (s := s) (by omega) (by omega) (row_one.1 a1) (row_one.1 a2)
      (row_one.1 a3) (row_one.1 a4) (row_one.1 a5) (row_one.1 a6)
    simp at this; omega
  have hF := three_rows (c := c) (by omega) (row_le (G := G) (f := f) x) (row_le y) (row_le z)
    (row_per hO.toCycF x) (row_per hO.toCycF y) (row_per hO.toCycF z) (row_four hO ox)
    (row_four hO oy) (row_four hO oz) (two ox oy xy) (two oy ox xy.symm) (two ox oz xz)
    (two oz ox xz.symm) (two oy oz yz) (two oz oy yz.symm) (three ox oy oz xy xz yz)
    (three ox oz oy xz xy yz.symm) (three oy ox oz xy.symm yz xz)
    (three oy oz ox yz xy.symm xz.symm) (three oz ox oy xz.symm yz.symm xy)
    (three oz oy ox yz.symm xz.symm xy.symm)
    (by rw [sum_add_distrib, sum_add_distrib]
        change 2 * c ≤ deg G c f x + deg G c f y + deg G c f z
        omega)
  obtain ⟨s, hs, hp⟩ := patterns (row_le (G := G) (f := f) x) (row_le y) (row_le z) hF 1
  -- one row 1110111
  have one : ∀ {a : V}, (∀ t, f t ≠ a) → code (row G f a) s = 23 → code (row G f a) (s + 2) = 29 →
      False := by
    intro a oa e1 e2
    have b0 := row_le (G := G) (f := f) a s
    have b1 := row_le (G := G) (f := f) a (s + 1)
    have b2 := row_le (G := G) (f := f) a (s + 2)
    have b3 := row_le (G := G) (f := f) a (s + 3)
    have b4 := row_le (G := G) (f := f) a (s + 4)
    have b5 := row_le (G := G) (f := f) a (s + 5)
    have b6 := row_le (G := G) (f := f) a (s + 6)
    simp only [code, add_assoc, Nat.reduceAdd] at e1 e2
    obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
    simp only [add_assoc, Nat.reduceAdd] at *
    refine hO.no_fk oa p 0 (by omega) (row_one.1 (by omega)) (row_one.1 (by omega))
      (row_one.1 (by omega)) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (row_one.1 ?_)
    · obtain rfl : i = 0 := by omega
      exact row_zero.1 (by simp only [Nat.mul_zero, Nat.add_zero]; omega)
    · obtain rfl : i = 0 := by omega
      exact row_one.1 (by simp only [Nat.mul_zero, Nat.add_zero, add_assoc, Nat.reduceAdd]; omega)
    · obtain rfl : i = 0 := by omega
      exact row_one.1 (by simp only [Nat.mul_zero, Nat.add_zero, add_assoc, Nat.reduceAdd]; omega)
    · simp only [Nat.mul_zero, Nat.add_zero, add_assoc, Nat.reduceAdd]; omega
  rcases hp with hp | hp | hp | ⟨p1, p2, p3, p4, p5, p6⟩
  · exact one ox hp.1 hp.2
  · exact one oy hp.1 hp.2
  · exact one oz hp.1 hp.2
  · have val : ∀ {a : V}, code (row G f a) s = 23 → code (row G f a) (s + 4) = 29 →
        ∀ j ∈ ({0, 1, 2, 4, 6, 7, 8} : Finset ℕ), G.Adj a (f (s + j)) := by
      intro a e1 e2 j hj
      have b0 := row_le (G := G) (f := f) a s
      have b1 := row_le (G := G) (f := f) a (s + 1)
      have b2 := row_le (G := G) (f := f) a (s + 2)
      have b3 := row_le (G := G) (f := f) a (s + 3)
      have b4 := row_le (G := G) (f := f) a (s + 4)
      have b5 := row_le (G := G) (f := f) a (s + 5)
      have b6 := row_le (G := G) (f := f) a (s + 6)
      have b7 := row_le (G := G) (f := f) a (s + 7)
      have b8 := row_le (G := G) (f := f) a (s + 8)
      simp only [code, add_assoc, Nat.reduceAdd] at e1 e2
      simp only [mem_insert, mem_singleton] at hj
      apply row_one.1
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | (simp only [Nat.add_zero]; omega)
    exact hO.no_333 (by omega) ox oy oz xy xz yz fun j hj =>
      ⟨val p1 p4 j hj, val p2 p5 j hj, val p3 p6 j hj⟩

end Posa
