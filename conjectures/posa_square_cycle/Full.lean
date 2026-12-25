import conjectures.posa_square_cycle.Exact
import conjectures.posa_square_cycle.Tri

/-!
All pairs of `H` are joined, and `H` has at least 4 points: contradiction.
-/

namespace Posa

open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

theorem sqP_of_pairwise {l : List V} (h : l.Pairwise G.Adj) : SqP G l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    cases l with
    | nil => trivial
    | cons b l =>
      cases l with
      | nil => exact h.1 b (by simp)
      | cons d l => exact ⟨h.1 b (by simp), h.1 d (by simp), ih h.2⟩

/-- sums of rows in which two neighbours have together at most `h` -/
theorem pair_sum (h : ℕ) (n : ℕ) : ∀ g : ℕ → ℕ, (∀ j, j + 1 < n → g j + g (j + 1) ≤ h) →
    (∀ j < n, g j ≤ h) → ∑ j ∈ range n, g j ≤ ((n + 1) / 2) * h := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g h1 h2
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
    · simp
    · simpa using h2 0 (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
      rw [sum_range_succ', sum_range_succ']
      have := ih m (by omega) (fun j => g (j + 1 + 1)) (fun j hj => h1 (j + 2) (by omega))
        (fun j hj => h2 (j + 2) (by omega))
      have := h1 0 (by omega)
      rw [show (m + 1 + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega, add_mul]
      simp only [Nat.zero_add] at *
      omega

theorem pair_sum_eq {h m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℕ)
    (h1 : ∀ j, j + 1 < 2 * m + 1 → g j + g (j + 1) ≤ h) (h2 : ∀ j < 2 * m + 1, g j ≤ h)
    (he : (m + 1) * h ≤ ∑ j ∈ range (2 * m + 1), g j) : g 0 = h ∧ g 2 = h := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have a0 := h2 0 (by omega)
  have a2 := h2 2 (by omega)
  have a1 := h1 0 (by omega)
  have e1 := pair_sum h (2 * (m + 1)) (fun j => g (j + 1)) (fun j hj => h1 (j + 1) (by omega))
    (fun j hj => h2 (j + 1) (by omega))
  have e2 := pair_sum h (2 * m) (fun j => g (j + 1 + 1 + 1)) (fun j hj => h1 (j + 3) (by omega))
    (fun j hj => h2 (j + 3) (by omega))
  rw [show (2 * (m + 1) + 1) / 2 = m + 1 by omega] at e1
  rw [show (2 * m + 1) / 2 = m by omega] at e2
  have s1 := sum_range_succ' g (2 * (m + 1))
  have s2 : ∑ j ∈ range (2 * (m + 1) + 1), g j =
      ∑ j ∈ range (2 * m), g (j + 1 + 1 + 1) + g 2 + g 1 + g 0 := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ',
      sum_range_succ']
  rw [s1] at he
  rw [s1] at s2
  simp only [add_mul, one_mul, Nat.zero_add] at *
  omega

variable [Fintype V] {k : ℕ} {H : Finset V}

/-- a square path through all points of a complete `H` with given ends -/
theorem Ctx.fullPath (h : Ctx G k c f H) (hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y)
    {p q q' p' : V} (hp : p ∈ H) (hq : q ∈ H) (hq' : q' ∈ H) (hp' : p' ∈ H)
    (hn : [p, q, q', p'].Nodup) : ∃ P, Path G f p q q' p' P ∧ P.length = #H ∧ (∀ v ∈ P, v ∈ H) := by
  set R := H \ {p, q, q', p'} with hR
  have hsub : ({p, q, q', p'} : Finset V) ⊆ H := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hc4 : #({p, q, q', p'} : Finset V) = 4 := by
    have := List.toFinset_card_of_nodup hn
    simpa using this
  have hRc := card_sdiff_add_card_eq_card hsub
  rw [← hR, hc4] at hRc
  have hmem : ∀ v ∈ p :: q :: (R.toList ++ [q', p']), v ∈ H := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, mem_toList, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | hv | rfl | rfl
    · exact hp
    · exact hq
    · exact (mem_sdiff.1 hv).1
    · exact hq'
    · exact hp'
  have hnd : (p :: q :: (R.toList ++ [q', p'])).Nodup := by
    have h1 : ([p, q, q', p'] ++ R.toList).Nodup := by
      refine List.Nodup.append hn (nodup_toList _) ?_
      intro v hv hv'
      rw [mem_toList, hR, mem_sdiff] at hv'
      exact hv'.2 (by simpa using hv)
    refine (List.Perm.nodup_iff ?_).1 h1
    exact ((List.perm_append_comm (l₁ := [q', p']) (l₂ := R.toList)).cons q).cons p
  refine ⟨p :: q :: (R.toList ++ [q', p']), ⟨⟨_, rfl⟩, ⟨p :: q :: R.toList, rfl⟩, hnd,
    fun v hv => h.out (hmem v hv), ?_⟩, ?_, hmem⟩
  · refine sqP_of_pairwise ?_
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro a b ha hb hab
    exact hK a (hmem a ha) b (hmem b hb) hab
  · simp; omega

omit [Fintype V] in
theorem exists_other {F : Finset V} (hF : #F < #H) : ∃ w ∈ H, w ∉ F := by
  by_contra hcon; push Not at hcon
  have := card_le_card (show H ⊆ F from hcon)
  omega

theorem Ctx.fullLinked (h : Ctx G k c f H) (hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y)
    {x y x' y' : V} (hx : x ∈ H) (hy : y ∈ H) (hx' : x' ∈ H) (hy' : y' ∈ H) (n1 : x ≠ y)
    (n2 : x ≠ x') (n3 : x ≠ y') (n4 : y ≠ x') (n5 : y ≠ y') (n6 : x' ≠ y') :
    Linked G f #H x y x' y' := by
  intro p q p' q' h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨P, hP, hl, _⟩ := h.fullPath hK hx hy hy' hx' (by simp [n1, n2, n3, n4, n5, n6.symm])
    exact ⟨P, hP, hl.ge⟩
  · obtain ⟨P, hP, hl, _⟩ := h.fullPath hK hx hy hx' hy' (by simp [n1, n2, n3, n4, n5, n6])
    exact ⟨P, hP, hl.ge⟩
  · obtain ⟨P, hP, hl, _⟩ := h.fullPath hK hy hx hy' hx' (by simp [n1.symm, n2, n3, n4, n5, n6.symm])
    exact ⟨P, hP, hl.ge⟩
  · obtain ⟨P, hP, hl, _⟩ := h.fullPath hK hy hx hx' hy' (by simp [n1.symm, n2, n3, n4, n5, n6])
    exact ⟨P, hP, hl.ge⟩

/-- the sizes are forced -/
theorem Ctx.full_size (h : Ctx G k c f H) (h4 : 4 ≤ #H)
    (hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) :
    k = #H + 2 ∧ ∀ x ∈ H, deg G c f x = #H + 5 := by
  have hcc := h.card
  have hsm := h.small
  have main : ∀ x ∈ H, k = #H + 2 ∧ deg G c f x = #H + 5 := by
    intro x hx
    obtain ⟨y, hy, hyn⟩ := exists_other (H := H) (F := {x}) (by simp; omega)
    obtain ⟨x', hx', hxn⟩ := exists_other (H := H) (F := {x, y}) (by
      have := card_le_two (a := x) (b := y); omega)
    obtain ⟨y', hy', hyn'⟩ := exists_other (H := H) (F := {x, y, x'}) (by
      have := card_le_three (a := x) (b := y) (c := x'); omega)
    simp only [mem_insert, mem_singleton, not_or] at hyn hxn hyn'
    have d1 := h.deg_ge hx
    have d2 := h.deg_ge hy
    have d3 := h.deg_ge hx'
    have d4 := h.deg_ge hy'
    obtain ⟨r, hr⟩ : ∃ r, deg G c f x + deg G c f y = c + r :=
      ⟨deg G c f x + deg G c f y - c, by omega⟩
    obtain ⟨r', hr'⟩ : ∃ r, deg G c f x' + deg G c f y' = c + r :=
      ⟨deg G c f x' + deg G c f y' - c, by omega⟩
    have hl := h.fullLinked hK hx hy hx' hy' (Ne.symm hyn) (Ne.symm hxn.1) (Ne.symm hyn'.1)
      (Ne.symm hxn.2) (Ne.symm hyn'.2.1) (Ne.symm hyn'.2.2)
    obtain ⟨a, b, a', b', _, _, h2⟩ := linked_two h.opt hl (by omega) (h.out hx) (h.out hy)
      (h.out hx') (h.out hy') (by omega) (by omega) hr hr'
    rcases h2.main h4 (by omega) (by omega) (by omega) with h3 | ⟨m, hm, m1, m2⟩
    · omega
    · rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
      · push_cast at m1 m2; omega
      · exfalso
        have e1 : (3 : ℤ) * (#H - 1) ≤ m * (#H - 1) := by
          apply mul_le_mul_of_nonneg_right <;> omega
        rcases (show #H = 4 ∨ 5 ≤ #H by omega) with h5 | h5
        · have h5' : (#H : ℤ) = 4 := by exact_mod_cast h5
          rw [h5'] at m1 m2
          norm_num at m1 m2
          omega
        · have e2 : (3 : ℤ) * (#H - 5) ≤ m * (#H - 5) := by
            apply mul_le_mul_of_nonneg_right <;> omega
          omega
  obtain ⟨x, hx⟩ : ∃ x, x ∈ H := card_pos.1 (by omega)
  exact ⟨(main x hx).1, fun x hx => (main x hx).2⟩

/-- the two windows of three places seen by all of `H` -/
theorem Ctx.full_windows (h : Ctx G k c f H) (h4 : 4 ≤ #H)
    (hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) : ∃ p, ∀ w ∈ H,
      ∀ j ∈ ({0, 1, 2, #H + 3, #H + 4, #H + 5} : Finset ℕ), G.Adj w (f (p + j)) := by
  obtain ⟨hk, hd⟩ := h.full_size h4 hK
  have hcc := h.card
  have hO := h.opt
  have hc : c = 2 * #H + 6 := by omega
  obtain ⟨x, hx, _⟩ := exists_other (H := H) (F := ∅) (by rw [card_empty]; omega)
  obtain ⟨y, hy, hyn⟩ := exists_other (H := H) (F := {x}) (by simp; omega)
  have hyn : y ≠ x := by simpa using hyn
  have iv : ∀ u ∈ H, ∀ v ∈ H, ∃ a b, Iv (row G f u) (row G f v) c 4 a b := by
    intro u hu v hv
    refine exists_iv (by omega) (by omega) (row_le (G := G) (f := f) u) (row_le v)
      (row_per hO.toCycF u) (row_per hO.toCycF v) (row_four hO (h.out hu)) (row_four hO (h.out hv)) ?_
    rw [sum_add_distrib]
    change deg G c f u + deg G c f v = _
    rw [hd u hu, hd v hv]; omega
  obtain ⟨a, b, i1⟩ := iv x hx y hy
  have win : ∀ x' ∈ H, ∀ y' ∈ H, x' ≠ x → x' ≠ y → y' ≠ x → y' ≠ y → x' ≠ y' → ∃ a' b',
      Iv (row G f x') (row G f y') c 4 a' b' ∧ (∀ k, b (k + 2) = b k + (#H + 3)) ∧
      (∃ K, b (K + 1) = b K + 1) ∧ ∃ N, ∀ K, N ≤ K → b (K + 1) = b K + 1 →
      a K + 1 = b K ∧ a (K + 1) = b K ∧ a (K + 2) = b K + (#H + 2) ∧
        ∃ J, a' J + 1 = b K ∧ b' J = b K ∧ b' (J + 1) = b K + 1 := by
    intro x' hx' y' hy' n1 n2 n3 n4 n5
    obtain ⟨a', b', i2⟩ := iv x' hx' y' hy'
    have hl := h.fullLinked hK hx hy hx' hy' hyn.symm n1.symm n3.symm n2.symm n4.symm n5
    have t1 : Two c #H 4 4 a b a' b' := ⟨i1.lt, i1.le, i1.pb, i1.span, i2.lt, i2.le, i2.pa, i2.span,
      fun j k h => link_iv hO hl (by omega) i1 i2 h,
      fun j k h => link_iv hO hl.symm (by omega) i2 i1 h⟩
    have t2 : Two c #H 4 4 a' b' a b := ⟨i2.lt, i2.le, i2.pb, i2.span, i1.lt, i1.le, i1.pa, i1.span,
      fun j k h => link_iv hO hl.symm (by omega) i2 i1 h,
      fun j k h => link_iv hO hl (by omega) i1 i2 h⟩
    exact ⟨a', b', i2, windows t1 t2 h4 hc⟩
  have bper : ∀ m K, b (K + 4 * m) = b K + m * c := by
    intro m
    induction m with
    | zero => intro K; simp
    | succ m ih => intro K; rw [show K + 4 * (m + 1) = K + 4 * m + 4 by ring, i1.pb, ih]; ring
  -- all of `H` sees the window at any `K` of the right kind
  have key : ∀ K p, b K = p + 1 → b (K + 1) = p + 2 → ∀ w ∈ H,
      G.Adj w (f p) ∧ G.Adj w (f (p + 1)) ∧ G.Adj w (f (p + 2)) := by
    intro K p hp hp2 w hw
    have hback : ∀ m, (∀ j ∈ ({0, 1, 2} : Finset ℕ), G.Adj w (f (p + m * c + j))) →
        G.Adj w (f p) ∧ G.Adj w (f (p + 1)) ∧ G.Adj w (f (p + 2)) := by
      intro m hm
      have e0 := hm 0 (by simp)
      have e1 := hm 1 (by simp)
      have e2 := hm 2 (by simp)
      rw [Nat.add_zero, hO.toCycF.per_mul] at e0
      rw [show p + m * c + 1 = p + 1 + m * c by ring, hO.toCycF.per_mul] at e1
      rw [show p + m * c + 2 = p + 2 + m * c by ring, hO.toCycF.per_mul] at e2
      exact ⟨e0, e1, e2⟩
    -- a pair `x' y'` that contains `w` when `w` is not `x` or `y`
    obtain ⟨x', hx', y', hy', n1, n2, n3, n4, n5, hwm⟩ : ∃ x' ∈ H, ∃ y' ∈ H, x' ≠ x ∧ x' ≠ y ∧
        y' ≠ x ∧ y' ≠ y ∧ x' ≠ y' ∧ (w = x ∨ w = y ∨ w = x') := by
      by_cases hwx : w = x ∨ w = y
      · obtain ⟨x', hx', e1⟩ := exists_other (H := H) (F := {x, y}) (by
          have := card_le_two (a := x) (b := y); omega)
        obtain ⟨y', hy', e2⟩ := exists_other (H := H) (F := {x, y, x'}) (by
          have := card_le_three (a := x) (b := y) (c := x'); omega)
        simp only [mem_insert, mem_singleton, not_or] at e1 e2
        exact ⟨x', hx', y', hy', e1.1, e1.2, e2.1, e2.2.1, Ne.symm e2.2.2, by tauto⟩
      · push Not at hwx
        obtain ⟨y', hy', e2⟩ := exists_other (H := H) (F := {x, y, w}) (by
          have := card_le_three (a := x) (b := y) (c := w); omega)
        simp only [mem_insert, mem_singleton, not_or] at e2
        exact ⟨w, hw, y', hy', hwx.1, hwx.2, e2.1, e2.2.1, Ne.symm e2.2.2, by tauto⟩
    obtain ⟨a', b', i2, _, _, N, hN⟩ := win x' hx' y' hy' n1 n2 n3 n4 n5
    have b1 := bper N K
    have b2 := bper N (K + 1)
    rw [show K + 1 + 4 * N = K + 4 * N + 1 by ring] at b2
    obtain ⟨w1, w2, _, J, w4, w5, w6⟩ := hN (K + 4 * N) (by omega) (by omega)
    refine hback N fun j hj => ?_
    simp only [mem_insert, mem_singleton] at hj
    have q1 := i1.va (K + 4 * N)
    have q2 := i1.vb (K + 4 * N)
    have q3 := i1.vb (K + 4 * N + 1)
    have q4 := i2.va J
    have q5 := i2.vb J
    have q6 := i2.vb (J + 1)
    rw [show a (K + 4 * N) = p + N * c + 0 by omega] at q1
    rw [show b (K + 4 * N) = p + N * c + 1 by omega] at q2
    rw [show b (K + 4 * N + 1) = p + N * c + 2 by omega] at q3
    rw [show a' J = p + N * c + 0 by omega] at q4
    rw [show b' J = p + N * c + 1 by omega] at q5
    rw [show b' (J + 1) = p + N * c + 2 by omega] at q6
    rcases hj with rfl | rfl | rfl <;> rcases hwm with rfl | rfl | rfl
    · exact row_one.1 q1.1
    · exact row_one.1 q1.2
    · exact row_one.1 q4.1
    · exact row_one.1 q2.1
    · exact row_one.1 q2.2
    · exact row_one.1 q5.1
    · exact row_one.1 q3.1
    · exact row_one.1 q3.2
    · exact row_one.1 q6.1
  obtain ⟨x', hx', e1⟩ := exists_other (H := H) (F := {x, y}) (by
    have := card_le_two (a := x) (b := y); omega)
  obtain ⟨y', hy', e2⟩ := exists_other (H := H) (F := {x, y, x'}) (by
    have := card_le_three (a := x) (b := y) (c := x'); omega)
  simp only [mem_insert, mem_singleton, not_or] at e1 e2
  obtain ⟨_, _, _, b2, ⟨K, hKb⟩, _⟩ := win x' hx' y' hy' e1.1 e1.2 e2.1 e2.2.1 (Ne.symm e2.2.2)
  have hpos := i1.lt K
  obtain ⟨p, hp⟩ : ∃ p, b K = p + 1 := ⟨b K - 1, by omega⟩
  refine ⟨p, fun w hw j hj => ?_⟩
  have k1 := key K p hp (by omega) w hw
  have k2 := key (K + 2) (p + (#H + 3)) (by rw [b2]; omega) (by
    have := b2 (K + 1)
    rw [show K + 2 + 1 = K + 1 + 2 by ring, this]; omega) w hw
  simp only [add_assoc, Nat.reduceAdd] at k2
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact k1.1
  · exact k1.2.1
  · exact k1.2.2
  · exact k2.1
  · exact k2.2.1
  · exact k2.2.2

end Posa
