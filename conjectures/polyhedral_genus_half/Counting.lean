import conjectures.polyhedral_genus_half.Links

/-! # The number of vertices and triangles -/

namespace PolyhedralSurface

open Vtx

theorem pat_vertices {m : ℕ} : {s ∈ Pat m | s.card = 1}.ncard = 12 * m := by
  let f : Fin (4 * m) ⊕ Fin (4 * m) ⊕ Fin (4 * m) → Finset Vtx
    | .inl i => {A i}
    | .inr (.inl j) => {X j}
    | .inr (.inr l) => {Y l}
  have hf : Function.Injective f := by
    rintro (i | j | l) (i' | j' | l') h <;> simp [f, Fin.ext_iff] at h ⊢ <;> exact h
  have e : {s ∈ Pat m | s.card = 1} = Set.range f := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hs, h1⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      obtain ⟨y, z, h⟩ := mem1.1 hs
      have hx := used_of_T h
      rcases x with i | j | l
      · exact ⟨.inl ⟨i, hx⟩, rfl⟩
      · exact ⟨.inr (.inl ⟨j, hx⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨l, hx⟩), rfl⟩
    · have rung : ∀ i j, i < 4 * m → j < 4 * m → (i + j = 2 * m ∨ i + j = 6 * m) →
          T m (A i) (X j) (Y j) := by
        intro i j hi hj h; simp [T, Tri]; omega
      have rung' : ∀ j, j < 4 * m → ∃ i, T m (A i) (X j) (Y j) := by
        intro j hj
        by_cases h : j ≤ 2 * m
        · exact ⟨2 * m - j, rung _ _ (by omega) hj (by omega)⟩
        · exact ⟨6 * m - j, rung _ _ (by omega) hj (by omega)⟩
      rintro ⟨i | j | l, rfl⟩
      · refine ⟨mem1.2 ?_, rfl⟩
        have := i.2
        by_cases h : i.1 ≤ 2 * m
        · exact ⟨_, _, rung i (2 * m - i) this (by omega) (by omega)⟩
        · exact ⟨_, _, rung i (6 * m - i) this (by omega) (by omega)⟩
      · obtain ⟨i, h⟩ := rung' j j.2
        exact ⟨mem1.2 ⟨_, _, h.rot⟩, rfl⟩
      · obtain ⟨i, h⟩ := rung' l l.2
        exact ⟨mem1.2 ⟨_, _, h.rot.rot⟩, rfl⟩
  rw [e, Set.ncard_range_of_injective hf]
  simp [Nat.card_eq_fintype_card]
  ring

/-- the `l` such that `A i` and `Y l` are joined -/
def used (m i : ℕ) : Finset ℕ := (Finset.range (4 * m)).filter fun l =>
  2 * m ≤ i + l ∧ i + l ≤ 6 * m ∧ i + 2 * l + 1 ≠ 6 * m ∧ i + 2 * l + 2 ≠ 6 * m

theorem card_used {m i : ℕ} (hm : 2 ≤ m) (hi : i < 4 * m) :
    (used m i).card = if i < 2 * m + 1 then 2 * m + i - 1 else 6 * m - i := by
  have e : used m i =
      (Finset.Icc (2 * m - i) (min (6 * m - i) (4 * m - 1))).erase ((6 * m - 1 - i) / 2) := by
    ext l
    simp only [used, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [e, Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
  split_ifs <;> omega

theorem sum_used {m : ℕ} (hm : 2 ≤ m) :
    ∑ i ∈ Finset.range (4 * m), (used m i).card + 2 * m + 1 = 12 * m ^ 2 := by
  have h1 : ∀ n, n ≤ 2 * m + 1 →
      2 * ∑ i ∈ Finset.range n, (used m i).card + 2 * n + n = 4 * m * n + n * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, card_used hm (by omega), ite_eq_left (by omega)]
      have := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k, 2 * m + n - 1 = k ∧ k + 1 = 2 * m + n := ⟨_, rfl, by omega⟩
      rw [hk.1]
      nlinarith [hk.2]
  have h2 : ∀ n, n ≤ 2 * m - 1 →
      2 * ∑ i ∈ Finset.range (2 * m + 1 + n), (used m i).card + n * n + n =
        2 * ∑ i ∈ Finset.range (2 * m + 1), (used m i).card + 8 * m * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [show 2 * m + 1 + (n + 1) = 2 * m + 1 + n + 1 from rfl, Finset.sum_range_succ, card_used hm (by omega),
        ite_eq_right (by omega)]
      have := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k, 6 * m - (2 * m + 1 + n) = k ∧ k + 1 + n = 4 * m := ⟨_, rfl, by omega⟩
      rw [hk.1]
      nlinarith [hk.2]
  have a := h1 _ le_rfl
  have b := h2 _ le_rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 + (2 * (k + 1) - 1) = 4 * (k + 1) by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at b
  nlinarith

/-- The triangles, listed without repetition: two for every joined pair `A i`, `Y l`, and the
triangles without a vertex `A`. -/
abbrev Idx (m : ℕ) := ((Finset.range (4 * m)).sigma (used m)) × Bool ⊕
  Fin m × Bool ⊕ Fin (m - 1) × Bool ⊕ Bool × Bool

/-- the two `X` that complete `A i`, `Y l` -/
def third (m i l : ℕ) (b : Bool) : ℕ :=
  if i + l = 2 * m then bif b then l else 4 * m - 1
  else if i + l = 6 * m then bif b then l else 0
  else if i + 2 * l + 3 = 6 * m then bif b then l + 1 else l + 3
  else if i + 2 * l = 6 * m then bif b then l - 1 else l + 1
  else bif b then 6 * m - i - l else 6 * m - 1 - i - l

def tri (m : ℕ) : Idx m → Vtx × Vtx × Vtx
  | .inl p => (A p.1.1.1, X (third m p.1.1.1 p.1.1.2 p.2), Y p.1.1.2)
  | .inr (.inl p) => (X (bif p.2 then p.1 else 2 * m - p.1), Y p.1, Y (2 * m - p.1))
  | .inr (.inr (.inl p)) =>
      (X (bif p.2 then 2 * m + 1 + p.1 else 4 * m - 1 - p.1), Y (2 * m + 1 + p.1),
        Y (4 * m - 1 - p.1))
  | .inr (.inr (.inr p)) =>
      (X ((bif p.1 then m else 3 * m) + (bif p.2 then 0 else 1)), Y ((bif p.1 then m else 3 * m) - 1),
        Y (bif p.1 then m else 3 * m))

theorem mem_used {m i l : ℕ} : l ∈ used m i ↔ l < 4 * m ∧ 2 * m ≤ i + l ∧ i + l ≤ 6 * m ∧
    i + 2 * l + 1 ≠ 6 * m ∧ i + 2 * l + 2 ≠ 6 * m := by
  simp [used]

theorem third_ne {m i l : ℕ} (hm : 2 ≤ m) (hi : i < 4 * m) (hl : l ∈ used m i) :
    third m i l true ≠ third m i l false := by
  rw [mem_used] at hl
  unfold third
  simp only [Bool.cond_true, Bool.cond_false]
  split_ifs <;> omega

theorem tri_injective {m : ℕ} (hm : 2 ≤ m) : Function.Injective (tri m) := by
  rintro (⟨⟨⟨i, l⟩, h1⟩, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    (⟨⟨⟨i', l'⟩, h1'⟩, b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩) h
  · simp only [tri, Prod.mk.injEq, A.injEq, X.injEq, Y.injEq] at h
    obtain ⟨rfl, h2, rfl⟩ := h
    rw [Finset.mem_sigma, Finset.mem_range] at h1
    have := third_ne hm h1.1 h1.2
    rcases b with _ | _ <;> rcases b' with _ | _
    · rfl
    · exact absurd h2.symm this
    · exact absurd h2 this
    · rfl
  · simp [tri] at h
  · simp [tri] at h
  · simp [tri] at h
  · simp [tri] at h
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : a = a' := Fin.ext h2
    subst this
    have := a.2
    rcases b with _ | _ <;> rcases b' with _ | _ <;> first
      | rfl
      | (exfalso; simp only [Bool.cond_true, Bool.cond_false] at h1; omega)
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    have := a.2
    have := a'.2
    omega
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    have := a.2
    rcases b with _ | _ <;> rcases a' with _ | _ <;> rcases b' with _ | _ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h <;> omega
  · simp [tri] at h
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    have := a.2
    have := a'.2
    omega
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : a = a' := Fin.ext (by omega)
    subst this
    have := a.2
    rcases b with _ | _ <;> rcases b' with _ | _ <;> first
      | rfl
      | (exfalso; simp only [Bool.cond_true, Bool.cond_false] at h1; omega)
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    have := a.2
    rcases b with _ | _ <;> rcases a' with _ | _ <;> rcases b' with _ | _ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h <;> omega
  · simp [tri] at h
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    have := a'.2
    rcases b with _ | _ <;> rcases a with _ | _ <;> rcases b' with _ | _ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h <;> omega
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    have := a'.2
    rcases b with _ | _ <;> rcases a with _ | _ <;> rcases b' with _ | _ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h <;> omega
  · simp only [tri, Prod.mk.injEq, X.injEq, Y.injEq] at h
    rcases a with _ | _ <;> rcases b with _ | _ <;> rcases a' with _ | _ <;>
      rcases b' with _ | _ <;> first
      | rfl
      | (exfalso; simp only [Bool.cond_true, Bool.cond_false] at h; omega)

theorem tri_mem {m : ℕ} (hm : 2 ≤ m) (p : Idx m) :
    Tri m (tri m p).1 (tri m p).2.1 (tri m p).2.2 := by
  rcases p with ⟨⟨⟨i, l⟩, h1⟩, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [Finset.mem_sigma, Finset.mem_range, mem_used] at h1
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h1
    dsimp only at h0 h1 h2 h3 h4 h5
    simp only [tri, Tri, third]
    rcases b with _ | _ <;> simp only [Bool.cond_true, Bool.cond_false] <;> split_ifs <;> omega
  · have := a.2
    simp only [tri, Tri]
    rcases b with _ | _ <;> simp only [Bool.cond_true, Bool.cond_false] <;>
      exact ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by simp⟩⟩
  · have := a.2
    simp only [tri, Tri]
    rcases b with _ | _ <;> simp only [Bool.cond_true, Bool.cond_false] <;>
      exact ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by simp⟩⟩
  · simp only [tri, Tri]
    rcases a with _ | _ <;> rcases b with _ | _ <;>
      simp only [Bool.cond_true, Bool.cond_false] <;>
      exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, by simp, by simp⟩⟩

theorem tri_surj {m : ℕ} (hm : 2 ≤ m) {x y z : Vtx} (h : Tri m x y z) :
    ∃ p, tri m p = (x, y, z) := by
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | l | l <;>
    try (simp [Tri] at h; done)
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hl : l ∈ used m i := by rw [mem_used]; omega
    have hb : j' = third m i l true ∨ j' = third m i l false := by
      unfold third
      simp only [Bool.cond_true, Bool.cond_false]
      split_ifs <;> omega
    have hp : (⟨i, l⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range (4 * m)).sigma (used m) := by
      rw [Finset.mem_sigma, Finset.mem_range]; exact ⟨h1, hl⟩
    rcases hb with hb | hb
    · exact ⟨.inl (⟨⟨i, l⟩, hp⟩, true), by simp only [tri, ← hb]⟩
    · exact ⟨.inl (⟨⟨i, l⟩, hp⟩, false), by simp only [tri, ← hb]⟩
  · obtain ⟨h1, h2, h3, ⟨h4 | h4, h5 | h5⟩ | ⟨h4, h5 | h5, h6 | h6⟩⟩ := h
    · refine ⟨.inr (.inl (⟨j', by omega⟩, true)), ?_⟩
      simp [tri]; omega
    · refine ⟨.inr (.inl (⟨j', by omega⟩, false)), ?_⟩
      simp [tri]; omega
    · refine ⟨.inr (.inr (.inl (⟨j' - (2 * m + 1), by omega⟩, true))), ?_⟩
      simp [tri]; omega
    · refine ⟨.inr (.inr (.inl (⟨j' - (2 * m + 1), by omega⟩, false))), ?_⟩
      simp [tri]; omega
    · refine ⟨.inr (.inr (.inr (true, true))), ?_⟩
      simp [tri]; omega
    · refine ⟨.inr (.inr (.inr (true, false))), ?_⟩
      simp [tri]; omega
    · refine ⟨.inr (.inr (.inr (false, true))), ?_⟩
      simp [tri]; omega
    · refine ⟨.inr (.inr (.inr (false, false))), ?_⟩
      simp [tri]; omega

/-- two listed triangles with the same vertices are the same -/
theorem Tri_eq {m : ℕ} {x y z x' y' z' : Vtx} (h : Tri m x y z) (h' : Tri m x' y' z')
    (e : ({x, y, z} : Finset Vtx) = {x', y', z'}) : (x, y, z) = (x', y', z') := by
  have e1 := (Finset.ext_iff.1 e x).1 (by simp)
  have e2 := (Finset.ext_iff.1 e y).1 (by simp)
  have e3 := (Finset.ext_iff.1 e z).1 (by simp)
  have e4 := (Finset.ext_iff.1 e y').2 (by simp)
  clear e
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | l | l <;>
    try (simp [Tri] at h; done)
  all_goals
    rcases x' with i₁ | j₁ | j₁ <;> rcases y' with i₂ | j₂ | j₂ <;> rcases z' with i₃ | l₃ | l₃ <;>
      try (simp [Tri] at h'; done)
  · simp at e1 e2 e3 ⊢; omega
  · simp at e1
  · simp at e2 e3
    have := h.2.1
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, X.injEq, Y.injEq, reduceCtorEq, or_false,
      false_or] at e1 e2 e3
    have h2 := h.2.1
    have h2' := h'.2.1
    simp only [Prod.mk.injEq, X.injEq, Y.injEq]
    omega

theorem pat_triangles {m : ℕ} (hm : 2 ≤ m) :
    {s ∈ Pat m | s.card = 3}.ncard = 24 * m ^ 2 := by
  let f : Idx m → Finset Vtx := fun p => {(tri m p).1, (tri m p).2.1, (tri m p).2.2}
  have hf : Function.Injective f := fun p q h =>
    tri_injective hm (Tri_eq (tri_mem hm p) (tri_mem hm q) h)
  have e : {s ∈ Pat m | s.card = 3} = Set.range f := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨-, x, y, z, h, hs⟩, h3⟩
      have hs' : s = {x, y, z} := Finset.eq_of_subset_of_card_le hs (by
        rw [h3]; exact Finset.card_le_three)
      obtain ⟨p, hp⟩ := tri_surj hm h
      exact ⟨p, by simp only [f, hp, hs']⟩
    · rintro ⟨p, rfl⟩
      exact and_comm.1 (mem3.2 (Or.inl (tri_mem hm p)))
  rw [e, Set.ncard_range_of_injective hf]
  have h := sum_used hm
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    Finset.card_sigma, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  linarith

end PolyhedralSurface
