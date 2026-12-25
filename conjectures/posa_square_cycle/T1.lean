import conjectures.posa_square_cycle.Ctx

/-!
Two edges of `H` with a pair between them that is not joined, linked through a square path that
contains nearly all other points of `H`.
-/

namespace Posa

open Finset Classical

variable {V : Type*} {G : SimpleGraph V}

theorem mu_mono {S T : Finset V} (h : S ⊆ T) (x : V) : mu G S x ≤ mu G T x :=
  card_le_card (filter_subset_filter _ h)

theorem mu_union {S T : Finset V} (h : Disjoint S T) (x : V) :
    mu G (S ∪ T) x = mu G S x + mu G T x := by
  rw [mu, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]; rfl

theorem mu_pos {S : Finset V} {x y : V} (hy : y ∈ S) (hne : y ≠ x) (h : ¬ G.Adj x y) :
    1 ≤ mu G S x := card_pos.2 ⟨y, mem_filter.2 ⟨hy, hne, h⟩⟩

theorem mu_two {S : Finset V} {x y z : V} (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z) (hy1 : y ≠ x)
    (hz1 : z ≠ x) (h : ¬ G.Adj x y) (h' : ¬ G.Adj x z) : 2 ≤ mu G S x := by
  have : ({y, z} : Finset V) ⊆ {w ∈ S | w ≠ x ∧ ¬ G.Adj x w} := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_filter.2 ⟨hy, hy1, h⟩
    · exact mem_filter.2 ⟨hz, hz1, h'⟩
  have h2 := card_le_card this
  rwa [card_pair hyz] at h2

/-- Good places near both ends of a path, for a point `x` that misses the places with `X = 1` and a
point `y` that misses the places with `Y = 1`. -/
theorem ends (X Y : ℕ → ℕ) (m : ℕ) : ∀ l r, r - l ≤ m → ∑ i ∈ Ico l r, (X i + 2 * Y i) + 2 ≤ r - l →
    ∃ i j, l ≤ i ∧ i + 1 < r ∧ X i = 0 ∧ Y i = 0 ∧ Y (i + 1) = 0 ∧
      l ≤ j ∧ j + 1 < r ∧ X (j + 1) = 0 ∧ Y (j + 1) = 0 ∧ Y j = 0 ∧
      i + r ≤ ∑ i ∈ Ico l r, (X i + 2 * Y i) + l + j + 2 := by
  induction m with
  | zero => intro l r h1 h2; omega
  | succ m ih =>
    intro l r h1 h2
    have e1 := sum_eq_sum_Ico_succ_bot (show l < r by omega) (fun i => X i + 2 * Y i)
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have e2 := sum_Ico_succ_top (show l ≤ r by omega) (fun i => X i + 2 * Y i)
    by_cases h3 : 1 ≤ X l + 2 * Y l
    · obtain ⟨i, j, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
        ih (l + 1) (r + 1) (by omega) (by omega)
      exact ⟨i, j, by omega, a2, a3, a4, a5, by omega, a7, a8, a9, a10, by omega⟩
    by_cases h4 : 1 ≤ X r + 2 * Y r
    · obtain ⟨i, j, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
        ih l r (by omega) (by omega)
      exact ⟨i, j, by omega, by omega, a3, a4, a5, by omega, by omega, a8, a9, a10, by omega⟩
    have e3 := sum_eq_sum_Ico_succ_bot (show l + 1 < r + 1 by omega) (fun i => X i + 2 * Y i)
    by_cases h5 : 1 ≤ Y (l + 1)
    · obtain ⟨i, j, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
        ih (l + 1 + 1) (r + 1) (by omega) (by omega)
      exact ⟨i, j, by omega, a2, a3, a4, a5, by omega, a7, a8, a9, a10, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have e4 := sum_Ico_succ_top (show l ≤ r by omega) (fun i => X i + 2 * Y i)
    by_cases h6 : 1 ≤ Y r
    · obtain ⟨i, j, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
        ih l r (by omega) (by omega)
      exact ⟨i, j, by omega, by omega, a3, a4, a5, by omega, by omega, a8, a9, a10, by omega⟩
    exact ⟨l, r, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega⟩

/-- A square path as a function. -/
theorem sqP_fun {l : List V} (h : SqP G l) (hn : l.Nodup) (hl : l ≠ []) : ∃ P : ℕ → V,
    (∀ i, i + 1 < l.length → G.Adj (P i) (P (i + 1))) ∧
    (∀ i, i + 2 < l.length → G.Adj (P i) (P (i + 2))) ∧
    (∀ i j, i < j → j < l.length → P i ≠ P j) ∧ (∀ v, v ∈ l ↔ ∃ i < l.length, P i = v) := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  have key : ∀ (L : List V), SqP G L → ∀ i (hi : i + 1 < L.length),
      G.Adj (L[i]'(by omega)) (L[i + 1]) ∧ ∀ hj : i + 2 < L.length, G.Adj (L[i]'(by omega)) (L[i + 2]) := by
    intro L
    induction L with
    | nil => intro _ i hi; simp at hi
    | cons a L ih =>
      intro hL i hi
      cases i with
      | zero =>
        cases L with
        | nil => simp at hi
        | cons b L =>
          cases L with
          | nil => exact ⟨by simpa using hL, fun hj => by simp at hj⟩
          | cons c L => exact ⟨by simpa using hL.1, fun _ => by simpa using hL.2.1⟩
      | succ i =>
        have := ih (sqP_tail hL) i (by simpa using hi)
        refine ⟨by simpa using this.1, fun hj => ?_⟩
        have := this.2 (by simp at hj; omega)
        simpa using this
  have hget : ∀ i (hi : i < l.length), l.getD i (l[0]) = l[i] := fun i hi => by
    simp [List.getD, hi]
  refine ⟨fun i => l.getD i (l[0]), ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hget _ hi, hget _ (show i < l.length by omega)]
    exact (key l h i hi).1
  · intro i hi
    simp only [hget _ hi, hget _ (show i < l.length by omega)]
    exact (key l h i (by omega)).2 hi
  · intro i j hij hj
    simp only [hget _ hj, hget _ (show i < l.length by omega)]
    intro he
    have := (List.Nodup.getElem_inj_iff hn).1 he
    omega
  · intro v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ⟨i, hi, hget _ hi⟩
    · rintro ⟨i, hi, rfl⟩
      simp only [hget _ hi]
      exact List.getElem_mem _

theorem sqP_seg' {P : ℕ → V} {n : ℕ} (h1 : ∀ i, i + 1 < n → G.Adj (P i) (P (i + 1)))
    (h2 : ∀ i, i + 2 < n → G.Adj (P i) (P (i + 2))) (m : ℕ) : ∀ s, s + m ≤ n → SqP G (seg P s m) := by
  induction m with
  | zero => intro s _; simp [seg]
  | succ m ih =>
    intro s hs
    rw [seg_succ]
    cases m with
    | zero => simp [seg]
    | succ m =>
      have := ih (s + 1) (by omega)
      rw [seg_succ] at this ⊢
      cases m with
      | zero => simpa [seg] using h1 s (by omega)
      | succ m =>
        rw [seg_succ] at this ⊢
        exact ⟨h1 s (by omega), h2 s (by omega), this⟩

/-- A path from the edge `xy` through the places `i, .., j` of a square path to the edge `x'y'`. -/
theorem path_through {f : ℕ → V} {P : ℕ → V} {n : ℕ}
    (h1 : ∀ i, i + 1 < n → G.Adj (P i) (P (i + 1)))
    (h2 : ∀ i, i + 2 < n → G.Adj (P i) (P (i + 2))) (h3 : ∀ i j, i < j → j < n → P i ≠ P j)
    {x y x' y' : V} (hn : [x, y, y', x'].Nodup) (hW : ∀ v ∈ [x, y, y', x'], ∀ i < n, P i ≠ v)
    (hfW : ∀ v ∈ [x, y, y', x'], ∀ t, f t ≠ v) (hfP : ∀ i < n, ∀ t, f t ≠ P i)
    (hxy : G.Adj x y) (hxy' : G.Adj x' y') {i m : ℕ} (hm : i + m + 1 < n)
    (a1 : G.Adj x (P i)) (a2 : G.Adj y (P i)) (a3 : G.Adj y (P (i + 1)))
    (b1 : G.Adj x' (P (i + m + 1))) (b2 : G.Adj y' (P (i + m + 1))) (b3 : G.Adj y' (P (i + m))) :
    ∃ Q, Path G f x y y' x' Q ∧ Q.length = m + 6 := by
  have hs : seg P i (m + 2) = P i :: P (i + 1) :: seg P (i + 1 + 1) m := by rw [seg_succ, seg_succ]
  have hs' : seg P i (m + 2) = seg P i m ++ [P (i + m), P (i + m + 1)] := by
    rw [seg_add, seg_succ, seg_succ, seg_zero]
  refine ⟨x :: y :: (seg P i (m + 2) ++ [y', x']), ⟨⟨_, rfl⟩, ⟨x :: y :: seg P i (m + 2), rfl⟩, ?_, ?_, ?_⟩, by simp⟩
  · have hd : (seg P i (m + 2)).Nodup := by
      rw [seg]
      refine List.Nodup.map_on ?_ (List.nodup_range' (step := 1))
      intro s hs t ht hst
      simp only [List.mem_range'_1] at hs ht
      rcases lt_trichotomy s t with h | h | h
      · exact absurd hst (h3 s t h (by omega))
      · exact h
      · exact absurd hst.symm (h3 t s h (by omega))
    have hm' : ∀ v ∈ [x, y, y', x'], v ∉ seg P i (m + 2) := by
      intro v hv hv'
      obtain ⟨j, _, hj, rfl⟩ := mem_seg.1 hv'
      exact hW _ hv j (by omega) rfl
    have : ([x, y, y', x'] ++ seg P i (m + 2)).Nodup := by
      refine List.Nodup.append hn hd ?_
      intro v hv hv'; exact hm' v hv hv'
    refine (List.Perm.nodup_iff ?_).1 this
    have : x :: y :: (seg P i (m + 2) ++ [y', x']) = [x, y] ++ (seg P i (m + 2) ++ [y', x']) := rfl
    rw [this]
    have e : [x, y, y', x'] ++ seg P i (m + 2) = [x, y] ++ ([y', x'] ++ seg P i (m + 2)) := rfl
    rw [e]
    exact List.Perm.append_left _ List.perm_append_comm
  · intro v hv t
    have : v ∈ [x, y, y', x'] ∨ v ∈ seg P i (m + 2) := by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢; tauto
    rcases this with h | h
    · exact hfW v h t
    · obtain ⟨j, _, hj, rfl⟩ := mem_seg.1 h
      exact hfP j (by omega) t
  · have h4 := sqP_seg' h1 h2 (m + 2) i (by omega)
    have h5 : SqP G (seg P i (m + 2) ++ [y', x']) := by
      rw [hs'] at h4 ⊢
      have h6 := sqP_snoc h4 b3.symm b2.symm
      have h7 : SqP G ((seg P i m ++ [P (i + m)]) ++ [P (i + m + 1), y']) := by simpa using h6
      have h8 := sqP_snoc h7 b1.symm hxy'.symm
      simpa using h8
    rw [hs] at h5 ⊢
    exact ⟨hxy, a1, a2, a3, h5⟩

end Posa
