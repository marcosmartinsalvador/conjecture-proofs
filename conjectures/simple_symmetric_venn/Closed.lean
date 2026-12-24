import conjectures.simple_symmetric_venn.Count

/-! A rule that picks a block in every set gives a sweep. -/

open Finset

namespace SymmVenn

/-- Curves `1, ..., n` as residues mod `n`. -/
def res (n : ℕ) (X : Finset ℕ) : Finset (ZMod n) := X.image (Nat.cast)

/-- A rule `est` that picks a block (by its first element) in every set of residues, commutes with shifts, does not look at
how many elements the block has, and is consistent in the two ways the walk needs. -/
structure Pick (n : ℕ) [NeZero n] where
  est : Finset (ZMod n) → ZMod n
  shift : ∀ S : Finset (ZMod n), S.Nonempty → S ≠ univ → ∀ j, est (shift j S) = est S + j
  start : ∀ S : Finset (ZMod n), S.Nonempty → S ≠ univ → est S ∈ S ∧ est S - 1 ∉ S
  len : ∀ x y P, 1 ≤ x → x + 1 ≤ y → y + 1 ≤ n - 1 → P ⊆ Icc (y + 2) (n - 1) →
    (est (res n (seg x ∪ insert (y + 1) P)) = 1 ↔ est (res n (seg 1 ∪ insert (y + 1) P)) = 1)
  toggle : ∀ y P, 2 ≤ y → y + 2 ≤ n - 1 → P ⊆ Icc (y + 3) (n - 1) →
    (est (res n (seg 1 ∪ insert (y + 1) P)) = 1 ↔ est (res n (seg 1 ∪ insert (y + 1) (insert (y + 2) P))) = 1)
  grow : ∀ y P, 2 ≤ y → y + 2 ≤ n - 1 → P ⊆ Icc (y + 3) (n - 1) →
    est (res n (seg 1 ∪ insert (y + 1) P)) = 1 → est (res n (seg 1 ∪ insert (y + 2) P)) = 1
  root : est (res n (seg 1 ∪ {n - 1})) = 1

section
variable {n : ℕ}

lemma cast_inj {a b : ℕ} (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) (h : (a : ZMod n) = b) : a = b := by
  rw [mem_Icc] at ha hb
  rw [ZMod.natCast_eq_natCast_iff] at h
  rcases le_total a b with h1 | h1
  · have := (Nat.modEq_iff_dvd' h1).1 h
    have := Nat.eq_zero_of_dvd_of_lt this (by omega); omega
  · have := (Nat.modEq_iff_dvd' h1).1 h.symm
    have := Nat.eq_zero_of_dvd_of_lt this (by omega); omega

lemma mem_res {X : Finset ℕ} (hX : X ⊆ Icc 1 n) {a : ℕ} (ha : a ∈ Icc 1 n) : (a : ZMod n) ∈ res n X ↔ a ∈ X := by
  unfold res
  rw [mem_image]
  constructor
  · rintro ⟨b, hb, h⟩; rwa [← cast_inj (hX hb) ha h]
  · intro h; exact ⟨a, h, rfl⟩

lemma res_inj {X Y : Finset ℕ} (hX : X ⊆ Icc 1 n) (hY : Y ⊆ Icc 1 n) (h : res n X = res n Y) : X = Y := by
  ext a
  constructor
  · intro ha; rw [← mem_res hY (hX ha), ← h]; exact (mem_res hX (hX ha)).2 ha
  · intro ha; rw [← mem_res hX (hY ha), h]; exact (mem_res hY (hY ha)).2 ha

lemma exists_cast [NeZero n] (x : ZMod n) : ∃ a ∈ Icc 1 n, (a : ZMod n) = x := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases h : x.val = 0
  · exact ⟨n, mem_Icc.2 ⟨hn, le_rfl⟩, by rw [ZMod.natCast_self, (ZMod.val_eq_zero x).1 h]⟩
  · exact ⟨x.val, mem_Icc.2 ⟨by omega, x.val_lt.le⟩, by simp⟩

lemma exists_res [NeZero n] (T : Finset (ZMod n)) : ∃ X ⊆ Icc 1 n, res n X = T := by
  classical
  refine ⟨(Icc 1 n).filter fun a => (a : ZMod n) ∈ T, filter_subset _ _, ?_⟩
  ext x
  obtain ⟨a, ha, rfl⟩ := exists_cast x
  rw [mem_res (filter_subset _ _) ha, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- `T` is one block starting at `s`. -/
def Arc (T : Finset (ZMod n)) (s : ZMod n) : Prop :=
  ∃ L, 1 ≤ L ∧ L ≤ n - 1 ∧ T = (range L).image fun i : ℕ => s + i

lemma Arc.start {T : Finset (ZMod n)} {s u : ZMod n} (h : Arc T s) (h1 : u ∈ T) (h2 : u - 1 ∉ T) :
    u = s := by
  obtain ⟨L, hL1, hL2, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
  rw [mem_range] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · exfalso
    apply h2
    refine mem_image.2 ⟨i - 1, mem_range.2 (by omega), ?_⟩
    push_cast [Nat.cast_sub hi0]
    ring

lemma Arc.shift {T : Finset (ZMod n)} {s : ZMod n} (h : Arc T s) (j : ZMod n) : Arc (shift j T) (s + j) := by
  obtain ⟨L, hL1, hL2, rfl⟩ := h
  refine ⟨L, hL1, hL2, ?_⟩
  ext x
  rw [mem_shift]
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by linear_combination h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by linear_combination h⟩

/-- The one-block sets the walk creates start at `n - 1`. -/
lemma arc_neg_one (hn : 3 ≤ n) (T : Finset (ZMod n)) : Arc T (-1) ↔
    T = res n {n - 1} ∨ T = res n {n - 1, n} ∨ ∃ x, 1 ≤ x ∧ x ≤ n - 3 ∧ T = res n (seg x ∪ {n, n - 1}) := by
  have e1 : ((n - 1 : ℕ) : ZMod n) = -1 := by rw [Nat.cast_sub (by omega)]; simp
  have key : ∀ L, 2 ≤ L → (range L).image (fun i : ℕ => (-1 : ZMod n) + i) = res n (seg (L - 2) ∪ {n, n - 1}) := by
    intro L hL
    ext x
    simp only [res, mem_image, mem_range, mem_union, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i 2 with h | h
      · interval_cases i
        · exact ⟨n - 1, Or.inr (Or.inr rfl), by rw [e1]; simp⟩
        · exact ⟨n, Or.inr (Or.inl rfl), by simp⟩
      · refine ⟨i - 1, Or.inl ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    · rintro ⟨a, h | rfl | rfl, rfl⟩
      · exact ⟨a + 1, by omega, by push_cast; ring⟩
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨0, by omega, by rw [e1]; simp⟩
  constructor
  · rintro ⟨L, h1, h2, rfl⟩
    rcases Nat.lt_or_ge L 2 with h | h
    · obtain rfl : L = 1 := by omega
      left
      ext x; simp only [res, mem_image, mem_range, mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain rfl : i = 0 := by omega
        exact ⟨n - 1, rfl, by rw [e1]; simp⟩
      · rintro ⟨a, rfl, rfl⟩; exact ⟨0, by omega, by rw [e1]; simp⟩
    · right
      rw [key L h]
      by_cases h3 : L = 2
      · subst h3
        left
        congr 1
        ext a; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
      · right; exact ⟨L - 2, by omega, by omega, rfl⟩
  · rintro (rfl | rfl | ⟨x, h1, h2, rfl⟩)
    · refine ⟨1, le_rfl, by omega, ?_⟩
      ext x; simp only [res, mem_image, mem_range, mem_singleton]
      constructor
      · rintro ⟨a, rfl, rfl⟩; exact ⟨0, by omega, by rw [e1]; simp⟩
      · rintro ⟨i, hi, rfl⟩
        obtain rfl : i = 0 := by omega
        exact ⟨n - 1, rfl, by rw [e1]; simp⟩
    · refine ⟨2, by omega, by omega, ?_⟩
      rw [key 2 le_rfl]
      congr 1
      ext a; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
    · refine ⟨x + 2, by omega, by omega, ?_⟩
      rw [key (x + 2) (by omega), Nat.add_sub_cancel]

/-- **A rule gives a sweep.** -/
theorem sweep_of_pick [NeZero n] (hn : 5 ≤ n) (h2 : IsUnit (-2 : ZMod n)) (E : Pick n) : ∃ m, 0 < m ∧ Nonempty (Sweep n m) := by
  have : Fact (1 < n) := ⟨by omega⟩
  let El : ℕ → Finset ℕ → Prop := fun y P => E.est (res n (seg 1 ∪ insert (y + 1) P)) = 1
  obtain ⟨A, hA, hA'⟩ := path_whole El (n := n) (by omega)
  have hroot : El (n - 2) ∅ := by
    have := E.root
    have e : n - 2 + 1 = n - 1 := by omega
    change E.est (res n (seg 1 ∪ insert (n - 2 + 1) ∅)) = 1
    rw [e]; exact this
  obtain ⟨hnd, hmem⟩ := mem_made (n := n) (El := El) E.toggle E.grow (Y := n - 2) (by omega) (P := ∅) (by simp) hroot
  have hsub : ∀ X, IsCh n El (n - 2) X → X ⊆ Icc 1 (n - 1) := by
    rintro X ⟨x, y, P, g1, g2, g3, g4, -, rfl⟩ a ha
    simp only [mem_union, mem_Icc, mem_insert] at ha
    rw [mem_Icc]
    rcases ha with ha | rfl | ha
    · omega
    · omega
    · have := mem_Icc.1 (g4 ha); omega
  have hmem' : ∀ X, X ∈ made El (n - 2) ∅ ↔ IsCh n El (n - 2) X := by
    intro X
    rw [hmem]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [filter_eq_empty_iff]
    intro a ha
    have := mem_Icc.1 (hsub X h ha); omega
  have hle : Icc 1 (n - 1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (by omega)
  -- the sets with two blocks do not contain `n`, contain `1` and are not arcs
  have hch : ∀ X, IsCh n El (n - 2) X → (∀ s, ¬ Arc (res n X) s) ∧ E.est (res n X) = 1 := by
    rintro X hX
    have hXs := (hsub X hX).trans hle
    obtain ⟨x, y, P, g1, g2, g3, g4, g5, rfl⟩ := id hX
    refine ⟨fun s hs => ?_, (E.len x y P g1 g2 (by omega) g4).2 g5⟩
    have k1 : ((1 : ℕ) : ZMod n) ∈ res n (seg x ∪ insert (y + 1) P) :=
      (mem_res hXs (mem_Icc.2 ⟨le_rfl, by omega⟩)).2 (by simp [g1])
    have k2 : ((1 : ℕ) : ZMod n) - 1 ∉ res n (seg x ∪ insert (y + 1) P) := by
      have : ((1 : ℕ) : ZMod n) - 1 = (n : ℕ) := by simp
      rw [this, mem_res hXs (mem_Icc.2 ⟨by omega, le_rfl⟩)]
      intro h; have := mem_Icc.1 (hsub _ hX h); omega
    have k3 : ((y + 1 : ℕ) : ZMod n) ∈ res n (seg x ∪ insert (y + 1) P) :=
      (mem_res hXs (mem_Icc.2 ⟨by omega, by omega⟩)).2 (by simp)
    have k4 : ((y + 1 : ℕ) : ZMod n) - 1 ∉ res n (seg x ∪ insert (y + 1) P) := by
      have : ((y + 1 : ℕ) : ZMod n) - 1 = (y : ℕ) := by push_cast; ring
      rw [this, mem_res hXs (mem_Icc.2 ⟨by omega, by omega⟩)]
      simp only [mem_union, mem_Icc, mem_insert, not_or]
      refine ⟨by omega, by omega, fun h => ?_⟩
      have := mem_Icc.1 (g4 h); omega
    have := (hs.start k1 k2).trans (hs.start k3 k4).symm
    have := cast_inj (n := n) (mem_Icc.2 ⟨le_rfl, by omega⟩) (mem_Icc.2 ⟨by omega, by omega⟩) this
    omega
  -- which sets are created
  have hmemA : ∀ T, T ∈ A.map (res n) ↔ (∃ X, IsCh n El (n - 2) X ∧ res n X = T) ∨ Arc T (-1) := by
    intro T
    rw [arc_neg_one (by omega), List.mem_map]
    have : ∀ X, X ∈ A ↔ X ∈ made El (n - 2) ∅ ∨ X = {n - 1} ∨ (∃ x, 1 ≤ x ∧ x ≤ n - 3 ∧ X = seg x ∪ {n, n - 1}) ∨ X = {n - 1, n} := by
      intro X
      rw [← Multiset.mem_coe, hA']
      simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Finset.mem_val, mem_Icc]
      constructor
      · rintro (h | h | ⟨x, h, rfl⟩ | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨x, h.1, h.2, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | ⟨x, h, h', rfl⟩ | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨x, ⟨h, h'⟩, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr h))
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [this, hmem'] at hX
      rcases hX with h | rfl | ⟨x, h, h', rfl⟩ | rfl
      · exact Or.inl ⟨X, h, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨x, h, h', rfl⟩))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (⟨X, h, rfl⟩ | h | h | ⟨x, h, h', h3⟩)
      · exact ⟨X, (this X).2 (Or.inl ((hmem' X).2 h)), rfl⟩
      · exact ⟨_, (this _).2 (Or.inr (Or.inl rfl)), h.symm⟩
      · exact ⟨_, (this _).2 (Or.inr (Or.inr (Or.inr rfl))), h.symm⟩
      · exact ⟨_, (this _).2 (Or.inr (Or.inr (Or.inl ⟨x, h, h', rfl⟩))), h3.symm⟩
  have hsubA : ∀ X ∈ A, X ⊆ Icc 1 n := by
    intro X hX
    rw [← Multiset.mem_coe, hA'] at hX
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Finset.mem_val, mem_Icc] at hX
    rcases hX with h | rfl | ⟨x, h, rfl⟩ | rfl
    · exact (hsub X ((hmem' X).1 h)).trans hle
    all_goals
      intro a ha
      simp only [mem_union, mem_insert, mem_singleton, mem_Icc] at ha ⊢
      omega
  have hAnd : A.Nodup := by
    rw [← Multiset.coe_nodup, hA']
    have s1 : ∀ X, IsCh n El (n - 2) X → n ∉ X ∧ 1 ∈ X := by
      intro X hX
      refine ⟨fun h => by have := mem_Icc.1 (hsub X hX h); omega, ?_⟩
      obtain ⟨x, y, P, g1, g2, g3, g4, g5, rfl⟩ := hX
      simp [g1]
    rw [Multiset.nodup_add, Multiset.nodup_add, Multiset.nodup_add]
    refine ⟨hnd, ⟨Multiset.nodup_singleton _, ⟨?_, Multiset.nodup_singleton _, ?_⟩, ?_⟩, ?_⟩
    · refine Multiset.Nodup.map_on ?_ (Icc 1 (n - 3)).nodup
      intro x hx x' hx' h
      have hx := mem_Icc.1 (show x ∈ Icc _ _ from hx)
      have hx' := mem_Icc.1 (show x' ∈ Icc _ _ from hx')
      have k1 := Finset.ext_iff.1 h x
      have k2 := Finset.ext_iff.1 h x'
      simp only [mem_union, mem_Icc, mem_insert, mem_singleton] at k1 k2
      omega
    · rw [Multiset.disjoint_left]
      intro X h1 h2
      rw [Multiset.mem_singleton] at h2
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 h1
      have hx := mem_Icc.1 (show x ∈ Icc _ _ from hx)
      have := Finset.ext_iff.1 h2 1
      simp only [mem_union, mem_Icc, mem_insert, mem_singleton] at this
      omega
    · rw [Multiset.disjoint_left]
      intro X h1 h2
      rw [Multiset.mem_singleton] at h1
      subst h1
      rw [Multiset.mem_add, Multiset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · obtain ⟨x, hx, h3⟩ := Multiset.mem_map.1 h2
        have : n ∈ ({n - 1} : Finset ℕ) := h3 ▸ (by simp)
        rw [mem_singleton] at this
        omega
      · have : n ∈ ({n - 1} : Finset ℕ) := h2 ▸ (by simp)
        rw [mem_singleton] at this
        omega
    · rw [Multiset.disjoint_left]
      intro X h1 h2
      obtain ⟨k1, k2⟩ := s1 X ((hmem' X).1 h1)
      simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Finset.mem_val, mem_Icc] at h2
      rcases h2 with rfl | ⟨x, h, rfl⟩ | rfl
      · simp only [mem_singleton] at k2; omega
      · simp at k1
      · simp at k1
  have hAnd' : (A.map (res n)).Nodup :=
    hAnd.map_on fun X hX Y hY h => res_inj (hsubA X hX) (hsubA Y hY) h
  -- the order at the start
  have hstart : 1 :: (mid (n - 2) ++ [n - 1, n]) = List.range' 1 n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    unfold mid
    have e1 : k + 3 - 2 - 1 = k := by omega
    have e2 : k + 3 - 1 = k + 2 := by omega
    rw [e1, e2, List.range'_succ, List.range'_concat, List.range'_concat]
    simp [Nat.add_comm]
  have hl : ((List.range' 1 n).map (Nat.cast : ℕ → ZMod n)).Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range' ..)
    intro a ha b hb h
    rw [List.mem_range'_1] at ha hb
    exact cast_inj (mem_Icc.2 ⟨ha.1, by omega⟩) (mem_Icc.2 ⟨hb.1, by omega⟩) h
  have hlm : ∀ x : ZMod n, x ∈ (List.range' 1 n).map (Nat.cast : ℕ → ZMod n) := by
    intro x
    obtain ⟨a, ha, rfl⟩ := exists_cast x
    rw [mem_Icc] at ha
    exact List.mem_map_of_mem (List.mem_range'_1.2 ⟨ha.1, by omega⟩)
  have hend : ((n - 1) :: n :: 1 :: mid (n - 2)).map (Nat.cast : ℕ → ZMod n) =
      ((List.range' 1 n).map (Nat.cast : ℕ → ZMod n)).map (Equiv.addRight (-2)) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have e0 : (1 :: mid (k + 3 - 2)) = List.range' 1 (k + 1) := by
      unfold mid
      have e1 : k + 3 - 2 - 1 = k := by omega
      rw [e1, List.range'_succ]
    have e2 : List.range' 1 (k + 3) = 1 :: 2 :: List.range' 3 (k + 1) := by
      rw [List.range'_succ, List.range'_succ]
    have e3 : List.range' 3 (k + 1) = (List.range' 1 (k + 1)).map (2 + ·) := by
      rw [List.map_add_range']
    rw [e0, e2, e3]
    simp only [List.map_cons, List.map_map]
    have e4 : ((k + 3 - 1 : ℕ) : ZMod (k + 3)) = -1 := by rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    congr 1
    · rw [e4]; simp only [Equiv.coe_addRight]; push_cast; ring
    · congr 1
      · rw [ZMod.natCast_self]; simp
      · apply List.map_congr_left
        intro a _
        simp only [Function.comp, Equiv.coe_addRight]; push_cast; ring
  have hp := hA.map (Nat.cast : ℕ → ZMod n)
  rw [hstart, hend] at hp
  have hne : A.map (res n) ≠ [] := by
    intro h
    have := (hmemA (res n {n - 1})).2 (Or.inr ((arc_neg_one (by omega) _).2 (Or.inl rfl)))
    rw [h] at this; simp at this
  refine ⟨_, List.length_pos_iff.2 hne, sweep_of_path hl hlm h2 hp hAnd' hne ?_⟩
  -- every set has exactly one shift in the list
  intro S hS1 hS2
  obtain ⟨st1, st2⟩ := E.start S hS1 hS2
  by_cases hS : ∃ s, Arc S s
  · obtain ⟨s, hs⟩ := hS
    refine ⟨-1 - s, (hmemA _).2 (Or.inr ?_), ?_⟩
    · have := hs.shift (-1 - s)
      rwa [show s + (-1 - s) = -1 by ring] at this
    · intro j hj
      rcases (hmemA _).1 hj with ⟨X, hX, h⟩ | h
      · exact absurd (h ▸ hs.shift j) ((hch X hX).1 _)
      · have h3 := h.shift (-j)
        rw [shift_shift, add_neg_cancel, shift_zero] at h3
        have h4 := (h3.start st1 st2).symm.trans (hs.start st1 st2)
        linear_combination -h4
  · refine ⟨1 - E.est S, (hmemA _).2 (Or.inl ?_), ?_⟩
    · -- the shifted set, read from 1
      set j := 1 - E.est S with hj
      have t1 : (shift j S).Nonempty := by
        obtain ⟨a, ha⟩ := hS1; exact ⟨a + j, mem_shift.2 (by simpa using ha)⟩
      have t2 : shift j S ≠ univ := by
        obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
          by_contra h; push Not at h; exact hS2 (eq_univ_iff_forall.2 h)
        intro h; have := h ▸ mem_univ (a + j); rw [mem_shift] at this; simp at this; exact ha this
      have t3 : E.est (shift j S) = 1 := by rw [E.shift S hS1 hS2, hj]; ring
      have t4 : ∀ s, ¬ Arc (shift j S) s := by
        intro s hs
        have := hs.shift (-j)
        rw [shift_shift, add_neg_cancel, shift_zero] at this
        exact hS ⟨_, this⟩
      obtain ⟨X, hX, hXT⟩ := exists_res (shift j S)
      rw [← hXT] at t3 t4 t1 t2 ⊢
      obtain ⟨u1, u2⟩ := E.start _ t1 t2
      rw [t3] at u1 u2
      have v1 : 1 ∈ X := by
        rw [← mem_res hX (mem_Icc.2 ⟨le_rfl, by omega⟩)]; simpa using u1
      have v2 : n ∉ X := by
        rw [← mem_res hX (mem_Icc.2 ⟨by omega, le_rfl⟩)]; simpa using u2
      -- the end of the first run of elements, and the next element
      have w0 : ∃ a, a + 2 ∉ X := ⟨n - 2, by rwa [Nat.sub_add_cancel (by omega)]⟩
      classical
      set x := Nat.find w0 with hx
      have w1 : x + 2 ∉ X := Nat.find_spec w0
      have w2 : seg (x + 1) ⊆ X := by
        intro a ha
        rw [mem_Icc] at ha
        by_cases h : a = 1
        · rwa [h]
        · have := Nat.find_min w0 (m := a - 2) (by omega)
          rw [not_not, Nat.sub_add_cancel (by omega)] at this
          exact this
      have w3 : ∃ a, a ∈ X ∧ x + 2 < a := by
        by_contra h
        push Not at h
        apply t4 1
        have hxn : x + 1 ≤ n - 1 := by
          have := mem_Icc.1 (hX (w2 (mem_Icc.2 ⟨by omega, le_rfl⟩)))
          rcases Nat.lt_or_ge (x + 1) n with h | h
          · omega
          · exact absurd (w2 (mem_Icc.2 ⟨by omega, h⟩)) v2
        refine ⟨x + 1, by omega, hxn, ?_⟩
        have : X = seg (x + 1) := by
          apply Subset.antisymm _ w2
          intro a ha
          have := h a ha
          have h3 : a ≠ x + 2 := by rintro rfl; exact w1 ha
          have := mem_Icc.1 (hX ha)
          exact mem_Icc.2 ⟨this.1, by omega⟩
        rw [this]
        ext b
        simp only [res, mem_image, mem_Icc, mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨a - 1, by omega, by rw [Nat.cast_sub ha.1]; push_cast; ring⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨i + 1, by omega, by push_cast; ring⟩
      set z := Nat.find w3 with hz
      obtain ⟨z1, z2⟩ : z ∈ X ∧ x + 2 < z := Nat.find_spec w3
      have z3 : ∀ a ∈ X, x + 2 < a → z ≤ a := fun a h1 h2 => Nat.find_min' w3 ⟨h1, h2⟩
      have z4 : z ≤ n - 1 := by
        have := mem_Icc.1 (hX z1)
        have : z ≠ n := by intro h; rw [h] at z1; exact v2 z1
        omega
      have hXeq : X = seg (x + 1) ∪ insert (z - 1 + 1) (X.filter (z < ·)) := by
        rw [Nat.sub_add_cancel (by omega)]
        ext a
        simp only [mem_union, mem_insert, mem_filter]
        constructor
        · intro ha
          rcases Nat.lt_or_ge (x + 2) a with h | h
          · rcases (z3 a ha h).eq_or_lt with h' | h'
            · exact Or.inr (Or.inl h'.symm)
            · exact Or.inr (Or.inr ⟨ha, h'⟩)
          · left
            have : a ≠ x + 2 := by rintro rfl; exact w1 ha
            exact mem_Icc.2 ⟨(mem_Icc.1 (hX ha)).1, by omega⟩
        · rintro (h | rfl | h)
          · exact w2 h
          · exact z1
          · exact h.1
      have hP : X.filter (z < ·) ⊆ Icc (z - 1 + 2) (n - 1) := by
        intro a ha
        rw [mem_filter] at ha
        have := mem_Icc.1 (hX ha.1)
        have : a ≠ n := by rintro rfl; exact v2 ha.1
        exact mem_Icc.2 ⟨by omega, by omega⟩
      refine ⟨X, ⟨x + 1, z - 1, _, by omega, by omega, by omega, hP, ?_, hXeq⟩, rfl⟩
      refine (E.len (x + 1) (z - 1) _ (by omega) (by omega) (by omega) hP).1 ?_
      rw [← hXeq]; exact t3
    · intro j hj
      rcases (hmemA _).1 hj with ⟨X, hX, h⟩ | h
      · have h3 := (hch X hX).2
        rw [h, E.shift S hS1 hS2] at h3
        linear_combination h3
      · exfalso
        have h3 := h.shift (-j)
        rw [shift_shift, add_neg_cancel, shift_zero] at h3
        exact hS ⟨_, h3⟩

end
end SymmVenn
