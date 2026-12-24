import conjectures.simple_symmetric_venn.Choose
import conjectures.simple_symmetric_venn.Closed

/-! The choice of a block in every set of residues, for a prime `n ≥ 11`. -/

open Finset

namespace SymmVenn

section
variable {n : ℕ}

/-- The ends of the blocks of `S`: places outside `S` just before an element of `S`. -/
def cuts (S : Finset (ZMod n)) : Set (ZMod n) := {p | p ∉ S ∧ p + 1 ∈ S}

lemma cuts_shift (S : Finset (ZMod n)) (j : ZMod n) : cuts (shift j S) = tr j (cuts S) := by
  ext p
  simp only [cuts, mem_tr, Set.mem_ofPred_eq, mem_shift]
  rw [show p + 1 - j = p - j + 1 by ring]

lemma cut_cuts [NeZero n] {S : Finset (ZMod n)} (h1 : S.Nonempty) (h2 : S ≠ univ) : Cut (cuts S) := by
  refine ⟨?_, fun p hp hp' => hp'.1 hp.2⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra h; push Not at h; exact h2 (eq_univ_iff_forall.2 h)
  have key : ∀ k : ℕ, b + k ∉ S := by
    intro k
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      intro h
      refine hne _ ⟨ih, ?_⟩
      push_cast at h; rwa [add_assoc]
  obtain ⟨a, ha⟩ := h1
  apply key (a - b).val
  rw [ZMod.natCast_zmod_val]; simpa using ha

/-- How far back the previous element of `C` is. -/
noncomputable def back (C : Set (ZMod n)) (p : ZMod n) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ p - k ∈ C}

lemma back_tr (C : Set (ZMod n)) (p j : ZMod n) : back (tr j C) (p + j) = back C p := by
  unfold back
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, mem_tr]
  rw [show p + j - k - j = p - k by ring]

lemma back_mem [NeZero n] {C : Set (ZMod n)} {p : ZMod n} (hp : p ∈ C) : 1 ≤ back C p ∧ p - back C p ∈ C := by
  have : {k : ℕ | 1 ≤ k ∧ p - k ∈ C}.Nonempty := ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), by simpa using hp⟩
  exact Nat.sInf_mem this

lemma back_le {C : Set (ZMod n)} {p : ZMod n} {k : ℕ} (h1 : 1 ≤ k) (h : p - k ∈ C) : back C p ≤ k := Nat.sInf_le ⟨h1, h⟩

lemma mem_cuts [NeZero n] {X : Finset ℕ} (hX : X ⊆ Icc 1 (n - 1)) {a : ℕ} (ha : a < n) :
    (a : ZMod n) ∈ cuts (res n X) ↔ a ∉ X ∧ a + 1 ∈ X := by
  have hX' : X ⊆ Icc 1 n := hX.trans (Icc_subset_Icc le_rfl (by omega))
  have h1 : ((a : ZMod n) ∈ res n X) ↔ a ∈ X := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · have e : ((0 : ℕ) : ZMod n) = (n : ℕ) := by simp
      rw [e, mem_res hX' (mem_Icc.2 ⟨by omega, le_rfl⟩)]
      constructor
      · intro h; have := mem_Icc.1 (hX h); omega
      · intro h; have := mem_Icc.1 (hX h); omega
    · exact mem_res hX' (mem_Icc.2 ⟨h, ha.le⟩)
  have h2 : ((a : ZMod n) + 1 ∈ res n X) ↔ a + 1 ∈ X := by
    have := mem_res hX' (n := n) (a := a + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    push_cast at this; exact this
  unfold cuts
  rw [Set.mem_ofPred_eq, h1, h2]

/-- The chosen block starts at 1 exactly when it ends at the first cut `y`. -/
lemma start_one [NeZero n] {C : Set (ZMod n)} {p : ZMod n} (hp : p ∈ C) (h0 : (0 : ZMod n) ∈ C) {y : ℕ} (hy1 : 1 ≤ y)
    (hy : (y : ZMod n) ∈ C) (hno : ∀ a : ℕ, 1 ≤ a → a < y → (a : ZMod n) ∉ C) :
    p - back C p + 1 = 1 ↔ p = y := by
  obtain ⟨b1, b2⟩ := back_mem hp
  constructor
  · intro h
    have h1 : p = back C p := by linear_combination h
    set k := back C p with hk
    rcases lt_trichotomy k y with h2 | h2 | h2
    · exact absurd (h1 ▸ hp) (hno k b1 h2)
    · rw [h1, h2]
    · have := back_le (C := C) (p := p) (k := k - y) (by omega) (by
        rw [Nat.cast_sub h2.le]
        have e : p - ((k : ZMod n) - y) = y := by linear_combination h1
        rwa [e])
      omega
  · rintro rfl
    have h1 : back C (y : ZMod n) ≤ y := back_le hy1 (by rwa [sub_self])
    have h2 : back C (y : ZMod n) = y := by
      by_contra hne
      refine hno (y - back C (y : ZMod n)) (by omega) (by omega) ?_
      rwa [Nat.cast_sub h1]
    rw [h2]; simp

lemma sub_first {x y : ℕ} {P : Finset ℕ} (hx : x + 1 ≤ y) (hy : y + 1 ≤ n - 1) (hP : P ⊆ Icc (y + 2) (n - 1)) :
    seg x ∪ insert (y + 1) P ⊆ Icc 1 (n - 1) := by
  intro a ha
  simp only [mem_union, mem_Icc, mem_insert] at ha ⊢
  rcases ha with h | h | h
  · omega
  · omega
  · have := mem_Icc.1 (hP h); omega

/-- The cuts of the sets in the walk. -/
lemma mem_cuts_first [NeZero n] {x y : ℕ} {P : Finset ℕ} (hx1 : 1 ≤ x) (hx : x + 1 ≤ y) (hy : y + 1 ≤ n - 1)
    (hP : P ⊆ Icc (y + 2) (n - 1)) {a : ℕ} (ha : a < n) : (a : ZMod n) ∈ cuts (res n (seg x ∪ insert (y + 1) P)) ↔
      a = 0 ∨ a = y ∨ (y + 1 < a ∧ a ∉ P ∧ a + 1 ∈ P) := by
  rw [mem_cuts (sub_first hx hy hP) ha]
  simp only [mem_union, mem_Icc, mem_insert]
  have k1 : a ∈ P → y + 2 ≤ a := fun h => (mem_Icc.1 (hP h)).1
  have k2 : a + 1 ∈ P → y + 2 ≤ a + 1 := fun h => (mem_Icc.1 (hP h)).1
  by_cases h1 : a ∈ P <;> by_cases h2 : a + 1 ∈ P <;> simp only [h1, h2, true_implies, false_implies] at k1 k2 ⊢ <;> 
    simp only [or_true, or_false, not_true_eq_false, not_false_eq_true, and_true, and_false, false_and, false_iff, not_or] <;> omega

/-- For a prime `n ≥ 11` there is a consistent choice of a block. -/
theorem exists_pick [NeZero n] [Fact n.Prime] (hn : 11 ≤ n) : Nonempty (Pick n) := by
  obtain ⟨φ, hφ⟩ := exists_end hn
  let est : Finset (ZMod n) → ZMod n := fun S => φ (cuts S) - back (cuts S) (φ (cuts S)) + 1
  have hne : ∀ {X : Finset ℕ}, X ⊆ Icc 1 (n - 1) → 1 ∈ X → Cut (cuts (res n X)) := by
    intro X hX h1
    have hX' : X ⊆ Icc 1 n := hX.trans (Icc_subset_Icc le_rfl (by omega))
    refine cut_cuts ⟨_, (mem_res hX' (mem_Icc.2 ⟨le_rfl, by omega⟩)).2 h1⟩ fun h => ?_
    have := (mem_res hX' (n := n) (mem_Icc.2 ⟨by omega, le_rfl⟩)).1 (h ▸ mem_univ ((n : ℕ) : ZMod n))
    have := mem_Icc.1 (hX this); omega
  have hcast : ∀ q : ZMod n, ∃ a : ℕ, a < n ∧ (a : ZMod n) = q := fun q => ⟨q.val, q.val_lt, by simp⟩
  have hinj : ∀ {a b : ℕ}, a < n → b < n → (a : ZMod n) = b → a = b := by
    intro a b ha hb h
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  have hcut : ∀ {x y : ℕ} {P : Finset ℕ}, 1 ≤ x → x + 1 ≤ y → y + 1 ≤ n - 1 → P ⊆ Icc (y + 2) (n - 1) →
      Cut (cuts (res n (seg x ∪ insert (y + 1) P))) := fun h1 h2 h3 h4 =>
    hne (sub_first h2 h3 h4) (by simp [h1])
  -- the condition of the walk
  have main : ∀ {x y : ℕ} {P : Finset ℕ}, 1 ≤ x → x + 1 ≤ y → y + 1 ≤ n - 1 → P ⊆ Icc (y + 2) (n - 1) →
      (est (res n (seg x ∪ insert (y + 1) P)) = 1 ↔ φ (cuts (res n (seg x ∪ insert (y + 1) P))) = y) := by
    intro x y P h1 h2 h3 h4
    refine start_one (hφ _ (hcut h1 h2 h3 h4)).1 ?_ (by omega)
      ((mem_cuts_first h1 h2 h3 h4 (by omega)).2 (Or.inr (Or.inl rfl))) ?_
    · have := (mem_cuts_first h1 h2 h3 h4 (n := n) (a := 0) (by omega)).2 (Or.inl rfl)
      simpa using this
    · intro a ha1 ha2 h
      rw [mem_cuts_first h1 h2 h3 h4 (by omega)] at h
      omega
  have tog : ∀ y P, 2 ≤ y → y + 2 ≤ n - 1 → P ⊆ Icc (y + 3) (n - 1) → ∀ q : ZMod n, q ≠ (y : ℕ) + 2 →
      (q ∈ cuts (res n (seg 1 ∪ insert (y + 1) P)) ↔ q ∈ cuts (res n (seg 1 ∪ insert (y + 1) (insert (y + 2) P)))) := by
    intro y P h1 h2 h3 q hq
    obtain ⟨a, ha, rfl⟩ := hcast q
    have ha2 : a ≠ y + 2 := by rintro rfl; exact hq (by push_cast; rfl)
    have h3' : P ⊆ Icc (y + 2) (n - 1) := h3.trans (Icc_subset_Icc (by omega) le_rfl)
    rw [mem_cuts_first le_rfl h1 (by omega) h3' ha, mem_cuts_first le_rfl h1 (by omega) (insert_subset
      (mem_Icc.2 ⟨le_rfl, h2⟩) h3') ha]
    simp only [mem_insert]
    constructor
    · rintro (h | h | ⟨h, h', h''⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h, by tauto, Or.inr h''⟩)
    · rintro (h | h | ⟨h, h', h''⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨h, by tauto, h''.resolve_left (by omega)⟩)
  refine ⟨⟨est, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro S h1 h2 j
    have hC := cut_cuts h1 h2
    change φ (cuts (shift j S)) - back (cuts (shift j S)) (φ (cuts (shift j S))) + 1 = φ (cuts S) - back (cuts S) (φ (cuts S)) + 1 + j
    rw [cuts_shift, (hφ _ hC).2.1 j, back_tr]; ring
  · intro S h1 h2
    have hC := cut_cuts h1 h2
    have := (back_mem (hφ _ hC).1).2
    refine ⟨this.2, ?_⟩
    change φ (cuts S) - back (cuts S) (φ (cuts S)) + 1 - 1 ∉ S
    rw [add_sub_cancel_right]; exact this.1
  · intro x y P h1 h2 h3 h4
    rw [main h1 h2 h3 h4, main le_rfl (by omega) h3 h4]
    have : cuts (res n (seg x ∪ insert (y + 1) P)) = cuts (res n (seg 1 ∪ insert (y + 1) P)) := by
      ext q
      obtain ⟨a, ha, rfl⟩ := hcast q
      rw [mem_cuts_first h1 h2 h3 h4 ha, mem_cuts_first le_rfl (by omega) h3 h4 ha]
    rw [this]
  · intro y P h1 h2 h3
    have h3' : P ⊆ Icc (y + 2) (n - 1) := h3.trans (Icc_subset_Icc (by omega) le_rfl)
    have h3'' : insert (y + 2) P ⊆ Icc (y + 2) (n - 1) := insert_subset (mem_Icc.2 ⟨le_rfl, h2⟩) h3'
    rw [main le_rfl h1 (by omega) h3', main le_rfl h1 (by omega) h3'']
    have t := tog y P h1 h2 h3
    constructor
    · intro h
      rw [(hφ _ (hcut le_rfl h1 (by omega) h3')).2.2.1 _ (hcut le_rfl h1 (by omega) h3'') (by rw [h]; exact t), h]
    · intro h
      rw [(hφ _ (hcut le_rfl h1 (by omega) h3'')).2.2.1 _ (hcut le_rfl h1 (by omega) h3')
        (by rw [h]; exact fun q hq => (t q hq).symm), h]
  · intro y P h1 h2 h3
    have h3' : P ⊆ Icc (y + 2) (n - 1) := h3.trans (Icc_subset_Icc (by omega) le_rfl)
    rw [main le_rfl h1 (by omega) h3', main le_rfl (by omega) (by omega) h3]
    intro h
    have hC := hcut le_rfl h1 (by omega) h3'
    have hC' := hcut (x := 1) (y := y + 1) le_rfl (by omega) (by omega) h3
    set C := cuts (res n (seg 1 ∪ insert (y + 1) P)) with hCdef
    set C' := cuts (res n (seg 1 ∪ insert (y + 1 + 1) P)) with hCdef'
    have hy2 : (y : ZMod n) ≠ (y : ZMod n) + 2 := by
      intro h
      have := hinj (a := y) (b := y + 2) (by omega) (by omega) (by push_cast; exact h)
      omega
    -- first take away the end two further on
    have hC1 : Cut (C \ {(y : ZMod n) + 2}) := by
      refine ⟨⟨y, (h ▸ (hφ _ hC).1), hy2⟩, fun p hp hp' => hC.2 p hp.1 hp'.1⟩
    have e1 : φ (C \ {(y : ZMod n) + 2}) = y := by
      rw [(hφ _ hC).2.2.1 _ hC1 (by
        rw [h]; intro q hq
        simp [hq]), h]
    have e2 := (hφ _ hC1).2.2.2 C' hC'
    rw [e1] at e2
    rw [e2 (by simp) ?_ ?_]
    · push_cast; ring
    · have := (mem_cuts_first (n := n) (x := 1) (y := y + 1) (P := P) (a := y + 1) le_rfl (by omega) (by omega) h3 (by omega)).2
        (Or.inr (Or.inl rfl))
      push_cast at this ⊢; exact this
    · intro q q0 q1 q2
      obtain ⟨a, ha, rfl⟩ := hcast q
      have a0 : a ≠ y := by rintro rfl; exact q0 rfl
      have a1 : a ≠ y + 1 := by rintro rfl; exact q1 (by push_cast; rfl)
      have a2 : a ≠ y + 2 := by rintro rfl; exact q2 (by push_cast; rfl)
      rw [Set.mem_sdiff, Set.mem_singleton_iff, hCdef, hCdef', mem_cuts_first le_rfl h1 (by omega) h3' ha,
        mem_cuts_first le_rfl (by omega) (by omega) h3 ha]
      constructor
      · rintro ⟨h | h | ⟨h, h', h''⟩, -⟩
        · exact Or.inl h
        · omega
        · exact Or.inr (Or.inr ⟨by omega, h', h''⟩)
      · rintro (h | h | ⟨h, h', h''⟩)
        · exact ⟨Or.inl h, q2⟩
        · omega
        · exact ⟨Or.inr (Or.inr ⟨by omega, h', h''⟩), q2⟩
  · have e : ({n - 1} : Finset ℕ) = insert (n - 2 + 1) ∅ := by
      rw [show n - 2 + 1 = n - 1 by omega]; rfl
    rw [e, main le_rfl (by omega) (by omega) (by simp)]
    have hC := hcut (x := 1) (y := n - 2) (P := ∅) le_rfl (by omega) (by omega) (by simp)
    have hC0 : Cut ({((n - 2 : ℕ) : ZMod n)} : Set (ZMod n)) := by
      refine ⟨⟨_, rfl⟩, fun p hp hp' => ?_⟩
      rw [Set.mem_singleton_iff] at hp hp'
      rw [← hp] at hp'
      have := hinj (a := 1) (b := 0) (by omega) (by omega) (by push_cast; linear_combination hp')
      omega
    have e1 : φ ({((n - 2 : ℕ) : ZMod n)} : Set (ZMod n)) = ((n - 2 : ℕ) : ZMod n) := (hφ _ hC0).1
    rw [(hφ _ hC0).2.2.1 _ hC ?_, e1]
    rw [e1]
    intro q hq
    obtain ⟨a, ha, rfl⟩ := hcast q
    rw [mem_cuts_first le_rfl (by omega) (by omega) (by simp) ha, Set.mem_singleton_iff]
    have a0 : a ≠ 0 := by
      rintro rfl
      apply hq
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    constructor
    · intro h; exact Or.inr (Or.inl (hinj ha (by omega) h))
    · rintro (h | h | ⟨-, -, h⟩)
      · exact absurd h a0
      · rw [h]
      · simp at h

end
end SymmVenn
