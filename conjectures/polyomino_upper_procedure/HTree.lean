import conjectures.polyomino_upper_procedure.Forest

/-! For every `i ≥ 13` there is a twig with `i` dead and at least `i / 26` open cells: the H-tree. -/

namespace KlarnerRivest
open Tree

theorem new_sub {t : Tree} : ∀ c ∈ t.New, c ∈ t.Touch := by
  induction t with
  | leaf => intro c hc; exact hc
  | st t ih =>
    rintro c (hc | ⟨d, hd, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hc]; exact Or.inl (by simp)
    · exact Or.inr ⟨d, ih d hd, rfl⟩
  | tn t ih =>
    rintro c (hc | ⟨d, hd, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hc]; exact Or.inl (by simp)
    · exact Or.inr ⟨d, ih d hd, rfl⟩
  | br t1 t2 ih1 ih2 =>
    rintro c (hc | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · refine Or.inl ?_; rcases hc with hc | hc <;> simp_all
    · exact Or.inr (Or.inl ⟨d, ih1 d hd, rfl⟩)
    · exact Or.inr (Or.inr ⟨d, ih2 d hd, rfl⟩)

/-- First `k` steps straight on. -/
def str : ℕ → Tree → Tree
  | 0, t => t
  | k + 1, t => st (str k t)

/-- Nothing behind the root, except far to the sides. -/
def Clear (t : Tree) : Prop := ∀ c ∈ t.Touch, 1 ≤ c.1 ∨ 2 ≤ |c.2| ∨ (c.1 = 0 ∧ c.2 = -1)

def Box (t : Tree) (P Q : ℕ) : Prop := ∀ c ∈ t.Touch, |c.1| ≤ P ∧ |c.2| ≤ Q

theorem str_valid {t : Tree} (hv : t.Valid) (hc : Clear t) (k : ℕ) :
    (str k t).Valid ∧ Clear (str k t) := by
  induction k with
  | zero => exact ⟨hv, hc⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · intro c hc h
      have := h2 c (new_sub c hc)
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases this with h3 | h3 | h3
      · omega
      · rcases h with h | h | h <;> rw [le_abs] at h3 <;> omega
      · omega
    · rintro c (hc | ⟨d, hd, rfl⟩)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with hc | hc | hc <;> subst hc <;> simp
      · have := h2 d hd
        simp only [S, abs_neg]
        rcases this with h3 | h3 | h3
        · left; omega
        · right; left; exact h3
        · left; omega

theorem str_shape {t : Tree} {P Q : ℕ} (hb : Box t P Q) (k : ℕ) :
    ∀ c ∈ (str k t).Touch, (c.1 = 0 ∧ c.2 = -1) ∨ (1 ≤ c.1 ∧ c.1 ≤ k ∧ -1 ≤ c.2 ∧ c.2 ≤ 1) ∨
      ((k : ℤ) - P ≤ c.1 ∧ c.1 ≤ k + P ∧ -(Q : ℤ) ≤ c.2 ∧ c.2 ≤ Q) := by
  induction k with
  | zero =>
    intro c hc
    have := hb c hc
    rw [abs_le, abs_le] at this
    right; right; push_cast; omega
  | succ k ih =>
    rintro c (hc | ⟨d, hd, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with hc | hc | hc <;> subst hc <;> simp <;> omega
    · have := ih d hd
      simp only [S]; push_cast; omega

theorem str_dep {t : Tree} {n : ℕ} (h : t.Dep n) (k : ℕ) : (str k t).Dep (n + k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ⟨n + k, rfl, ih⟩

theorem str_count (t : Tree) (k : ℕ) :
    (str k t).nodes = t.nodes + k ∧ (str k t).leaves = t.leaves := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => simp only [str, nodes, leaves]; omega

/-- The H-tree and the size of its box. -/
def H : ℕ → Tree × ℕ × ℕ
  | 0 => (leaf, 1, 1)
  | m + 1 =>
    let (t, P, Q) := H m
    (br (str (P + 2) t) (tn (str (P + 1) t)), Q + 1, 2 * P + 3)

theorem next {t : Tree} {P Q : ℕ} (hQ : 1 ≤ Q) (hv : t.Valid) (hc : Clear t) (hb : Box t P Q) :
    (br (str (P + 2) t) (tn (str (P + 1) t))).Valid ∧
      Clear (br (str (P + 2) t) (tn (str (P + 1) t))) ∧
      Box (br (str (P + 2) t) (tn (str (P + 1) t))) (Q + 1) (2 * P + 3) := by
  have s1 := str_shape hb (P + 2)
  have s3 := str_shape hb (P + 1)
  have v1 := (str_valid hv hc (P + 2)).1
  have v3 := (str_valid hv hc (P + 1)).1
  push_cast at s1 s3
  refine ⟨⟨v1, ⟨v3, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc h
    have := s3 c (new_sub c hc)
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    omega
  · intro c hc h
    have := s1 c (new_sub c hc)
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    omega
  · rintro c (hc | ⟨d, hd, rfl⟩) h
    · rw [Set.mem_singleton_iff] at hc; subst hc
      simp [S] at h
    · have := s3 d (new_sub d hd)
      simp only [R, S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      omega
  · intro c hc d hd h
    have h1 := s1 c (new_sub c hc)
    rcases hd with hd | ⟨e, he, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with hd | hd <;> subst hd <;> simp only [R, S, Prod.mk.injEq] at h <;> omega
    · have h3 := s3 e he
      simp only [R, S, Prod.mk.injEq] at h
      omega
  · intro c hc d hd h
    have h1 := s1 c hc
    rcases hd with hd | ⟨e, he, rfl⟩
    · rw [Set.mem_singleton_iff] at hd
      subst hd; simp only [R, S, Prod.mk.injEq] at h; omega
    · have h3 := s3 e (new_sub e he)
      simp only [R, S, Prod.mk.injEq] at h
      omega
  · rintro c (hc | ⟨d, hd, rfl⟩ | ⟨d, (hd | ⟨e, he, rfl⟩), rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with hc | hc <;> subst hc <;> simp
    · have := s1 d hd
      simp only [R]; rw [le_abs]; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with hd | hd <;> subst hd <;> simp [S]
    · have := s3 e he
      simp only [R, S]; rw [le_abs]; omega
  · rintro c (hc | ⟨d, hd, rfl⟩ | ⟨d, (hd | ⟨e, he, rfl⟩), rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with hc | hc <;> subst hc <;> simp <;> omega
    · have := s1 d hd
      simp only [R]; rw [abs_le, abs_le]; push_cast; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with hd | hd <;> subst hd <;> simp only [S] <;> rw [abs_le, abs_le] <;> push_cast <;> omega
    · have := s3 e he
      simp only [R, S]; rw [abs_le, abs_le]; push_cast; omega

theorem H_all (m : ℕ) : (H m).1.Valid ∧ Clear (H m).1 ∧ Box (H m).1 (H m).2.1 (H m).2.2 ∧ 1 ≤ (H m).2.2 ∧
    (∃ n, (H m).1.Dep n) ∧ (H m).1.leaves = 2 ^ m ∧
    (H m).1.nodes + 2 * (H m).2.1 + (H m).2.2 + 10 ≤ 13 * 2 ^ m := by
  induction m with
  | zero => simp [H, Valid, Clear, Box, Touch, Dep, leaves, nodes]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, ⟨n, h5⟩, h6, h7⟩ := ih
    obtain ⟨g1, g2, g3⟩ := next h4 h1 h2 h3
    have c1 := str_count (H m).1 ((H m).2.1 + 2)
    have c2 := str_count (H m).1 ((H m).2.1 + 1)
    refine ⟨g1, g2, g3, ?_, ⟨n + (H m).2.1 + 3, ?_⟩, ?_, ?_⟩
    · simp [H]
    · refine ⟨n + ((H m).2.1 + 2), by ring, str_dep h5 _, ⟨n + ((H m).2.1 + 1), by ring, str_dep h5 _⟩⟩
    · simp only [H, leaves, c1.2, c2.2, h6]; ring
    · show ((str ((H m).2.1 + 2) (H m).1).nodes + ((str ((H m).2.1 + 1) (H m).1).nodes + 1) + 1) +
        2 * ((H m).2.2 + 1) + (2 * (H m).2.1 + 3) + 10 ≤ _
      rw [c1.1, c2.1, pow_succ]; omega

/-- **Many open cells.** -/
theorem many_open (i : ℕ) (hi : 13 ≤ i) : ∃ w b, HasOpen w b ∧ w.length = i ∧ i ≤ 26 * b := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 13 * 2 ^ m ≤ i ∧ i < 13 * 2 ^ (m + 1) := by
    have h0 : i / 13 ≠ 0 := by omega
    refine ⟨Nat.log 2 (i / 13), ?_, ?_⟩
    · have := Nat.pow_log_le_self 2 h0; omega
    · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (i / 13); omega
  obtain ⟨h1, h2, h3, h4, ⟨n, h5⟩, h6, h7⟩ := H_all m
  set k := i - (H m).1.nodes with hk
  have c := str_count (H m).1 k
  obtain ⟨v1, v2⟩ := str_valid h1 h2 k
  let a : OpenCell := ⟨(0, 0), (0, 1), (-1, 0)⟩
  have hg : Good [(a, str k (H m).1)] start.known := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]; left; simp [a]
    · simpa using v1
    · simp only [List.mem_singleton, forall_eq]
      intro c hc hs
      have := v2 c (new_sub c hc)
      simp only [start, pl, a, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs
      rcases this with h | h | h
      · omega
      · rw [le_abs] at h; omega
      · omega
    · simp
  obtain ⟨w, q, K', e1, e2, e3⟩ := forest _ _ _ hg (by simpa using str_dep h5 k)
  refine ⟨w, q.length, ⟨_, e1, rfl⟩, ?_, ?_⟩
  · rw [e2]; simp only [total, List.map_cons, List.map_nil, List.sum_singleton, c.1]; omega
  · rw [e3]; simp only [total, List.map_cons, List.map_nil, List.sum_singleton, c.2, h6]
    rw [pow_succ] at hm2; omega

end KlarnerRivest
