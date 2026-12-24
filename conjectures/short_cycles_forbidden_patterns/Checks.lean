import conjectures.short_cycles_forbidden_patterns.Bridge

/-! Two special cases with a name, and a check that the hypotheses can hold and that the bound is attained. -/

namespace SCF

variable {V : Type}

/-- Razborov's theorem for every `l ≥ 3`; Bai (2014) needs one more pattern when `l ≥ 4`. -/
theorem razborov_all_lengths [Fintype V] [Nonempty V] (D : Digraph V) (l : ℕ) (hl : 3 ≤ l)
    (hc : ∀ m, 1 ≤ m → m ≤ l → ¬ D.HasDirectedCycle m) (h1 : ¬ D.HasInduced inPendant)
    (h2 : ¬ D.HasInduced outPendant)
    (h3 : ∀ k, 4 ≤ k → k ≤ l + 1 → ¬ D.HasInduced (quasiCycle k)) :
    ∃ x, l * D.outDegree x < Fintype.card V :=
  claim V D l hl hc h1 h3 (Or.inl h2)

/-- If the in-neighbours of each vertex are pairwise joined, the patterns with two unjoined in-neighbours are missing. -/
theorem no_patterns_of_joined (D : Digraph V)
    (h : ∀ x y z, x ≠ y → D.Adj x z → D.Adj y z → D.Adj x y ∨ D.Adj y x) :
    ¬ D.HasInduced inPendant ∧ (∀ k, 4 ≤ k → ¬ D.HasInduced (quasiCycle k)) ∧
      ¬ D.HasInduced inFan := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf, hA⟩
    rcases h (f 0) (f 3) (f 1) (fun e => absurd (hf e) (by decide))
      ((hA 0 1).2 (by simp [inPendant, pattern])) ((hA 3 1).2 (by simp [inPendant, pattern]))
      with e | e
    · simpa [inPendant, pattern] using (hA 0 3).1 e
    · simpa [inPendant, pattern] using (hA 3 0).1 e
  · rintro k hk ⟨f, hf, hA⟩
    rcases h (f ⟨0, by omega⟩) (f ⟨k - 2, by omega⟩) (f ⟨k - 1, by omega⟩)
      (fun e => by have := congrArg Fin.val (hf e); simp only at this; omega)
      ((hA _ _).2 (Or.inr ⟨rfl, by simp only; omega⟩))
      ((hA _ _).2 (Or.inl (by simp only; omega))) with e | e
    · rcases (hA _ _).1 e with e | e <;> simp only at e <;> omega
    · rcases (hA _ _).1 e with e | e <;> simp only at e <;> omega
  · rintro ⟨f, hf, hA⟩
    rcases h (f 0) (f 2) (f 3) (fun e => absurd (hf e) (by decide))
      ((hA 0 3).2 (by simp [inFan, pattern])) ((hA 2 3).2 (by simp [inFan, pattern])) with e | e
    · simpa [inFan, pattern] using (hA 0 2).1 e
    · simpa [inFan, pattern] using (hA 2 0).1 e

/-- Lichiardopol's theorem (2013): the conjecture holds if the in-neighbours of each vertex are pairwise joined. -/
theorem in_neighbours_joined [Fintype V] [Nonempty V] (D : Digraph V) (l : ℕ) (hl : 3 ≤ l)
    (hc : ∀ m, 1 ≤ m → m ≤ l → ¬ D.HasDirectedCycle m)
    (h : ∀ x y z, x ≠ y → D.Adj x z → D.Adj y z → D.Adj x y ∨ D.Adj y x) :
    ∃ x, l * D.outDegree x < Fintype.card V := by
  obtain ⟨h1, h2, h3⟩ := no_patterns_of_joined D h
  exact claim V D l hl hc h1 (fun k hk _ => h2 k hk) (Or.inr (Or.inl h3))

/-- `l r + 1` points in a ring, with arcs from each point to the next `r` points. -/
def ring (l r : ℕ) : Digraph (ZMod (l * r + 1)) where
  Adj a b := ∃ i : ℕ, 1 ≤ i ∧ i ≤ r ∧ b = a + i

theorem ring_joined (l r : ℕ) (x y z : ZMod (l * r + 1)) (hxy : x ≠ y) (h1 : (ring l r).Adj x z)
    (h2 : (ring l r).Adj y z) : (ring l r).Adj x y ∨ (ring l r).Adj y x := by
  obtain ⟨i, hi1, hi2, hi⟩ := h1
  obtain ⟨j, hj1, hj2, hj⟩ := h2
  have e : x + (i : ZMod (l * r + 1)) = y + j := hi.symm.trans hj
  rcases lt_trichotomy i j with h | h | h
  · right
    refine ⟨j - i, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h.le, ← add_sub_assoc, ← e, add_sub_cancel_right]
  · exact absurd (add_right_cancel (h ▸ e)) hxy
  · left
    refine ⟨i - j, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h.le, ← add_sub_assoc, e, add_sub_cancel_right]

theorem ring_no_cycle (l r k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ l) : ¬ (ring l r).HasDirectedCycle k := by
  rintro ⟨c, -, hc⟩
  have : NeZero k := ⟨by omega⟩
  choose s hs1 hs2 hs3 using hc
  have hsum : ∑ i, c (i + 1) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) c
  have h0 : ((∑ i, s i : ℕ) : ZMod (l * r + 1)) = 0 := by
    have : ∑ i, c (i + 1) = ∑ i, c i + ∑ i, (s i : ZMod (l * r + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hs3 i
    rw [hsum] at this
    push_cast
    exact (left_eq_add.1 this)
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hlow : k ≤ ∑ i, s i := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (ZMod k)) s 1 fun i _ => hs1 i
    simpa [ZMod.card] using this
  have hupp : ∑ i, s i ≤ k * r := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (ZMod k)) s r fun i _ => hs2 i
    simpa [ZMod.card] using this
  have h3 := Nat.le_of_dvd (by omega) hdvd
  have h4 := Nat.mul_le_mul_right r h2
  omega

theorem ring_out (l r : ℕ) (hl : 1 ≤ l) (x : ZMod (l * r + 1)) : r ≤ (ring l r).outDegree x := by
  have hr : r ≤ l * r := Nat.le_mul_of_pos_left r hl
  have h : Set.InjOn (fun i : ℕ => x + ((i + 1 : ℕ) : ZMod (l * r + 1)))
      (Finset.range r : Set ℕ) := by
    intro a ha b hb hab
    have ha := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel hab)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hc := h.ncard_image
  rw [Set.ncard_coe_finset, Finset.card_range] at hc
  refine hc.symm.le.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i + 1, by omega, Finset.mem_range.1 (Finset.mem_coe.1 hi), rfl⟩

/-- The ring satisfies every hypothesis of `Claim`, and all its out-degrees are at least `(n - 1) / l`: the bound is attained. -/
theorem ring_sharp (l r : ℕ) (hl : 3 ≤ l) :
    (∀ m, 1 ≤ m → m ≤ l → ¬ (ring l r).HasDirectedCycle m) ∧ ¬ (ring l r).HasInduced inPendant ∧
      (∀ k, 4 ≤ k → k ≤ l + 1 → ¬ (ring l r).HasInduced (quasiCycle k)) ∧
      ¬ (ring l r).HasInduced inFan ∧
      ∀ x, Fintype.card (ZMod (l * r + 1)) ≤ l * (ring l r).outDegree x + 1 := by
  obtain ⟨h1, h2, h3⟩ := no_patterns_of_joined (ring l r) (ring_joined l r)
  refine ⟨ring_no_cycle l r, h1, fun k hk _ => h2 k hk, h3, fun x => ?_⟩
  rw [ZMod.card]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left l (ring_out l r (by omega) x))

end SCF
