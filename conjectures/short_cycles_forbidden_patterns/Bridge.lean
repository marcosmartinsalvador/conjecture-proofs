import conjectures.short_cycles_forbidden_patterns.Statement
import conjectures.short_cycles_forbidden_patterns.Count

/-! From digraphs, cycles and induced patterns to the hypotheses used in the proof. -/

namespace SCF

variable {V : Type}

theorem walk_iff (A : V → V → Prop) (n : ℕ) (v w : V) :
    W A n v w ↔ ∃ c : ℕ → V, c 0 = v ∧ c n = w ∧ ∀ i < n, A (c i) (c (i + 1)) := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => v, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rintro ⟨c, h0, h1, -⟩
      exact h0.symm.trans h1
  | succ n ih =>
    constructor
    · rintro ⟨u, h, hu⟩
      obtain ⟨c, h0, h1, h2⟩ := (ih u).1 h
      refine ⟨fun i => if i ≤ n then c i else w, by simp [h0], by simp, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i n with h' | h'
      · simpa [h'.le, Nat.succ_le_of_lt h'] using h2 i h'
      · obtain rfl : i = n := by omega
        simpa [h1] using hu
    · rintro ⟨c, h0, h1, h2⟩
      exact ⟨c n, (ih _).2 ⟨c, h0, rfl, fun i hi => h2 i (by omega)⟩, h1 ▸ h2 n (by omega)⟩

/-- A closed walk contains a directed cycle that is not longer. -/
theorem cycle_of_walk (D : Digraph V) {n : ℕ} (hn : 1 ≤ n) {v : V} (h : W D.Adj n v v) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ D.HasDirectedCycle k := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ ∃ v, W D.Adj m v v := ⟨n, hn, v, h⟩
  obtain ⟨hk1, x, hx⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (1 ≤ m ∧ ∃ v, W D.Adj m v v) := fun m hm =>
    Nat.find_min hex hm
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, v, h⟩
  generalize Nat.find hex = k at hk1 hx hmin hkn
  refine ⟨k, hk1, hkn, ?_⟩
  obtain ⟨c, h0, h1, h2⟩ := (walk_iff D.Adj k x x).1 hx
  have hne : ∀ a b, a < b → b < k → c a ≠ c b := by
    intro a b hab hbk heq
    refine hmin (b - a) (by omega) ⟨by omega, c a, (walk_iff D.Adj _ _ _).2
      ⟨fun i => c (a + i), rfl, ?_, fun i hi => h2 (a + i) (by omega)⟩⟩
    have : a + (b - a) = b := by omega
    simp only [this]
    exact heq.symm
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun i => c i.val, fun a b hab => ?_, fun i => ?_⟩
  · have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact absurd hab (hne _ _ h hb)
    · exact ZMod.val_injective k h
    · exact absurd hab.symm (hne _ _ h ha)
  · have hi := ZMod.val_lt i
    have hval : (i + 1).val = (i.val + 1) % k := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    dsimp only
    rw [hval]
    by_cases h : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h]
      exact h2 _ hi
    · have h' : i.val + 1 = k := by omega
      have h3 := h2 _ hi
      rw [h'] at h3 ⊢
      rwa [Nat.mod_self, h0, ← h1]

/-- Four points with the arcs of a pattern, and no other arcs. -/
theorem induced_of (D : Digraph V) (arcs : List (ℕ × ℕ)) (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ i j : Fin 4, D.Adj (![a, b, c, d] i) (![a, b, c, d] j) ↔ (i.val, j.val) ∈ arcs) :
    D.HasInduced (pattern 4 arcs) := by
  refine ⟨![a, b, c, d], fun i j hij => ?_, h⟩
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›

theorem good_of (D : Digraph V) {l : ℕ} (hl : 3 ≤ l)
    (hc : ∀ m, 1 ≤ m → m ≤ l → ¬ D.HasDirectedCycle m) (hi : ¬ D.HasInduced inPendant)
    (hq : ∀ k, 4 ≤ k → k ≤ l + 1 → ¬ D.HasInduced (quasiCycle k)) : Good l D.Adj := by
  have hcyc : ∀ m, 1 ≤ m → m ≤ l → ∀ x, ¬ W D.Adj m x x := by
    intro m h1 h2 x h
    obtain ⟨k, hk1, hk2, hk⟩ := cycle_of_walk D h1 h
    exact hc k hk1 (hk2.trans h2) hk
  have h1 : ∀ x, ¬ D.Adj x x := fun x h => hcyc 1 le_rfl (by omega) x ⟨x, rfl, h⟩
  have h2 : ∀ x z, D.Adj x z → ¬ D.Adj z x := fun x z h h' =>
    hcyc 2 (by omega) (by omega) x ⟨z, ⟨x, rfl, h⟩, h'⟩
  refine ⟨hcyc, ?_, ?_⟩
  · intro a b c p hab hbc hac hpb hpa hpc
    by_contra hJ
    have e1 : ¬ D.Adj p a := fun h => hJ (Or.inl (Or.inl h))
    have e2 : ¬ D.Adj a p := fun h => hJ (Or.inl (Or.inr h))
    have e3 : ¬ D.Adj p c := fun h => hJ (Or.inr (Or.inl h))
    have e4 : ¬ D.Adj c p := fun h => hJ (Or.inr (Or.inr h))
    have f1 := h2 _ _ hab
    have f2 := h2 _ _ hbc
    have f3 := h2 _ _ hac
    have f4 := h2 _ _ hpb
    refine hi (induced_of D _ a b c p (fun e => h1 _ (e ▸ hab)) (fun e => h1 _ (e ▸ hac)) hpa.symm
      (fun e => h1 _ (e ▸ hbc)) (fun e => h1 _ (e ▸ hpb)) hpc.symm ?_)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [*]
  · intro M hM1 hM2 c hc1 hc2 hc3
    refine hq (M + 1) (by omega) (by omega) ⟨fun i => c i.val, ?_, ?_⟩
    · have hne : ∀ a b, a < b → b ≤ M → c a ≠ c b := by
        intro a b hab hb e
        refine hcyc (b - a) (by omega) (by omega) (c a) ((walk_iff D.Adj _ _ _).2
          ⟨fun i => c (a + i), rfl, ?_, fun i hi => hc1 (a + i) (by omega)⟩)
        have : a + (b - a) = b := by omega
        simp only [this]
        exact e.symm
      intro i j hij
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact absurd hij (hne _ _ h (by omega))
      · exact Fin.ext h
      · exact absurd hij.symm (hne _ _ h (by omega))
    · intro i j
      constructor
      · intro h
        rcases hc3 i.val (by omega) j.val (by omega) h with h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, by omega⟩
      · rintro (h | ⟨h, h'⟩)
        · have := hc1 i.val (by omega)
          rwa [← h] at this
        · have e : j.val = M := by omega
          simpa only [h, e] using hc2

theorem extra_of (D : Digraph V) (h1 : ∀ x, ¬ D.Adj x x) (h2 : ∀ x z, D.Adj x z → ¬ D.Adj z x)
    (h : ¬ D.HasInduced outPendant ∨ ¬ D.HasInduced inFan ∨ ¬ D.HasInduced squaredPath) :
    Extra D.Adj := by
  rcases h with h | h | h
  · refine Or.inl fun a b c p hab hbc hac hbp hpa hpc => ?_
    by_contra hJ
    have e1 : ¬ D.Adj p a := fun h => hJ (Or.inl (Or.inl h))
    have e2 : ¬ D.Adj a p := fun h => hJ (Or.inl (Or.inr h))
    have e3 : ¬ D.Adj p c := fun h => hJ (Or.inr (Or.inl h))
    have e4 : ¬ D.Adj c p := fun h => hJ (Or.inr (Or.inr h))
    have f1 := h2 _ _ hab
    have f2 := h2 _ _ hbc
    have f3 := h2 _ _ hac
    have f4 := h2 _ _ hbp
    refine h (induced_of D _ a b c p (fun e => h1 _ (e ▸ hab)) (fun e => h1 _ (e ▸ hac)) hpa.symm
      (fun e => h1 _ (e ▸ hbc)) (fun e => h1 _ (e ▸ hbp)) hpc.symm ?_)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [*]
  · refine Or.inr (Or.inl fun a b c d hab hbc hcd had hbd => ?_)
    by_contra hJ
    have e1 : ¬ D.Adj a c := fun h => hJ (Or.inl h)
    have e2 : ¬ D.Adj c a := fun h => hJ (Or.inr h)
    have f1 := h2 _ _ hab
    have f2 := h2 _ _ hbc
    have f3 := h2 _ _ hcd
    have f4 := h2 _ _ had
    have f5 := h2 _ _ hbd
    refine h (induced_of D _ a b c d (fun e => h1 _ (e ▸ hab)) (fun e => f2 (e ▸ hab))
      (fun e => h1 _ (e ▸ had)) (fun e => h1 _ (e ▸ hbc)) (fun e => h1 _ (e ▸ hbd))
      (fun e => h1 _ (e ▸ hcd)) ?_)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [*]
  · refine Or.inr (Or.inr fun a b c d hab hbc hcd hac hbd => ?_)
    by_contra hJ
    have e1 : ¬ D.Adj a d := fun h => hJ (Or.inl h)
    have e2 : ¬ D.Adj d a := fun h => hJ (Or.inr h)
    have f1 := h2 _ _ hab
    have f2 := h2 _ _ hbc
    have f3 := h2 _ _ hcd
    have f4 := h2 _ _ hac
    have f5 := h2 _ _ hbd
    refine h (induced_of D _ a b c d (fun e => h1 _ (e ▸ hab)) (fun e => h1 _ (e ▸ hac))
      (fun e => f5 (e ▸ hab)) (fun e => h1 _ (e ▸ hbc)) (fun e => h1 _ (e ▸ hbd))
      (fun e => h1 _ (e ▸ hcd)) ?_)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [*]

theorem claim : Claim := by
  classical
  intro V _ _ D l hl hc hi hq h
  have hG := good_of D hl hc hi hq
  obtain ⟨x, hx⟩ := main l hl _ V D.Adj rfl hG
    (extra_of D (hG.irr hl) (fun _ _ h => hG.two hl h) h)
  refine ⟨x, ?_⟩
  rwa [Digraph.outDegree, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

end SCF
