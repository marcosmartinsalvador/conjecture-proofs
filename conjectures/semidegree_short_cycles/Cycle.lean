import conjectures.semidegree_short_cycles.Statement
import conjectures.semidegree_short_cycles.Final

/-! From the reflexive relations back to digraphs, walks and cycles. -/

namespace KN

theorem walk_iff {V : Type} (G : Digraph V) (n : ℕ) (v w : V) :
    Walk G n v w ↔ ∃ c : ℕ → V, c 0 = v ∧ c n = w ∧ ∀ i < n, G.Adj (c i) (c (i + 1)) := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => v, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rintro ⟨c, h0, h1, -⟩
      exact h0.symm.trans h1
  | succ n ih =>
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨c, h0, h1, h2⟩ := (ih u).1 h
      refine ⟨fun i => if i = 0 then v else c (i - 1), by simp, by simp [h1], fun i hi => ?_⟩
      rcases i with _ | i
      · simpa [h0] using hu
      · simpa using h2 i (by omega)
    · rintro ⟨c, h0, h1, h2⟩
      refine ⟨c 1, h0 ▸ h2 0 (Nat.succ_pos n), (ih _).2 ⟨fun i => c (i + 1), rfl, h1, ?_⟩⟩
      exact fun i hi => h2 (i + 1) (by omega)

theorem walk_trans {V : Type} {G : Digraph V} {n m : ℕ} {u v w : V} (h1 : Walk G n u v)
    (h2 : Walk G m v w) : Walk G (n + m) u w := by
  induction n generalizing u with
  | zero =>
    have h1 : u = v := h1
    subst h1
    rwa [Nat.zero_add]
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := h1
    rw [Nat.succ_add]
    exact ⟨x, hx, ih h⟩

/-- A closed walk contains a directed cycle that is not longer. -/
theorem cycle_of_walk {V : Type} {G : Digraph V} {n : ℕ} (hn : 1 ≤ n) {v : V}
    (h : Walk G n v v) : ∃ k, 1 ≤ k ∧ k ≤ n ∧ HasCycle G k := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ ∃ v, Walk G m v v := ⟨n, hn, v, h⟩
  obtain ⟨hk1, x, hx⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (1 ≤ m ∧ ∃ v, Walk G m v v) := fun m hm =>
    Nat.find_min hex hm
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, v, h⟩
  generalize Nat.find hex = k at hk1 hx hmin hkn
  refine ⟨k, hk1, hkn, ?_⟩
  obtain ⟨c, h0, h1, h2⟩ := (walk_iff G k x x).1 hx
  have hne : ∀ a b, a < b → b < k → c a ≠ c b := by
    intro a b hab hbk heq
    refine hmin (b - a) (by omega) ⟨by omega, c a, (walk_iff G _ _ _).2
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

theorem neighbourhoods : Neighbourhoods := by
  classical
  intro V _ _ G j hj hcyc
  have := Fintype.ofFinite V
  have hloop : ∀ v, ¬ G.Adj v v := by
    intro v h
    obtain ⟨k, h1, h2, h3⟩ := cycle_of_walk (G := G) (n := 1) le_rfl (v := v) ⟨v, h, rfl⟩
    exact hcyc k h1 (by omega) h3
  let R : V → Finset V := fun v => Finset.univ.filter fun w => w = v ∨ G.Adj v w
  have memR : ∀ v w, w ∈ R v ↔ w = v ∨ G.Adj v w := fun v w => by simp [R]
  have hR : ∀ v, v ∈ R v := fun v => (memR v v).2 (Or.inl rfl)
  have hpw : ∀ s v w, w ∈ pw R s v ↔ ∃ t, t ≤ s ∧ Walk G t v w := by
    intro s
    induction s with
    | zero =>
      intro v w
      simp only [pw, Finset.mem_singleton, Nat.le_zero]
      constructor
      · rintro rfl
        exact ⟨0, rfl, rfl⟩
      · rintro ⟨t, rfl, h⟩
        exact Eq.symm h
    | succ s ih =>
      intro v w
      rw [add_comm s 1, mem_pw_add]
      constructor
      · rintro ⟨u, hu, hw⟩
        rw [pw_one, memR] at hu
        obtain ⟨t, ht, h⟩ := (ih u w).1 hw
        rcases hu with rfl | hu
        · exact ⟨t, by omega, h⟩
        · exact ⟨t + 1, by omega, u, hu, h⟩
      · rintro ⟨t, ht, h⟩
        rcases t with _ | t
        · have h : v = w := h
          subst h
          exact ⟨v, by rw [pw_one]; exact hR v, self_mem_pw hR s v⟩
        · obtain ⟨u, hu, h⟩ := h
          exact ⟨u, by rw [pw_one, memR]; exact Or.inr hu, (ih u w).2 ⟨t, by omega, h⟩⟩
  have hO : Oriented (pw R j) := by
    intro u v h1 h2
    obtain ⟨s, hs, h1⟩ := (hpw j u v).1 h1
    obtain ⟨t, ht, h2⟩ := (hpw j v u).1 h2
    by_contra hne
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hne h1
    obtain ⟨k, hk1, hk2, hk3⟩ := cycle_of_walk (by omega) (walk_trans h1 h2)
    exact hcyc k hk1 (by omega) hk3
  have h := not_fails hj _ _ V R rfl rfl hR hO
  simp only [Fails, not_forall, not_lt] at h
  obtain ⟨v, hv⟩ := h
  refine ⟨v, ?_⟩
  have h1 : Nat.card {w // G.Adj v w} + 1 = (R v).card := by
    have : R v = insert v (Finset.univ.filter fun w => G.Adj v w) := by
      ext w; simp [R]
    rw [this, Finset.card_insert_of_notMem (by simp [hloop]), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have h2 : Nat.card {w // w ≠ v ∧ ∃ s, s ≤ j + 1 ∧ Walk G s v w} + 1 = (pw R (j + 1) v).card := by
    have : pw R (j + 1) v =
        insert v (Finset.univ.filter fun w => w ≠ v ∧ ∃ s, s ≤ j + 1 ∧ Walk G s v w) := by
      ext w
      rw [hpw, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro h
        by_cases hw : w = v
        · exact Or.inl hw
        · exact Or.inr ⟨Finset.mem_univ _, hw, h⟩
      · rintro (rfl | ⟨-, -, h⟩)
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · exact h
    rw [this, Finset.card_insert_of_notMem (by simp), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [← h1, ← h2] at hv
  push_cast at hv
  have : (((j + 1) * Nat.card {w // G.Adj v w} : ℕ) : ℤ) ≤
      (Nat.card {w // w ≠ v ∧ ∃ s, s ≤ j + 1 ∧ Walk G s v w} : ℕ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- No cycle of length at most `2 j` and all degrees at least `r` give `(j + 2) r + 1 ≤ n`. -/
theorem order_bound {V : Type} [Finite V] [Nonempty V] (G : Digraph V) (j r : ℕ) (hj : 2 ≤ j)
    (hout : ∀ v, r ≤ Nat.card {w // G.Adj v w}) (hin : ∀ v, r ≤ Nat.card {u // G.Adj u v})
    (hcyc : ∀ k, 1 ≤ k → k ≤ 2 * j → ¬ HasCycle G k) : (j + 2) * r + 1 ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := neighbourhoods V G j (by omega) hcyc
  rw [Nat.card_eq_fintype_card (α := {w // w ≠ v ∧ _}), Fintype.card_subtype] at hv
  have h1 := hin v
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  have h2 := Nat.mul_le_mul_left (j + 1) (hout v)
  set A := Finset.univ.filter fun w => w ≠ v ∧ ∃ s, s ≤ j + 1 ∧ Walk G s v w
  set B := Finset.univ.filter fun u => G.Adj u v
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hA hB
    obtain ⟨-, hne, s, hs, hw⟩ := Finset.mem_filter.1 hA
    have hB := (Finset.mem_filter.1 hB).2
    obtain ⟨k, hk1, hk2, hk3⟩ := cycle_of_walk (G := G) (n := s + 1) (by omega) (v := v)
      (walk_trans hw ⟨v, hB, rfl⟩)
    exact hcyc k hk1 (by omega) hk3
  have hvAB : v ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact (Finset.mem_filter.1 h).2.1 rfl
    · obtain ⟨k, hk1, hk2, hk3⟩ := cycle_of_walk (G := G) (n := 1) le_rfl (v := v)
        ⟨v, (Finset.mem_filter.1 h).2, rfl⟩
      exact hcyc k hk1 (by omega) hk3
  have h3 := Finset.card_le_univ (insert v (A ∪ B))
  rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint hAB] at h3
  rw [Nat.card_eq_fintype_card]
  have h4 : (j + 2) * r = (j + 1) * r + r := by ring
  omega

theorem semidegreeQuarter : SemidegreeQuarter := by
  intro V _ _ G r hr hn hout hin
  by_contra h
  push Not at h
  have := order_bound G 2 r (by norm_num) hout hin fun k h1 h2 => h k h1 (by omega)
  omega

end KN
