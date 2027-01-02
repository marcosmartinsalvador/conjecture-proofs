import conjectures.boolean_dimension_planar.DrawB

/-!
From a drawing with straight edges to a plane map, third part: the map.
-/

namespace BDP

open Classical

variable {V : Type*} {adj : V → V → Prop} {X Y : V → ℝ}

theorem Dr.uniq (D : Dr adj X Y) {v c d : V} (hc : adj v c) (hd : adj v d)
    (h : X v < X c ↔ X v < X d) (hs : sl X Y v c = sl X Y v d) : c = d := by
  have nv : ∀ c, adj v c → X v ≠ X c := fun c hc e => by
    rw [D.inj _ _ e] at hc; exact D.irr _ hc
  have nc := nv c hc
  have nd := nv d hd
  have key : ∀ c d, adj v c → adj v d → (X v < X c ↔ X v < X d) → sl X Y v c = sl X Y v d →
      c ≠ d → |X c - X v| ≤ |X d - X v| → False := by
    intro c d hc hd h hs hne hle
    have hx : ∀ x, ln X Y v c x = ln X Y v d x := fun x => by unfold ln; rw [hs]
    have nc := nv c hc
    have nd := nv d hd
    have ncd : X c ≠ X d := fun e => hne (D.inj _ _ e)
    rcases lt_or_gt_of_ne nc with w | w
    · have w' := h.1 w
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hle
      have := (D.nc v c v d hc hd w w' (fun e => hne e.2) (X c) w.le le_rfl w.le (by linarith) (hx _)).2
      rcases this with e | e
      · exact nc e.symm
      · exact ncd e
    · have w' : X d < X v := lt_of_le_of_ne (not_lt.1 fun q => by have := h.2 q; linarith) nd.symm
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
      have hx' : ∀ c, X c < X v → ∀ x, ln X Y c v x = ln X Y v c x := by
        intro c w x
        have e := ln_r Y w.ne
        have e2 : ln X Y c v x = ln X Y c v (X v) + sl X Y c v * (x - X v) := by unfold ln; ring
        rw [e2, e, sl_symm]; rfl
      have := (D.nc c v d v (D.symm _ _ hc) (D.symm _ _ hd) w w' (fun e => hne e.1) (X c) le_rfl w.le
        (by linarith) w.le (by rw [hx' c w, hx' d w', hx])).2
      rcases this with e | e
      · exact ncd e
      · exact nc e.symm
  by_contra hne
  rcases le_total |X c - X v| |X d - X v| with q | q
  · exact key c d hc hd h hs hne q
  · exact key d c hd hc h.symm hs.symm (Ne.symm hne) q

variable [Fintype V]

/-- **A drawing with straight edges, no two vertices above one another, gives a plane map.** -/
theorem Dr.pmap (D : Dr adj X Y) : ∃ P : PMap V, P.adj = adj := by
  have hk : ∀ v : V, ∃ k : V → ℕ, ∀ d c, k d < k c ↔
      ((X v < X d ∧ ¬ X v < X c) ∨ ((X v < X d ↔ X v < X c) ∧ sl X Y v c < sl X Y v d)) := by
    intro v
    obtain ⟨k, hk⟩ := num_key (fun d => toLex ((if X v < X d then 0 else 1 : ℕ), - sl X Y v d))
    refine ⟨k, fun d c => (hk d c).trans ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
    by_cases a : X v < X d <;> by_cases b : X v < X c <;> simp [a, b]
  choose k hk using hk
  have hle : ∀ v d c, k v d ≤ k v c ↔
      ((X v < X d ∧ ¬ X v < X c) ∨ ((X v < X d ↔ X v < X c) ∧ sl X Y v c ≤ sl X Y v d)) := by
    intro v d c
    rw [← not_lt, hk v c d]
    by_cases a : X v < X d <;> by_cases b : X v < X c <;> simp [a, b]
  have keq : ∀ v c d, k v c = k v d → (X v < X c ↔ X v < X d) ∧ sl X Y v c = sl X Y v d := by
    intro v c d h
    have h1 := (hle v c d).1 h.le
    have h2 := (hle v d c).1 h.ge
    by_cases a : X v < X c <;> by_cases b : X v < X d <;> simp only [a, b, true_and, not_true,
      not_false_iff, false_and, and_false, false_or, or_false, iff_true, iff_false, true_iff, and_true] at h1 h2 ⊢
    · exact le_antisymm h2 h1
    · exact le_antisymm h2 h1
  let M := (Finset.univ.sup fun v => Finset.univ.sup fun c => k v c) + 2
  have hM : ∀ v c, k v c + 1 < M := by
    intro v c
    have h1 : k v c ≤ Finset.univ.sup fun c => k v c := Finset.le_sup (f := fun c => k v c) (Finset.mem_univ c)
    have h2 := Finset.le_sup (f := fun v => Finset.univ.sup fun c => k v c) (Finset.mem_univ v)
    have h3 : k v c ≤ Finset.univ.sup fun v => Finset.univ.sup fun c => k v c := h1.trans h2
    show k v c + 1 < (Finset.univ.sup fun v => Finset.univ.sup fun c => k v c) + 2
    omega
  refine ⟨{ adj := adj, symm := D.symm, M := M, pos := fun v c => k v c + 1, pos_lt := ?_,
            pos_inj := ?_, planar := ?_ }, rfl⟩
  · intro v c _; exact ⟨Nat.succ_pos _, hM v c⟩
  · intro v c d hc hd h
    have h1 := keq v c d (by omega)
    exact D.uniq hc hd h1.1 h1.2
  · intro F h1 h2 h3
    refine ⟨fun v => BB X Y F v + ∑ d, ind (X v < X d) * F v d, fun v c hvc => ?_⟩
    have nv : ∀ v c, adj v c → X v ≠ X c := fun v c hc e => by
      rw [D.inj _ _ e] at hc; exact D.irr _ hc
    have conv : ∀ (p : Prop) [Decidable p] (z : ZMod 2), (if p then z else 0) = ind p * z := by
      intro p _ z; unfold ind; by_cases p <;> simp_all
    have t1 : ∀ v c, X v < X c → ∑ d, ind (X v < X d) * F v d +
        ∑ d, (if k v d + 1 < k v c + 1 then F v d else 0) =
        ∑ d, ind (X v < X d ∧ sl X Y v d ≤ sl X Y v c) * F v d := by
      intro v c h
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro d _
      rw [conv, ← add_mul]; congr 1
      have e : k v d + 1 < k v c + 1 ↔ X v < X d ∧ sl X Y v c < sl X Y v d := by
        rw [Nat.add_lt_add_iff_right, hk]; tauto
      rw [ind_congr e]
      by_cases a : X v < X d <;> by_cases b : sl X Y v d ≤ sl X Y v c
      · rw [ind_one a, ind_zero (fun q => absurd q.2 (not_lt.2 b)), ind_one ⟨a, b⟩, add_zero]
      · rw [ind_one a, ind_one ⟨a, not_le.1 b⟩, ind_zero (fun q => b q.2)]; decide
      · rw [ind_zero a, ind_zero (fun q => a q.1), ind_zero (fun q => a q.1), add_zero]
      · rw [ind_zero a, ind_zero (fun q => a q.1), ind_zero (fun q => a q.1), add_zero]
    have t2 : ∀ v c, X c < X v → ∑ d, ind (X v < X d) * F v d +
        ∑ d, (if k v d + 1 ≤ k v c + 1 then F v d else 0) =
        ∑ d, ind (X d < X v ∧ sl X Y v c ≤ sl X Y v d) * F v d := by
      intro v c h
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro d _
      by_cases hd : adj v d
      swap
      · rw [h2 v d hd]; simp
      have nd := nv v d hd
      rw [conv, ← add_mul]; congr 1
      have hc : ¬ X v < X c := not_lt.2 h.le
      have e : k v d + 1 ≤ k v c + 1 ↔ X v < X d ∨ (X d < X v ∧ sl X Y v c ≤ sl X Y v d) := by
        rw [Nat.add_le_add_iff_right, hle]
        rcases lt_or_gt_of_ne nd with w | w
        · simp [hc, w]
        · simp [hc, w, w.not_gt]
      rw [ind_congr e]
      rcases lt_or_gt_of_ne nd with w | w
      · rw [ind_one w, ind_one (Or.inl w), ind_zero (fun q => lt_asymm w q.1)]; decide
      · rw [ind_zero w.not_gt, zero_add]; apply ind_congr
        exact ⟨fun q => q.resolve_left w.not_gt, Or.inr⟩
    have t3 : ∀ v c, adj v c → ∑ d, (if k v d + 1 < k v c + 1 then F v d else 0) + F v c =
        ∑ d, (if k v d + 1 ≤ k v c + 1 then F v d else 0) := by
      intro v c hvc
      have e0 : F v c = ∑ d, if d = c then F v d else 0 := by simp
      rw [e0, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro d _
      by_cases hd : adj v d
      swap
      · rw [h2 v d hd]; simp
      by_cases e : d = c
      · subst e; simp
      · have : k v d ≠ k v c := by
          intro q
          have h1 := keq v d c q
          exact e (D.uniq hd hvc h1.1 h1.2)
        rw [ite_eq_right e, add_zero]
        by_cases q : k v d < k v c
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    show BB X Y F v + ∑ d, ind (X v < X d) * F v d + ∑ d, (if k v d + 1 < k v c + 1 then F v d else 0) =
      BB X Y F c + ∑ d, ind (X c < X d) * F c d + ∑ d, (if k c d + 1 ≤ k c v + 1 then F c d else 0)
    rcases lt_or_gt_of_ne (nv v c hvc) with h | h
    · rw [add_assoc, add_assoc, t1 v c h, t2 c v h]
      exact D.sweep hvc h h1 h2 h3
    · have s := D.sweep (D.symm _ _ hvc) h h1 h2 h3
      rw [← t1 c v h, ← t2 v c h, ← t3 v c hvc] at s
      rw [← t3 c v (D.symm _ _ hvc), h1 c v]
      have : ∀ a b c d e f g : ZMod 2, a + (b + c) = d + (e + (f + g)) → d + e + f = a + b + (c + g) := by
        decide
      exact this _ _ _ _ _ _ _ s

end BDP
