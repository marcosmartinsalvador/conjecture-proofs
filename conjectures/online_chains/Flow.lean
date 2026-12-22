import conjectures.online_chains.Basic

/-! Rounding a fractional flow on `G` to an integral one, and the flow used in the row step. -/

namespace OnlineChains
open Finset
open scoped Classical

/-- A nonnegative matrix on `G` with integral row sums and columns bounded by integers can be
rounded to an integral one, no entry falling below its floor. -/
theorem hall_round {n : ℕ} {G : Rel n} {z : Mat n} (h0 : ∀ m t, 0 ≤ z m t)
    (hG : ∀ m t, ¬ G m t → z m t = 0) (r s : Fin n → ℕ) (hr : ∀ m, ∑ t, z m t = r m)
    (hs : ∀ t, ∑ m, z m t ≤ s t) :
    ∃ y : Fin n → Fin n → ℕ, (∀ m t, y m t ≠ 0 → G m t) ∧ (∀ m, ∑ t, y m t = r m) ∧
      (∀ t, ∑ m, y m t ≤ s t) ∧ ∀ m t, ⌊z m t⌋₊ ≤ y m t := by
  have hf : ∀ m t, 0 ≤ z m t - (⌊z m t⌋₊ : ℝ) := fun m t =>
    sub_nonneg.2 (Nat.floor_le (h0 m t))
  have hrf : ∀ m, ∑ t, ⌊z m t⌋₊ ≤ r m := by
    intro m
    have : (∑ t, (⌊z m t⌋₊ : ℝ)) ≤ r m := by
      rw [← hr m]
      exact Finset.sum_le_sum fun t _ => Nat.floor_le (h0 m t)
    exact_mod_cast this
  have hsf : ∀ t, ∑ m, ⌊z m t⌋₊ ≤ s t := by
    intro t
    have : (∑ m, (⌊z m t⌋₊ : ℝ)) ≤ s t :=
      (Finset.sum_le_sum fun m _ => Nat.floor_le (h0 m t)).trans (hs t)
    exact_mod_cast this
  obtain ⟨r', hr'⟩ : ∃ r' : Fin n → ℕ, ∀ m, ∑ t, ⌊z m t⌋₊ + r' m = r m :=
    ⟨fun m => r m - ∑ t, ⌊z m t⌋₊, fun m => Nat.add_sub_cancel' (hrf m)⟩
  obtain ⟨s', hs'⟩ : ∃ s' : Fin n → ℕ, ∀ t, ∑ m, ⌊z m t⌋₊ + s' t = s t :=
    ⟨fun t => s t - ∑ m, ⌊z m t⌋₊, fun t => Nat.add_sub_cancel' (hsf t)⟩
  have hrz : ∀ m, (r' m : ℝ) = ∑ t, (z m t - (⌊z m t⌋₊ : ℝ)) := by
    intro m
    have : (∑ t, (⌊z m t⌋₊ : ℝ)) + r' m = r m := by exact_mod_cast hr' m
    rw [Finset.sum_sub_distrib, hr m]
    linarith
  have hsz : ∀ t, ∑ m, (z m t - (⌊z m t⌋₊ : ℝ)) ≤ s' t := by
    intro t
    have : (∑ m, (⌊z m t⌋₊ : ℝ)) + s' t = s t := by exact_mod_cast hs' t
    have := hs t
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨g, hg, hgr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (a : Σ m, Fin (r' m)) (b : Σ t, Fin (s' t)) =>
      0 < z a.1 b.1 - (⌊z a.1 b.1⌋₊ : ℝ))).1 (by
    intro A
    set S : Finset (Fin n) := A.image Sigma.fst with hS
    set N : Finset (Fin n) := univ.filter fun t => ∃ m ∈ S, 0 < z m t - (⌊z m t⌋₊ : ℝ) with hN
    have h1 : #A ≤ ∑ m ∈ S, r' m := by
      have : A ⊆ S.sigma (fun m => (univ : Finset (Fin (r' m)))) := by
        intro a ha
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true]
        exact Finset.mem_image_of_mem _ ha
      simpa using Finset.card_le_card this
    have h2 : ∑ t ∈ N, s' t ≤ #{b : Σ t, Fin (s' t) | ∃ a ∈ A,
        0 < z a.1 b.1 - (⌊z a.1 b.1⌋₊ : ℝ)} := by
      have : N.sigma (fun t => (univ : Finset (Fin (s' t)))) ⊆
          ({b : Σ t, Fin (s' t) | ∃ a ∈ A, 0 < z a.1 b.1 - (⌊z a.1 b.1⌋₊ : ℝ)} : Finset _) := by
        intro b hb
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true, hN, Finset.mem_filter,
          true_and, hS, Finset.mem_image] at hb
        obtain ⟨m, ⟨a, ha, rfl⟩, h⟩ := hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, ha, h⟩
      simpa using Finset.card_le_card this
    have h3 : ((∑ m ∈ S, r' m : ℕ) : ℝ) ≤ ((∑ t ∈ N, s' t : ℕ) : ℝ) := by
      push_cast
      calc ∑ m ∈ S, (r' m : ℝ) = ∑ m ∈ S, ∑ t ∈ N, (z m t - (⌊z m t⌋₊ : ℝ)) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hrz m]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
            refine le_antisymm (not_lt.1 fun h => ht ?_) (hf m t)
            simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨m, hm, h⟩
        _ = ∑ t ∈ N, ∑ m ∈ S, (z m t - (⌊z m t⌋₊ : ℝ)) := Finset.sum_comm
        _ ≤ ∑ t ∈ N, (s' t : ℝ) := by
            refine Finset.sum_le_sum fun t _ => le_trans ?_ (hsz t)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun m _ _ => hf m t
    exact h1.trans ((by exact_mod_cast h3 : _ ≤ _).trans h2))
  refine ⟨fun m t => ⌊z m t⌋₊ + #{i : Fin (r' m) | (g ⟨m, i⟩).1 = t}, ?_, ?_, ?_, ?_⟩
  · intro m t h
    by_contra hmt
    have hz := hG m t hmt
    apply h
    simp only [hz, Nat.floor_zero, zero_add, Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.2 fun i _ hi => ?_
    have := hgr ⟨m, i⟩
    simp only [hi, hz] at this
    simp at this
  · intro m
    rw [Finset.sum_add_distrib, ← hr' m]
    congr 1
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (r' m))))
      (t := (univ : Finset (Fin n))) (f := fun i => (g ⟨m, i⟩).1) (fun i _ => by simp)
    rw [← this]; simp
  · intro t
    rw [Finset.sum_add_distrib, ← hs' t]
    refine Nat.add_le_add_left ?_ _
    rw [← Finset.card_sigma]
    have : #(({t} : Finset (Fin n)).sigma fun t => (univ : Finset (Fin (s' t)))) = s' t := by simp
    rw [← this]
    refine Finset.card_le_card_of_injOn g ?_ hg.injOn
    rintro ⟨m, i⟩ h
    simpa using h
  · intro m t
    exact Nat.le_add_right _ _

/-- Two columns are joined when they meet in a row of `G`. -/
def colGraph {n : ℕ} (G : Rel n) : SimpleGraph (Fin n) where
  Adj t t' := t ≠ t' ∧ ∃ m, G m t ∧ G m t'
  symm := ⟨fun _ _ ⟨h, m, a, b⟩ => ⟨h.symm, m, b, a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem walk_bound {n : ℕ} {G : Rel n} (f : Fin n → ℕ) (B : ℕ)
    (hB : ∀ m t t', G m t → G m t' → |(f t : ℝ) - f t'| ≤ B) {t t' : Fin n}
    (p : (colGraph G).Walk t t') : |(f t : ℝ) - f t'| ≤ p.length * B := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have h1 := h.2.elim fun m hm => hB m _ _ hm.1 hm.2
    have h2 := abs_sub_le (f _ : ℝ) (f _) (f _) |>.trans (add_le_add h1 ih)
    refine h2.trans (le_of_eq ?_)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    ring

theorem reach_bound {n : ℕ} {G : Rel n} (f : Fin n → ℕ) (B : ℕ)
    (hB : ∀ m t t', G m t → G m t' → |(f t : ℝ) - f t'| ≤ B) {t t' : Fin n}
    (h : (colGraph G).Reachable t t') : |(f t : ℝ) - f t'| ≤ n * B := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  refine (walk_bound f B hB p).trans ?_
  have h1 := hp.length_lt
  rw [Fintype.card_fin] at h1
  have h2 : (p.length : ℝ) ≤ n := by exact_mod_cast h1.le
  exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)

theorem row_flow {n : ℕ} {G : Rel n} {D : Mat n} (hD : DS G D) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ m, G m (σ m)) (f : Fin n → ℕ) (B : ℕ)
    (hB : ∀ m t t', G m t → G m t' → |(f t : ℝ) - f t'| ≤ B) :
    ∃ y : Fin n → Fin n → ℕ, (∀ m t, y m t ≠ 0 → G m t) ∧ (∀ m, ∑ t, y m t = f (σ m)) ∧
      (∀ t, ∑ m, y m t ≤ f t) ∧
      ∀ m t, (f t : ℝ) * D m t - 2 * n * B * D m t - 1 ≤ y m t := by
  -- a level `k`, constant on components, a little below `f`
  obtain ⟨k, hk0, hkf, hfk, hkc⟩ : ∃ k : Fin n → ℝ, (∀ t, 0 ≤ k t) ∧ (∀ t, k t ≤ f t) ∧
      (∀ t, (f t : ℝ) - 2 * n * B ≤ k t) ∧ ∀ m t t', G m t → G m t' → k t = k t' := by
    let c : Fin n → Fin n := fun t => ((colGraph G).connectedComponentMk t).out
    have hc : ∀ t, |(f (c t) : ℝ) - f t| ≤ n * B := fun t =>
      reach_bound f B hB (SimpleGraph.ConnectedComponent.exact (Quot.out_eq _))
    refine ⟨fun t => max 0 ((f (c t) : ℝ) - n * B), fun t => le_max_left _ _, fun t => ?_,
      fun t => ?_, fun m t t' h h' => ?_⟩
    · have := abs_le.1 (hc t)
      exact max_le (Nat.cast_nonneg _) (by linarith [this.2])
    · have := abs_le.1 (hc t)
      exact le_trans (by linarith [this.1]) (le_max_right _ _)
    · have : c t = c t' := by
        by_cases e : t = t'
        · rw [e]
        · have hadj : (colGraph G).Adj t t' := ⟨e, m, h, h'⟩
          have := SimpleGraph.ConnectedComponent.sound hadj.reachable
          simp only [c, this]
      simp only [this]
  obtain ⟨y, h1, h2, h3, h4⟩ := hall_round (G := G)
    (z := fun m t => k t * D m t + if t = σ m then f t - k t else 0) (fun m t => by
      have a := mul_nonneg (hk0 t) (hD.nonneg m t)
      have b := hkf t
      split_ifs <;> linarith) (fun m t h => by
      have : t ≠ σ m := by rintro rfl; exact h (hσ m)
      simp [hD.supp m t h, this]) (fun m => f (σ m)) f (fun m => by
      have : ∀ t, k t * D m t = k (σ m) * D m t := by
        intro t
        by_cases h : G m t
        · rw [hkc m t (σ m) h (hσ m)]
        · rw [hD.supp m t h]; simp
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hD.row m]
      simp) (fun t => by
      have : ∀ m, (if t = σ m then (f t : ℝ) - k t else 0) =
          if m = σ.symm t then (f t : ℝ) - k t else 0 := by
        intro m
        congr 1
        rw [Equiv.eq_symm_apply]
        exact propext eq_comm
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hD.col t]
      simp)
  refine ⟨y, h1, h2, h3, fun m t => ?_⟩
  have a1 : ((⌊k t * D m t + if t = σ m then (f t : ℝ) - k t else 0⌋₊ : ℕ) : ℝ) ≤ y m t := by
    exact_mod_cast h4 m t
  have a2 := (Nat.lt_floor_add_one (k t * D m t + if t = σ m then (f t : ℝ) - k t else 0)).le
  have a3 : (0 : ℝ) ≤ if t = σ m then (f t : ℝ) - k t else 0 := by
    have := hkf t
    split_ifs <;> linarith
  have a4 := mul_le_mul_of_nonneg_right (hfk t) (hD.nonneg m t)
  linarith [sub_mul (f t : ℝ) (2 * n * B) (D m t)]

end OnlineChains
