import conjectures.posa_square_cycle.Shape

/-!
Weaving: a cycle on `2M` points and `M` points joined to all (or enough) of it give a square cycle.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V}

theorem weave {M : ℕ} {v u : ℕ → V} (hM : 1 ≤ M) (hv : ∀ t, v (t + 2 * M) = v t)
    (hu : ∀ j, u (j + M) = u j) (iv : ∀ s t, s < t → t < s + 2 * M → v s ≠ v t)
    (iu : ∀ s t, s < t → t < s + M → u s ≠ u t) (iuv : ∀ s t, u s ≠ v t)
    (av : ∀ t, G.Adj (v t) (v (t + 1))) (a : ∀ j, ∀ i < 4, G.Adj (u j) (v (2 * j + i))) :
    ∃ g, CycF G (3 * M) g := by
  let g : ℕ → V := fun t => if t % 3 = 0 then v (2 * (t / 3)) else
    if t % 3 = 1 then v (2 * (t / 3) + 1) else u (t / 3)
  have g0 : ∀ j, g (3 * j) = v (2 * j) := fun j => by
    simp only [g]; rw [show 3 * j % 3 = 0 by omega, show 3 * j / 3 = j by omega]; simp
  have g1 : ∀ j, g (3 * j + 1) = v (2 * j + 1) := fun j => by
    simp only [g]; rw [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega]; simp
  have g2 : ∀ j, g (3 * j + 2) = u j := fun j => by
    simp only [g]; rw [show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega]; simp
  have cases3 : ∀ t : ℕ, ∃ j, t = 3 * j ∨ t = 3 * j + 1 ∨ t = 3 * j + 2 := fun t => ⟨t / 3, by omega⟩
  refine ⟨g, by omega, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨j, rfl | rfl | rfl⟩ := cases3 t
    · rw [show 3 * j + 3 * M = 3 * (j + M) by ring, g0, g0, mul_add, hv]
    · rw [show 3 * j + 1 + 3 * M = 3 * (j + M) + 1 by ring, g1, g1,
        show 2 * (j + M) + 1 = 2 * j + 1 + 2 * M by ring, hv]
    · rw [show 3 * j + 2 + 3 * M = 3 * (j + M) + 2 by ring, g2, g2, hu]
  · intro s t hst hts
    obtain ⟨i, rfl | rfl | rfl⟩ := cases3 s <;> obtain ⟨j, rfl | rfl | rfl⟩ := cases3 t
    · rw [g0, g0]; exact iv _ _ (by omega) (by omega)
    · rw [g0, g1]; exact iv _ _ (by omega) (by omega)
    · rw [g0, g2]; exact (iuv _ _).symm
    · rw [g1, g0]; exact iv _ _ (by omega) (by omega)
    · rw [g1, g1]; exact iv _ _ (by omega) (by omega)
    · rw [g1, g2]; exact (iuv _ _).symm
    · rw [g2, g0]; exact iuv _ _
    · rw [g2, g1]; exact iuv _ _
    · rw [g2, g2]; exact iu _ _ (by omega) (by omega)
  · intro t
    obtain ⟨j, rfl | rfl | rfl⟩ := cases3 t
    · rw [g0, g1]; exact av _
    · rw [show 3 * j + 1 + 1 = 3 * j + 2 by ring, g1, g2]; exact (a j 1 (by omega)).symm
    · rw [show 3 * j + 2 + 1 = 3 * (j + 1) by ring, g2, g0]; exact a j 2 (by omega)
  · intro t
    obtain ⟨j, rfl | rfl | rfl⟩ := cases3 t
    · rw [g0, g2]; exact (a j 0 (by omega)).symm
    · rw [show 3 * j + 1 + 2 = 3 * (j + 1) by ring, g1, g0]; exact av (2 * j + 1)
    · rw [show 3 * j + 2 + 2 = 3 * (j + 1) + 1 by ring, g2, g1]; exact a j 3 (by omega)

theorem mod_succ (t : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (t % N + 1 < N ∧ (t + 1) % N = t % N + 1) ∨ (t % N = N - 1 ∧ (t + 1) % N = 0) := by
  have h1 : t % N < N := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega)]
  rcases Nat.lt_or_ge (t % N + 1) N with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [show t % N + 1 = N by omega, Nat.mod_self]

/-- `v` on `0..2M-1`, all points of `U` joined to all of it but `v 0`, two of them to `v 0` too -/
theorem weave_fin {M : ℕ} (hM : 2 ≤ M) (v : ℕ → V)
    (iv : ∀ s t, s < t → t < 2 * M → v s ≠ v t) (av : ∀ t, t + 1 < 2 * M → G.Adj (v t) (v (t + 1)))
    (last : G.Adj (v (2 * M - 1)) (v 0)) (U : Finset V) (hU : #U = M)
    (a : ∀ u ∈ U, ∀ t, 1 ≤ t → t < 2 * M → G.Adj u (v t)) (h0 : v 0 ∉ U) {u₁ u₂ : V}
    (h1 : u₁ ∈ U) (h2 : u₂ ∈ U) (h12 : u₁ ≠ u₂) (a1 : G.Adj u₁ (v 0)) (a2 : G.Adj u₂ (v 0)) :
    ∃ g, CycF G (3 * M) g := by
  classical
  set R := ((U.erase u₁).erase u₂).toList with hR
  have hRl : R.length + 2 = M := by
    rw [hR, length_toList, card_erase_of_mem (mem_erase.2 ⟨h12.symm, h2⟩), card_erase_of_mem h1]
    omega
  set l := u₁ :: (R ++ [u₂]) with hl
  have hll : l.length = M := by simp [hl]; omega
  have hmem : ∀ x ∈ l, x ∈ U := by
    intro x hx
    simp only [hl, hR, List.mem_cons, List.mem_append, mem_toList, mem_erase, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact h1
    · exact hx.2.2
    · exact h2
  have hnd : l.Nodup := by
    rw [hl, List.nodup_cons]
    refine ⟨by simp [hR, h12], ?_⟩
    refine List.Nodup.append (nodup_toList _) (by simp) ?_
    intro x hx hx'
    simp only [List.mem_singleton] at hx'
    subst hx'
    simp [hR] at hx
  have hget : ∀ j, j < M → ∃ h : j < l.length, l.getD j u₁ = l[j] := fun j hj =>
    ⟨by omega, by simp [List.getD, show j < l.length by omega]⟩
  set u : ℕ → V := fun j => l.getD (j % M) u₁ with hu
  have uU : ∀ j, u j ∈ U := fun j => by
    obtain ⟨h, e⟩ := hget (j % M) (Nat.mod_lt _ (by omega))
    simp only [hu]; rw [e]; exact hmem _ (List.getElem_mem _)
  have u0 : ∀ j, j % M = 0 → u j = u₁ := fun j hj => by simp only [hu]; rw [hj]; simp [hl]
  have ul : ∀ j, j % M = M - 1 → u j = u₂ := fun j hj => by
    simp only [hu]
    rw [hj, show M - 1 = R.length + 1 by omega]; simp [hl]
  set v' : ℕ → V := fun t => v (t % (2 * M)) with hv'
  have hlt : ∀ t, t % (2 * M) < 2 * M := fun t => Nat.mod_lt _ (by omega)
  have adjU : ∀ x ∈ U, ∀ t, t % (2 * M) ≠ 0 → G.Adj x (v' t) := fun x hx t ht =>
    a x hx _ (by omega) (hlt t)
  refine weave (v := v') (u := u) (by omega) (fun t => ?_) (fun j => ?_) ?_ ?_ ?_ ?_ ?_
  · simp only [hv', Nat.add_mod_right]
  · simp only [hu, Nat.add_mod_right]
  · intro s t hst hts
    have hne := mod_ne (c := 2 * M) (s := t) (z := s) (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (iv _ _ h (hlt s)).symm
    · exact iv _ _ h (hlt t)
  · intro s t hst hts
    have hne := mod_ne (c := M) (s := t) (z := s) (by omega) (by omega) (by omega)
    obtain ⟨h3, e3⟩ := hget (s % M) (Nat.mod_lt _ (by omega))
    obtain ⟨h4, e4⟩ := hget (t % M) (Nat.mod_lt _ (by omega))
    simp only [hu]
    rw [e3, e4]
    intro h
    exact hne ((hnd.getElem_inj_iff).1 h).symm
  · intro s t h
    by_cases ht : t % (2 * M) = 0
    · apply h0
      have : v' t = v 0 := by simp only [hv', ht]
      rw [← this, ← h]; exact uU s
    · have := adjU _ (uU s) t ht
      rw [h] at this; exact G.loopless.irrefl _ this
  · intro t
    simp only [hv']
    rcases mod_succ t (N := 2 * M) (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h4]; exact av _ h3
    · rw [h3, h4]; exact last
  · intro j i hi
    by_cases ht : (2 * j + i) % (2 * M) = 0
    · have e : v' (2 * j + i) = v 0 := by simp only [hv', ht]
      rw [e]
      obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero ht
      have hd' : 2 * j + i = 2 * (M * d) := by rw [hd]; ring
      have : i = 0 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · rw [u0 j (by rw [show j = M * d by omega]; simp)]; exact a1
      · rw [ul j (by
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by
            rcases d with _ | d
            · simp at hd'
            · omega⟩
          rw [show j = M - 1 + M * d' by rw [mul_add] at hd'; omega, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega))]
        exact a2
    · exact adjU _ (uU j) _ ht

/-- a cycle on `2m+1` points and `m+1` points joined to all of it -/
structure Web (G : SimpleGraph V) (m : ℕ) (w : ℕ → V) (U : Finset V) : Prop where
  per : ∀ t, w (t + (2 * m + 1)) = w t
  inj : ∀ s t, s < t → t < s + (2 * m + 1) → w s ≠ w t
  adj : ∀ t, G.Adj (w t) (w (t + 1))
  card : #U = m + 1
  all : ∀ u ∈ U, ∀ t, G.Adj u (w t)

variable {m : ℕ} {w : ℕ → V} {U : Finset V}

/-- one more point, joined to two consecutive ones -/
theorem Web.fill (h : Web G m w U) (hm : 1 ≤ m) {y : V} (hw : ∀ t, w t ≠ y) (hy : y ∉ U) {j : ℕ}
    (h1 : G.Adj y (w j)) (h2 : G.Adj y (w (j + 1))) {u₁ u₂ : V} (m1 : u₁ ∈ U) (m2 : u₂ ∈ U)
    (h12 : u₁ ≠ u₂) (a1 : G.Adj u₁ y) (a2 : G.Adj u₂ y) : ∃ g, CycF G (3 * (m + 1)) g := by
  have e : ∀ t, 1 ≤ t → (if t = 0 then y else w (j + t)) = w (j + t) := fun t ht =>
    ite_eq_right (by omega)
  refine weave_fin (M := m + 1) (by omega) (fun t => if t = 0 then y else w (j + t)) ?_ ?_ ?_ U
    h.card ?_ (by simpa using hy) m1 m2 h12 (by simpa using a1) (by simpa using a2)
  · intro s t hst ht
    simp only [e t (by omega)]
    split_ifs with h3
    · exact (hw _).symm
    · exact h.inj _ _ (by omega) (by omega)
  · intro t ht
    simp only [e (t + 1) (by omega)]
    split_ifs with h3
    · subst h3; exact h2
    · exact h.adj _
  · simp only [e (2 * (m + 1) - 1) (by omega), ite_true]
    rw [show j + (2 * (m + 1) - 1) = j + (2 * m + 1) by omega, h.per]; exact h1.symm
  · intro u hu t ht _
    simp only [e t ht]; exact h.all u hu _

/-- two more points, joined to each other and to all of `U`, in place of one -/
theorem Web.fill2 (h : Web G m w U) (hm : 1 ≤ m) {y z : V} (hwy : ∀ t, w t ≠ y) (hwz : ∀ t, w t ≠ z)
    (hyU : ∀ u ∈ U, G.Adj u y) (hzU : ∀ u ∈ U, G.Adj u z) (hyz : G.Adj y z) {j : ℕ}
    (h1 : G.Adj y (w j)) (h2 : G.Adj z (w (j + 2))) : ∃ g, CycF G (3 * (m + 1)) g := by
  have hy : y ∉ U := fun hy => G.loopless.irrefl _ (hyU y hy)
  obtain ⟨u₁, m1, u₂, m2, h12⟩ := one_lt_card.1 (show 1 < #U by rw [h.card]; omega)
  have e : ∀ t, 2 ≤ t → (if t = 0 then y else if t = 1 then z else w (j + t)) = w (j + t) :=
    fun t ht => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine weave_fin (M := m + 1) (by omega)
    (fun t => if t = 0 then y else if t = 1 then z else w (j + t)) ?_ ?_ ?_ U
    h.card ?_ (by simpa using hy) m1 m2 h12 (by simpa using hyU _ m1) (by simpa using hyU _ m2)
  · intro s t hst ht
    by_cases t1 : t = 1
    · subst t1
      obtain rfl : s = 0 := by omega
      simpa using hyz.ne
    simp only [e t (by omega)]
    split_ifs with h3 h4
    · exact (hwy _).symm
    · exact (hwz _).symm
    · exact h.inj _ _ (by omega) (by omega)
  · intro t ht
    by_cases t0 : t = 0
    · subst t0; simpa using hyz
    simp only [e (t + 1) (by omega)]
    rw [ite_eq_right t0]
    split_ifs with h3
    · subst h3; exact h2
    · exact h.adj _
  · simp only [e (2 * (m + 1) - 1) (by omega), ite_true]
    rw [show j + (2 * (m + 1) - 1) = j + (2 * m + 1) by omega, h.per]; exact h1.symm
  · intro u hu t ht _
    by_cases t1 : t = 1
    · subst t1; simpa using hzU u hu
    · simp only [e t (by omega)]; exact h.all u hu _

end Posa
