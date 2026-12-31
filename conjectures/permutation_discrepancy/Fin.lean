import conjectures.permutation_discrepancy.Statement

/-! An injective rank gives an order of `Fin n`, and then all sums over `rank < θ` are prefix sums. -/

namespace PermDisc

lemma exists_perm {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ a a', π.symm a < π.symm a' ↔ f a < f a' := by
  classical
  let S : Finset ℕ := Finset.univ.image f
  have hS : S.card = n := by simp [S, Finset.card_image_of_injective _ hf]
  let o := S.orderIsoOfFin hS
  let e : Fin n ≃ S := Equiv.ofBijective (fun a => ⟨f a, by simp [S]⟩) (by
    constructor
    · intro a a' h; exact hf (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a, rfl⟩)
  refine ⟨o.toEquiv.trans e.symm, fun a a' => ?_⟩
  change o.symm (e a) < o.symm (e a') ↔ _
  rw [o.symm.lt_iff_lt]
  exact Iff.rfl

lemma prefixSum_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ℤ) (i : ℕ) :
    prefixSum π x i = ∑ a, if (π.symm a : ℕ) < i then x a else 0 := by
  unfold prefixSum
  rw [← Equiv.sum_comp π.symm]
  simp

/-- Every injective rank `f` has an order in which each sum over `f a < θ` is a prefix sum. -/
lemma exists_perm_sum {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ θ, ∃ i, ∀ x : Fin n → ℤ, ∑ a, (if f a < θ then x a else 0) = prefixSum π x i := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm f hf
  refine ⟨π, fun θ => ?_⟩
  by_cases h : ∃ a, θ ≤ f a
  · obtain ⟨a0, h0, h1⟩ := Finset.exists_min_image (Finset.univ.filter fun a => θ ≤ f a) f (by
      obtain ⟨a, ha⟩ := h; exact ⟨a, by simpa using ha⟩)
    have h2 : θ ≤ f a0 := by simpa using h0
    refine ⟨π.symm a0, fun x => ?_⟩
    rw [prefixSum_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 : f a < θ ↔ (π.symm a : ℕ) < π.symm a0 := by
      refine Iff.trans ⟨fun h => h.trans_le h2, fun h => ?_⟩ (hπ a a0).symm
      by_contra h4
      exact absurd (h1 a (by simpa using h4)) (not_le.mpr h)
    simp only [h3]
  · refine ⟨n, fun x => ?_⟩
    rw [prefixSum_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ite_eq_left (not_le.mp fun h1 => h ⟨a, h1⟩), ite_eq_left (π.symm a).2]

/-- The same for a set `P` that is a part of `Fin n`: the other elements come last. -/
lemma exists_perm_part {n : ℕ} {P : Type} [Fintype P] (ι : P ↪ Fin n) (f : P → ℕ) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ θ, ∃ i, ∀ x : Fin n → ℤ, ∑ p, (if f p < θ then x (ι p) else 0) = prefixSum π x i := by
  classical
  have hM : ∀ p, f p < ∑ p, f p + 1 := fun p =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
  let F : Fin n → ℕ := fun a => if h : ∃ p, ι p = a then f h.choose else ∑ p, f p + 1 + a
  have f1 : ∀ p, F (ι p) = f p := by
    intro p
    have h : ∃ p', ι p' = ι p := ⟨p, rfl⟩
    simp only [F, dif_pos h]
    rw [ι.injective h.choose_spec]
  have f2 : ∀ a, (¬ ∃ p, ι p = a) → F a = ∑ p, f p + 1 + a := fun a h => by simp only [F, dif_neg h]
  have f3 : Function.Injective F := by
    intro a a' h
    by_cases h1 : ∃ p, ι p = a <;> by_cases h2 : ∃ p, ι p = a'
    · obtain ⟨p, rfl⟩ := h1
      obtain ⟨p', rfl⟩ := h2
      rw [f1, f1] at h
      rw [hf h]
    · obtain ⟨p, rfl⟩ := h1
      rw [f1, f2 _ h2] at h
      have := hM p; omega
    · obtain ⟨p, rfl⟩ := h2
      rw [f1, f2 _ h1] at h
      have := hM p; omega
    · rw [f2 _ h1, f2 _ h2] at h
      exact Fin.ext (by omega)
  obtain ⟨π, hπ⟩ := exists_perm_sum F f3
  refine ⟨π, fun θ => ?_⟩
  obtain ⟨i, hi⟩ := hπ (min θ (∑ p, f p + 1))
  refine ⟨i, fun x => (Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_).trans (hi x)⟩
  · intro a ha
    refine ite_eq_right fun h => ?_
    rw [f2 a ha] at h
    omega
  · intro p
    have : f p < θ ↔ F (ι p) < min θ (∑ p, f p + 1) := by
      rw [f1]; have := hM p; omega
    simp only [this]

end PermDisc
