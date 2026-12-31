import conjectures.permutation_discrepancy.Tree
import conjectures.permutation_discrepancy.Fin

/-! The `3 ^ (m + 1)` orders: first by the class of a linear form, then by one of the three cyclic orders of the strings. -/

namespace PermDisc

/-- Any fixed order of `V m`, for the ties. -/
noncomputable def tau (m : ℕ) (z : V m) : ℕ := (Fintype.equivFin (V m) z : ℕ)

lemma tau_lt {m : ℕ} (z : V m) : tau m z < Fintype.card (V m) := (Fintype.equivFin (V m) z).2

lemma tau_inj (m : ℕ) : Function.Injective (tau m) := fun _ _ h => (Fintype.equivFin (V m)).injective (Fin.ext h)

variable {m h : ℕ}

/-- The rank of `(z, q)` in the order with the linear form `a` and the cyclic order `i`. -/
noncomputable def rank (T : Tern m h) (a : V m) (i : ZMod 3) (p : V m × T.Q) : ℕ :=
  ((dot a p.1).val * T.M + T.g i p.2) * Fintype.card (V m) + tau m p.1

lemma mul_add_inj {κ κ' g g' M : ℕ} (hg : g < M) (hg' : g' < M) (h : κ * M + g = κ' * M + g') : κ = κ' ∧ g = g' := by
  have := (sg_eq_zero (p := κ * M + g)).mpr h
  rw [sg_lex hg hg'] at this
  split_ifs at this with h1
  · exact ⟨h1, sg_eq_zero.mp this⟩
  · exact absurd (sg_eq_zero.mp this) h1

lemma rank_inj (T : Tern m h) (a : V m) (i : ZMod 3) : Function.Injective (rank T a i) := by
  rintro ⟨z, q⟩ ⟨z', q'⟩ hp
  obtain ⟨h1, h2⟩ := mul_add_inj (tau_lt z) (tau_lt z') hp
  obtain ⟨-, h3⟩ := mul_add_inj (T.lt i q) (T.lt i q') h1
  exact Prod.ext (tau_inj m h2) (T.inj i h3)

lemma rank_lt (T : Tern m h) (a : V m) (i : ZMod 3) (p : V m × T.Q) (e : ZMod 3) {ρ : ℕ} (hρ : ρ ≤ T.M) :
    rank T a i p < (e.val * T.M + ρ) * Fintype.card (V m) ↔
      (dot a p.1).val < e.val ∨ (dot a p.1 = e ∧ T.g i p.2 < ρ) := by
  have h1 := tau_lt p.1
  have h2 := T.lt i p.2
  have h3 : rank T a i p < (e.val * T.M + ρ) * Fintype.card (V m) ↔ (dot a p.1).val * T.M + T.g i p.2 < e.val * T.M + ρ := by
    unfold rank
    constructor
    · intro h; by_contra h4
      have := Nat.mul_le_mul_right (Fintype.card (V m)) (not_lt.mp h4)
      omega
    · intro h
      have := Nat.mul_le_mul_right (Fintype.card (V m)) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  rw [h3]
  have h4 : dot a p.1 = e ↔ (dot a p.1).val = e.val := ⟨fun h => by rw [h], fun h => ZMod.val_injective 3 h⟩
  rw [h4]
  rcases lt_trichotomy (dot a p.1).val e.val with h5 | h5 | h5
  · have := Nat.mul_le_mul_right T.M (Nat.succ_le_of_lt h5)
    rw [Nat.succ_mul] at this
    constructor
    · intro _; exact Or.inl h5
    · intro _; omega
  · rw [h5]
    constructor
    · intro h; exact Or.inr ⟨rfl, by omega⟩
    · rintro (h | ⟨-, h⟩)
      · omega
      · omega
  · have := Nat.mul_le_mul_right T.M (Nat.succ_le_of_lt h5)
    rw [Nat.succ_mul] at this
    constructor
    · intro h; omega
    · rintro (h | ⟨h, -⟩) <;> omega

lemma core (T : Tern m h) (x : V m → T.Q → ℤ) (hx : ∀ z q, Odd (x z q)) {D : ℝ} (hD : 0 ≤ D)
    (h1 : letI := T.fin; ∀ a i θ, |((∑ p : V m × T.Q, if rank T a i p < θ then x p.1 p.2 else 0 : ℤ) : ℝ)| ≤ D) :
    (h : ℝ) * 3 ^ m ≤ 549 * D ^ 2 := by
  letI := T.fin
  letI := T.dec
  -- the part of a class below a rank
  set A : V m × ZMod 3 → ZMod 3 → ℕ → ℤ := fun j i ρ => ∑ q, if T.g i q < ρ then cls (fun z => x z q) j else 0 with hA
  have hA1 : ∀ j i ρ, ρ ≤ T.M → |(A j i ρ : ℝ)| ≤ 2 * D := by
    rintro ⟨a, e⟩ i ρ hρ
    have h2 : A (a, e) i ρ =
        (∑ p : V m × T.Q, if rank T a i p < (e.val * T.M + ρ) * Fintype.card (V m) then x p.1 p.2 else 0) -
        ∑ p : V m × T.Q, if rank T a i p < (e.val * T.M + 0) * Fintype.card (V m) then x p.1 p.2 else 0 := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h3 : (if T.g i q < ρ then cls (fun z => x z q) (a, e) else 0) =
          ∑ z, if dot a z = e ∧ T.g i q < ρ then x z q else 0 := by
        unfold cls
        by_cases hq : T.g i q < ρ <;> simp [hq]
      rw [h3]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [rank_lt T a i (z, q) e hρ, rank_lt T a i (z, q) e (Nat.zero_le _), Nat.not_lt_zero, and_false, or_false]
      by_cases h4 : dot a z = e
      · simp [h4]
      · simp [h4]
    have h3 := h1 a i ((e.val * T.M + ρ) * Fintype.card (V m))
    have h4 := h1 a i ((e.val * T.M + 0) * Fintype.card (V m))
    rw [h2]
    push_cast at h3 h4 ⊢
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 * D := by linarith
  have hF : ∀ j q, |((∑ q', T.K q q' * cls (fun z => x z q') j : ℤ) : ℝ)| ≤ 18 * D := by
    intro j q
    have h3 : ∑ q', T.K q q' * cls (fun z => x z q') j = ∑ i, (A j i (T.g i q) + A j i (T.g i q + 1) - A j i T.M) := by
      simp only [← T.ker, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hA]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have h4 := T.lt i q'
      unfold sg
      rcases lt_trichotomy (T.g i q') (T.g i q) with h5 | h5 | h5
      · rw [ite_eq_left h5, ite_eq_right h5.not_gt, ite_eq_left h5, ite_eq_left (by omega), ite_eq_left h4]; ring
      · rw [h5] at h4 ⊢; simp [h4]
      · rw [ite_eq_right h5.not_gt, ite_eq_left h5, ite_eq_right h5.not_gt, ite_eq_right (by omega), ite_eq_left h4]; ring
    rw [h3]
    push_cast
    calc _ ≤ ∑ i : ZMod 3, 6 * D := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have a1 := abs_le.mp (hA1 j i (T.g i q) (T.lt i q).le)
          have a2 := abs_le.mp (hA1 j i (T.g i q + 1) (T.lt i q))
          have a3 := abs_le.mp (hA1 j i T.M le_rfl)
          rw [abs_le]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
      _ = 18 * D := by simp [ZMod.card]; ring
  have hG : ∀ j, |((cls (fun z => ∑ q, x z q) j : ℤ) : ℝ)| ≤ 2 * D := by
    intro j
    have h2 : cls (fun z => ∑ q, x z q) j = A j 0 T.M := by
      rw [cls_sum (fun q z => x z q)]
      simp only [hA]
      exact Finset.sum_congr rfl fun q _ => (ite_eq_left (T.lt 0 q)).symm
    rw [h2]
    exact hA1 j 0 T.M le_rfl
  have e := T.energy x hx
  have e' : ((3 : ℝ) ^ h * (16 * h * (3 ^ m * 3 ^ m) - 3 * ∑ j, ((cls (fun z => ∑ q, x z q) j : ℤ) : ℝ) ^ 2)) ≤
      9 * ∑ j, ∑ q, ((∑ q', T.K q q' * cls (fun z => x z q') j : ℤ) : ℝ) ^ 2 := by exact_mod_cast e
  have c1 : (Fintype.card (V m × ZMod 3) : ℝ) = 3 * 3 ^ m := by simp [ZMod.card]; ring
  have c2 : (Fintype.card T.Q : ℝ) = 3 ^ h := by rw [T.card]; push_cast; rfl
  have h4 : ∑ j, ∑ q, ((∑ q', T.K q q' * cls (fun z => x z q') j : ℤ) : ℝ) ^ 2 ≤ 3 * 3 ^ m * (3 ^ h * (18 * D) ^ 2) := by
    calc _ ≤ ∑ j : V m × ZMod 3, ∑ q : T.Q, (18 * D) ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => sq_le_sq' (abs_le.mp (hF j q)).1 (abs_le.mp (hF j q)).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c1, c2]
  have h5 : ∑ j, ((cls (fun z => ∑ q, x z q) j : ℤ) : ℝ) ^ 2 ≤ 3 * 3 ^ m * (2 * D) ^ 2 := by
    calc _ ≤ ∑ j : V m × ZMod 3, (2 * D) ^ 2 :=
          Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.mp (hG j)).1 (abs_le.mp (hG j)).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c1]
  have hb : (0 : ℝ) < 3 ^ m := by positivity
  have hn : (0 : ℝ) < 3 ^ h := by positivity
  generalize ∑ j, ((cls (fun z => ∑ q, x z q) j : ℤ) : ℝ) ^ 2 = S at *
  generalize ∑ j, ∑ q, ((∑ q', T.K q q' * cls (fun z => x z q') j : ℤ) : ℝ) ^ 2 = B at *
  generalize (3 : ℝ) ^ h = n at *
  generalize (3 : ℝ) ^ m = b at *
  generalize (h : ℝ) = t at *
  have h6 : 16 * t * (b * b) - 3 * S ≤ 8748 * b * D ^ 2 := by
    have : n * (16 * t * (b * b) - 3 * S) ≤ n * (8748 * b * D ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have h7 : b * (16 * (t * b)) ≤ b * (8784 * D ^ 2) := by nlinarith
  have h8 := le_of_mul_le_mul_left h7 hb
  linarith

end PermDisc
