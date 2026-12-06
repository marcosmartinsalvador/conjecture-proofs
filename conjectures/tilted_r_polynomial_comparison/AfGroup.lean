import conjectures.tilted_r_polynomial_comparison.Statement

/-!
# Affine permutations form a group (Theorem B job)

Björner-Brenti, *Combinatorics of Coxeter Groups*, §8.3. Window positions are `0, …, n-1`.
-/

namespace TiltedCore

open Finset

/-! ## Definitions used by other files (may later move into `Statement.lean`) -/

/-- the underlying function of `affRefl n a b` when `a ≢ b (mod n)` -/
def affReflFun (n : ℕ) (a b p : ℤ) : ℤ :=
  if p % (n : ℤ) = a % (n : ℤ) then p - a + b
  else if p % (n : ℤ) = b % (n : ℤ) then p - b + a else p

theorem affReflFun_invol (n : ℕ) (a b : ℤ) (hab : ¬ a % (n : ℤ) = b % (n : ℤ)) (p : ℤ) :
    affReflFun n a b (affReflFun n a b p) = p := by
  unfold affReflFun
  by_cases h1 : p % (n : ℤ) = a % (n : ℤ)
  · have h2 : (p - a + b) % (n : ℤ) = b % (n : ℤ) := by
      have := Int.ModEq.add_right b (Int.ModEq.sub_right a h1)
      rwa [sub_self, zero_add] at this
    have h3 : ¬ (p - a + b) % (n : ℤ) = a % (n : ℤ) := by rw [h2]; exact fun h => hab h.symm
    rw [ite_eq_left h1, ite_eq_right h3, ite_eq_left h2]
    ring
  · by_cases h2 : p % (n : ℤ) = b % (n : ℤ)
    · have h3 : (p - b + a) % (n : ℤ) = a % (n : ℤ) := by
        have := Int.ModEq.add_right a (Int.ModEq.sub_right b h2)
        rwa [sub_self, zero_add] at this
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- the affine transposition `t_{a,b}`: swaps `a + kn` and `b + kn` for every `k`; the identity
if `a ≡ b (mod n)` -/
def affRefl (n : ℕ) (a b : ℤ) : Equiv.Perm ℤ :=
  if hab : a % (n : ℤ) = b % (n : ℤ) then 1
  else
    { toFun := affReflFun n a b
      invFun := affReflFun n a b
      left_inv := fun p => affReflFun_invol n a b hab p
      right_inv := fun p => affReflFun_invol n a b hab p }

/-- the residue of `p` mod `n`, as an element of `Fin n` -/
def affRes (n : ℕ) (hn : 0 < n) (p : ℤ) : Fin n :=
  ⟨(p % (n : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos p (show (0 : ℤ) < n by exact_mod_cast hn)
    have h2 := Int.emod_nonneg p (show (n : ℤ) ≠ 0 by omega)
    omega⟩

theorem affRes_val (n : ℕ) (hn : 0 < n) (p : ℤ) : ((affRes n hn p : ℕ) : ℤ) = p % (n : ℤ) := by
  have h2 := Int.emod_nonneg p (show (n : ℤ) ≠ 0 by omega)
  simp [affRes, Int.toNat_of_nonneg h2]

theorem affRes_add_mul (n : ℕ) (hn : 0 < n) (p k : ℤ) :
    affRes n hn (p + k * n) = affRes n hn p := by
  apply Fin.ext
  have := affRes_val n hn (p + k * n)
  rw [Int.add_mul_emod_self_right, ← affRes_val n hn p] at this
  exact_mod_cast this

theorem affRes_fin (n : ℕ) (hn : 0 < n) (r : Fin n) : affRes n hn (r : ℤ) = r := by
  apply Fin.ext
  have := affRes_val n hn (r : ℤ)
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.2)] at this
  exact_mod_cast this

/-- the decomposition `p = (p / n) * n + res p` -/
theorem affRes_decomp (n : ℕ) (hn : 0 < n) (p : ℤ) :
    p = p / (n : ℤ) * n + ((affRes n hn p : ℕ) : ℤ) := by
  rw [affRes_val]; have := Int.mul_ediv_add_emod p n; linarith [mul_comm (p / (n : ℤ)) (n : ℤ)]

/-- the function underlying `affOfPerm` -/
def affOfPermFun (n : ℕ) (hn : 0 < n) (z : Equiv.Perm (Fin n)) (p : ℤ) : ℤ :=
  p / (n : ℤ) * n + ((z (affRes n hn p) : ℕ) : ℤ)

theorem affOfPermFun_div (n : ℕ) (hn : 0 < n) (q : ℤ) (r : Fin n) :
    (q * n + ((r : ℕ) : ℤ)) / (n : ℤ) = q := by
  rw [add_comm, Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.2), zero_add]

theorem affOfPermFun_res (n : ℕ) (hn : 0 < n) (q : ℤ) (r : Fin n) :
    affRes n hn (q * n + ((r : ℕ) : ℤ)) = r := by
  rw [add_comm, affRes_add_mul, affRes_fin]

theorem affOfPermFun_comp (n : ℕ) (hn : 0 < n) (z y : Equiv.Perm (Fin n)) (p : ℤ) :
    affOfPermFun n hn z (affOfPermFun n hn y p) = affOfPermFun n hn (z * y) p := by
  unfold affOfPermFun
  rw [affOfPermFun_div n hn, affOfPermFun_res n hn]; rfl

theorem affOfPermFun_one (n : ℕ) (hn : 0 < n) (p : ℤ) : affOfPermFun n hn 1 p = p := by
  unfold affOfPermFun; exact (affRes_decomp n hn p).symm

/-- the finite permutation `z` of the window, extended periodically: `q n + r ↦ q n + z r` -/
def affOfPerm (n : ℕ) (z : Equiv.Perm (Fin n)) : Equiv.Perm ℤ :=
  if hn : 0 < n then
    { toFun := affOfPermFun n hn z
      invFun := affOfPermFun n hn z⁻¹
      left_inv := fun p => by
        rw [affOfPermFun_comp, inv_mul_cancel, affOfPermFun_one]
      right_inv := fun p => by
        rw [affOfPermFun_comp, mul_inv_cancel, affOfPermFun_one] }
  else 1

/-- the function underlying `affTrans` -/
def affTransFun (n : ℕ) (hn : 0 < n) (lam : Fin n → ℤ) (p : ℤ) : ℤ :=
  p + n * lam (affRes n hn p)

theorem affTransFun_comp (n : ℕ) (hn : 0 < n) (lam mu : Fin n → ℤ) (p : ℤ) :
    affTransFun n hn lam (affTransFun n hn mu p) = affTransFun n hn (lam + mu) p := by
  unfold affTransFun
  rw [show p + (n : ℤ) * mu (affRes n hn p) = p + mu (affRes n hn p) * n by ring,
    affRes_add_mul]
  simp only [Pi.add_apply]; ring

theorem affTransFun_zero (n : ℕ) (hn : 0 < n) (p : ℤ) : affTransFun n hn 0 p = p := by
  simp [affTransFun]

/-- the translation `t(λ)`: `p ↦ p + n λ(p mod n)` -/
def affTrans (n : ℕ) (lam : Fin n → ℤ) : Equiv.Perm ℤ :=
  if hn : 0 < n then
    { toFun := affTransFun n hn lam
      invFun := affTransFun n hn (-lam)
      left_inv := fun p => by rw [affTransFun_comp, neg_add_cancel, affTransFun_zero]
      right_inv := fun p => by rw [affTransFun_comp, add_neg_cancel, affTransFun_zero] }
  else 1

/-! ## Periodic permutations -/

theorem perm_apply_inv (f : Equiv.Perm ℤ) (x : ℤ) : f (f⁻¹ x) = x := f.apply_symm_apply x
theorem perm_inv_apply (f : Equiv.Perm ℤ) (x : ℤ) : f⁻¹ (f x) = x := f.symm_apply_apply x

/-- `f` commutes with the shift by `n` -/
def IsPer (n : ℕ) (f : Equiv.Perm ℤ) : Prop := ∀ i : ℤ, f (i + n) = f i + n

theorem IsAff.per {n : ℕ} {f : Equiv.Perm ℤ} (h : IsAff n f) : IsPer n f := h.1

theorem IsPer.add_mul {n : ℕ} {f : Equiv.Perm ℤ} (h : IsPer n f) (i k : ℤ) :
    f (i + k * n) = f i + k * n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show i + (k + 1) * n = (i + k * n) + n by ring, h, ih]; ring
  | pred k ih =>
    have := h (i + (-(k : ℤ) - 1) * n)
    rw [show i + (-(k : ℤ) - 1) * n + n = i + -(k : ℤ) * n by ring, ih] at this
    linarith

theorem IsPer.inv {n : ℕ} {f : Equiv.Perm ℤ} (h : IsPer n f) : IsPer n f⁻¹ := by
  intro i
  apply f.injective
  rw [perm_apply_inv, h, perm_apply_inv]

theorem IsPer.mul {n : ℕ} {f g : Equiv.Perm ℤ} (hf : IsPer n f) (hg : IsPer n g) :
    IsPer n (f * g) := by
  intro i; simp only [Equiv.Perm.mul_apply]; rw [hg, hf]

theorem IsPer.one (n : ℕ) : IsPer n 1 := fun _ => rfl

/-- a periodic permutation preserves congruence mod `n` -/
theorem IsPer.emod_eq {n : ℕ} {f : Equiv.Perm ℤ} (h : IsPer n f) {a b : ℤ}
    (hab : a % (n : ℤ) = b % (n : ℤ)) : f a % (n : ℤ) = f b % (n : ℤ) := by
  obtain ⟨k, hk⟩ : (n : ℤ) ∣ b - a := Int.ModEq.dvd hab
  have : b = a + k * n := by linarith [mul_comm (n : ℤ) k]
  rw [this, h.add_mul, Int.add_mul_emod_self_right]

theorem IsPer.emod_eq_iff {n : ℕ} {f : Equiv.Perm ℤ} (h : IsPer n f) (a b : ℤ) :
    f a % (n : ℤ) = f b % (n : ℤ) ↔ a % (n : ℤ) = b % (n : ℤ) := by
  refine ⟨fun hab => ?_, h.emod_eq⟩
  have := h.inv.emod_eq hab
  simpa using this

/-- a periodic function is determined by its value at the residue -/
theorem per_fun_emod {n : ℕ} {h : ℤ → ℤ} (hh : ∀ x, h (x + n) = h x) (x : ℤ) :
    h x = h (x % (n : ℤ)) := by
  have key : ∀ y k : ℤ, h (y + k * n) = h y := by
    intro y k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [show y + (k + 1) * n = (y + k * n) + n by ring, hh, ih]
    | pred k ih =>
      have := hh (y + (-(k : ℤ) - 1) * n)
      rw [show y + (-(k : ℤ) - 1) * n + n = y + -(k : ℤ) * n by ring, ih] at this
      exact this.symm
  conv_lhs => rw [← Int.mul_ediv_add_emod x n, add_comm, mul_comm]
  exact key _ _

/-- summing a periodic function over the image of a window under a periodic permutation -/
theorem IsPer.sum_comp {n : ℕ} (hn : 0 < n) {g : Equiv.Perm ℤ} (hg : IsPer n g) {h : ℤ → ℤ}
    (hh : ∀ x, h (x + n) = h x) :
    ∑ i ∈ range n, h (g (i : ℤ)) = ∑ i ∈ range n, h (i : ℤ) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnn : (n : ℤ) ≠ 0 := by omega
  have cast_toNat : ∀ x : ℤ, (((x % (n : ℤ)).toNat : ℕ) : ℤ) = x % (n : ℤ) := fun x =>
    Int.toNat_of_nonneg (Int.emod_nonneg x hnn)
  have lt_n : ∀ x : ℤ, (x % (n : ℤ)).toNat < n := fun x => by
    have := Int.emod_lt_of_pos x hn'; have := cast_toNat x; omega
  have small : ∀ i : ℕ, i < n → (i : ℤ) % (n : ℤ) = i := fun i hi =>
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)
  refine Finset.sum_nbij' (fun i => (g i % (n : ℤ)).toNat) (fun j => (g⁻¹ j % (n : ℤ)).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro i _; simp only [mem_range]; exact lt_n _
  · intro i _; simp only [mem_range]; exact lt_n _
  · intro i hi
    simp only [mem_range] at hi
    have h1 : g⁻¹ ((g i % (n : ℤ)).toNat : ℤ) % (n : ℤ) = (i : ℤ) % (n : ℤ) := by
      rw [cast_toNat]
      have := (hg.inv.emod_eq_iff (g i % (n : ℤ)) (g i)).2 (Int.emod_emod_of_dvd _ (dvd_refl _))
      simpa [perm_inv_apply, perm_apply_inv] using this
    apply Nat.cast_injective (R := ℤ)
    show ((( _ : ℤ) % (n : ℤ)).toNat : ℤ) = _
    rw [cast_toNat, h1, small i hi]
  · intro i hi
    simp only [mem_range] at hi
    have h1 : g ((g⁻¹ i % (n : ℤ)).toNat : ℤ) % (n : ℤ) = (i : ℤ) % (n : ℤ) := by
      rw [cast_toNat]
      have := (hg.emod_eq_iff (g⁻¹ i % (n : ℤ)) (g⁻¹ i)).2 (Int.emod_emod_of_dvd _ (dvd_refl _))
      simpa [perm_inv_apply, perm_apply_inv] using this
    apply Nat.cast_injective (R := ℤ)
    show ((( _ : ℤ) % (n : ℤ)).toNat : ℤ) = _
    rw [cast_toNat, h1, small i hi]
  · intro i _
    rw [cast_toNat, ← per_fun_emod hh]

/-! ## Affine permutations form a group -/

theorem isAff_one (n : ℕ) : IsAff n 1 := ⟨fun _ => rfl, by simp⟩

theorem IsAff.mul {n : ℕ} {f g : Equiv.Perm ℤ} (hf : IsAff n f) (hg : IsAff n g) :
    IsAff n (f * g) := by
  refine ⟨hf.per.mul hg.per, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have key := hg.per.sum_comp hn (h := fun x => f x - x) (fun x => by
    rw [hf.1]; ring)
  simp only [Equiv.Perm.mul_apply]
  have : ∑ i ∈ range n, (f (g (i : ℤ)) - (i : ℤ)) =
      ∑ i ∈ range n, (f (g (i : ℤ)) - g i) + ∑ i ∈ range n, (g (i : ℤ) - i) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
  rw [this, key, hf.2, hg.2, add_zero]

theorem IsAff.inv {n : ℕ} {f : Equiv.Perm ℤ} (hf : IsAff n f) : IsAff n f⁻¹ := by
  refine ⟨hf.per.inv, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have key := hf.per.sum_comp hn (h := fun x => f⁻¹ x - x) (fun x => by
    rw [hf.per.inv]; ring)
  simp only [perm_inv_apply] at key
  rw [← key]
  have : ∑ i ∈ range n, ((i : ℤ) - f i) = - ∑ i ∈ range n, (f (i : ℤ) - i) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intros; ring
  rw [this, hf.2, neg_zero]

/-- the affine symmetric group as a subgroup of `Equiv.Perm ℤ` -/
def affPerm (n : ℕ) : Subgroup (Equiv.Perm ℤ) where
  carrier := {f | IsAff n f}
  mul_mem' := fun ha hb => IsAff.mul ha hb
  one_mem' := isAff_one n
  inv_mem' := fun ha => IsAff.inv ha

theorem mem_affPerm {n : ℕ} {f : Equiv.Perm ℤ} : f ∈ affPerm n ↔ IsAff n f := Iff.rfl

/-- `f (i + k n) = f i + k n` -/
theorem IsAff.add_mul {n : ℕ} {f : Equiv.Perm ℤ} (h : IsAff n f) (i k : ℤ) :
    f (i + k * n) = f i + k * n := h.per.add_mul i k

/-- a periodic permutation is determined by its window -/
theorem IsPer.ext_window {n : ℕ} (hn : 0 < n) {f g : Equiv.Perm ℤ} (hf : IsPer n f)
    (hg : IsPer n g) (h : ∀ r : ℕ, r < n → f r = g r) : f = g := by
  ext p
  rw [affRes_decomp n hn p, add_comm, hf.add_mul, hg.add_mul, h _ (affRes n hn p).2]

/-- the window values of an affine permutation are pairwise incongruent mod `n` -/
theorem IsPer.window_incongr {n : ℕ} {f : Equiv.Perm ℤ} (hf : IsPer n f) {i j : ℕ}
    (hi : i < n) (hj : j < n) (h : f (i : ℤ) % (n : ℤ) = f (j : ℤ) % (n : ℤ)) : i = j := by
  rw [hf.emod_eq_iff, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)] at h
  exact_mod_cast h

/-! ## Affine transpositions -/

theorem affRefl_apply {n : ℕ} {a b : ℤ} (hab : ¬ a % (n : ℤ) = b % (n : ℤ)) (p : ℤ) :
    affRefl n a b p = affReflFun n a b p := by
  rw [affRefl, dite_eq_right hab]; rfl

theorem affRefl_of_emod_eq {n : ℕ} {a b : ℤ} (hab : a % (n : ℤ) = b % (n : ℤ)) :
    affRefl n a b = 1 := by
  rw [affRefl, dite_eq_left hab]

theorem affRefl_comm (n : ℕ) (a b : ℤ) : affRefl n a b = affRefl n b a := by
  by_cases hab : a % (n : ℤ) = b % (n : ℤ)
  · rw [affRefl_of_emod_eq hab, affRefl_of_emod_eq hab.symm]
  · have hba : ¬ b % (n : ℤ) = a % (n : ℤ) := fun h => hab h.symm
    ext p
    rw [affRefl_apply hab, affRefl_apply hba]
    unfold affReflFun
    by_cases h1 : p % (n : ℤ) = a % (n : ℤ)
    · have h2 : ¬ p % (n : ℤ) = b % (n : ℤ) := by rw [h1]; exact hab
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
    · by_cases h2 : p % (n : ℤ) = b % (n : ℤ)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

theorem affRefl_mul_self (n : ℕ) (a b : ℤ) : affRefl n a b * affRefl n a b = 1 := by
  by_cases hab : a % (n : ℤ) = b % (n : ℤ)
  · rw [affRefl_of_emod_eq hab, one_mul]
  · ext p
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rw [affRefl_apply hab, affRefl_apply hab, affReflFun_invol n a b hab]

theorem affRefl_inv (n : ℕ) (a b : ℤ) : (affRefl n a b)⁻¹ = affRefl n a b :=
  inv_eq_of_mul_eq_one_right (affRefl_mul_self n a b)

theorem isPer_affRefl (n : ℕ) (a b : ℤ) : IsPer n (affRefl n a b) := by
  by_cases hab : a % (n : ℤ) = b % (n : ℤ)
  · rw [affRefl_of_emod_eq hab]; exact IsPer.one n
  · intro p
    rw [affRefl_apply hab, affRefl_apply hab]
    unfold affReflFun
    rw [Int.add_emod_right]
    split_ifs <;> ring

/-- `∑_{p<n} [p ≡ c] x = x` -/
theorem sum_window_ind {n : ℕ} (hn : 0 < n) (c x : ℤ) :
    ∑ p ∈ range n, (if (p : ℤ) % (n : ℤ) = c % (n : ℤ) then x else 0) = x := by
  have : ∀ p ∈ range n, (if (p : ℤ) % (n : ℤ) = c % (n : ℤ) then x else 0) =
      (if (affRes n hn c : ℕ) = p then x else 0) := by
    intro p hp
    rw [mem_range] at hp
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hp), ← affRes_val n hn c]
    congr 1
    apply propext; constructor
    · intro h; exact_mod_cast h.symm
    · intro h; rw [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, ite_eq_left (mem_range.2 (affRes n hn c).2)]

theorem isAff_affRefl (n : ℕ) (a b : ℤ) : IsAff n (affRefl n a b) := by
  refine ⟨isPer_affRefl n a b, ?_⟩
  by_cases hab : a % (n : ℤ) = b % (n : ℤ)
  · rw [affRefl_of_emod_eq hab]; simp
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have : ∀ p ∈ range n, affRefl n a b (p : ℤ) - (p : ℤ) =
      (if (p : ℤ) % (n : ℤ) = a % (n : ℤ) then b - a else 0) +
      (if (p : ℤ) % (n : ℤ) = b % (n : ℤ) then a - b else 0) := by
    intro p _
    rw [affRefl_apply hab]; unfold affReflFun
    by_cases h1 : (p : ℤ) % (n : ℤ) = a % (n : ℤ)
    · have h2 : ¬ (p : ℤ) % (n : ℤ) = b % (n : ℤ) := by rw [h1]; exact hab
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2]; ring
    · by_cases h2 : (p : ℤ) % (n : ℤ) = b % (n : ℤ)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, sum_window_ind hn, sum_window_ind hn]
  ring

/-- the key computation behind conjugation -/
theorem IsPer.apply_shift {n : ℕ} {g : Equiv.Perm ℤ} (hg : IsPer n g) {q a : ℤ}
    (h : q % (n : ℤ) = a % (n : ℤ)) (b : ℤ) : g (q - a + b) = g q - g a + g b := by
  obtain ⟨k, hk⟩ : (n : ℤ) ∣ q - a := Int.ModEq.dvd h.symm
  have e1 : q - a + b = b + k * n := by rw [hk]; ring
  have e2 : q = a + k * n := by linarith [mul_comm (n : ℤ) k]
  rw [e1, hg.add_mul, e2, hg.add_mul]; ring

/-- conjugating an affine transposition: `g t_{a,b} g⁻¹ = t_{g a, g b}` -/
theorem IsPer.conj_affRefl {n : ℕ} {g : Equiv.Perm ℤ} (hg : IsPer n g) (a b : ℤ) :
    g * affRefl n a b * g⁻¹ = affRefl n (g a) (g b) := by
  by_cases hab : a % (n : ℤ) = b % (n : ℤ)
  · rw [affRefl_of_emod_eq hab, affRefl_of_emod_eq (hg.emod_eq hab), mul_one, mul_inv_cancel]
  have hab' : ¬ g a % (n : ℤ) = g b % (n : ℤ) := by rwa [hg.emod_eq_iff]
  ext p
  simp only [Equiv.Perm.mul_apply]
  rw [affRefl_apply hab, affRefl_apply hab']
  unfold affReflFun
  have ea : g⁻¹ p % (n : ℤ) = a % (n : ℤ) ↔ p % (n : ℤ) = g a % (n : ℤ) := by
    rw [← hg.emod_eq_iff, perm_apply_inv]
  have eb : g⁻¹ p % (n : ℤ) = b % (n : ℤ) ↔ p % (n : ℤ) = g b % (n : ℤ) := by
    rw [← hg.emod_eq_iff, perm_apply_inv]
  by_cases h1 : g⁻¹ p % (n : ℤ) = a % (n : ℤ)
  · rw [ite_eq_left h1, ite_eq_left (ea.1 h1), hg.apply_shift h1, perm_apply_inv]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (ea.2 h))]
    by_cases h2 : g⁻¹ p % (n : ℤ) = b % (n : ℤ)
    · rw [ite_eq_left h2, ite_eq_left (eb.1 h2), hg.apply_shift h2, perm_apply_inv]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (eb.2 h)), perm_apply_inv]

/-! ## Simple reflections -/

theorem emod_add_one_ne {n : ℕ} (hn : 2 ≤ n) (a : ℤ) : ¬ a % (n : ℤ) = (a + 1) % (n : ℤ) := by
  intro h
  have h1 : (n : ℤ) ∣ (a + 1) - a := Int.ModEq.dvd h
  rw [show a + 1 - a = 1 by ring] at h1
  have := Int.le_of_dvd one_pos h1
  omega

theorem affSimple_of_lt {n : ℕ} (hn : n < 2) (i : ℤ) : affSimple n i = 1 := by
  rw [affSimple, dite_eq_right (by omega)]

theorem affSimple_apply {n : ℕ} (hn : 2 ≤ n) (i p : ℤ) : affSimple n i p = affSimpleFun n i p := by
  rw [affSimple, dite_eq_left hn]; rfl

/-- `s_i = t_{i, i+1}` -/
theorem affSimple_eq_affRefl {n : ℕ} (hn : 2 ≤ n) (i : ℤ) : affSimple n i = affRefl n i (i + 1) := by
  ext p
  rw [affSimple_apply hn, affRefl_apply (emod_add_one_ne hn i)]
  unfold affSimpleFun affReflFun
  split_ifs <;> ring

theorem isAff_affSimple (n : ℕ) (i : ℤ) : IsAff n (affSimple n i) := by
  by_cases hn : 2 ≤ n
  · rw [affSimple_eq_affRefl hn]; exact isAff_affRefl n _ _
  · rw [affSimple_of_lt (by omega)]; exact isAff_one n

theorem affSimple_mul_self (n : ℕ) (i : ℤ) : affSimple n i * affSimple n i = 1 := by
  by_cases hn : 2 ≤ n
  · rw [affSimple_eq_affRefl hn]; exact affRefl_mul_self n _ _
  · rw [affSimple_of_lt (by omega), one_mul]

theorem affSimple_inv (n : ℕ) (i : ℤ) : (affSimple n i)⁻¹ = affSimple n i :=
  inv_eq_of_mul_eq_one_right (affSimple_mul_self n i)

/-- `s_i` depends only on `i mod n` -/
theorem affSimple_congr {n : ℕ} {i j : ℤ} (h : i % (n : ℤ) = j % (n : ℤ)) :
    affSimple n i = affSimple n j := by
  by_cases hn : 2 ≤ n
  · ext p
    rw [affSimple_apply hn, affSimple_apply hn]
    unfold affSimpleFun
    have h' : (i + 1) % (n : ℤ) = (j + 1) % (n : ℤ) := Int.ModEq.add_right 1 h
    rw [h, h']
  · rw [affSimple_of_lt (by omega), affSimple_of_lt (by omega)]

theorem affSimple_add_mul (n : ℕ) (i k : ℤ) : affSimple n (i + k * n) = affSimple n i :=
  affSimple_congr (Int.add_mul_emod_self_right i k n)

/-! ## Lifts of finite permutations and translations -/

theorem fperm_apply_inv {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x
theorem fperm_inv_apply {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

theorem affOfPerm_apply {n : ℕ} (hn : 0 < n) (z : Equiv.Perm (Fin n)) (p : ℤ) :
    affOfPerm n z p = affOfPermFun n hn z p := by
  rw [affOfPerm, dite_eq_left hn]; rfl

theorem affTrans_apply {n : ℕ} (hn : 0 < n) (lam : Fin n → ℤ) (p : ℤ) :
    affTrans n lam p = p + n * lam (affRes n hn p) := by
  rw [affTrans, dite_eq_left hn]; rfl

/-- on the window, `affOfPerm n z` is `z` -/
theorem affOfPerm_apply_fin {n : ℕ} (z : Equiv.Perm (Fin n)) (r : Fin n) :
    affOfPerm n z ((r : ℕ) : ℤ) = ((z r : ℕ) : ℤ) := by
  have hn : 0 < n := by have := r.2; omega
  rw [affOfPerm_apply hn]; unfold affOfPermFun
  rw [affRes_fin, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.2)]; simp

theorem affOfPerm_mul (n : ℕ) (z y : Equiv.Perm (Fin n)) :
    affOfPerm n (z * y) = affOfPerm n z * affOfPerm n y := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [affOfPerm]
  ext p; simp only [Equiv.Perm.mul_apply]
  rw [affOfPerm_apply hn, affOfPerm_apply hn, affOfPerm_apply hn, affOfPermFun_comp]

theorem affOfPerm_one (n : ℕ) : affOfPerm n 1 = 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [affOfPerm]
  ext p; rw [affOfPerm_apply hn, affOfPermFun_one]; rfl

/-- `affOfPerm` as a group homomorphism -/
def affOfPermHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm ℤ where
  toFun := affOfPerm n
  map_one' := affOfPerm_one n
  map_mul' := affOfPerm_mul n

theorem affOfPerm_inv (n : ℕ) (z : Equiv.Perm (Fin n)) : (affOfPerm n z)⁻¹ = affOfPerm n z⁻¹ :=
  (map_inv (affOfPermHom n) z).symm

theorem isPer_affOfPerm (n : ℕ) (z : Equiv.Perm (Fin n)) : IsPer n (affOfPerm n z) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [affOfPerm]; exact IsPer.one 0
  intro p
  rw [affOfPerm_apply hn, affOfPerm_apply hn]; unfold affOfPermFun
  rw [show p + (n : ℤ) = p + 1 * n by ring, affRes_add_mul, Int.add_mul_ediv_right _ _ (by omega)]
  ring

theorem isAff_affOfPerm (n : ℕ) (z : Equiv.Perm (Fin n)) : IsAff n (affOfPerm n z) := by
  refine ⟨isPer_affOfPerm n z, ?_⟩
  rw [Finset.sum_range (fun i => affOfPerm n z (i : ℤ) - (i : ℤ))]
  simp only [affOfPerm_apply_fin, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp z (fun i : Fin n => ((i : ℕ) : ℤ)), sub_self]

theorem affTrans_add (n : ℕ) (lam mu : Fin n → ℤ) :
    affTrans n (lam + mu) = affTrans n lam * affTrans n mu := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [affTrans]
  ext p; simp only [Equiv.Perm.mul_apply]
  rw [affTrans_apply hn, affTrans_apply hn, affTrans_apply hn,
    show p + (n : ℤ) * mu (affRes n hn p) = p + mu (affRes n hn p) * n by ring, affRes_add_mul]
  simp only [Pi.add_apply]; ring

theorem affTrans_zero (n : ℕ) : affTrans n 0 = 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [affTrans]
  ext p; rw [affTrans_apply hn]; simp

theorem isPer_affTrans (n : ℕ) (lam : Fin n → ℤ) : IsPer n (affTrans n lam) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [affTrans]; exact IsPer.one 0
  intro p
  rw [affTrans_apply hn, affTrans_apply hn, show p + (n : ℤ) = p + 1 * n by ring, affRes_add_mul]
  ring

/-- `t(λ)` is affine iff `∑ λ = 0` -/
theorem isAff_affTrans_iff {n : ℕ} (hn : 0 < n) (lam : Fin n → ℤ) :
    IsAff n (affTrans n lam) ↔ ∑ i, lam i = 0 := by
  have e : ∑ i ∈ range n, (affTrans n lam (i : ℤ) - (i : ℤ)) = n * ∑ i, lam i := by
    rw [Finset.sum_range (fun i => affTrans n lam (i : ℤ) - (i : ℤ)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [affTrans_apply hn, affRes_fin]; ring
  constructor
  · intro h
    have := h.2; rw [e] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (by exact_mod_cast hn.ne')
    · exact h1
  · intro h; exact ⟨isPer_affTrans n lam, by rw [e, h, mul_zero]⟩

/-- the conjugation rule `z t(λ) z⁻¹ = t(λ ∘ z⁻¹)` -/
theorem affOfPerm_conj_affTrans (n : ℕ) (z : Equiv.Perm (Fin n)) (lam : Fin n → ℤ) :
    affOfPerm n z * affTrans n lam * (affOfPerm n z)⁻¹ = affTrans n (fun r => lam (z⁻¹ r)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [affOfPerm, affTrans]
  rw [affOfPerm_inv]
  apply IsPer.ext_window hn (((isPer_affOfPerm n z).mul (isPer_affTrans n lam)).mul
    (isPer_affOfPerm n _)) (isPer_affTrans n _)
  intro r hr
  have e := affOfPerm_apply_fin z⁻¹ ⟨r, hr⟩
  simp only [Equiv.Perm.mul_apply] at e ⊢
  rw [e, affTrans_apply hn, affRes_fin, affOfPerm_apply hn]
  unfold affOfPermFun
  rw [show ((((z⁻¹ ⟨r, hr⟩ : Fin n) : ℕ) : ℤ) + (n : ℤ) * lam (z⁻¹ ⟨r, hr⟩)) =
    lam (z⁻¹ ⟨r, hr⟩) * n + (((z⁻¹ ⟨r, hr⟩ : Fin n) : ℕ) : ℤ) by ring,
    affOfPermFun_div n hn, affOfPermFun_res n hn, affTrans_apply hn]
  have : affRes n hn (r : ℤ) = ⟨r, hr⟩ := affRes_fin n hn ⟨r, hr⟩
  rw [this, fperm_apply_inv]; ring

/-- every affine permutation is `t(λ) · z` -/
theorem IsAff.exists_trans_mul_perm {n : ℕ} (hn : 0 < n) {f : Equiv.Perm ℤ} (hf : IsAff n f) :
    ∃ lam : Fin n → ℤ, ∃ z : Equiv.Perm (Fin n), ∑ i, lam i = 0 ∧
      f = affTrans n lam * affOfPerm n z := by
  have hinj : Function.Injective (fun r : Fin n => affRes n hn (f ((r : ℕ) : ℤ))) := by
    intro r r' h
    simp only at h
    have h' := congrArg (fun x : Fin n => ((x : ℕ) : ℤ)) h
    simp only [affRes_val] at h'
    exact Fin.ext (hf.per.window_incongr r.2 r'.2 h')
  let z : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  let lam : Fin n → ℤ := fun s => f (((z⁻¹ s : Fin n) : ℕ) : ℤ) / n
  have key : f = affTrans n lam * affOfPerm n z := by
    apply IsPer.ext_window hn hf.per ((isPer_affTrans n lam).mul (isPer_affOfPerm n z))
    intro r hr
    simp only [Equiv.Perm.mul_apply]
    rw [show ((r : ℕ) : ℤ) = (((⟨r, hr⟩ : Fin n) : ℕ) : ℤ) from rfl, affOfPerm_apply_fin,
      affTrans_apply hn, affRes_fin]
    have hz : z ⟨r, hr⟩ = affRes n hn (f r) := rfl
    simp only [lam, fperm_inv_apply]
    rw [hz, affRes_val]
    have := Int.mul_ediv_add_emod (f r) n
    linarith
  refine ⟨lam, z, ?_, key⟩
  rw [← isAff_affTrans_iff hn]
  have : affTrans n lam = f * (affOfPerm n z)⁻¹ := by rw [key, mul_inv_cancel_right]
  rw [this]; exact hf.mul (isAff_affOfPerm n z).inv

/-- uniqueness of `t(λ) · z` -/
theorem affTrans_mul_perm_inj {n : ℕ} {lam lam' : Fin n → ℤ} {z z' : Equiv.Perm (Fin n)}
    (h : affTrans n lam * affOfPerm n z = affTrans n lam' * affOfPerm n z') : lam = lam' ∧ z = z' := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; exact ⟨funext fun r => r.elim0, Equiv.ext fun r => r.elim0⟩
  have hv : ∀ r : Fin n, ((z r : ℕ) : ℤ) + n * lam (z r) = ((z' r : ℕ) : ℤ) + n * lam' (z' r) := by
    intro r
    have := congrArg (fun f : Equiv.Perm ℤ => f ((r : ℕ) : ℤ)) h
    simp only [Equiv.Perm.mul_apply, affOfPerm_apply_fin, affTrans_apply hn, affRes_fin] at this
    exact this
  have hz : z = z' := by
    ext r
    have e1 := hv r
    have e2 : ((z r : ℕ) : ℤ) % n = ((z' r : ℕ) : ℤ) % n := by
      rw [show ((z r : ℕ) : ℤ) = ((z' r : ℕ) : ℤ) + n * lam' (z' r) - n * lam (z r) by linarith,
        show ((z' r : ℕ) : ℤ) + n * lam' (z' r) - n * lam (z r) =
          ((z' r : ℕ) : ℤ) + (lam' (z' r) - lam (z r)) * n by ring, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast (z r).2),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast (z' r).2)] at e2
    exact_mod_cast e2
  subst hz
  refine ⟨funext fun s => ?_, rfl⟩
  have := hv (z⁻¹ s)
  rw [fperm_apply_inv] at this
  have hn' : (n : ℤ) ≠ 0 := by omega
  exact mul_left_cancel₀ hn' (by linarith)

/-- every affine permutation is `z · t(μ)` -/
theorem IsAff.exists_perm_mul_trans {n : ℕ} (hn : 0 < n) {f : Equiv.Perm ℤ} (hf : IsAff n f) :
    ∃ mu : Fin n → ℤ, ∃ z : Equiv.Perm (Fin n), ∑ i, mu i = 0 ∧
      f = affOfPerm n z * affTrans n mu := by
  obtain ⟨lam, z, hs, hf'⟩ := hf.exists_trans_mul_perm hn
  refine ⟨fun r => lam (z r), z, by rw [← hs]; exact Equiv.sum_comp z lam, ?_⟩
  have := affOfPerm_conj_affTrans n z (fun r => lam (z r))
  simp only [fperm_apply_inv] at this
  rw [hf', ← this, inv_mul_cancel_right]

end TiltedCore
