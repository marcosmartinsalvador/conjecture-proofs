import Mathlib

/-! The combinatorial part. Axis `i` of the cell `x` gets the point `Q x i = n * x i + i`.
`H x k y` counts the points of the other axes before `y` (times `n`) minus `y`. -/

namespace HoffmanOneLong

variable {n : ℕ}

/-- the point of axis `i` -/
def Q (x : Fin n → Fin n) (i : Fin n) : ℕ := n * (x i : ℕ) + i

def cnt (x : Fin n → Fin n) (k : Fin n) (y : ℕ) : ℕ :=
  ((Finset.univ.erase k).filter fun j => Q x j < y).card

def H (x : Fin n → Fin n) (k : Fin n) (y : ℕ) : ℤ := (n : ℤ) * cnt x k y - y

/-- all points, `k` included -/
def cntA (x : Fin n → Fin n) (y : ℕ) : ℕ := (Finset.univ.filter fun j => Q x j < y).card

def G (x : Fin n → Fin n) (y : ℕ) : ℤ := (n : ℤ) * cntA x y - y

lemma Q_lt (x : Fin n → Fin n) (i : Fin n) : Q x i < n * n := by
  have h1 := (x i).2
  have h2 := i.2
  unfold Q
  nlinarith

lemma Q_mod (x : Fin n → Fin n) (i : Fin n) : Q x i % n = i := by
  unfold Q
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]

lemma Q_inj {x x' : Fin n → Fin n} {i i' : Fin n} (h : Q x i = Q x' i') : i = i' := by
  have h1 := Q_mod x i
  have h2 := Q_mod x' i'
  rw [h] at h1
  exact Fin.ext (h1.symm.trans h2)

lemma G_eq (x : Fin n → Fin n) (k : Fin n) (y : ℕ) :
    G x y = H x k y + if Q x k < y then (n : ℤ) else 0 := by
  unfold G H cntA cnt
  have h : (Finset.univ.filter fun j => Q x j < y).card
      = ((Finset.univ.erase k).filter fun j => Q x j < y).card + if Q x k < y then 1 else 0 := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k), Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  rw [h]
  split_ifs <;> push_cast <;> ring

lemma H_congr {x x' : Fin n → Fin n} {k : Fin n} (h : ∀ j, j ≠ k → x j = x' j) (y : ℕ) :
    H x k y = H x' k y := by
  have h1 : cnt x k y = cnt x' k y := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro j hj
    unfold Q
    rw [h j (Finset.ne_of_mem_erase hj)]
  unfold H
  rw [h1]

lemma H_zero (x : Fin n → Fin n) (k : Fin n) : H x k 0 = 0 := by simp [H, cnt]

lemma H_end (x : Fin n → Fin n) (k : Fin n) : H x k (n * n) = -n := by
  have h : ((Finset.univ.erase k).filter fun j => Q x j < n * n) = Finset.univ.erase k :=
    Finset.filter_true_of_mem fun j _ => Q_lt x j
  have hn : 1 ≤ n := k.pos
  unfold H cnt
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  push_cast [Nat.cast_sub hn]
  ring

/-- one step down, at most -/
lemma H_succ_ge (x : Fin n → Fin n) (k : Fin n) (y : ℕ) : H x k y - 1 ≤ H x k (y + 1) := by
  have h : cnt x k y ≤ cnt x k (y + 1) :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun j _ (hj : Q x j < y) => Nat.lt_succ_of_lt hj)
  unfold H
  push_cast
  have : (n : ℤ) * cnt x k y ≤ n * cnt x k (y + 1) := by gcongr
  linarith

/-- exactly one step down where no other axis has its point -/
lemma H_succ (x : Fin n → Fin n) (k : Fin n) (y : ℕ) (hy : y % n = k) : H x k (y + 1) = H x k y - 1 := by
  have h : cnt x k (y + 1) = cnt x k y := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro j hj
    have hne : Q x j ≠ y := by
      intro h
      apply Finset.ne_of_mem_erase hj
      have := Q_mod x j
      rw [h, hy] at this
      exact (Fin.ext this).symm
    omega
  unfold H
  rw [h]
  push_cast
  ring

lemma G_succ (x : Fin n → Fin n) (y : ℕ) (hy : ∀ j, Q x j ≠ y) : G x (y + 1) = G x y - 1 := by
  have h : cntA x (y + 1) = cntA x y := by
    unfold cntA
    congr 1
    apply Finset.filter_congr
    intro j _
    have := hy j
    omega
  unfold G
  rw [h]
  push_cast
  ring

/-- `t` is the place of the long box on the line in direction `k` through `x` -/
def At (x : Fin n → Fin n) (k : Fin n) (t : ℕ) : Prop :=
  (∀ y ≤ n * t + k, H x k (n * t + k) ≤ H x k y) ∧
    ∀ y ≤ n * n, n * t + k < y → H x k (n * t + k) ≤ H x k y + n

lemma emod_H (x : Fin n → Fin n) (k : Fin n) (y : ℕ) : (n : ℤ) ∣ H x k y + y := by
  exact ⟨cnt x k y, by unfold H; ring⟩

/-- two values at points of axis `k` that differ by less than `n` upwards are in order -/
lemma le_of_dvd {u v : ℤ} (h : (n : ℤ) ∣ u - v) (h2 : u ≤ v + n - 1) : u ≤ v := by
  obtain ⟨w, hw⟩ := h
  by_contra hc
  push Not at hc
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h3 : (n : ℤ) * w < n := by linarith
  have h4 : 0 < (n : ℤ) * w := by linarith
  have h5 : 0 < w := by
    by_contra h; push Not at h; nlinarith
  nlinarith

lemma mod_of_dvd {y : ℕ} {k : Fin n} (h : (n : ℤ) ∣ (y : ℤ) - (k : ℕ)) : y % n = k := by
  have h2 : ((k : ℕ) : ℤ) ≡ (y : ℤ) [ZMOD n] := Int.modEq_iff_dvd.2 h
  have h3 : (k : ℕ) ≡ y [MOD n] := (Int.natCast_modEq_iff).1 h2
  have h4 : (k : ℕ) % n = y % n := h3
  rw [← h4, Nat.mod_eq_of_lt k.2]

lemma dvd_pts (x x' : Fin n → Fin n) (k : Fin n) (t t' : ℕ) :
    (n : ℤ) ∣ H x k (n * t + k) - H x' k (n * t' + k) := by
  unfold H
  push_cast
  exact ⟨(cnt x k (n * t + k) : ℤ) - cnt x' k (n * t' + k) - t + t', by ring⟩

lemma pt_mod (k : Fin n) (t : ℕ) : (n * t + (k : ℕ)) % n = k := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]

lemma pt_lt (k : Fin n) {t : ℕ} (ht : t < n) : n * t + (k : ℕ) < n * n := by
  have := k.2; nlinarith

lemma At_unique_aux {x : Fin n → Fin n} {k : Fin n} {t t' : ℕ} (ht' : t' < n) (h : At x k t) (h' : At x k t') :
    ¬ t < t' := by
  intro hlt
  have hn : 0 < n := k.pos
  have h0 : n * t + (k : ℕ) + 1 ≤ n * t' + k := by nlinarith
  have hend := pt_lt k ht'
  have h1 := h.2 (n * t' + k + 1) (by omega) (by omega)
  rw [H_succ x k _ (pt_mod k t')] at h1
  have h2 := le_of_dvd (dvd_pts x x k t t') (by linarith)
  have h3 := h'.1 (n * t + k + 1) h0
  rw [H_succ x k _ (pt_mod k t)] at h3
  linarith

lemma At_unique {x : Fin n → Fin n} {k : Fin n} {t t' : ℕ} (ht : t < n) (ht' : t' < n) (h : At x k t) (h' : At x k t') :
    t = t' := by
  have := At_unique_aux ht' h h'
  have := At_unique_aux ht h' h
  omega

lemma At_exists (x : Fin n → Fin n) (k : Fin n) : ∃ t < n, At x k t := by
  have hn : 0 < n := k.pos
  obtain ⟨y1, hy1, hmin⟩ := Finset.exists_min_image (Finset.range (n * n + 1)) (H x k) ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hy1 hmin
  have hm : H x k y1 ≤ -n := H_end x k ▸ hmin (n * n) le_rfl
  -- the number `A` congruent to `-k` in `(m, m + n]`
  obtain ⟨A, hA1, hA2, hA3⟩ : ∃ A : ℤ, H x k y1 < A ∧ A ≤ H x k y1 + n ∧ (n : ℤ) ∣ A + k := by
    have hnz : (0 : ℤ) < n := by exact_mod_cast hn
    refine ⟨H x k y1 + n - (H x k y1 + n + k) % n, ?_, ?_, ?_⟩
    · have := Int.emod_lt_of_pos (H x k y1 + n + k) hnz
      linarith
    · have := Int.emod_nonneg (H x k y1 + n + k) hnz.ne'
      linarith
    · have := Int.dvd_self_sub_emod (x := H x k y1 + n + k) (m := n)
      convert this using 1; ring
  classical
  have hex : ∃ y, H x k y ≤ A := ⟨y1, hA1.le⟩
  set y := Nat.find hex with hy
  have hyA : H x k y ≤ A := Nat.find_spec hex
  have hbefore : ∀ z < y, A < H x k z := fun z hz => not_le.1 (Nat.find_min hex hz)
  have hyy1 : y ≤ y1 := Nat.find_min' hex hA1.le
  have hEq : H x k y = A := by
    apply le_antisymm hyA
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [h0, H_zero]; linarith
    · have h1 := hbefore (y - 1) (by omega)
      have h2 := H_succ_ge x k (y - 1)
      rw [Nat.sub_add_cancel h0] at h2
      linarith
  have hylt : y < n * n := by
    rcases lt_or_eq_of_le (hyy1.trans hy1) with h | h
    · exact h
    · exfalso
      have h1 : y1 = n * n := by omega
      rw [h] at hEq
      rw [h1] at hA1
      linarith
  have hmod : y % n = k := by
    have h1 : (n : ℤ) ∣ (y : ℤ) - k := by
      have h2 := emod_H x k y
      rw [hEq] at h2
      have := dvd_sub h2 hA3
      convert this using 1; ring
    exact mod_of_dvd h1
  have hdiv : n * (y / n) + (k : ℕ) = y := by
    conv_rhs => rw [← Nat.div_add_mod y n, hmod]
  refine ⟨y / n, Nat.div_lt_of_lt_mul hylt, ?_, ?_⟩
  · rw [hdiv, hEq]
    intro z hz
    rcases lt_or_eq_of_le hz with h | h
    · exact (hbefore z h).le
    · rw [h, hEq]
  · rw [hdiv, hEq]
    intro z hz _
    have := hmin z hz
    linarith

end HoffmanOneLong
