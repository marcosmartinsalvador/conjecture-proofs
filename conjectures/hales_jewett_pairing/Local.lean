import conjectures.hales_jewett_pairing.Words

/-! The load `G` of a cell from its diagonal lines, and the bound on how much one coordinate can raise it
above the average. -/

namespace HJ

open Finset

variable {n d : ℕ}

/-- How many coordinates in `J` have the value `u` or its mirror image. -/
def cJ (J : Finset (Fin d)) (r : Cell n d) (u : Fin n) : ℕ :=
  (J.filter fun j => r j = u ∨ r j = Fin.rev u).card

lemma cJ_rev (J : Finset (Fin d)) (r : Cell n d) (u : Fin n) : cJ J r (Fin.rev u) = cJ J r u := by
  unfold cJ; congr 1; ext j; simp [or_comm]

lemma sum_cJ_le (J : Finset (Fin d)) (r : Cell n d) : ∑ u, cJ J r u ≤ 2 * J.card := by
  simp only [cJ, card_filter]
  rw [sum_comm, mul_comm]
  refine sum_le_card_nsmul _ _ _ fun j _ => ?_
  rw [← card_filter]
  refine (card_le_card (t := {r j, Fin.rev (r j)}) ?_).trans card_le_two
  intro u hu
  simp only [mem_filter, mem_univ, true_and] at hu
  rcases hu with h | h
  · simp [h]
  · simp [h]

def heavy (p : Cell n d) : Finset (Fin n) := univ.filter fun v => v ≠ Fin.rev v ∧ 2 ≤ cJ univ p v
def free (p : Cell n d) : Finset (Fin n) := univ.filter fun v => v ≠ Fin.rev v ∧ cJ univ p v = 0

/-- The load of a cell from the lines with two or more running coordinates. -/
def G (p : Cell n d) : ℚ := ((heavy p).card : ℚ) / ((free p).card + 2)

lemma cJ_update (r : Cell n d) (i : Fin d) (v u : Fin n) :
    cJ univ (Function.update r i v) u
      = cJ (univ.erase i) r u + if v = u ∨ v = Fin.rev u then 1 else 0 := by
  have h : (univ : Finset (Fin d)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  unfold cJ
  conv_lhs => rw [h]
  rw [filter_insert]
  have h2 : (univ.erase i).filter (fun j => Function.update r i v j = u ∨ Function.update r i v j = Fin.rev u)
      = (univ.erase i).filter (fun j => r j = u ∨ r j = Fin.rev u) := by
    refine filter_congr fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h2]
  simp only [Function.update_self]
  split_ifs with hc
  · rw [card_insert_of_notMem]
    simp
  · simp

lemma card_centre : (univ.filter fun u : Fin n => u = Fin.rev u).card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_rev] at ha hb ⊢
  omega

section
variable (r : Cell n d) (i : Fin d)

def F0 : Finset (Fin n) := univ.filter fun u => u ≠ Fin.rev u ∧ cJ (univ.erase i) r u = 0
def S0 : Finset (Fin n) := univ.filter fun u => u ≠ Fin.rev u ∧ cJ (univ.erase i) r u = 1
def H0 : Finset (Fin n) := univ.filter fun u => u ≠ Fin.rev u ∧ 2 ≤ cJ (univ.erase i) r u

lemma counts (hn : 2 * d ≤ n) :
    n ≤ (F0 r i).card + (S0 r i).card + (H0 r i).card + 1 ∧
    (F0 r i).card + (S0 r i).card + (H0 r i).card ≤ n ∧
    (H0 r i).card < (F0 r i).card := by
  have hZ := card_centre (n := n)
  have htot : (F0 r i).card + (S0 r i).card + (H0 r i).card
      + (univ.filter fun u : Fin n => u = Fin.rev u).card = n := by
    have h1 : ∀ u : Fin n, (if u ≠ Fin.rev u ∧ cJ (univ.erase i) r u = 0 then 1 else 0)
        + (if u ≠ Fin.rev u ∧ cJ (univ.erase i) r u = 1 then 1 else 0)
        + (if u ≠ Fin.rev u ∧ 2 ≤ cJ (univ.erase i) r u then 1 else 0)
        + (if u = Fin.rev u then 1 else 0) = 1 := by
      intro u
      by_cases hu : u = Fin.rev u
      · simp [← hu]
      · simp only [ne_eq, hu, not_false_eq_true, true_and, ite_false]
        rcases Nat.lt_or_ge (cJ (univ.erase i) r u) 2 with h | h
        · interval_cases (cJ (univ.erase i) r u) <;> simp
        · have a : cJ (univ.erase i) r u ≠ 0 := by omega
          have b : cJ (univ.erase i) r u ≠ 1 := by omega
          simp [a, b, h]
    have := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun u _ => h1 u)
    simp only [sum_add_distrib, ← card_filter] at this
    simpa [F0, S0, H0] using this
  have hsum : (S0 r i).card + 2 * (H0 r i).card ≤ 2 * (d - 1) := by
    have h1 := sum_cJ_le (univ.erase i) r
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h1
    refine le_trans ?_ h1
    unfold S0 H0
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    split_ifs <;> omega
  have hd : 0 < d := i.pos
  omega

variable {r i}

lemma heavy_update (v : Fin n) :
    (heavy (Function.update r i v)).card = (H0 r i).card + if v ∈ S0 r i then 2 else 0 := by
  by_cases hv : v ∈ S0 r i
  · rw [ite_eq_left hv]
    simp only [S0, mem_filter, mem_univ, true_and] at hv
    have : heavy (Function.update r i v) = H0 r i ∪ {v, Fin.rev v} := by
      ext u
      simp only [heavy, H0, mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton, cJ_update]
      constructor
      · rintro ⟨h1, h2⟩
        split_ifs at h2 with h
        · right
          rcases h with h | h
          · exact .inl h.symm
          · right; rw [h, Fin.rev_rev]
        · exact .inl ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | h | h)
        · exact ⟨h1, by omega⟩
        · subst h; exact ⟨hv.1, by simp [hv.2]⟩
        · subst h
          refine ⟨?_, by simp [cJ_rev, hv.2]⟩
          rw [Fin.rev_rev]; exact hv.1.symm
    rw [this, card_union_of_disjoint, card_pair hv.1]
    rw [disjoint_left]
    intro u hu hu'
    simp only [H0, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hu hu'
    rcases hu' with h | h
    · subst h; omega
    · subst h; rw [cJ_rev] at hu; omega
  · rw [ite_eq_right hv, add_zero]
    congr 1
    ext u
    simp only [S0, mem_filter, mem_univ, true_and, not_and] at hv
    simp only [heavy, H0, mem_filter, mem_univ, true_and, cJ_update]
    refine and_congr_right fun hu => ?_
    split_ifs with h
    · have : v ≠ Fin.rev v ∧ cJ (univ.erase i) r u = cJ (univ.erase i) r v := by
        rcases h with h | h
        · subst h; exact ⟨hu, rfl⟩
        · subst h; exact ⟨by rw [Fin.rev_rev]; exact hu.symm, (cJ_rev _ _ _).symm⟩
      have h3 := hv this.1
      rw [this.2]; omega
    · simp

lemma free_update (v : Fin n) :
    (free (Function.update r i v)).card + (if v ∈ F0 r i then 2 else 0) = (F0 r i).card := by
  by_cases hv : v ∈ F0 r i
  · rw [ite_eq_left hv]
    have hv' := hv
    simp only [F0, mem_filter, mem_univ, true_and] at hv
    have h1 : free (Function.update r i v) = F0 r i \ {v, Fin.rev v} := by
      ext u
      simp only [free, F0, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, cJ_update,
        Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false, not_or, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [eq_comm (a := v) (b := u)]
      refine and_congr_right fun _ => ?_
      rw [not_iff_not]
      constructor
      · intro h; rw [h, Fin.rev_rev]
      · intro h; rw [h, Fin.rev_rev]
    have h2 : ({v, Fin.rev v} : Finset (Fin n)) ⊆ F0 r i := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with h | h
      · subst h; exact hv'
      · subst h
        simp only [F0, mem_filter, mem_univ, true_and, cJ_rev, Fin.rev_rev]
        exact ⟨hv.1.symm, hv.2⟩
    rw [h1, card_sdiff_of_subset h2, card_pair hv.1]
    have := card_le_card h2
    rw [card_pair hv.1] at this
    omega
  · rw [ite_eq_right hv, add_zero]
    congr 1
    ext u
    simp only [F0, mem_filter, mem_univ, true_and, not_and] at hv
    simp only [free, F0, mem_filter, mem_univ, true_and, cJ_update]
    refine and_congr_right fun hu => ?_
    split_ifs with h
    · have : v ≠ Fin.rev v ∧ cJ (univ.erase i) r u = cJ (univ.erase i) r v := by
        rcases h with h | h
        · subst h; exact ⟨hu, rfl⟩
        · subst h; exact ⟨by rw [Fin.rev_rev]; exact hu.symm, (cJ_rev _ _ _).symm⟩
      have h3 := hv this.1
      rw [this.2]; constructor
      · intro h; exact h.elim
      · intro h; exact absurd h h3
    · simp

lemma G_update (v : Fin n) :
    G (Function.update r i v)
      = if v ∈ F0 r i then ((H0 r i).card : ℚ) / (F0 r i).card
        else if v ∈ S0 r i then ((H0 r i).card + 2 : ℚ) / ((F0 r i).card + 2)
        else ((H0 r i).card : ℚ) / ((F0 r i).card + 2) := by
  have h1 := heavy_update (r := r) (i := i) v
  have h2 := free_update (r := r) (i := i) v
  unfold G
  by_cases hF : v ∈ F0 r i
  · have hS : v ∉ S0 r i := by
      simp only [F0, S0, mem_filter, mem_univ, true_and] at hF ⊢
      omega
    rw [ite_eq_right hS, add_zero] at h1
    rw [ite_eq_left hF] at h2 ⊢
    rw [h1, ← h2]; push_cast; rfl
  · rw [ite_eq_right hF] at h2 ⊢
    rw [add_zero] at h2
    split_ifs at h1 ⊢ with hS
    · rw [h1, h2]; push_cast; rfl
    · rw [h1, h2]; push_cast; ring

lemma sum_G_update :
    ∑ u, G (Function.update r i u)
      = (F0 r i).card * (((H0 r i).card : ℚ) / (F0 r i).card)
        + (S0 r i).card * (((H0 r i).card + 2 : ℚ) / ((F0 r i).card + 2))
        + (n - (F0 r i).card - (S0 r i).card) * (((H0 r i).card : ℚ) / ((F0 r i).card + 2)) := by
  simp only [G_update]
  set a := ((H0 r i).card : ℚ) / (F0 r i).card
  set b := ((H0 r i).card + 2 : ℚ) / ((F0 r i).card + 2)
  set c := ((H0 r i).card : ℚ) / ((F0 r i).card + 2)
  have hd : ∀ u, u ∈ S0 r i → u ∉ F0 r i := by
    intro u hu
    simp only [F0, S0, mem_filter, mem_univ, true_and] at hu ⊢
    omega
  have : ∀ u : Fin n, (if u ∈ F0 r i then a else if u ∈ S0 r i then b else c)
      = c + (if u ∈ F0 r i then a - c else 0) + (if u ∈ S0 r i then b - c else 0) := by
    intro u
    by_cases h1 : u ∈ F0 r i
    · have h2 : u ∉ S0 r i := fun h => hd u h h1
      simp [h1, h2]
    · by_cases h2 : u ∈ S0 r i <;> simp [h1, h2]
  simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_mem,
    univ_inter]
  ring

/-- One coordinate raises `G` by at most `2 / n` above the average. -/
lemma local_bound (hn : 2 * d ≤ n) (v : Fin n) :
    n * G (Function.update r i v) - ∑ u, G (Function.update r i u) ≤ 2 := by
  obtain ⟨c1, c2, c3⟩ := counts r i hn
  rw [sum_G_update, G_update]
  have c1' : (n : ℚ) ≤ (F0 r i).card + (S0 r i).card + (H0 r i).card + 1 := by exact_mod_cast c1
  have c2' : ((F0 r i).card + (S0 r i).card + (H0 r i).card : ℚ) ≤ n := by exact_mod_cast c2
  have c3' : ((H0 r i).card : ℚ) ≤ (F0 r i).card := by exact_mod_cast c3.le
  have hx : (0 : ℚ) < (F0 r i).card := by exact_mod_cast (Nat.zero_le _).trans_lt c3
  have hy : (0 : ℚ) ≤ (S0 r i).card := by positivity
  have hh : (0 : ℚ) ≤ (H0 r i).card := by positivity
  generalize ((F0 r i).card : ℚ) = x at *
  generalize ((S0 r i).card : ℚ) = y at *
  generalize ((H0 r i).card : ℚ) = h at *
  generalize (n : ℚ) = N at *
  have hx2 : 0 < x + 2 := by linarith
  split_ifs
  · have e : N * (h / x) - (x * (h / x) + y * ((h + 2) / (x + 2)) + (N - x - y) * (h / (x + 2)))
        = 2 * ((N - x) * (h / x) - y) / (x + 2) := by field_simp; ring
    rw [e, div_le_iff₀ hx2]
    have h1 : h / x ≤ 1 := (div_le_one hx).2 c3'
    have h2 : (N - x) * (h / x) ≤ (N - x) * 1 := by
      refine mul_le_mul_of_nonneg_left h1 ?_; linarith
    linarith
  · have e : N * ((h + 2) / (x + 2)) - (x * (h / x) + y * ((h + 2) / (x + 2)) + (N - x - y) * (h / (x + 2)))
        = 2 * (N - h - y) / (x + 2) := by field_simp; ring
    rw [e, div_le_iff₀ hx2]; linarith
  · have e : N * (h / (x + 2)) - (x * (h / x) + y * ((h + 2) / (x + 2)) + (N - x - y) * (h / (x + 2)))
        = -(2 * (h + y)) / (x + 2) := by field_simp; ring
    rw [e, div_le_iff₀ hx2]; linarith

end

end HJ
