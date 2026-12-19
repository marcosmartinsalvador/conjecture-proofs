import conjectures.tripartite_odd.Lift

/-!
# Edge vectors, legal vectors, and signed sums of words (PROOF.md, sections 2 and 4)

An edge vector on a set `α` of labels is a function `α → α → ℤ`, symmetric and zero on pairs
in the same part. `cntZ L w` is the edge vector of a closed word `w` of length `L`.
-/

open Finset

namespace TripartiteOdd

/-- Signs as integers: `false` is `+1`, `true` is `-1`. -/
def sgnZ {α : Type} (σ : α → α → Bool) (a b : α) : ℤ := if σ a b then -1 else 1

section generic

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A legal edge vector: balanced at every label, with equal totals to parts 1 and 2 at every
label of part 0, and with total on the pair (1,2) equal to `2k - 1` times the total on the
pair (0,1). -/
structure GLegal (gp : α → Fin 3) (sg : α → α → ℤ) (k : ℕ) (E : α → α → ℤ) : Prop where
  sym : ∀ x y, E x y = E y x
  supp : ∀ x y, gp x = gp y → E x y = 0
  bal : ∀ x, ∑ y, sg x y * E x y = 0
  arow : ∀ x, gp x = 0 →
    ∑ y, (if gp y = 1 then E x y else 0) = ∑ y, (if gp y = 2 then E x y else 0)
  glob : ∑ x, ∑ y, (if gp x = 1 ∧ gp y = 2 then E x y else 0) =
    (2 * (k : ℤ) - 1) * ∑ x, ∑ y, (if gp x = 0 ∧ gp y = 1 then E x y else 0)

/-- The norm: the sum of the absolute values over all ordered pairs (so every unordered pair
is counted twice). -/
def nrm (E : α → α → ℤ) : ℕ := ∑ x, ∑ y, (E x y).natAbs

/-- The edge vector of a closed word. -/
def cntZ (L : ℕ) (w : ℕ → α) : α → α → ℤ := fun x y => (ecnt L w x y : ℤ)

/-- The edge vector with a single edge `{x, y}`. -/
def eU (x y : α) : α → α → ℤ := fun a b => (edge x y a b : ℤ)

private theorem vec_ite_lin (P : Prop) [Decidable P] (a b u v : ℤ) :
    (if P then a * u + b * v else 0) = a * (if P then u else 0) + b * (if P then v else 0) := by
  split_ifs <;> simp

private theorem vec_lin {gp : α → Fin 3} {sg : α → α → ℤ} {k : ℕ} {E F : α → α → ℤ}
    (hE : GLegal gp sg k E) (hF : GLegal gp sg k F) (a b : ℤ) :
    GLegal gp sg k (fun x y => a * E x y + b * F x y) where
  sym x y := by simp only [hE.sym x y, hF.sym x y]
  supp x y h := by simp only [hE.supp x y h, hF.supp x y h, mul_zero, add_zero]
  bal x := by
    have h1 := hE.bal x
    have h2 := hF.bal x
    calc ∑ y, sg x y * (a * E x y + b * F x y)
        = a * ∑ y, sg x y * E x y + b * ∑ y, sg x y * F x y := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl (fun y _ => by ring)
      _ = 0 := by rw [h1, h2]; ring
  arow x hx := by
    simp only [vec_ite_lin, sum_add_distrib, ← mul_sum]
    rw [hE.arow x hx, hF.arow x hx]
  glob := by
    simp only [vec_ite_lin, sum_add_distrib, ← mul_sum]
    rw [hE.glob, hF.glob]
    ring

theorem GLegal.zero (gp : α → Fin 3) (sg : α → α → ℤ) (k : ℕ) :
    GLegal gp sg k (fun _ _ => 0) := by
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => by simp, fun _ _ => by simp, by simp⟩

theorem GLegal.add {gp : α → Fin 3} {sg : α → α → ℤ} {k : ℕ} {E F : α → α → ℤ}
    (hE : GLegal gp sg k E) (hF : GLegal gp sg k F) :
    GLegal gp sg k (fun x y => E x y + F x y) := by
  have := vec_lin hE hF 1 1
  simpa only [one_mul] using this

theorem GLegal.sub {gp : α → Fin 3} {sg : α → α → ℤ} {k : ℕ} {E F : α → α → ℤ}
    (hE : GLegal gp sg k E) (hF : GLegal gp sg k F) :
    GLegal gp sg k (fun x y => E x y - F x y) := by
  have := vec_lin hE hF 1 (-1)
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using this

theorem GLegal.smul {gp : α → Fin 3} {sg : α → α → ℤ} {k : ℕ} {E : α → α → ℤ}
    (hE : GLegal gp sg k E) (c : ℤ) : GLegal gp sg k (fun x y => c * E x y) := by
  have := vec_lin hE hE c 0
  simpa only [zero_mul, add_zero] using this

theorem GLegal.sum {ι : Type} {gp : α → Fin 3} {sg : α → α → ℤ} {k : ℕ} (s : Finset ι)
    (f : ι → α → α → ℤ) (h : ∀ i ∈ s, GLegal gp sg k (f i)) :
    GLegal gp sg k (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GLegal.zero gp sg k
  | insert a s ha ih =>
    have h1 := (h a (mem_insert_self a s)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
    simpa only [sum_insert ha] using h1

theorem nrm_add_le (E F : α → α → ℤ) : nrm (fun x y => E x y + F x y) ≤ nrm E + nrm F := by
  unfold nrm
  rw [← sum_add_distrib]
  refine sum_le_sum (fun x _ => ?_)
  rw [← sum_add_distrib]
  exact sum_le_sum (fun y _ => Int.natAbs_add_le _ _)

theorem nrm_sub_le (E F : α → α → ℤ) : nrm (fun x y => E x y - F x y) ≤ nrm E + nrm F := by
  unfold nrm
  rw [← sum_add_distrib]
  refine sum_le_sum (fun x _ => ?_)
  rw [← sum_add_distrib]
  exact sum_le_sum (fun y _ => Int.natAbs_sub_le _ _)

theorem nrm_smul (c : ℤ) (E : α → α → ℤ) : nrm (fun x y => c * E x y) = c.natAbs * nrm E := by
  unfold nrm
  simp only [Int.natAbs_mul, mul_sum]

theorem nrm_sum_le {ι : Type} (s : Finset ι) (f : ι → α → α → ℤ) :
    nrm (fun x y => ∑ i ∈ s, f i x y) ≤ ∑ i ∈ s, nrm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (nrm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem vec_edge_split {u v : α} (huv : u ≠ v) (x y : α) :
    (edge u v x y : ℤ) = (if x = u then (if y = v then 1 else 0) else 0) +
      (if x = v then (if y = u then 1 else 0) else 0) := by
  unfold edge
  by_cases h1 : x = u <;> by_cases h2 : y = v <;> by_cases h3 : x = v <;> by_cases h4 : y = u <;>
    simp_all [eq_comm]

private theorem vec_edge_le (u v : α) : ∑ x, ∑ y, edge u v x y ≤ 2 := by
  by_cases huv : u = v
  · subst huv
    have : ∀ x y, edge u u x y = if x = u then (if y = u then 1 else 0) else 0 := by
      intro x y; unfold edge
      by_cases h1 : x = u <;> by_cases h2 : y = u <;> simp_all [eq_comm]
    simp [this]
  · have : ∀ x y, (edge u v x y : ℤ) = _ := vec_edge_split huv
    have h2 : (∑ x, ∑ y, (edge u v x y : ℤ)) = 2 := by
      simp only [this, sum_add_distrib]
      simp
    have : ((∑ x, ∑ y, edge u v x y : ℕ) : ℤ) = 2 := by push_cast; exact h2
    omega

theorem vec_cntZ_eq (L : ℕ) (w : ℕ → α) (x y : α) :
    cntZ L w x y = ∑ i ∈ range L, (edge (w i) (w (i + 1)) x y : ℤ) := by
  unfold cntZ ecnt
  push_cast
  rfl

theorem nrm_cntZ_le (L : ℕ) (w : ℕ → α) : nrm (cntZ L w) ≤ 2 * L := by
  unfold nrm cntZ ecnt
  simp only [Int.natAbs_natCast]
  calc ∑ x, ∑ y, ∑ i ∈ range L, edge (w i) (w (i + 1)) x y
      = ∑ x, ∑ i ∈ range L, ∑ y, edge (w i) (w (i + 1)) x y :=
        sum_congr rfl (fun x _ => sum_comm)
    _ = ∑ i ∈ range L, ∑ x, ∑ y, edge (w i) (w (i + 1)) x y := sum_comm
    _ ≤ ∑ i ∈ range L, 2 := sum_le_sum (fun i _ => vec_edge_le _ _)
    _ = 2 * L := by simp [mul_comm]

theorem cntZ_symm (L : ℕ) (w : ℕ → α) (x y : α) : cntZ L w x y = cntZ L w y x := by
  unfold cntZ
  rw [ecnt_comm]

/-- A turning word has no side inside a part. -/
theorem cntZ_supp {gp : α → Fin 3} {σ : α → α → Bool} {L : ℕ} {w : ℕ → α}
    (ht : Turning gp σ w) (x y : α) (h : gp x = gp y) : cntZ L w x y = 0 := by
  unfold cntZ ecnt
  rw [sum_eq_zero]
  · rfl
  intro i _
  have := (ht i).1
  unfold edge
  split_ifs with hc
  · exfalso
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at this; exact this h
    · rw [h1, h2] at this; exact this h.symm
  · rfl

private theorem vec_row {u v : α} (huv : u ≠ v) (x : α) (g : α → ℤ) :
    ∑ y, g y * (edge u v x y : ℤ) =
      (if x = u then g v else 0) + (if x = v then g u else 0) := by
  simp only [vec_edge_split huv, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem vec_sgn_cancel (σ : α → α → Bool) (x a b : α) (h : σ x a ≠ σ x b) :
    sgnZ σ x a + sgnZ σ x b = 0 := by
  unfold sgnZ
  revert h
  cases σ x a <;> cases σ x b <;> decide

/-- The edge vector of a turning closed word is balanced at every label. -/
theorem cntZ_bal {gp : α → Fin 3} {σ : α → α → Bool} {L : ℕ} {w : ℕ → α}
    (hp : Per L w) (ht : Turning gp σ w) (x : α) :
    ∑ y, sgnZ σ x y * cntZ L w x y = 0 := by
  have hne : ∀ i, w i ≠ w (i + 1) := fun i h => (ht i).1 (by rw [h])
  simp only [vec_cntZ_eq, mul_sum]
  rw [sum_comm]
  simp only [vec_row (hne _), sum_add_distrib]
  have hs := sum_range_shift (ℓ := L)
    (fun i => if x = w i then sgnZ σ x (w (i + 1)) else 0)
    (fun i => by rw [hp i, Nat.add_right_comm i L 1, hp (i + 1)]) 1
  rw [← hs, ← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  by_cases hx : x = w (i + 1)
  · subst hx
    simp only [↓reduceIte]
    rw [show i + 1 + 1 = i + 2 by omega, add_comm]
    exact vec_sgn_cancel σ _ _ _ (ht i).2
  · simp only [hx, ↓reduceIte, add_zero]

private theorem vec_ite_sum {ι : Type} (P : Prop) [Decidable P] (s : Finset ι) (f : ι → ℤ) :
    (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, (if P then f i else 0) := by
  split_ifs <;> simp

private theorem vec_row_pred {u v : α} (huv : u ≠ v) (x : α) (P : α → Prop) [DecidablePred P] :
    ∑ y, (if P y then (edge u v x y : ℤ) else 0) =
      (if x = u then (if P v then 1 else 0) else 0) +
        (if x = v then (if P u then 1 else 0) else 0) := by
  have := vec_row huv x (fun y => if P y then 1 else 0)
  rw [← this]
  refine sum_congr rfl (fun y _ => ?_)
  split_ifs <;> simp

private theorem vec_pair {u v : α} (huv : u ≠ v) (Q : α → α → Prop)
    [∀ x y, Decidable (Q x y)] :
    ∑ x, ∑ y, (if Q x y then (edge u v x y : ℤ) else 0) =
      (if Q u v then 1 else 0) + (if Q v u then 1 else 0) := by
  simp only [vec_row_pred huv _ (Q _), sum_add_distrib]
  simp

private theorem vec_split3 (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (2 * (k + 1) + 1), f i =
      f 0 + ∑ j ∈ range (2 * k + 1), f (j + 1) + f (2 * k + 2) := by
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ',
    show 2 * k + 1 + 1 = 2 * k + 2 by omega]
  ring

private theorem vec_fin3 (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (if a = 1 ∧ b = 2 then (1 : ℤ) else 0) + (if b = 1 ∧ a = 2 then 1 else 0) = 1 := by
  revert ha hb hab
  fin_cases a <;> fin_cases b <;> decide

/-- The edge vector of a turning closed word of length `2k + 1` that is in part 0 exactly at
the positions `0, L, 2L, …`, between a label of part 1 and a label of part 2, is legal. -/
theorem word_glegal (gp : α → Fin 3) (σ : α → α → Bool) (k : ℕ) (hk : 1 ≤ k) (w : ℕ → α)
    (hp : Per (2 * k + 1) w) (ht : Turning gp σ w)
    (h0 : ∀ i, gp (w i) = 0 ↔ i % (2 * k + 1) = 0)
    (hn : (gp (w 1) = 1 ∧ gp (w (2 * k)) = 2) ∨ (gp (w 1) = 2 ∧ gp (w (2 * k)) = 1)) :
    GLegal gp (sgnZ σ) k (cntZ (2 * k + 1) w) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hne : ∀ i, w i ≠ w (i + 1) := fun i h => (ht i).1 (by rw [h])
  have hpart : ∀ i, i < 2 * (k + 1) + 1 → (gp (w i) = 0 ↔ i = 0) := by
    intro i hi
    rw [h0, Nat.mod_eq_of_lt hi]
  have hg0 : gp (w 0) = 0 := (hpart 0 (by omega)).2 rfl
  have hwN : w (2 * k + 2 + 1) = w 0 := by
    rw [show 2 * k + 2 + 1 = 0 + (2 * (k + 1) + 1) by ring, hp 0]
  have hmid : ∀ j, j < 2 * k + 1 → gp (w (j + 1)) ≠ 0 ∧ gp (w (j + 1 + 1)) ≠ 0 := by
    intro j hj
    exact ⟨fun h => by have := (hpart (j + 1) (by omega)).1 h; omega,
      fun h => by have := (hpart (j + 1 + 1) (by omega)).1 h; omega⟩
  have hg1 : gp (w 1) ≠ 0 := (hmid 0 (by omega)).1
  have hgL : gp (w (2 * k + 2)) ≠ 0 := by
    have := (hmid (2 * k) (by omega)).2
    rwa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at this
  have hn' : (gp (w 1) = 1 ∧ gp (w (2 * k + 2)) = 2) ∨
      (gp (w 1) = 2 ∧ gp (w (2 * k + 2)) = 1) := by
    rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at hn
  -- global counts
  have hglob : ∀ (Q : α → α → Prop) [∀ x y, Decidable (Q x y)],
      ∑ x, ∑ y, (if Q x y then cntZ (2 * (k + 1) + 1) w x y else 0) =
        ∑ i ∈ range (2 * (k + 1) + 1),
          ((if Q (w i) (w (i + 1)) then 1 else 0) + (if Q (w (i + 1)) (w i) then 1 else 0)) := by
    intro Q _
    simp only [vec_cntZ_eq, vec_ite_sum]
    simp_rw [Finset.sum_comm (s := (univ : Finset α)) (t := range (2 * (k + 1) + 1))]
    exact sum_congr rfl (fun i _ => vec_pair (hne i) Q)
  -- row counts at a label of part 0
  have hrow : ∀ (x : α), gp x = 0 → ∀ (P : α → Prop) [DecidablePred P],
      ∑ y, (if P y then cntZ (2 * (k + 1) + 1) w x y else 0) =
        if x = w 0 then (if P (w 1) then 1 else 0) + (if P (w (2 * k + 2)) then 1 else 0)
        else 0 := by
    intro x hx P _
    simp only [vec_cntZ_eq, vec_ite_sum]
    rw [sum_comm]
    simp only [vec_row_pred (hne _)]
    rw [vec_split3]
    have hm : ∑ j ∈ range (2 * k + 1),
        ((if x = w (j + 1) then (if P (w (j + 1 + 1)) then (1 : ℤ) else 0) else 0) +
          (if x = w (j + 1 + 1) then (if P (w (j + 1)) then 1 else 0) else 0)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := hmid j (mem_range.1 hj)
      have e1 : x ≠ w (j + 1) := fun h => this.1 (h ▸ hx)
      have e2 : x ≠ w (j + 1 + 1) := fun h => this.2 (h ▸ hx)
      simp only [e1, e2, ↓reduceIte, add_zero]
    rw [hm]
    have e1 : x ≠ w (0 + 1) := fun h => hg1 (h ▸ hx)
    have e2 : x ≠ w (2 * k + 2) := fun h => hgL (h ▸ hx)
    rw [hwN]
    simp only [e1, e2, ↓reduceIte, add_zero, zero_add]
    split_ifs <;> simp
  refine ⟨cntZ_symm _ w, cntZ_supp ht, cntZ_bal hp ht, ?_, ?_⟩
  · intro x hx
    rw [hrow x hx (fun y => gp y = 1), hrow x hx (fun y => gp y = 2)]
    rcases hn' with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
  · rw [hglob (fun x y => gp x = 1 ∧ gp y = 2), hglob (fun x y => gp x = 0 ∧ gp y = 1),
      vec_split3, vec_split3]
    have m1 : ∑ j ∈ range (2 * k + 1),
        ((if gp (w (j + 1)) = 1 ∧ gp (w (j + 1 + 1)) = 2 then (1 : ℤ) else 0) +
          (if gp (w (j + 1 + 1)) = 1 ∧ gp (w (j + 1)) = 2 then 1 else 0)) = 2 * k + 1 := by
      rw [sum_congr rfl (g := fun _ => (1 : ℤ))]
      · simp
      intro j hj
      have := hmid j (mem_range.1 hj)
      exact vec_fin3 _ _ this.1 this.2 (ht (j + 1)).1
    have m2 : ∑ j ∈ range (2 * k + 1),
        ((if gp (w (j + 1)) = 0 ∧ gp (w (j + 1 + 1)) = 1 then (1 : ℤ) else 0) +
          (if gp (w (j + 1 + 1)) = 0 ∧ gp (w (j + 1)) = 1 then 1 else 0)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := hmid j (mem_range.1 hj)
      simp [this.1, this.2]
    simp only [m1, m2, hwN, hg0, zero_add]
    rcases hn' with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b] <;> ring

end generic

/-- A lift of a closed walk on types: a closed word on labels with the same types and no
repeated label. -/
def IsLift (m L : ℕ) (e : ℕ → Ty) (w : ℕ → Lab m) : Prop :=
  Per L w ∧ (∀ i, (w i).1 = e i) ∧ ∀ i j, i < L → j < L → w i = w j → i = j

/-- The part of a label. -/
def lp {m : ℕ} (x : Lab m) : Fin 3 := tp x.1

/-- The sign that label `x` gives label `y`: it depends on the types only. -/
def lsig {m : ℕ} (σ : Ty → Ty → Bool) (x y : Lab m) : Bool := σ x.1 y.1

/-- `E` is a signed sum of at most `n` words taken from `W`. -/
def Gen {m : ℕ} (L : ℕ) (W : (ℕ → Lab m) → Prop) (n : ℕ) (E : Lab m → Lab m → ℤ) : Prop :=
  ∃ p q : List (ℕ → Lab m), (∀ w ∈ p, W w) ∧ (∀ w ∈ q, W w) ∧ p.length + q.length ≤ n ∧
    ∀ x y, E x y = (p.map fun w => cntZ L w x y).sum - (q.map fun w => cntZ L w x y).sum

section gen

variable {m : ℕ} {L : ℕ} {W : (ℕ → Lab m) → Prop}

theorem Gen.zero : Gen L W 0 (fun _ _ => 0) := by
  exact ⟨[], [], by simp, by simp, by simp, fun _ _ => by simp⟩

theorem Gen.mono {n n' : ℕ} {E : Lab m → Lab m → ℤ} (h : Gen L W n E) (hn : n ≤ n') :
    Gen L W n' E := by
  obtain ⟨p, q, hp, hq, hl, he⟩ := h
  exact ⟨p, q, hp, hq, hl.trans hn, he⟩

theorem Gen.congr {n : ℕ} {E F : Lab m → Lab m → ℤ} (h : Gen L W n E)
    (hEF : ∀ x y, F x y = E x y) : Gen L W n F := by
  obtain ⟨p, q, hp, hq, hl, he⟩ := h
  exact ⟨p, q, hp, hq, hl, fun x y => by rw [hEF, he]⟩

theorem Gen.word {w : ℕ → Lab m} (hw : W w) : Gen L W 1 (cntZ L w) := by
  refine ⟨[w], [], by simpa using hw, by simp, by simp, fun x y => by simp⟩

theorem Gen.add {n n' : ℕ} {E F : Lab m → Lab m → ℤ} (hE : Gen L W n E) (hF : Gen L W n' F) :
    Gen L W (n + n') (fun x y => E x y + F x y) := by
  obtain ⟨p, q, hp, hq, hl, he⟩ := hE
  obtain ⟨p', q', hp', hq', hl', he'⟩ := hF
  refine ⟨p ++ p', q ++ q', ?_, ?_, ?_, fun x y => ?_⟩
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact hp w h
    · exact hp' w h
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact hq w h
    · exact hq' w h
  · simp only [List.length_append]
    omega
  · simp only [List.map_append, List.sum_append, he, he']
    ring

theorem Gen.neg {n : ℕ} {E : Lab m → Lab m → ℤ} (hE : Gen L W n E) :
    Gen L W n (fun x y => - E x y) := by
  obtain ⟨p, q, hp, hq, hl, he⟩ := hE
  exact ⟨q, p, hq, hp, by omega, fun x y => by show -E x y = _; rw [he]; ring⟩

theorem Gen.sub {n n' : ℕ} {E F : Lab m → Lab m → ℤ} (hE : Gen L W n E) (hF : Gen L W n' F) :
    Gen L W (n + n') (fun x y => E x y - F x y) := by
  exact (hE.add hF.neg).congr (fun x y => by ring)

private theorem vec_gen_nsmul {n : ℕ} {E : Lab m → Lab m → ℤ} (hE : Gen L W n E) (c : ℕ) :
    Gen L W (c * n) (fun x y => (c : ℤ) * E x y) := by
  induction c with
  | zero => exact (Gen.zero (L := L) (W := W)).congr (fun x y => by simp) |>.mono (by simp)
  | succ c ih =>
    have := ih.add hE
    rw [show c * n + n = (c + 1) * n by ring] at this
    exact this.congr (fun x y => by push_cast; ring)

theorem Gen.smul {n : ℕ} {E : Lab m → Lab m → ℤ} (hE : Gen L W n E) (c : ℤ) :
    Gen L W (c.natAbs * n) (fun x y => c * E x y) := by
  obtain ⟨c, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · simpa using vec_gen_nsmul hE c
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact (vec_gen_nsmul hE c).neg.congr (fun x y => by ring)

theorem Gen.sum {ι : Type} (s : Finset ι) (n : ι → ℕ) (f : ι → Lab m → Lab m → ℤ)
    (h : ∀ i ∈ s, Gen L W (n i) (f i)) :
    Gen L W (∑ i ∈ s, n i) (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Gen.zero (L := L) (W := W)).congr (fun x y => by simp) |>.mono (by simp)
  | insert a s ha ih =>
    have h1 := (h a (mem_insert_self a s)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
    rw [sum_insert ha]
    exact h1.congr (fun x y => by rw [sum_insert ha])

end gen

end TripartiteOdd
