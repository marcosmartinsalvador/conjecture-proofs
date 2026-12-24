import conjectures.simple_symmetric_venn.Walk

/-! The primes 2, 3, 5 and 7: explicit walks. -/

namespace SymmVenn

section
variable {α : Type*} [DecidableEq α]

/-- Swap the places `k` and `k + 1`. -/
def sw : ℕ → List α → List α
  | 0, a :: b :: Z => b :: a :: Z
  | k + 1, a :: Z => a :: sw k Z
  | _, l => l

/-- The set this swap creates. -/
def cre : ℕ → List α → Finset α
  | 0, _ :: b :: _ => {b}
  | k + 1, a :: Z => insert a (cre k Z)
  | _, _ => ∅

/-- The order at the end of a list of swaps. -/
def fin : List α → List ℕ → List α
  | l, [] => l
  | l, k :: ks => fin (sw k l) ks

/-- The sets a list of swaps creates. -/
def crs : List α → List ℕ → List (Finset α)
  | _, [] => []
  | l, k :: ks => cre k l :: crs (sw k l) ks

lemma step_sw (k : ℕ) (l : List α) (h : k + 2 ≤ l.length) : Step l (sw k l) (cre k l) := by
  induction k generalizing l with
  | zero =>
    match l, h with
    | a :: b :: Z, _ => exact ⟨[], a, b, Z, rfl, rfl, by simp [cre]⟩
  | succ k ih =>
    match l, h with
    | a :: Z, h =>
      obtain ⟨X, u, v, W, e1, e2, e3⟩ := ih Z (by simp at h; omega)
      refine ⟨a :: X, u, v, W, by rw [e1]; rfl, by simp only [sw, e2]; rfl, ?_⟩
      simp only [cre, e3, List.toFinset_cons]
      rw [Finset.insert_comm]

omit [DecidableEq α] in
lemma length_sw (k : ℕ) (l : List α) : (sw k l).length = l.length := by
  induction k generalizing l with
  | zero => rcases l with _ | ⟨a, _ | ⟨b, Z⟩⟩ <;> rfl
  | succ k ih =>
    rcases l with _ | ⟨a, Z⟩
    · rfl
    · simp [sw, ih]

lemma path_crs (l : List α) (ks : List ℕ) (h : ∀ k ∈ ks, k + 2 ≤ l.length) : Path l (fin l ks) (crs l ks) := by
  induction ks generalizing l with
  | nil => exact .nil _
  | cons k ks ih =>
    exact .cons (step_sw k l (h k (by simp))) (ih _ fun j hj => by rw [length_sw]; exact h j (by simp [hj]))

end

/-- A list of swaps that can be checked by computation. -/
lemma sweep_of_swaps {n : ℕ} [NeZero n] (l : List (ZMod n)) (c : ZMod n) (ks : List ℕ) (h0 : ∀ k ∈ ks, k + 2 ≤ l.length)
    (h1 : fin l ks = l.map (Equiv.addRight c)) (hl : l.Nodup) (hm : ∀ x, x ∈ l) (hc : IsUnit c) (hA : (crs l ks).Nodup)
    (hA' : 0 < (crs l ks).length)
    (hS : ∀ S : Finset (ZMod n), S.Nonempty → S ≠ Finset.univ →
      ∃ j, shift j S ∈ crs l ks ∧ ∀ i, shift i S ∈ crs l ks → i = j) : ∃ m, 0 < m ∧ Nonempty (Sweep n m) :=
  ⟨_, hA', sweep_of_path hl hm hc (h1 ▸ path_crs l ks h0) hA (List.length_pos_iff.1 hA') hS⟩

lemma sweep_two : ∃ m, 0 < m ∧ Nonempty (Sweep 2 m) :=
  sweep_of_swaps [0, 1] 1 [0] (by decide) (by decide) (by decide) (by decide) isUnit_one (by decide) (by decide)
    (by decide +kernel)

lemma sweep_three : ∃ m, 0 < m ∧ Nonempty (Sweep 3 m) :=
  sweep_of_swaps [0, 1, 2] 1 [0, 1] (by decide) (by decide) (by decide) (by decide) isUnit_one (by decide) (by decide)
    (by decide +kernel)

lemma sweep_five : ∃ m, 0 < m ∧ Nonempty (Sweep 5 m) :=
  sweep_of_swaps [0, 1, 2, 3, 4] 1 [0, 2, 1, 2, 1, 3] (by decide) (by decide) (by decide) (by decide) isUnit_one
    (by decide +kernel) (by decide) (by decide +kernel)

lemma sweep_seven : ∃ m, 0 < m ∧ Nonempty (Sweep 7 m) :=
  sweep_of_swaps [0, 1, 2, 3, 4, 5, 6] 1 [0, 2, 1, 3, 2, 4, 3, 2, 1, 3, 4, 3, 2, 1, 2, 4, 3, 5] (by decide) (by decide)
    (by decide) (by decide) isUnit_one (by decide +kernel) (by decide) (by decide +kernel)

end SymmVenn
