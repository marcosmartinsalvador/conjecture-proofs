import conjectures.dudeney_round_table.Reduction

/-! The sizes that no family reaches, by tables that Lean checks one by one. -/

namespace DudeneyRoundTable

/-- A list of seatings. -/
theorem Covers.of_table {n D : ℕ} [NeZero n] (t : Fin D → ZMod n → Fin n) (hD : 2 * D = (n - 1) * (n - 2))
    (h1 : ∀ d, Function.Injective (t d))
    (h2 : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → ∃ d, ∃ i : ZMod n, t d i = y ∧
      ((t d (i - 1) = x ∧ t d (i + 1) = z) ∨ (t d (i - 1) = z ∧ t d (i + 1) = x))) : Covers n := by
  have hb : ∀ d, Function.Bijective (t d) := fun d =>
    (Fintype.bijective_iff_injective_and_card _).2 ⟨h1 d, by rw [ZMod.card, Fintype.card_fin]⟩
  refine ⟨Fin n, Fin D, inferInstance, inferInstance, fun d => Equiv.ofBijective _ (hb d), Fintype.card_fin n, ?_, ?_⟩
  · rw [Fintype.card_fin]; exact hD
  · intro x y z a b c
    obtain ⟨d, i, h⟩ := h2 x y z a b c
    exact ⟨d, i, by simpa using h⟩

variable {r : ℕ}

instance (v w : Pt r) : Decidable (U v w) := by
  unfold U; split <;> infer_instance

/-- What Lean checks for a list of `r` matchings. -/
structure Good (r : ℕ) (C : Fin r → Pt r → Pt r) : Prop where
  inv : ∀ j v, C j (C j v) = v
  ne : ∀ j v, C j v ≠ v
  conn : ∀ j v, ∃ k : Fin (r + 1), (fun w => C j (F w))^[k] (some 0) = v ∨ F ((fun w => C j (F w))^[k] (some 0)) = v
  cov : ∀ v w, v ≠ w → U v w → ∃ j, C j v = w
  disj : ∀ i j v, C i v = C j v → i = j
  hit : ∀ j, ∃ v, C j v = A v

/-- The split of a checked list. -/
def Good.split {C : Fin r → Pt r → Pt r} (G : Good r C) : Split r (Fin r) where
  C := C
  inv := G.inv
  ne := G.ne
  cov := G.cov
  conn := by
    intro j R hR hF hM
    have h : ∀ k : ℕ, R (some 0) ((fun w => C j (F w))^[k] (some 0)) := by
      intro k
      induction k with
      | zero => exact hR.refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hR.trans ih (hR.trans (hF _) (hM _))
    have h' : ∀ v, R (some 0) v := by
      intro v
      obtain ⟨k, hk | hk⟩ := G.conn j v
      · rw [← hk]; exact h k
      · rw [← hk]; exact hR.trans (h k) (hF _)
    exact fun v w => hR.trans (hR.symm (h' v)) (h' w)

theorem Good.covers {C : Fin r → Pt r → Pt r} (G : Good r C) : Covers (2 * r + 3) ∧ Covers (2 * r + 2) :=
  ⟨G.split.odd (Fintype.card_fin r) G.disj G.hit, G.split.even (Fintype.card_fin r)⟩

/-- The matching with a given table: point `x` is at index `x`, infinity at index `2r + 1`. -/
def ofT (T : List (List ℕ)) (j : Fin r) (v : Pt r) : Pt r :=
  let i := (T.getD j []).getD (match v with | none => 2 * r + 1 | some a => a.val) 0
  if i = 2 * r + 1 then none else some (i : ZMod (2 * r + 1))

def t6 : Fin 10 → ZMod 6 → Fin 6 := fun d i =>
  Fin.ofNat 6 ((([[0, 5, 3, 2, 4, 1],
    [1, 5, 4, 3, 0, 2],
    [2, 5, 0, 4, 1, 3],
    [3, 5, 1, 0, 2, 4],
    [4, 5, 2, 1, 3, 0],
    [0, 5, 4, 1, 2, 3],
    [1, 5, 0, 2, 3, 4],
    [2, 5, 1, 3, 4, 0],
    [3, 5, 2, 4, 0, 1],
    [4, 5, 3, 0, 1, 2]] : List (List ℕ)).getD d []).getD i.val 0)

theorem raw6 : Covers 6 := Covers.of_table t6 (by norm_num) (by decide +kernel) (by decide +kernel)

def t7 : Fin 15 → ZMod 7 → Fin 7 := fun d i =>
  Fin.ofNat 7 ((([[0, 1, 3, 2, 6, 4, 5],
    [1, 2, 4, 0, 6, 5, 3],
    [2, 0, 5, 1, 6, 3, 4],
    [0, 1, 4, 5, 2, 3, 6],
    [1, 2, 5, 3, 0, 4, 6],
    [2, 0, 3, 4, 1, 5, 6],
    [0, 1, 2, 6, 3, 5, 4],
    [1, 2, 0, 6, 4, 3, 5],
    [2, 0, 1, 6, 5, 4, 3],
    [0, 1, 5, 2, 4, 6, 3],
    [1, 2, 3, 0, 5, 6, 4],
    [2, 0, 4, 1, 3, 6, 5],
    [0, 3, 1, 5, 4, 2, 6],
    [1, 4, 2, 3, 5, 0, 6],
    [2, 5, 0, 4, 3, 1, 6]] : List (List ℕ)).getD d []).getD i.val 0)

theorem raw7 : Covers 7 := Covers.of_table t7 (by norm_num) (by decide +kernel) (by decide +kernel)

def t9 : Fin 28 → ZMod 9 → Fin 9 := fun d i =>
  Fin.ofNat 9 ((([[8, 0, 1, 2, 4, 3, 5, 6, 7],
    [8, 1, 2, 3, 5, 4, 6, 0, 7],
    [8, 2, 3, 4, 6, 5, 0, 1, 7],
    [8, 3, 4, 5, 0, 6, 1, 2, 7],
    [8, 4, 5, 6, 1, 0, 2, 3, 7],
    [8, 5, 6, 0, 2, 1, 3, 4, 7],
    [8, 6, 0, 1, 3, 2, 4, 5, 7],
    [8, 0, 2, 4, 1, 7, 5, 3, 6],
    [8, 1, 3, 5, 2, 7, 6, 4, 0],
    [8, 2, 4, 6, 3, 7, 0, 5, 1],
    [8, 3, 5, 0, 4, 7, 1, 6, 2],
    [8, 4, 6, 1, 5, 7, 2, 0, 3],
    [8, 5, 0, 2, 6, 7, 3, 1, 4],
    [8, 6, 1, 3, 0, 7, 4, 2, 5],
    [8, 0, 3, 6, 5, 1, 7, 2, 4],
    [8, 1, 4, 0, 6, 2, 7, 3, 5],
    [8, 2, 5, 1, 0, 3, 7, 4, 6],
    [8, 3, 6, 2, 1, 4, 7, 5, 0],
    [8, 4, 0, 3, 2, 5, 7, 6, 1],
    [8, 5, 1, 4, 3, 6, 7, 0, 2],
    [8, 6, 2, 5, 4, 0, 7, 1, 3],
    [8, 0, 6, 3, 1, 5, 4, 7, 2],
    [8, 1, 0, 4, 2, 6, 5, 7, 3],
    [8, 2, 1, 5, 3, 0, 6, 7, 4],
    [8, 3, 2, 6, 4, 1, 0, 7, 5],
    [8, 4, 3, 0, 5, 2, 1, 7, 6],
    [8, 5, 4, 1, 6, 3, 2, 7, 0],
    [8, 6, 5, 2, 0, 4, 3, 7, 1]] : List (List ℕ)).getD d []).getD i.val 0)

theorem raw9 : Covers 9 := Covers.of_table t9 (by norm_num) (by decide +kernel) (by decide +kernel)

end DudeneyRoundTable
