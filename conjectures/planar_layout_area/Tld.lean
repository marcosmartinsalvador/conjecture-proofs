import conjectures.planar_layout_area.Gem

/-! The network as a rectangle cut into tiles: one tile for each edge. Nodes have heights `h`, faces have positions `F` from left to right. A cell lies in at most one tile. -/

noncomputable section

namespace PlanarLayout

open Classical Finset

variable {X : Type*} [Fintype X] {S : Gem X} {h : X → ℤ} {F : Fin 3 → X → ℤ} {bat : X → Prop}

namespace Gem

/-- `F j` is the position of the face at `x` that does not touch the edge of colour `j`; `bat` are the two ends of a battery, always an edge of colour 2. -/
structure Tld (S : Gem X) (h : X → ℤ) (F : Fin 3 → X → ℤ) (bat : X → Prop) : Prop where
  inv : ∀ j k x, j ≠ k → F j (S.m k x) = F j x
  bs : ∀ x, bat (S.m 2 x) ↔ bat x
  live : ∀ k x, ¬(k = 2 ∧ bat x) → 0 < S.sg x * (F (k + 2) x - F (k + 1) x) * (h x - h (S.m k x))
  rev : ∀ x, bat x → S.sg x * (F (2 + 2) x - F (2 + 1) x) * (h x - h (S.m 2 x)) < 0
  uq : ∀ x y i, bat x → bat y → (min (F (2 + 1) x) (F (2 + 2) x) ≤ i ∧ i < max (F (2 + 1) x) (F (2 + 2) x)) → (min (F (2 + 1) y) (F (2 + 2) y) ≤ i ∧ i < max (F (2 + 1) y) (F (2 + 2) y)) → y = x ∨ y = S.m 2 x

/-- the columns of an edge -/
def col (F : Fin 3 → X → ℤ) (k : Fin 3) (x : X) (i : ℤ) : Prop := min (F (k + 1) x) (F (k + 2) x) ≤ i ∧ i < max (F (k + 1) x) (F (k + 2) x)
/-- the rows of an edge -/
def row (S : Gem X) (h : X → ℤ) (k : Fin 3) (x : X) (j : ℤ) : Prop := min (h x) (h (S.m k x)) ≤ j ∧ j < max (h x) (h (S.m k x))
/-- the tile of an edge -/
def tl (S : Gem X) (h : X → ℤ) (F : Fin 3 → X → ℤ) (e : Fin 3 × X) (z : ℤ × ℤ) : Prop := col F e.1 e.2 z.1 ∧ row S h e.1 e.2 z.2

omit [Fintype X] in
theorem Tld.inv1 (T : S.Tld h F bat) (k : Fin 3) (x : X) : F (k + 1) (S.m k x) = F (k + 1) x := T.inv _ _ _ (by fin_cases k <;> decide)
omit [Fintype X] in
theorem Tld.inv2 (T : S.Tld h F bat) (k : Fin 3) (x : X) : F (k + 2) (S.m k x) = F (k + 2) x := T.inv _ _ _ (by fin_cases k <;> decide)

omit [Fintype X] in
theorem Tld.col_m (T : S.Tld h F bat) (k : Fin 3) (x : X) (i : ℤ) : col F k (S.m k x) i ↔ col F k x i := by unfold col; rw [T.inv1, T.inv2]
omit [Fintype X] in
theorem row_m (k : Fin 3) (x : X) (j : ℤ) : row S h k (S.m k x) j ↔ row S h k x j := by unfold row; rw [S.mm, min_comm, max_comm]
omit [Fintype X] in
theorem Tld.tl_m (T : S.Tld h F bat) (k : Fin 3) (x : X) (z : ℤ × ℤ) : tl S h F (k, S.m k x) z ↔ tl S h F (k, x) z := and_congr (T.col_m k x _) (row_m k x _)

/-- the sign with which an edge counts at a cell -/
def tt (S : Gem X) (h : X → ℤ) (F : Fin 3 → X → ℤ) (z : ℤ × ℤ) (k : Fin 3) (x : X) : ℤ :=
  S.sg x * ((if h x ≤ z.2 then 1 else 0) - (if h (S.m k x) ≤ z.2 then 1 else 0)) * ((if F (k + 2) x ≤ z.1 then 1 else 0) - (if F (k + 1) x ≤ z.1 then 1 else 0))

theorem Tld.tt_sum (T : S.Tld h F bat) (z : ℤ × ℤ) : ∑ k, ∑ x, tt S h F z k x = 0 := by
  let b : Fin 3 → X → ℤ := fun j x => if F j x ≤ z.1 then 1 else 0
  let a : X → ℤ := fun x => if h x ≤ z.2 then 1 else 0
  have h1 : ∀ k, ∑ x, tt S h F z k x = 2 * ∑ x, S.sg x * a x * (b (k + 2) x - b (k + 1) x) := by
    intro k
    have e1 : ∑ x, S.sg x * a (S.m k x) * (b (k + 2) x - b (k + 1) x) = - ∑ x, S.sg x * a x * (b (k + 2) x - b (k + 1) x) := by
      rw [← (inv_bij (S := S) k).sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [b, S.mm, S.sm, T.inv1, T.inv2]; ring
    have e2 : ∀ x, tt S h F z k x = S.sg x * a x * (b (k + 2) x - b (k + 1) x) - S.sg x * a (S.m k x) * (b (k + 2) x - b (k + 1) x) := fun x => by
      unfold tt; simp only [a, b]; ring
    simp_rw [e2]
    rw [Finset.sum_sub_distrib, e1]; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ x, ∑ k : Fin 3, S.sg x * a x * (b (k + 2) x - b (k + 1) x) = 0 := by
    intro x
    rw [← Finset.mul_sum, Fin.sum_univ_three]
    have : b (0 + 2) x - b (0 + 1) x + (b (1 + 2) x - b (1 + 1) x) + (b (2 + 2) x - b (2 + 1) x) = 0 := by
      change b 2 x - b 1 x + (b 0 x - b 2 x) + (b 1 x - b 0 x) = 0
      ring
    rw [this, mul_zero]
  simp_rw [h2]; simp

/-- the sign rule at one edge -/
theorem ind {s a a' b b' i j : ℤ} (hs : s = 1 ∨ s = -1) : (0 < s * (b' - b) * (a - a') → s * ((if a ≤ j then 1 else 0) - (if a' ≤ j then 1 else 0)) * ((if b' ≤ i then 1 else 0) - (if b ≤ i then 1 else 0)) =
      (if (min b b' ≤ i ∧ i < max b b') ∧ min a a' ≤ j ∧ j < max a a' then 1 else 0)) ∧
    (s * (b' - b) * (a - a') < 0 → s * ((if a ≤ j then 1 else 0) - (if a' ≤ j then 1 else 0)) * ((if b' ≤ i then 1 else 0) - (if b ≤ i then 1 else 0)) =
      -(if (min b b' ≤ i ∧ i < max b b') ∧ min a a' ≤ j ∧ j < max a a' then 1 else 0)) := by
  have split : ∀ {s : ℤ}, (0 < s * (b' - b) * (a - a') → (0 < s * (b' - b) ∧ a' < a) ∨ (s * (b' - b) < 0 ∧ a < a')) ∧ (s * (b' - b) * (a - a') < 0 → (0 < s * (b' - b) ∧ a < a') ∨ (s * (b' - b) < 0 ∧ a' < a)) := by
    intro s
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, by omega⟩
      · right; exact ⟨h1, by omega⟩
    · rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, by omega⟩
      · right; exact ⟨h1, by omega⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hs with rfl | rfl <;> rcases split.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega
  · rcases hs with rfl | rfl <;> rcases split.2 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega

omit [Fintype X] in
theorem Tld.tt_eq (T : S.Tld h F bat) (z : ℤ × ℤ) (k : Fin 3) (x : X) : tt S h F z k x = if tl S h F (k, x) z then (if k = 2 ∧ bat x then -1 else 1) else 0 := by
  unfold tt
  by_cases hb : k = 2 ∧ bat x
  · obtain ⟨rfl, hx⟩ := hb
    rw [(ind (S.s1 x)).2 (T.rev x hx)]
    unfold tl col row
    simp only [hx, and_self, if_true]
    split_ifs <;> rfl
  · rw [(ind (S.s1 x)).1 (T.live k x hb), if_neg hb]
    unfold tl col row
    split_ifs <;> rfl

/-- **A cell lies in at most one tile.** -/
theorem Tld.uniq (T : S.Tld h F bat) {k k' : Fin 3} {x x' : X} {z : ℤ × ℤ} (b1 : ¬(k = 2 ∧ bat x)) (b2 : ¬(k' = 2 ∧ bat x')) (h1 : tl S h F (k, x) z) (h2 : tl S h F (k', x') z) : k' = k ∧ (x' = x ∨ x' = S.m k x) := by
  by_contra hcon
  let A : Finset (Fin 3 × X) := Finset.univ.filter fun e => tl S h F e z ∧ ¬(e.1 = 2 ∧ bat e.2)
  let B : Finset (Fin 3 × X) := Finset.univ.filter fun e => tl S h F e z ∧ (e.1 = 2 ∧ bat e.2)
  have e1 : (A.card : ℤ) - B.card = 0 := by
    rw [← T.tt_sum z, ← Finset.sum_product', Finset.univ_product_univ]
    simp_rw [T.tt_eq]
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp_all
  have e2 : B.card ≤ 2 := by
    by_cases hB : B.Nonempty
    · obtain ⟨⟨k0, x0⟩, h0⟩ := hB
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h0
      obtain ⟨h3, rfl, h5⟩ := h0
      have : B ⊆ {((2 : Fin 3), x0), ((2 : Fin 3), S.m 2 x0)} := by
        rintro ⟨k1, y⟩ hy
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨h6, rfl, h8⟩ := hy
        rcases T.uq x0 y z.1 h5 h8 h3.1 h6.1 with rfl | rfl <;> simp
      exact (Finset.card_le_card this).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.1 hB]; simp
  have b1' : ¬(k = 2 ∧ bat (S.m k x)) := by rintro ⟨rfl, h⟩; exact b1 ⟨rfl, (T.bs x).1 h⟩
  have b2' : ¬(k' = 2 ∧ bat (S.m k' x')) := by rintro ⟨rfl, h⟩; exact b2 ⟨rfl, (T.bs x').1 h⟩
  have h1' := (T.tl_m k x z).2 h1
  have h2' := (T.tl_m k' x' z).2 h2
  have e3 : ({(k, x), (k, S.m k x), (k', x'), (k', S.m k' x')} : Finset (Fin 3 × X)) ⊆ A := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with rfl | rfl | rfl | rfl
    exacts [⟨h1, b1⟩, ⟨h1', b1'⟩, ⟨h2, b2⟩, ⟨h2', b2'⟩]
  have e4 : ({(k, x), (k, S.m k x), (k', x'), (k', S.m k' x')} : Finset (Fin 3 × X)).card = 4 := by
    have n1 := (S.ne k x).symm
    have n2 := (S.ne k' x').symm
    have n3 : ∀ y, k' = k → y = x' → ¬(x = y ∨ S.m k x = y) := by
      rintro y rfl rfl (h | h)
      · exact hcon ⟨rfl, Or.inl h.symm⟩
      · exact hcon ⟨rfl, Or.inr h.symm⟩
    have n4 : k' = k → ¬(x = S.m k' x' ∨ S.m k x = S.m k' x') := by
      rintro rfl (h | h)
      · exact hcon ⟨rfl, Or.inr (by rw [h, S.mm])⟩
      · exact hcon ⟨rfl, Or.inl ((inv_bij _).1 h).symm⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [n2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact n3 _ h3.symm rfl (Or.inr h4)
      · exact n4 h3.symm (Or.inr h4)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact n1 h4
      · exact n3 _ h3.symm rfl (Or.inl h4)
      · exact n4 h3.symm (Or.inl h4)
  have e5 := Finset.card_le_card e3
  rw [e4] at e5
  omega

end Gem

end PlanarLayout
