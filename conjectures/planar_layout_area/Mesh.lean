import Mathlib

/-!
# From bounded load to disjoint lines

Every lattice point of a coarse picture is replaced by a block of `6 C + 1` by `6 C + 1` grid points. In a block each row and each column belongs to at most one edge.
-/

namespace PlanarLayout.Mesh

/-- The data for drawing with bounded load: `E` edges, `N` nodes. `U e x y`: the edge `e` uses the cell `(x, y)`. -/
structure Dat (E N : Type*) where
  C : ℤ
  U : E → ℤ → ℤ → Prop
  idx : ℤ → ℤ → E → ℤ
  idx_nonneg : ∀ {e x y}, U e x y → 0 ≤ idx x y e
  idx_lt : ∀ {e x y}, U e x y → idx x y e < C
  idx_inj : ∀ {e e' x y}, U e x y → U e' x y → idx x y e = idx x y e' → e = e'
  px : N → ℤ
  py : N → ℤ
  k : N → ℤ
  k_nonneg : ∀ v, 0 ≤ k v
  k_lt : ∀ v, k v < 2 * C
  k_inj : ∀ {v w}, px v = px w → py v = py w → k v = k w → v = w
  right : N → E → Prop
  left : N → E → Prop
  up : N → E → Prop
  down : N → E → Prop
  right_uniq : ∀ {v e e'}, right v e → right v e' → e = e'
  left_uniq : ∀ {v e e'}, left v e → left v e' → e = e'
  up_uniq : ∀ {v e e'}, up v e → up v e' → e = e'
  down_uniq : ∀ {v e e'}, down v e → down v e' → e = e'
  right_U : ∀ {v e}, right v e → U e (px v) (py v)
  left_U : ∀ {v e}, left v e → U e (px v) (py v)
  up_U : ∀ {v e}, up v e → U e (px v) (py v)
  down_U : ∀ {v e}, down v e → U e (px v) (py v)

variable {E N : Type*}

/-- Exchange the two axes. -/
def Dat.swap (D : Dat E N) : Dat E N where
  C := D.C
  U e x y := D.U e y x
  idx x y e := D.idx y x e
  idx_nonneg h := D.idx_nonneg h
  idx_lt h := D.idx_lt h
  idx_inj h h' := D.idx_inj h h'
  px := D.py
  py := D.px
  k := D.k
  k_nonneg := D.k_nonneg
  k_lt := D.k_lt
  k_inj h h' := D.k_inj h' h
  right := D.up
  left := D.down
  up := D.right
  down := D.left
  right_uniq := D.up_uniq
  left_uniq := D.down_uniq
  up_uniq := D.right_uniq
  down_uniq := D.left_uniq
  right_U := D.up_U
  left_U := D.down_U
  up_U := D.right_U
  down_U := D.left_U

/-- the size of a block -/
def Dat.s (D : Dat E N) : ℤ := 6 * D.C + 1

/-- The five kinds of rows in the block `(x, y)`: row `r`, unit piece from column `t` to column `t + 1`. -/
def Dat.Row (D : Dat E N) (e : E) (x y t r : ℤ) : Prop :=
  (D.U e x y ∧ r = D.idx x y e ∧ t < D.s - 1) ∨
  (D.U e x y ∧ r = 3 * D.C + 1 + D.idx x y e ∧ t < D.s - 1) ∨
  (∃ v, D.px v = x ∧ D.py v = y ∧ r = D.C + D.k v ∧ t < D.s - 1 ∧ ((D.C + D.k v ≤ t ∧ D.right v e) ∨ (t < D.C + D.k v ∧ D.left v e))) ∨
  (D.U e x y ∧ D.U e (x + 1) y ∧ r = 4 * D.C + 1 + D.C * ((x + 1) % 2) + D.idx x y e) ∨
  (D.U e (x - 1) y ∧ D.U e x y ∧ r = 4 * D.C + 1 + D.C * (x % 2) + D.idx (x - 1) y e ∧ t < D.s - 1)

/-- The edge `e` owns the unit piece from `(X, Y)` to `(X + 1, Y)`. -/
def Dat.Own (D : Dat E N) (e : E) (X Y : ℤ) : Prop :=
  ∃ x y t r : ℤ, X = D.s * x + t ∧ Y = D.s * y + r ∧ 0 ≤ t ∧ t < D.s ∧ 0 ≤ r ∧ r < D.s ∧ D.Row e x y t r

/-- the grid point of a node -/
def Dat.nx (D : Dat E N) (v : N) : ℤ := D.s * D.px v + (D.C + D.k v)
def Dat.ny (D : Dat E N) (v : N) : ℤ := D.s * D.py v + (D.C + D.k v)

theorem div_unique {s x t x' t' : ℤ} (h : s * x + t = s * x' + t') (h0 : 0 ≤ t) (h1 : t < s) (h0' : 0 ≤ t') (h1' : t' < s) : x = x' ∧ t = t' := by
  have hs : 0 < s := by omega
  have e1 : (s * x + t) / s = x := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hs.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  have e2 : (s * x' + t') / s = x' := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hs.ne', Int.ediv_eq_zero_of_lt h0' h1', zero_add]
  have : x = x' := by rw [← e1, ← e2, h]
  subst this
  exact ⟨rfl, by omega⟩

theorem mod2 (C x : ℤ) : (x % 2 = 0 ∧ (x + 1) % 2 = 1 ∧ C * (x % 2) = 0 ∧ C * ((x + 1) % 2) = C) ∨ (x % 2 = 1 ∧ (x + 1) % 2 = 0 ∧ C * (x % 2) = C ∧ C * ((x + 1) % 2) = 0) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left
    have h' : (x + 1) % 2 = 1 := by omega
    simp [h, h']
  · right
    have h' : (x + 1) % 2 = 0 := by omega
    simp [h, h']

theorem Dat.row_same (D : Dat E N) {e e' : E} {x y t t' r : ℤ} (h : D.Row e x y t r) (h' : D.Row e' x y t' r) (ht : t = t' ∨ (t + 1 = t')) :
    e = e' ∨ (t + 1 = t' ∧ ∃ v, D.px v = x ∧ D.py v = y ∧ t' = D.C + D.k v ∧ r = D.C + D.k v) := by
  obtain ⟨z, hz⟩ : ∃ z, z = D.C * (x % 2) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = D.C * ((x + 1) % 2) := ⟨_, rfl⟩
  have hm : (z = 0 ∧ z' = D.C) ∨ (z = D.C ∧ z' = 0) := by
    rcases mod2 D.C x with h | h
    · left; rw [hz, hz']; exact h.2.2
    · right; rw [hz, hz']; exact h.2.2
  unfold Row at h h'
  rw [← hz, ← hz'] at h h'
  have K : ∀ v, 0 ≤ D.k v ∧ D.k v < 2 * D.C := fun v => ⟨D.k_nonneg v, D.k_lt v⟩
  rcases h with ⟨u, h, -⟩ | ⟨u, h, -⟩ | ⟨v, hv, hw, h, -, hh⟩ | ⟨u, u1, h⟩ | ⟨u1, u, h, -⟩ <;>
  rcases h' with ⟨w, h', -⟩ | ⟨w, h', -⟩ | ⟨v', hv', hw', h', -, hh'⟩ | ⟨w, w1, h'⟩ | ⟨w1, w, h', -⟩
  all_goals first
    | (have := K v; have := K v'
       have hvv : v = v' := D.k_inj (by omega) (by omega) (by omega)
       subst hvv
       rcases hh with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hh' with ⟨a', b'⟩ | ⟨a', b'⟩
       · exact Or.inl (D.right_uniq b b')
       · omega
       · by_cases h3 : t = t'
         · omega
         · exact Or.inr ⟨by omega, v, hv, hw, by omega, h⟩
       · exact Or.inl (D.left_uniq b b'))
    | (have := K v; have := D.idx_nonneg w; have := D.idx_lt w; exfalso; omega)
    | (have := K v; have := D.idx_nonneg w1; have := D.idx_lt w1; exfalso; omega)
    | (have := K v'; have := D.idx_nonneg u; have := D.idx_lt u; exfalso; omega)
    | (have := K v'; have := D.idx_nonneg u1; have := D.idx_lt u1; exfalso; omega)
    | (have := D.idx_nonneg u; have := D.idx_lt u; have := D.idx_nonneg w; have := D.idx_lt w; exact Or.inl (D.idx_inj u w (by omega)))
    | (have := D.idx_nonneg u1; have := D.idx_lt u1; have := D.idx_nonneg w1; have := D.idx_lt w1; exact Or.inl (D.idx_inj u1 w1 (by omega)))
    | (have := D.idx_nonneg u; have := D.idx_lt u; have := D.idx_nonneg w; have := D.idx_lt w; exfalso; omega)
    | (have := D.idx_nonneg u1; have := D.idx_lt u1; have := D.idx_nonneg w; have := D.idx_lt w; exfalso; omega)
    | (have := D.idx_nonneg u; have := D.idx_lt u; have := D.idx_nonneg w1; have := D.idx_lt w1; exfalso; omega)

theorem Dat.own_uniq (D : Dat E N) {e e' : E} {X Y : ℤ} (h : D.Own e X Y) (h' : D.Own e' X Y) : e = e' := by
  obtain ⟨x, y, t, r, hX, hY, a, b, c, d, h⟩ := h
  obtain ⟨x', y', t', r', hX', hY', a', b', c', d', h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := div_unique (hX.symm.trans hX') a b a' b'
  obtain ⟨rfl, rfl⟩ := div_unique (hY.symm.trans hY') c d c' d'
  rcases D.row_same h h' (Or.inl rfl) with h | h
  · exact h
  · omega

theorem Dat.own_next (D : Dat E N) {e e' : E} {X Y : ℤ} (h : D.Own e X Y) (h' : D.Own e' (X + 1) Y) :
    e = e' ∨ ∃ v, X + 1 = D.nx v ∧ Y = D.ny v := by
  obtain ⟨x, y, t, r, hX, hY, a, b, c, d, h⟩ := h
  obtain ⟨x', y', t', r', hX', hY', a', b', c', d', h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := div_unique (hY.symm.trans hY') c d c' d'
  by_cases ht : t + 1 < D.s
  · obtain ⟨rfl, rfl⟩ := div_unique (s := D.s) (x := x) (t := t + 1) (x' := x') (t' := t') (by omega) (by omega) ht a' b'
    rcases D.row_same h h' (Or.inr rfl) with h | ⟨-, v, h1, h2, h3, h4⟩
    · exact Or.inl h
    · right
      refine ⟨v, ?_, ?_⟩
      · unfold nx; rw [h1, ← h3]; omega
      · unfold ny; rw [h2, ← h4]; exact hY
  · left
    have hs : D.s = 6 * D.C + 1 := rfl
    obtain ⟨hx, ht'⟩ := div_unique (s := D.s) (x := x + 1) (t := 0) (x' := x') (t' := t') (by rw [mul_add]; omega) le_rfl (by omega) a' b'
    subst hx; subst ht'
    have h1 : D.U e x y ∧ D.U e (x + 1) y ∧ r = 4 * D.C + 1 + D.C * ((x + 1) % 2) + D.idx x y e := by
      rcases h with h | h | ⟨v, h⟩ | h | h
      · omega
      · omega
      · omega
      · exact h
      · omega
    obtain ⟨u, u1, hr⟩ := h1
    have i0 := D.idx_nonneg u
    have i1 := D.idx_lt u
    obtain ⟨z, hz⟩ : ∃ z, z = D.C * ((x + 1) % 2) := ⟨_, rfl⟩
    obtain ⟨z', hz'⟩ : ∃ z', z' = D.C * ((x + 1 + 1) % 2) := ⟨_, rfl⟩
    have hm : (z = 0 ∧ z' = D.C) ∨ (z = D.C ∧ z' = 0) := by
      rcases mod2 D.C (x + 1) with h | h
      · left; rw [hz, hz']; exact h.2.2
      · right; rw [hz, hz']; exact h.2.2
    unfold Row at h'
    rw [← hz, ← hz', add_sub_cancel_right] at h'
    rw [← hz] at hr
    rcases h' with ⟨w, h', -⟩ | ⟨w, h', -⟩ | ⟨v', hv', hw', h', -, hh'⟩ | ⟨w, w1, h'⟩ | ⟨w1, w, h', -⟩
    · have := D.idx_nonneg w; have := D.idx_lt w; omega
    · have := D.idx_nonneg w; have := D.idx_lt w; omega
    · have := D.k_nonneg v'; have := D.k_lt v'; omega
    · have := D.idx_nonneg w; have := D.idx_lt w; omega
    · exact D.idx_inj u w1 (by omega)

/-- At the point of a node, the pieces belong to edges at this node. -/
theorem Dat.own_node (D : Dat E N) {e : E} {v : N} : (D.Own e (D.nx v) (D.ny v) → D.right v e) ∧ (D.Own e (D.nx v - 1) (D.ny v) → D.left v e) := by
  have hs : D.s = 6 * D.C + 1 := rfl
  have k0 := D.k_nonneg v
  have k1 := D.k_lt v
  have key : ∀ t, 0 ≤ t → t < D.s → ∀ x y t' r', D.s * D.px v + t = D.s * x + t' → D.ny v = D.s * y + r' → 0 ≤ t' → t' < D.s → 0 ≤ r' → r' < D.s →
      D.Row e x y t' r' → (D.C + D.k v ≤ t ∧ D.right v e) ∨ (t < D.C + D.k v ∧ D.left v e) := by
    intro t t0 t1 x y t' r' hX hY a b c d h
    obtain ⟨rfl, rfl⟩ := div_unique hX t0 t1 a b
    obtain ⟨rfl, rfl⟩ := div_unique hY (by omega) (by omega) c d
    obtain ⟨z, hz⟩ : ∃ z, z = D.C * (D.px v % 2) := ⟨_, rfl⟩
    obtain ⟨z', hz'⟩ : ∃ z', z' = D.C * ((D.px v + 1) % 2) := ⟨_, rfl⟩
    have hm : (z = 0 ∧ z' = D.C) ∨ (z = D.C ∧ z' = 0) := by
      rcases mod2 D.C (D.px v) with h | h
      · left; rw [hz, hz']; exact h.2.2
      · right; rw [hz, hz']; exact h.2.2
    unfold Row at h
    rw [← hz, ← hz'] at h
    rcases h with ⟨w, h', -⟩ | ⟨w, h', -⟩ | ⟨v', hv', hw', h', -, hh'⟩ | ⟨w, w1, h'⟩ | ⟨w1, w, h', -⟩
    · have := D.idx_nonneg w; have := D.idx_lt w; omega
    · have := D.idx_nonneg w; have := D.idx_lt w; omega
    · have : v' = v := D.k_inj hv' hw' (by omega)
      subst this; exact hh'
    · have := D.idx_nonneg w; have := D.idx_lt w; omega
    · have := D.idx_nonneg w1; have := D.idx_lt w1; omega
  constructor
  · rintro ⟨x, y, t', r', hX, hY, a, b, c, d, h⟩
    rcases key (D.C + D.k v) (by omega) (by omega) x y t' r' hX hY a b c d h with h | h
    · exact h.2
    · omega
  · rintro ⟨x, y, t', r', hX, hY, a, b, c, d, h⟩
    rcases key (D.C + D.k v - 1) (by omega) (by omega) x y t' r' (by unfold nx at hX; omega) hY a b c d h with h | h
    · omega
    · exact h.2

end PlanarLayout.Mesh
