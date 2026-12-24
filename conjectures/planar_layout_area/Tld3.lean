import conjectures.planar_layout_area.Tld2

/-! Crossings of a grid segment, against the weight along it. -/

noncomputable section

namespace PlanarLayout

open Classical Finset

variable {X : Type*} [Fintype X] {S : Gem X} {h : X → ℤ} {F : Fin 3 → X → ℤ} {bat : X → Prop}

namespace Gem

/-- a tiled rectangle: even positions, tiles that are not long and thin -/
structure Tlx (S : Gem X) (h : X → ℤ) (F : Fin 3 → X → ℤ) (bat : X → Prop) : Prop extends Tld S h F bat where
  ev : ∀ j x, 2 ∣ F j x
  r1 : ∀ k x, ¬(k = 2 ∧ bat x) → |h x - h (S.m k x)| ≤ |F (k + 2) x - F (k + 1) x|
  r2 : ∀ k x, ¬(k = 2 ∧ bat x) → |F (k + 2) x - F (k + 1) x| ≤ 2 * |h x - h (S.m k x)|

/-- the column of the wire in a tile -/
def mid (F : Fin 3 → X → ℤ) (k : Fin 3) (x : X) : ℤ := (F (k + 1) x + F (k + 2) x) / 2

omit [Fintype X] in
theorem Tlx.mid_col (T : S.Tlx h F bat) (k : Fin 3) (x : X) : min (F (k + 1) x) (F (k + 2) x) < mid F k x ∧ 2 * (max (F (k + 1) x) (F (k + 2) x) - mid F k x) = |F (k + 2) x - F (k + 1) x| ∧ mid F k x < max (F (k + 1) x) (F (k + 2) x) := by
  have h1 := T.nz k x
  have h2 := T.ev (k + 1) x
  have h3 := T.ev (k + 2) x
  rw [← max_sub_min_eq_abs]
  unfold mid; omega

omit [Fintype X] in
theorem Tlx.mid_nod (T : S.Tlx h F bat) (k : Fin 3) (x : X) : nod F x (mid F k x) := ⟨k, by obtain ⟨h1, -, h2⟩ := T.mid_col k x; exact ⟨h1.le, h2⟩⟩

omit [Fintype X] in
theorem Tlx.mid_m (T : S.Tlx h F bat) (k : Fin 3) (x : X) : mid F k (S.m k x) = mid F k x := by unfold mid; rw [T.inv1, T.inv2]

omit [Fintype X] in
/-- the columns between two wires at a node are columns of the node -/
theorem Tlx.between (T : S.Tlx h F bat) {k k' : Fin 3} {x : X} {i : ℤ} (h1 : mid F k x ≤ i) (h2 : i < mid F k' x) : nod F x i := by
  obtain ⟨a1, -, a2⟩ := T.mid_col k x
  obtain ⟨b1, -, b2⟩ := T.mid_col k' x
  by_contra hcon
  unfold nod col at hcon
  push_neg at hcon
  have c0 : min (F 1 x) (F 2 x) ≤ i → max (F 1 x) (F 2 x) ≤ i := hcon 0
  have c1 : min (F 2 x) (F 0 x) ≤ i → max (F 2 x) (F 0 x) ≤ i := hcon 1
  have c2 : min (F 0 x) (F 1 x) ≤ i → max (F 0 x) (F 1 x) ≤ i := hcon 2
  have d1 : min (F 0 x) (min (F 1 x) (F 2 x)) ≤ i := by
    refine le_trans ?_ (a1.le.trans h1)
    fin_cases k
    · change _ ≤ min (F 1 x) (F 2 x); omega
    · change _ ≤ min (F 2 x) (F 0 x); omega
    · change _ ≤ min (F 0 x) (F 1 x); omega
  have d2 : i < max (F 0 x) (max (F 1 x) (F 2 x)) := by
    refine lt_of_lt_of_le (h2.trans b2) ?_
    fin_cases k'
    · change max (F 1 x) (F 2 x) ≤ _; omega
    · change max (F 2 x) (F 0 x) ≤ _; omega
    · change max (F 0 x) (F 1 x) ≤ _; omega
  omega

/-- **Nodes along a column.** -/
theorem Tlx.ver_count (T : S.Tlx h F bat) (i a b : ℤ) : ((Finset.univ.filter fun x => (a ≤ h x ∧ h x < b) ∧ nod F x i).card : ℝ) ≤ ∑ j ∈ Finset.Ico a b, wt S h F bat (i, j) + 2 := by
  let q : X → Fin 3 → Prop := fun x k => ¬(k = 2 ∧ bat x) ∧ h x < h (S.m k x) ∧ col F k x i
  let K : X → Fin 3 := fun x => if H : ∃ k, q x k then H.choose else 0
  have hK : ∀ x, (∃ k, q x k) → q x (K x) := fun x H => by simp only [K, dif_pos H]; exact H.choose_spec
  let A : Finset X := Finset.univ.filter fun x => ((a ≤ h x ∧ h x < b) ∧ ∃ k, q x k) ∧ h (S.m (K x) x) ≤ b
  let B : Finset X := Finset.univ.filter fun x => ((a ≤ h x ∧ h x < b) ∧ ∃ k, q x k) ∧ b < h (S.m (K x) x)
  let C : Finset X := Finset.univ.filter fun x => bat x ∧ h (S.m 2 x) < h x ∧ col F 2 x i
  have h1 : (Finset.univ.filter fun x => (a ≤ h x ∧ h x < b) ∧ nod F x i) ⊆ A ∪ B ∪ C := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases T.upw h2 with h3 | h3
    · left
      rcases le_or_gt (h (S.m (K x) x)) b with h4 | h4
      · exact Or.inl ⟨⟨h1, h3⟩, h4⟩
      · exact Or.inr ⟨⟨h1, h3⟩, h4⟩
    · exact Or.inr h3
  have hC : C.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    obtain ⟨-, x1, x2, x3⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, y1, y2, y3⟩ := Finset.mem_filter.1 hy
    rcases T.uq x y i x1 y1 x3 y3 with rfl | rfl
    · rfl
    · rw [S.mm] at y2; omega
  have hB : B.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    obtain ⟨-, ⟨⟨x1, x2⟩, x3⟩, x4⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, ⟨⟨y1, y2⟩, y3⟩, y4⟩ := Finset.mem_filter.1 hy
    obtain ⟨u1, u2, u3⟩ := hK x x3
    obtain ⟨v1, v2, v3⟩ := hK y y3
    have t1 : tl S h F (K x, x) (i, b - 1) := ⟨u3, by change min (h x) (h (S.m (K x) x)) ≤ b - 1 ∧ b - 1 < max (h x) (h (S.m (K x) x)); omega⟩
    have t2 : tl S h F (K y, y) (i, b - 1) := ⟨v3, by change min (h y) (h (S.m (K y) y)) ≤ b - 1 ∧ b - 1 < max (h y) (h (S.m (K y) y)); omega⟩
    exact (congrArg Prod.snd (T.ups_uniq (mem_ups.2 ⟨u1, u2⟩) (mem_ups.2 ⟨v1, v2⟩) t1 t2)).symm
  have hA : (A.card : ℝ) ≤ ∑ j ∈ Finset.Ico a b, wt S h F bat (i, j) := by
    have inj : Function.Injective fun x : X => (K x, x) := fun x y e => congrArg Prod.snd e
    have inj' : Function.Injective fun j : ℤ => (i, j) := fun x y e => congrArg Prod.snd e
    rw [← Finset.sum_image (g := fun j : ℤ => (i, j)) (f := wt S h F bat) inj'.injOn, ← Finset.card_image_of_injective A inj, ← one_mul (((A.image _).card : ℝ))]
    refine line_ge ?_ _ ?_
    · intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨-, ⟨-, x3⟩, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨u1, u2, u3⟩ := hK x x3
      exact mem_ups.2 ⟨u1, u2⟩
    · intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨-, ⟨⟨x1, x2⟩, x3⟩, x4⟩ := Finset.mem_filter.1 hx
      obtain ⟨u1, u2, u3⟩ := hK x x3
      have s1 : (Finset.Ico (h x) (h (S.m (K x) x))).image (fun j : ℤ => (i, j)) ⊆ ((Finset.Ico a b).image fun j : ℤ => (i, j)).filter fun z => tl S h F (K x, x) z := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩, u3, ?_⟩
        change min (h x) (h (S.m (K x) x)) ≤ j ∧ j < max (h x) (h (S.m (K x) x)); omega
      have s2 := Finset.card_le_card s1
      rw [Finset.card_image_of_injective _ inj', Int.card_Ico] at s2
      have s3 : h (S.m (K x) x) - h x ≤ ((((Finset.Ico a b).image fun j : ℤ => (i, j)).filter fun z => tl S h F (K x, x) z).card : ℤ) := by omega
      have s4 : ((h (S.m (K x) x) - h x : ℤ) : ℝ) ≤ ((((Finset.Ico a b).image fun j : ℤ => (i, j)).filter fun z => tl S h F (K x, x) z).card : ℝ) := by exact_mod_cast s3
      unfold hh; push_cast at s4; linarith
  have h2 : (Finset.univ.filter fun x => (a ≤ h x ∧ h x < b) ∧ nod F x i).card ≤ A.card + 1 + 1 :=
    (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans (add_le_add le_rfl hB)) hC))
  have h3 : ((Finset.univ.filter fun x => (a ≤ h x ∧ h x < b) ∧ nod F x i).card : ℝ) ≤ A.card + 1 + 1 := by exact_mod_cast h2
  linarith

/-- **Wires along a row.** -/
theorem Tlx.hor_count (T : S.Tlx h F bat) (j a b : ℤ) : (((ups S h bat).filter fun e => (a ≤ mid F e.1 e.2 ∧ mid F e.1 e.2 < b) ∧ row S h e.1 e.2 j).card : ℝ) ≤ 2 * ∑ i ∈ Finset.Ico a b, wt S h F bat (i, j) + 1 := by
  let Q := (ups S h bat).filter fun e => (a ≤ mid F e.1 e.2 ∧ mid F e.1 e.2 < b) ∧ row S h e.1 e.2 j
  let A := Q.filter fun e => max (F (e.1 + 1) e.2) (F (e.1 + 2) e.2) ≤ b
  let B := Q.filter fun e => ¬max (F (e.1 + 1) e.2) (F (e.1 + 2) e.2) ≤ b
  have h0 : A.card + B.card = Q.card := Finset.card_filter_add_card_filter_not _
  have hB : B.card ≤ 1 := Finset.card_le_one.2 fun e he e' he' => by
    obtain ⟨x0, x4⟩ := Finset.mem_filter.1 he
    obtain ⟨x1, ⟨x2, x3⟩, x5⟩ := Finset.mem_filter.1 x0
    obtain ⟨y0, y4⟩ := Finset.mem_filter.1 he'
    obtain ⟨y1, ⟨y2, y3⟩, y5⟩ := Finset.mem_filter.1 y0
    have a1 := T.mid_col e.1 e.2
    have a2 := T.mid_col e'.1 e'.2
    exact (T.ups_uniq x1 y1 (z := (b - 1, j)) ⟨⟨by simp only; omega, by simp only; omega⟩, x5⟩ ⟨⟨by simp only; omega, by simp only; omega⟩, y5⟩).symm
  have hA : 1 / 2 * (A.card : ℝ) ≤ ∑ i ∈ Finset.Ico a b, wt S h F bat (i, j) := by
    have inj' : Function.Injective fun i : ℤ => (i, j) := fun x y e => congrArg Prod.fst e
    rw [← Finset.sum_image (g := fun i : ℤ => (i, j)) (f := wt S h F bat) inj'.injOn]
    refine line_ge (fun e he => (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1) _ fun e he => ?_
    obtain ⟨x0, x4⟩ := Finset.mem_filter.1 he
    obtain ⟨x1, ⟨x2, x3⟩, x5⟩ := Finset.mem_filter.1 x0
    obtain ⟨a1, a2, a3⟩ := T.mid_col e.1 e.2
    have s1 : (Finset.Ico (mid F e.1 e.2) (max (F (e.1 + 1) e.2) (F (e.1 + 2) e.2))).image (fun i : ℤ => (i, j)) ⊆ ((Finset.Ico a b).image fun i : ℤ => (i, j)).filter fun z => tl S h F e z := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩, ⟨by simp only; omega, j2⟩, x5⟩
    have s2 := Finset.card_le_card s1
    rw [Finset.card_image_of_injective _ inj', Int.card_Ico] at s2
    obtain ⟨u1, u2⟩ := mem_ups.1 x1
    have r := T.r1 e.1 e.2 u1
    rw [← a2, abs_sub_comm, abs_of_pos (by omega)] at r
    have s3 : h (S.m e.1 e.2) - h e.2 ≤ 2 * ((((Finset.Ico a b).image fun i : ℤ => (i, j)).filter fun z => tl S h F e z).card : ℤ) := by omega
    have s4 : ((h (S.m e.1 e.2) - h e.2 : ℤ) : ℝ) ≤ 2 * ((((Finset.Ico a b).image fun i : ℤ => (i, j)).filter fun z => tl S h F e z).card : ℝ) := by exact_mod_cast s3
    unfold hh; push_cast at s4; linarith
  have h2 : Q.card ≤ A.card + 1 := by omega
  have h3 : (Q.card : ℝ) ≤ A.card + 1 := by exact_mod_cast h2
  change (Q.card : ℝ) ≤ _
  linarith

end Gem

end PlanarLayout
