import conjectures.planar_layout_area.Itm
import conjectures.planar_layout_area.Stage
import conjectures.planar_layout_area.Base

/-! Bags of items, their size, wires, potential and need. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {L ζ U : ℝ}

/-- **A bag**: disjoint good items -/
structure Bag (P : Pic G C0) (L ζ U : ℝ) (B : Finset Itm) : Prop where
  ok : ∀ I ∈ B, I.Ok P L ζ U
  dj : ∀ I ∈ B, ∀ I' ∈ B, I ≠ I' → Disjoint I.cells I'.cells

/-- size, wires, potential -/
def bN (P : Pic G C0) (B : Finset Itm) : ℝ := ∑ I ∈ B, I.sz P
def bG (P : Pic G C0) (B : Finset Itm) : ℝ := ∑ I ∈ B, ((P.X I.cells : ℝ) + 1)
def bP (P : Pic G C0) (c5 L : ℝ) (B : Finset Itm) : ℝ := ∑ I ∈ B, I.pot P c5 L

/-- **The need of a bag.** -/
def need (P : Pic G C0) (Γ lam M c5 L : ℝ) (B : Finset Itm) : ℝ := (lam * √(bN P B) + Γ * bG P B) ^ 2 + lam * M * bP P c5 L B

/-- the nodes of a bag -/
def bnd (P : Pic G C0) (B : Finset Itm) : Finset N := P.nd (B.biUnion Itm.cells)

theorem mem_nd {Z : Finset Cell} {u : N} : u ∈ P.nd Z ↔ P.loc u ∈ Z := by simp [Pic.nd]

omit [Fintype N] in
theorem Bag.sub {B B' : Finset Itm} (h : Bag P L ζ U B) (hB : B' ⊆ B) : Bag P L ζ U B' := ⟨fun S hS => h.ok S (hB hS), fun S hS S' hS' => h.dj S (hB hS) S' (hB hS')⟩

omit [Fintype N] in
theorem Bag.of_part {Z : Finset Cell} {F : Finset Rct} (h : Part Z F) (hF : ∀ S ∈ F, S.Ok) (hU : ∀ S ∈ F, P.n S.cells ≤ U) : Bag P L ζ U (rs F) := by
  refine ⟨fun I hI => ?_, fun I hI I' hI' hne => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := mem_rs.1 hI
    exact ⟨hF S hS, hU S hS⟩
  · obtain ⟨S, hS, rfl⟩ := mem_rs.1 hI
    obtain ⟨S', hS', rfl⟩ := mem_rs.1 hI'
    exact h.dj S hS S' hS' fun e => hne (by rw [e])

omit [Fintype N] in
theorem bN_rs (F : Finset Rct) : bN P (rs F) = ∑ S ∈ F, P.n S.cells := rs_sum _
omit [Fintype N] in
theorem bG_rs (F : Finset Rct) : bG P (rs F) = ∑ S ∈ F, ((P.X S.cells : ℝ) + 1) := rs_sum _
omit [Fintype N] in
theorem bP_rs (c5 : ℝ) (F : Finset Rct) : bP P c5 L (rs F) = ∑ S ∈ F, pot P c5 L S := rs_sum _

omit [Fintype N] in
theorem bN_nonneg (B : Finset Itm) : 0 ≤ bN P B := Finset.sum_nonneg fun I _ => I.sz_nonneg
omit [Fintype N] in
theorem bG_nonneg (B : Finset Itm) : 0 ≤ bG P B := Finset.sum_nonneg fun S _ => by positivity
omit [Fintype N] in
theorem bG_card (B : Finset Itm) : (B.card : ℝ) ≤ bG P B := by
  unfold bG
  rw [Finset.sum_add_distrib]
  have : 0 ≤ ∑ S ∈ B, (P.X S.cells : ℝ) := Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
  simp; exact this

omit [Fintype N] in
theorem bP_nonneg {c5 : ℝ} (hL : 1 ≤ L) {B : Finset Itm} (h : Bag P L ζ U B) : 0 ≤ bP P c5 L B := Finset.sum_nonneg fun I hI => I.pot_nonneg hL (h.ok I hI)

omit [Fintype N] in
theorem bN_union {B1 B2 : Finset Itm} (h : Disjoint B1 B2) : bN P (B1 ∪ B2) = bN P B1 + bN P B2 := Finset.sum_union h
omit [Fintype N] in
theorem bG_union {B1 B2 : Finset Itm} (h : Disjoint B1 B2) : bG P (B1 ∪ B2) = bG P B1 + bG P B2 := Finset.sum_union h
omit [Fintype N] in
theorem bP_union {c5 : ℝ} {B1 B2 : Finset Itm} (h : Disjoint B1 B2) : bP P c5 L (B1 ∪ B2) = bP P c5 L B1 + bP P c5 L B2 := Finset.sum_union h
theorem bnd_union (B1 B2 : Finset Itm) : bnd P (B1 ∪ B2) = bnd P B1 ∪ bnd P B2 := by
  ext u; unfold bnd; rw [mem_nd, Finset.mem_union, mem_nd, mem_nd, Finset.union_biUnion, Finset.mem_union]

omit [Fintype N] in
theorem bP_small {c5 CL : ℝ} (hL : 1 ≤ L) (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) (hCL : 0 ≤ CL) {B : Finset Itm} (h : Bag P L ζ U B) : bP P c5 L B ≤ (2 + 2 * CL) * √L * bN P B := by
  unfold bP bN; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun S hS => Itm.pot_small hL hU hCL (h.ok S hS)

omit [Fintype N] in
theorem lamP_small {c5 CL lam M : ℝ} (hL : 1 ≤ L) (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) (hCL : 0 ≤ CL) (hl : 0 ≤ lam) (hM : 0 ≤ M) {ε : ℝ} (hK : M * (2 + 2 * CL) * √L ≤ ε * lam) {B : Finset Itm} (h : Bag P L ζ U B) : lam * M * bP P c5 L B ≤ ε * (lam ^ 2 * bN P B) := by
  have h1 := bP_small (P := P) (c5 := c5) hL hU hCL h
  have h2 := bN_nonneg (P := P) B
  calc lam * M * bP P c5 L B ≤ lam * M * ((2 + 2 * CL) * √L * bN P B) := by gcongr
    _ = lam * bN P B * (M * (2 + 2 * CL) * √L) := by ring
    _ ≤ lam * bN P B * (ε * lam) := by gcongr
    _ = _ := by ring

/-- a wire that leaves a set of cells has a step that leaves it -/
theorem cut_X (Z : Finset Cell) : (cut (.plain G) (P.nd Z)).card ≤ P.X Z := by
  have key : ∀ e ∈ cut (.plain G) (P.nd Z), ∃ x y, (e, x, y) ∈ P.St ∧ x ∈ Z ∧ y ∉ Z := by
    intro e he
    obtain ⟨u, v, rfl, h, hu, hv⟩ := (Finset.mem_filter.1 he).2
    rw [mem_nd] at hu hv
    have hp := P.conn u v h
    obtain ⟨z, hz⟩ : ∃ z, z = P.loc v := ⟨_, rfl⟩
    rw [← hz] at hp hv
    clear hz he
    induction hp with
    | refl => exact absurd hu hv
    | @tail b d h1 h2 ih =>
      by_cases hb : b ∈ Z
      · exact ⟨b, d, h2, hb, hv⟩
      · exact ih hb
  choose! x y h using key
  refine Finset.card_le_card_of_injOn (fun e => (e, x e, y e)) (fun e he => Finset.mem_filter.2 (h e he)) fun e _ e' _ hh => (Prod.mk.inj hh).1

/-- the wires of a bag -/
theorem X_union {ι : Type*} (B : Finset ι) (f : ι → Finset Cell) : P.X (B.biUnion f) ≤ ∑ S ∈ B, P.X (f S) := by
  unfold Pic.X
  refine (Finset.card_le_card fun t ht => ?_).trans Finset.card_biUnion_le
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
  obtain ⟨S, hS, h4⟩ := Finset.mem_biUnion.1 h2
  exact Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_filter.2 ⟨h1, h4, fun h5 => h3 (Finset.mem_biUnion.2 ⟨S, hS, h5⟩)⟩⟩

theorem cut_bag (B : Finset Itm) : ((cut (.plain G) (bnd P B)).card : ℝ) + B.card ≤ bG P B := by
  have h : ((cut (.plain G) (bnd P B)).card : ℝ) ≤ ∑ S ∈ B, (P.X S.cells : ℝ) := by exact_mod_cast (cut_X _).trans (X_union B Itm.cells)
  unfold bG
  rw [Finset.sum_add_distrib]
  simp; exact h

/-- the number of nodes -/
theorem card_bnd {B : Finset Itm} (h : Bag P L ζ U B) : ((bnd P B).card : ℝ) ≤ bN P B := by
  have e : ∑ x ∈ B.biUnion Itm.cells, P.m x ≤ bN P B := (Finset.sum_biUnion h.dj).le.trans (Finset.sum_le_sum fun I hI => Itm.n_le (h.ok I hI))
  have h1 : (bnd P B).image P.loc ⊆ (B.biUnion Itm.cells).filter fun x => ∃ u, P.loc u = x := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_filter.2 ⟨mem_nd.1 hu, u, rfl⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ P.inj] at h2
  refine le_trans ?_ e
  calc ((bnd P B).card : ℝ) ≤ (((B.biUnion Itm.cells).filter fun x => ∃ u, P.loc u = x).card : ℝ) := by exact_mod_cast h2
    _ = ∑ x ∈ B.biUnion Itm.cells, if ∃ u, P.loc u = x then (1 : ℝ) else 0 := by rw [Finset.sum_ite]; simp
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      have := sq_nonneg (P.w x)
      unfold Pic.m
      by_cases hx : ∃ u, P.loc u = x
      · rw [if_pos hx, if_pos hx]; linarith
      · rw [if_neg hx, if_neg hx]; linarith

/-- nothing to lay out -/
theorem Fits.none {c r s A : ℝ} {σ : Set Side} : Fits (.plain G) c r s σ (∅ : Finset N) A := by
  intro V _ _ _ π _
  refine ⟨fun _ => (0, 0), fun _ => ∅, fun _ => Set.empty_subset _, fun p => by simp, fun u hu => absurd hu (Finset.notMem_empty _), fun u hu => absurd hu (Finset.notMem_empty _)⟩

/-- **Small bags.** -/
theorem small {c Γ lam M c5 c6 : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hdeg : ∀ v : N, {e | e ∈ G.edgeSet ∧ v ∈ e}.ncard ≤ 4) {B : Finset Itm} (h : Bag P L ζ U B) (hL : 1 ≤ L) (hΓ : 0 ≤ Γ) (hl : 0 ≤ lam) (hM : 0 ≤ M) (h1 : bN P B ≤ c6 * L) (h2 : 640000 / c * (c6 * L) ≤ lam ^ 2) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  rcases (bnd P B).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; exact Fits.none
  have h3 : (1 : ℝ) ≤ (bnd P B).card := by exact_mod_cast h0.card_pos
  have h4 := card_bnd (P := P) h
  have n0 := bN_nonneg (P := P) B
  refine (rule1 hc hc' (by norm_num) (by norm_num) hdeg (bnd P B) (s := 2 * bN P B) (by linarith)).up ?_
  have p0 := bP_nonneg (P := P) (c5 := c5) hL h
  have g0 := bG_nonneg (P := P) B
  have h5 : lam ^ 2 * bN P B ≤ (lam * √(bN P B) + Γ * bG P B) ^ 2 := by
    have a1 : 0 ≤ lam * √(bN P B) := by positivity
    have a2 : 0 ≤ Γ * bG P B := by positivity
    have a3 : (lam * √(bN P B)) ^ 2 = lam ^ 2 * bN P B := by rw [mul_pow, Real.sq_sqrt n0]
    nlinarith
  have h6 : 4 / c * (200 * (2 * bN P B)) ^ 2 = 640000 / c * bN P B * bN P B := by ring
  have h7 : 640000 / c * bN P B ≤ 640000 / c * (c6 * L) := by gcongr
  have h8 : 0 ≤ lam * M * bP P c5 L B := by positivity
  unfold need
  nlinarith

end PlanarLayout
