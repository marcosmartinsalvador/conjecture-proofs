import conjectures.tripartite_odd.Row
import conjectures.tripartite_odd.TypeSolve

/-!
# The transfer lemma (PROOF.md, section 4)

Every legal integral vector on the labels is a signed sum of lifts of the two pure A tables,
with at most `1406 k² · nrm E` words. The clones of one type at a time are collapsed onto
clone 0 (`coll`); each such step is paid for by `coll_gen`.
-/

open Finset

namespace TripartiteOdd

/-- Send every label of type `u` to clone 0 of `u`. -/
def cl {m : ℕ} (u : Ty) (x : Lab m) : Lab m := if x.1 = u then (u, 0) else x

/-- Collapse the clones of type `u`. -/
def coll {m : ℕ} [NeZero m] (u : Ty) (S : Lab m → Lab m → ℤ) : Lab m → Lab m → ℤ :=
  fun x y => ∑ x', ∑ y', if cl u x' = x ∧ cl u y' = y then S x' y' else 0

/-- The part of the norm on the rows of type `u`. -/
def nu {m : ℕ} [NeZero m] (u : Ty) (S : Lab m → Lab m → ℤ) : ℕ :=
  ∑ x : Lab m, ∑ y : Lab m, if x.1 = u then (S x y).natAbs else 0

/-- Collapse every type: the vector on types. -/
def tcoll {m : ℕ} [NeZero m] (S : Lab m → Lab m → ℤ) : Ty → Ty → ℤ :=
  fun a b => ∑ i : ZMod m, ∑ j : ZMod m, S (a, i) (b, j)

/-- The types with index at least `i` are already collapsed. -/
def Clean {m : ℕ} (i : ℕ) (S : Lab m → Lab m → ℤ) : Prop :=
  ∀ x y : Lab m, i ≤ x.1.val → x.2 ≠ 0 → S x y = 0

section coll

variable {m : ℕ} [NeZero m]

def tr_g (u : Ty) (x : Lab m) (f : Lab m → ℤ) : ℤ :=
  if x.1 = u then (if x.2 = 0 then ∑ j, f (u, j) else 0) else f x

omit [NeZero m] in
theorem tr_cl_fst (u : Ty) (x : Lab m) : (cl u x).1 = x.1 := by
  unfold cl; split_ifs with h <;> simp [h]

theorem tr_fib (u : Ty) (x : Lab m) (f : Lab m → ℤ) :
    ∑ x', (if cl u x' = x then f x' else 0) = tr_g u x f := by
  obtain ⟨t, c⟩ := x
  rw [Fintype.sum_prod_type]
  unfold tr_g cl
  by_cases ht : t = u
  · subst ht
    rw [Finset.sum_eq_single t]
    · by_cases hc : c = 0
      · subst hc; simp
      · simp [hc, Ne.symm hc]
    · intro b _ hb; simp [hb]
    · simp
  · simp only [ht, ite_false]
    rw [Finset.sum_eq_single t]
    · simp [ht]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro j _
      split_ifs with h1 h2 h2 <;> simp_all
    · simp

theorem tr_coll_eq (u : Ty) (S : Lab m → Lab m → ℤ) (x y : Lab m) :
    coll u S x y = tr_g u x (fun x' => tr_g u y (fun y' => S x' y')) := by
  unfold coll
  simp_rw [ite_and]
  have h1 : ∀ x', (∑ y', if cl u x' = x then (if cl u y' = y then S x' y' else 0) else 0) =
      if cl u x' = x then ∑ y', (if cl u y' = y then S x' y' else 0) else 0 := by
    intro x'; split_ifs <;> simp
  simp_rw [h1, tr_fib]

theorem tr_g_congr (u : Ty) (x : Lab m) {f f' : Lab m → ℤ} (h : ∀ z, f z = f' z) :
    tr_g u x f = tr_g u x f' := by
  have : f = f' := funext h
  rw [this]

theorem tr_g_sum_in {ι : Type} (s : Finset ι) (u : Ty) (x : Lab m) (h : ι → Lab m → ℤ) :
    ∑ j ∈ s, tr_g u x (h j) = tr_g u x (fun z => ∑ j ∈ s, h j z) := by
  unfold tr_g; split_ifs
  · rw [Finset.sum_comm]
  · simp
  · rfl

theorem tr_g_sum (u a : Ty) (f : Lab m → ℤ) :
    ∑ i : ZMod m, tr_g u (a, i) f = ∑ i : ZMod m, f (a, i) := by
  unfold tr_g
  by_cases ha : a = u
  · subst ha; simp
  · simp [ha]

theorem tr_g_abs (u : Ty) (f : Lab m → ℤ) :
    ∑ y : Lab m, (tr_g u y f).natAbs ≤ ∑ y : Lab m, (f y).natAbs := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro t _
  unfold tr_g
  by_cases ht : t = u
  · subst ht
    simp only [ite_true]
    rw [Finset.sum_eq_single (0 : ZMod m)]
    · simp only [ite_true]
      exact Int.natAbs_sum_le _ _ |>.trans (le_of_eq rfl)
    · intro b _ hb; simp [hb]
    · simp
  · simp [ht]

theorem tr_coll_other (u : Ty) (S : Lab m → Lab m → ℤ) (x y : Lab m) (hx : x.1 ≠ u) :
    coll u S x y = tr_g u y (fun y' => S x y') := by
  rw [tr_coll_eq]; unfold tr_g; simp [hx]

omit [NeZero m] in
theorem tr_eU_sum [Fintype (Lab m)] (x a b : Lab m) (f : Lab m → ℤ) :
    ∑ y, f y * eU x y a b = if x = a then f b else if x = b then f a else 0 := by
  unfold eU edge
  by_cases hxa : x = a
  · subst hxa
    simp only [ite_true, true_and]
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      by_cases hxb : x = b
      · subst hxb; simp [hy]
      · simp [hy, hxb]
    · simp
  · by_cases hxb : x = b
    · subst hxb
      simp only [hxa, ite_true, false_and, true_and, false_or, ite_false]
      rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    · simp [hxa, hxb]

theorem tr_split0 (g : ZMod m → ℤ) :
    ∑ j, g j = g 0 + ∑ j, (if j = 0 then 0 else g j) := by
  have : ∀ j, g j = (if j = 0 then g j else 0) + (if j = 0 then 0 else g j) := by
    intro j; split_ifs <;> simp
  conv_lhs => rw [Finset.sum_congr rfl (fun j _ => this j)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem tr_edge_sum (x y : Lab m) (hxy : x.1 ≠ y.1) (a b : Ty) :
    ∑ i : ZMod m, ∑ j : ZMod m, ((edge x y (a, i) (b, j) : ℕ) : ℤ) = ((edge x.1 y.1 a b : ℕ) : ℤ) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hxy
  unfold edge
  by_cases h1 : x1 = a ∧ y1 = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [Finset.sum_eq_single x2, Finset.sum_eq_single y2]
    · simp
    · intro j _ hj; simp [Ne.symm hj, Ne.symm hxy]
    · simp
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi, Ne.symm hxy]
    · simp
  · by_cases h2 : x1 = b ∧ y1 = a
    · obtain ⟨rfl, rfl⟩ := h2
      rw [Finset.sum_eq_single y2, Finset.sum_eq_single x2]
      · simp
      · intro j _ hj; simp [Ne.symm hj, hxy]
      · simp
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi, hxy]
      · simp
    · have : ¬ ((x1 = a ∧ y1 = b) ∨ (x1 = b ∧ y1 = a)) := by tauto
      simp only [this, ite_false, Nat.cast_zero]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      simp only [Prod.mk.injEq]
      split_ifs with h
      · exfalso; apply this; tauto
      · rfl

theorem tr_lift_tcoll {L : ℕ} {e : ℕ → Ty} {w : ℕ → Lab m} (hw : IsLift m L e w)
    (he : ∀ i, e i ≠ e (i + 1)) (a b : Ty) :
    tcoll (cntZ L w) a b = cntZ L e a b := by
  have key : ∀ p, ∑ i : ZMod m, ∑ j : ZMod m, ((edge (w p) (w (p + 1)) (a, i) (b, j) : ℕ) : ℤ) =
      ((edge (e p) (e (p + 1)) a b : ℕ) : ℤ) := by
    intro p
    have h := tr_edge_sum (w p) (w (p + 1)) (by rw [hw.2.1, hw.2.1]; exact he p) a b
    rw [hw.2.1, hw.2.1] at h
    exact h
  unfold tcoll cntZ ecnt
  push_cast
  rw [← Finset.sum_congr rfl (fun p _ => key p)]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  exact Finset.sum_comm

theorem tr_coll_row (u : Ty) (S : Lab m → Lab m → ℤ) (x : Lab m) (h : Lab m → ℤ) :
    ∑ y, h y * coll u S x y = ∑ x', if cl u x' = x then ∑ y', h (cl u y') * S x' y' else 0 := by
  unfold coll
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x' _
  split_ifs with hx
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y' _
    simp [hx]
  · apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro y' _
    simp [hx]

theorem tr_coll_tot (u : Ty) (S : Lab m → Lab m → ℤ) (h : Lab m → Lab m → ℤ) :
    ∑ x, ∑ y, h x y * coll u S x y = ∑ x', ∑ y', h (cl u x') (cl u y') * S x' y' := by
  simp_rw [tr_coll_row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x' _
  rw [Finset.sum_ite_eq]
  simp

omit [NeZero m] in
theorem tr_lp_cl (u : Ty) (x : Lab m) : lp (cl u x) = lp x := by
  simp only [lp, tr_cl_fst]

theorem tr_boole {β : Type} [Fintype β] (P : β → Prop) [DecidablePred P] (F : β → ℤ) :
    ∑ y, (if P y then F y else 0) = ∑ y, (if P y then 1 else 0) * F y := by
  apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp

theorem coll_sub (u : Ty) (S : Lab m → Lab m → ℤ) (hsym : ∀ x y, S x y = S y x)
    (hsupp : ∀ x y, lp x = lp y → S x y = 0) (a b : Lab m) :
    S a b - coll u S a b =
      ∑ j : ZMod m, if j = 0 then 0 else
        ∑ y, S (u, j) y * (eU (u, j) y a b - eU (u, (0 : ZMod m)) y a b) := by
  rw [tr_coll_eq]
  simp_rw [mul_sub, Finset.sum_sub_distrib, tr_eU_sum]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  by_cases ha : a1 = u <;> by_cases hb : b1 = u
  · have hz : ∀ j j', S (u, j) (u, j') = 0 := fun j j' => hsupp _ _ rfl
    subst ha hb
    simp [tr_g, hz]
  · subst ha
    have hb' : ∀ j, ((a1, j) : Lab m) ≠ (b1, b2) := by
      intro j h; simp only [Prod.mk.injEq] at h; exact hb h.1.symm
    simp only [tr_g, hb, ite_false, ite_true, hb', Prod.mk.injEq, true_and]
    by_cases h2 : a2 = 0
    · subst h2
      simp only [ite_true]
      rw [tr_split0 (fun j => S (a1, j) (b1, b2))]
      rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp_all
    · simp only [h2, ite_false, sub_zero]
      rw [Finset.sum_eq_single a2]
      · simp [h2, Ne.symm h2]
      · intro j _ hj; split_ifs <;> simp_all
      · simp
  · subst hb
    have ha' : ∀ j, ((b1, j) : Lab m) ≠ (a1, a2) := by
      intro j h; simp only [Prod.mk.injEq] at h; exact ha h.1.symm
    simp only [tr_g, ha, ite_false, ite_true, ha', Prod.mk.injEq, true_and]
    by_cases h2 : b2 = 0
    · subst h2
      simp only [ite_true]
      rw [tr_split0 (fun j => S (a1, a2) (b1, j))]
      rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j hj
      split_ifs with h0
      · simp
      · rw [hsym]; ring
    · simp only [h2, ite_false, sub_zero]
      rw [Finset.sum_eq_single b2]
      · simp [h2, Ne.symm h2, hsym]
      · intro j _ hj; split_ifs <;> simp_all
      · simp
  · have h1 : ∀ j, ((u, j) : Lab m) ≠ (a1, a2) := by
      intro j h; simp only [Prod.mk.injEq] at h; exact ha h.1.symm
    have h2 : ∀ j, ((u, j) : Lab m) ≠ (b1, b2) := by
      intro j h; simp only [Prod.mk.injEq] at h; exact hb h.1.symm
    simp [tr_g, ha, hb, h1, h2]

theorem coll_tcoll (u : Ty) (S : Lab m → Lab m → ℤ) (a b : Ty) :
    tcoll (coll u S) a b = tcoll S a b := by
  unfold tcoll
  simp_rw [tr_coll_eq]
  simp_rw [tr_g_sum_in, tr_g_sum]

theorem coll_clean (i : ℕ) (hi : i < 12) (S : Lab m → Lab m → ℤ) (h : Clean (i + 1) S) :
    Clean i (coll ⟨i, hi⟩ S) := by
  intro x y hx h2
  rw [tr_coll_eq]
  by_cases hxu : x.1 = ⟨i, hi⟩
  · unfold tr_g; simp [hxu, h2]
  · have hx' : i + 1 ≤ x.1.val := by
      have : x.1.val ≠ i := fun e => hxu (Fin.ext e)
      omega
    unfold tr_g
    simp only [hxu, ite_false]
    split_ifs
    · apply Finset.sum_eq_zero; intro j _; exact h x _ hx' h2
    · rfl
    · exact h x y hx' h2

theorem nu_coll_le (u u' : Ty) (hne : u' ≠ u) (S : Lab m → Lab m → ℤ) :
    nu u' (coll u S) ≤ nu u' S := by
  unfold nu
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x.1 = u'
  · simp only [hx, ite_true]
    have hxu : x.1 ≠ u := hx ▸ hne
    simp_rw [tr_coll_other u S x _ hxu]
    exact tr_g_abs u (S x)
  · simp [hx]

theorem clean_zero (S : Lab m → Lab m → ℤ) (hsym : ∀ x y, S x y = S y x) (hc : Clean 0 S)
    (ht : ∀ a b, tcoll S a b = 0) : ∀ x y, S x y = 0 := by
  have h1 : ∀ x y : Lab m, x.2 ≠ 0 → S x y = 0 := fun x y h => hc x y (Nat.zero_le _) h
  intro x y
  by_cases hx : x.2 = 0
  · by_cases hy : y.2 = 0
    · have := ht x.1 y.1
      unfold tcoll at this
      rw [Finset.sum_eq_single (0 : ZMod m), Finset.sum_eq_single (0 : ZMod m)] at this
      · obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
        simp only at hx hy; subst hx hy; exact this
      · intro b _ hb; rw [hsym]; exact h1 _ _ hb
      · simp
      · intro b _ hb
        apply Finset.sum_eq_zero; intro j _; exact h1 _ _ hb
      · simp
    · rw [hsym]; exact h1 y x hy
  · exact h1 x y hx

theorem nrm_eq_nu (S : Lab m → Lab m → ℤ) : nrm S = ∑ u : Ty, nu u S := by
  unfold nrm nu
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  simp

theorem tcoll_nrm (E : Lab m → Lab m → ℤ) : nrm (tcoll E) ≤ nrm E := by
  unfold nrm tcoll
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum; intro a _
  calc ∑ b, (∑ i : ZMod m, ∑ j : ZMod m, E (a, i) (b, j)).natAbs
      ≤ ∑ b, ∑ i : ZMod m, ∑ j : ZMod m, (E (a, i) (b, j)).natAbs := by
        apply Finset.sum_le_sum; intro b _
        refine (Int.natAbs_sum_le _ _).trans ?_
        apply Finset.sum_le_sum; intro i _
        exact Int.natAbs_sum_le _ _
    _ = ∑ i : ZMod m, ∑ y : Lab m, (E (a, i) y).natAbs := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Fintype.sum_prod_type]

/-- Collapsing a lift gives back the walk on types, when consecutive types are different.
(Without that hypothesis it fails: a side between two clones of one type would be counted
twice.) -/
theorem lift_tcoll {L : ℕ} {e : ℕ → Ty} {w : ℕ → Lab m} (hw : IsLift m L e w)
    (he : ∀ i, e i ≠ e (i + 1)) (a b : Ty) :
    tcoll (cntZ L w) a b = cntZ L e a b :=
  tr_lift_tcoll hw he a b

end coll

theorem tr_tc_tot {m : ℕ} [NeZero m] (E : Lab m → Lab m → ℤ) (P : Ty → Ty → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a, ∑ b, (if P a b then ∑ i : ZMod m, ∑ j : ZMod m, E (a, i) (b, j) else 0) =
      ∑ x : Lab m, ∑ y : Lab m, (if P x.1 y.1 then E x y else 0) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp

theorem tr_tc_row {m : ℕ} [NeZero m] (E : Lab m → Lab m → ℤ) (P : Ty → Prop)
    [DecidablePred P] (a : Ty) :
    ∑ b, (if P b then ∑ i : ZMod m, ∑ j : ZMod m, E (a, i) (b, j) else 0) =
      ∑ i : ZMod m, ∑ y : Lab m, (if P y.1 then E (a, i) y else 0) := by
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp

theorem tr_swap3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℤ) :
    ∑ x, ∑ y, ∑ i, f x y i = ∑ i, ∑ x, ∑ y, f x y i := by
  calc ∑ x, ∑ y, ∑ i, f x y i = ∑ x, ∑ i, ∑ y, f x y i :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ i, ∑ x, ∑ y, f x y i := Finset.sum_comm

theorem coll_legal (k : ℕ) (u : Ty) (S : Lab (k + 1) → Lab (k + 1) → ℤ) (hS : Legal k S) :
    Legal k (coll u S) := by
  constructor
  · intro x y
    unfold coll
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hS.sym]; simp only [and_comm]
  · intro x y hxy
    unfold coll
    apply Finset.sum_eq_zero; intro x' _; apply Finset.sum_eq_zero; intro y' _
    split_ifs with h
    · apply hS.supp
      rw [← tr_lp_cl u x', ← tr_lp_cl u y', h.1, h.2, hxy]
    · rfl
  · intro x
    rw [tr_coll_row]
    apply Finset.sum_eq_zero; intro x' _
    split_ifs with h
    · rw [← hS.bal x']
      apply Finset.sum_congr rfl; intro y' _
      simp only [sgnZ, lsig, tr_cl_fst, ← h]
      rfl
    · rfl
  · intro x hx
    rw [tr_boole (fun y => lp y = 1), tr_boole (fun y => lp y = 2), tr_coll_row, tr_coll_row]
    apply Finset.sum_congr rfl; intro x' _
    split_ifs with h
    · have hx' : lp x' = 0 := by rw [← tr_lp_cl u x', h, hx]
      have := hS.arow x' hx'
      rw [tr_boole (fun y => lp y = 1), tr_boole (fun y => lp y = 2)] at this
      simpa only [tr_lp_cl] using this
    · rfl
  · have h1 : ∀ E : Lab (k + 1) → Lab (k + 1) → ℤ, ∑ x, ∑ y,
        (if lp x = 1 ∧ lp y = 2 then E x y else 0) =
        ∑ x, ∑ y, (if lp x = 1 ∧ lp y = 2 then 1 else 0) * E x y := by
      intro E; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      split_ifs <;> simp
    have h2 : ∀ E : Lab (k + 1) → Lab (k + 1) → ℤ, ∑ x, ∑ y,
        (if lp x = 0 ∧ lp y = 1 then E x y else 0) =
        ∑ x, ∑ y, (if lp x = 0 ∧ lp y = 1 then 1 else 0) * E x y := by
      intro E; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      split_ifs <;> simp
    have := hS.glob
    rw [h1, h2] at this ⊢
    rw [tr_coll_tot, tr_coll_tot]
    simpa only [tr_lp_cl] using this


theorem tcoll_legal (k : ℕ) (E : Lab (k + 1) → Lab (k + 1) → ℤ) (hE : Legal k E) :
    GLegal tp (sgnZ sig1) k (tcoll E) := by
  constructor
  · intro a b
    unfold tcoll
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact hE.sym _ _
  · intro a b h
    unfold tcoll
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    exact hE.supp _ _ h
  · intro a
    unfold tcoll
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    have := hE.bal (a, i)
    rw [Fintype.sum_prod_type] at this
    exact this
  · intro a ha
    unfold tcoll
    rw [tr_tc_row E (fun b => tp b = 1), tr_tc_row E (fun b => tp b = 2)]
    apply Finset.sum_congr rfl; intro i _
    exact hE.arow (a, i) ha
  · unfold tcoll
    rw [tr_tc_tot E (fun a b => tp a = 1 ∧ tp b = 2), tr_tc_tot E (fun a b => tp a = 0 ∧ tp b = 1)]
    exact hE.glob

theorem lift_legal (k : ℕ) (hk : 4 ≤ k) (i : Fin 64) (w : ℕ → Lab (k + 1))
    (hw : IsLift (k + 1) (2 * k + 1) (extA k i) w) : Legal k (cntZ (2 * k + 1) w) := by
  have hP := extA_pure k hk i
  have hL : 2 * k + 1 - 1 = 2 * k := by omega
  apply word_glegal lp (lsig sig1) k (by omega) w hw.1
    (lift_turning hw ((extA_tab k hk).turn i))
  · intro p
    simp only [lp, hw.2.1]
    exact hP.one p
  · simp only [lp, hw.2.1]
    have := hP.nb
    rw [hL] at this
    exact this

/-- Collapsing one type is paid for by four words for every unit on the rows of that type. -/
theorem coll_gen (k : ℕ) (hk : 4 ≤ k) (u : Ty) (S : Lab (k + 1) → Lab (k + 1) → ℤ)
    (hS : Legal k S) :
    Gen (2 * k + 1) (WA k) (4 * nu u S) (fun a b => S a b - coll u S a b) := by
  have hG := Gen.sum (L := 2 * k + 1) (W := WA k) (Finset.univ : Finset (ZMod (k + 1)))
    (fun j => if j = 0 then 0 else 4 * ∑ y, (S (u, j) y).natAbs)
    (fun j a b => if j = 0 then 0 else
        ∑ y, S (u, j) y * (eU (u, j) y a b - eU (u, (0 : ZMod (k + 1))) y a b))
    (by
      intro j _
      by_cases hj : j = 0
      · simp only [hj, ite_true]
        exact Gen.zero
      · simp only [hj, ite_false]
        apply row_gen k hk u j hj (S (u, j))
        · intro y hy; exact hS.supp _ _ hy.symm
        · have := hS.bal (u, j)
          exact this
        · intro hu; exact hS.arow (u, j) hu)
  have hn : ∑ j : ZMod (k + 1), (if j = 0 then 0 else 4 * ∑ y, (S (u, j) y).natAbs) ≤
      4 * nu u S := by
    have : nu u S = ∑ j : ZMod (k + 1), ∑ y, (S (u, j) y).natAbs := by
      unfold nu
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [this, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    split_ifs <;> simp
  refine Gen.mono (Gen.congr hG ?_) hn
  intro a b
  exact coll_sub u S hS.sym hS.supp a b


theorem core (k : ℕ) (hk : 4 ≤ k) (i : ℕ) (hi : i ≤ 12) :
    ∀ S : Lab (k + 1) → Lab (k + 1) → ℤ, Legal k S → (∀ a b, tcoll S a b = 0) → Clean i S →
      Gen (2 * k + 1) (WA k) (4 * ∑ u : Ty, if u.val < i then nu u S else 0) S := by
  induction i with
  | zero =>
    intro S hS h0 hc
    have hz := clean_zero S hS.sym hc h0
    exact Gen.mono (Gen.congr Gen.zero (fun x y => hz x y)) (Nat.zero_le _)
  | succ i ih =>
    intro S hS h0 hc
    have hi' : i < 12 := by omega
    set u : Ty := ⟨i, hi'⟩ with hu
    have hS' : Legal k (coll u S) := coll_legal k u S hS
    have h0' : ∀ a b, tcoll (coll u S) a b = 0 := fun a b => by rw [coll_tcoll]; exact h0 a b
    have hc' : Clean i (coll u S) := coll_clean i hi' S hc
    have hI := ih (by omega) (coll u S) hS' h0' hc'
    have hC := coll_gen k hk u S hS
    have hA := Gen.add hC hI
    refine Gen.mono (Gen.congr hA (fun x y => by ring)) ?_
    have hle : ∑ u' : Ty, (if u'.val < i then nu u' (coll u S) else 0) ≤
        ∑ u' : Ty, (if u'.val < i then nu u' S else 0) := by
      apply Finset.sum_le_sum; intro u' _
      split_ifs with h
      · apply nu_coll_le
        intro e; rw [e] at h; simp [hu] at h
      · exact le_rfl
    have hsplit : ∑ u' : Ty, (if u'.val < i + 1 then nu u' S else 0) =
        nu u S + ∑ u' : Ty, (if u'.val < i then nu u' S else 0) := by
      have : ∀ u' : Ty, (if u'.val < i + 1 then nu u' S else 0) =
          (if u = u' then nu u' S else 0) + (if u'.val < i then nu u' S else 0) := by
        intro u'
        by_cases h1 : u'.val < i
        · have : u ≠ u' := by intro e; rw [← e] at h1; simp [hu] at h1
          simp [h1, this, show u'.val < i + 1 by omega]
        · by_cases h2 : u'.val = i
          · have : u = u' := by rw [hu]; exact Fin.ext h2.symm
            simp [h1, this, show u'.val < i + 1 by omega]
          · have : u ≠ u' := by intro e; rw [← e] at h2; simp [hu] at h2
            simp [h1, this, show ¬ u'.val < i + 1 by omega]
      rw [Finset.sum_congr rfl (fun u' _ => this u'), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [hsplit]
    omega

/-- A legal vector that sums to zero over every pair of types. -/
theorem transfer_zero (k : ℕ) (hk : 4 ≤ k) (R : Lab (k + 1) → Lab (k + 1) → ℤ)
    (hR : Legal k R) (h0 : ∀ a b, tcoll R a b = 0) :
    Gen (2 * k + 1) (WA k) (4 * nrm R) R := by
  have hc : Clean 12 R := by
    intro x y hx _
    exact absurd x.1.isLt (by omega)
  have := core k hk 12 le_rfl R hR h0 hc
  have e : ∑ u : Ty, (if u.val < 12 then nu u R else 0) = nrm R := by
    rw [nrm_eq_nu]
    apply Finset.sum_congr rfl; intro u _
    simp [u.isLt]
  rw [e] at this
  exact this


/-- The transfer lemma. -/
theorem transfer (k : ℕ) (hk : 4 ≤ k) (E : Lab (k + 1) → Lab (k + 1) → ℤ) (hE : Legal k E) :
    Gen (2 * k + 1) (WA k) (1406 * k ^ 2 * nrm E) E := by
  have hT := extA_tab k hk
  obtain ⟨a, haD, hasum⟩ := type_solve k hk (tcoll E) (tcoll_legal k E hE)
  obtain ⟨e, he⟩ : ∃ e : Fin 31 → ℕ → Ty, e = fun i => extA k (bas0 (k0of k) i) := ⟨_, rfl⟩
  have hex : ∀ i, ∃ w : ℕ → Lab (k + 1), IsLift (k + 1) (2 * k + 1) (e i) w := by
    intro i
    obtain ⟨w, hw, -⟩ := lift_one (m := k + 1) (e i) (by rw [he]; exact hT.per _) (by omega)
      (fun x => by rw [he]; exact (hT.visits _ x).trans (Nat.le_succ k)) 0 0
    exact ⟨w, hw⟩
  choose w hw using hex
  obtain ⟨F, hF⟩ : ∃ F : Lab (k + 1) → Lab (k + 1) → ℤ,
    F = fun x y => ∑ i ∈ (Finset.univ : Finset (Fin 31)), a i * cntZ (2 * k + 1) (w i) x y :=
    ⟨_, rfl⟩
  have hw' : ∀ i, IsLift (k + 1) (2 * k + 1) (extA k (bas0 (k0of k) i)) (w i) := by
    intro i; have := hw i; rw [he] at this; exact this
  have hFgen : Gen (2 * k + 1) (WA k) (∑ i ∈ (Finset.univ : Finset (Fin 31)), (a i).natAbs * 1) F := by
    rw [hF]
    exact Gen.sum _ _ _ (fun i _ => Gen.smul (Gen.word (Or.inl ⟨_, hw' i⟩)) (a i))
  have hFleg : Legal k F := by
    rw [hF]
    exact GLegal.sum _ _ (fun i _ => GLegal.smul (lift_legal k hk _ (w i) (hw' i)) (a i))
  have hFn : nrm F ≤ (∑ i, (a i).natAbs) * (2 * (2 * k + 1)) := by
    rw [hF]
    refine (nrm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    rw [nrm_smul]
    exact Nat.mul_le_mul_left _ (nrm_cntZ_le _ _)
  obtain ⟨R, hR⟩ : ∃ R : Lab (k + 1) → Lab (k + 1) → ℤ, R = fun x y => E x y - F x y :=
    ⟨_, rfl⟩
  have hRleg : Legal k R := by rw [hR]; exact GLegal.sub hE hFleg
  have hR0 : ∀ p q, tcoll R p q = 0 := by
    intro p q
    have h1 : tcoll R p q = tcoll E p q - ∑ i, a i * tcoll (cntZ (2 * k + 1) (w i)) p q := by
      unfold tcoll
      simp only [hR, hF, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact tr_swap3 _
    rw [h1, haD p q]
    rw [sub_eq_zero]
    apply Finset.sum_congr rfl; intro i _
    rw [tr_lift_tcoll (hw' i)]
    intro j hj
    exact ((hT.turn (bas0 (k0of k) i)) j).1 (congrArg tp hj)
  have hRgen := transfer_zero k hk R hRleg hR0
  have hsum := Gen.add hRgen hFgen
  refine Gen.mono (Gen.congr hsum (fun x y => by rw [hR]; simp only [sub_add_cancel])) ?_
  -- arithmetic
  have hRn : nrm R ≤ nrm E + nrm F := by rw [hR]; exact nrm_sub_le E F
  have hD : nrm (tcoll E) ≤ nrm E := tcoll_nrm E
  have hA' : ∑ i, (a i).natAbs ≤ 77 * k * nrm E := hasum.trans (Nat.mul_le_mul_left _ hD)
  simp only [mul_one]
  generalize ∑ i, (a i).natAbs = A at hA' hFn ⊢
  generalize nrm E = N at hA' hRn ⊢
  generalize nrm F = NF at hRn hFn ⊢
  generalize nrm R = NR at hRn ⊢
  calc 4 * NR + A ≤ 4 * (N + A * (2 * (2 * k + 1))) + A := by
        have := hRn.trans (Nat.add_le_add_left hFn N)
        linarith
    _ = 4 * N + A * (16 * k + 9) := by ring
    _ ≤ 4 * N + 77 * k * N * (16 * k + 9) := by
        have := Nat.mul_le_mul_right (16 * k + 9) hA'
        linarith
    _ = (1232 * k ^ 2 + 693 * k + 4) * N := by ring
    _ ≤ 1406 * k ^ 2 * N := by
        apply Nat.mul_le_mul_right
        nlinarith

end TripartiteOdd
