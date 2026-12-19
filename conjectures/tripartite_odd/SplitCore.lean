import conjectures.tripartite_odd.SplitDefs

/-!
# The splitting lemma in terms of labels (PROOF.md, section 1)

This is `conjectures/tripartite_c7/SplitCore.lean` with the cycle length 7 replaced by any
length `L ≥ 3`.
-/

namespace TripartiteOdd

namespace SplitCoreAux

variable {G ι : Type} {L : ℕ} [NeZero L]

/-! ### Positions on a cycle -/

theorem nx_pv (o : ι × Fin L) : nx (pv o) = o := by
  obtain ⟨k, i⟩ := o
  simp [nx, pv]

theorem pv_nx (o : ι × Fin L) : pv (nx o) = o := by
  obtain ⟨k, i⟩ := o
  simp [nx, pv]

theorem finL_succ_ne (hL : 3 ≤ L) (i : Fin L) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin L) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this
  have h2 := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h2
  omega

theorem finL_pred_ne_succ (hL : 3 ≤ L) (i : Fin L) : i - 1 ≠ i + 1 := by
  intro h
  have h1 : (1 : Fin L) + 1 = 0 := by
    have := congrArg (fun x => i + 1 - x) h
    simp only [sub_self] at this
    rw [← this]
    abel
  have h2 := congrArg Fin.val h1
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < L by omega),
    Nat.mod_eq_of_lt (show 1 + 1 < L by omega)] at h2
  omega

/-- The group at an occurrence. -/
def grp (c : ι → Fin L → G) (o : ι × Fin L) : G := c o.1 o.2

omit [NeZero L] in
theorem lab_eq_iff (c : ι → Fin L → G) (idx : ι × Fin L → ℕ) (o : ι × Fin L) (x : G × ℕ) :
    lab c idx o = x ↔ grp c o = x.1 ∧ idx o = x.2 := by
  obtain ⟨g, a⟩ := x
  simp [lab, grp, Prod.ext_iff]

theorem grp_nx_ne (hL : 3 ≤ L) (c : ι → Fin L → G) (hinj : ∀ k, Function.Injective (c k))
    (o : ι × Fin L) : grp c (nx o) ≠ grp c o := by
  intro h
  exact finL_succ_ne hL o.2 (hinj o.1 h)

theorem grp_pv_ne_nx (hL : 3 ≤ L) (c : ι → Fin L → G) (hinj : ∀ k, Function.Injective (c k))
    (o : ι × Fin L) : grp c (pv o) ≠ grp c (nx o) := by
  intro h
  exact finL_pred_ne_succ hL o.2 (hinj o.1 h)

theorem gp_pv_ne (gp : G → Fin 3) (c : ι → Fin L → G)
    (hpart : ∀ k i, gp (c k i) ≠ gp (c k (i + 1))) (o : ι × Fin L) :
    gp (grp c (pv o)) ≠ gp (grp c o) := by
  have h := hpart o.1 (o.2 - 1)
  rw [sub_add_cancel] at h
  exact h

/-! ### Counting lemmas -/

theorem card_filter_nx [Fintype ι] (P : ι × Fin L → Prop) [DecidablePred P] :
    (Finset.univ.filter fun o => P (nx o)).card = (Finset.univ.filter P).card := by
  apply Finset.card_nbij' nx pv
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ha
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    rw [nx_pv]
    exact ha
  · intro a _
    exact pv_nx a
  · intro a _
    exact nx_pv a

theorem card_sub {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (Q : α → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter fun o : {o // p o} => Q o.1).card =
      (Finset.univ.filter fun o => p o ∧ Q o).card := by
  apply Finset.card_bij (fun a _ => a.1)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨a.2, ha⟩
  · intro a₁ _ a₂ _ h
    exact Subtype.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

theorem ecount_comm [Fintype ι] [DecidableEq G] (c : ι → Fin L → G) (idx : ι × Fin L → ℕ)
    (x y : G × ℕ) : Ecount c idx x y = Ecount c idx y x := by
  unfold Ecount
  congr 1
  apply Finset.filter_congr
  intro o _
  exact or_comm

/-- The sides with ends labelled `x` and `y` correspond to the occurrences labelled `x`
having a neighbour labelled `y`. -/
theorem ecount_eq_passages [Fintype ι] [DecidableEq ι] [DecidableEq G] (hL : 3 ≤ L) (c : ι → Fin L → G)
    (hinj : ∀ k, Function.Injective (c k)) (idx : ι × Fin L → ℕ) (x y : G × ℕ)
    (hxy : x.1 ≠ y.1) :
    Ecount c idx x y = (Finset.univ.filter fun o =>
      lab c idx o = x ∧ (lab c idx (pv o) = y ∨ lab c idx (nx o) = y)).card := by
  unfold Ecount
  have e1 : (Finset.univ.filter fun o =>
      lab c idx o = x ∧ (lab c idx (pv o) = y ∨ lab c idx (nx o) = y)) =
      Finset.univ.filter fun o =>
        (lab c idx o = x ∧ lab c idx (nx o) = y) ∨ (lab c idx o = x ∧ lab c idx (pv o) = y) := by
    apply Finset.filter_congr
    intro o _
    tauto
  rw [e1, Finset.filter_or, Finset.filter_or, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · congr 1
    have e2 := card_filter_nx (fun o => lab c idx o = x ∧ lab c idx (pv o) = y)
    rw [← e2]
    congr 1
    apply Finset.filter_congr
    intro o _
    rw [pv_nx]
    exact and_comm
  · apply Finset.disjoint_filter.2
    rintro o _ ⟨_, h1⟩ ⟨_, h2⟩
    rw [lab_eq_iff] at h1 h2
    exact grp_pv_ne_nx hL c hinj o (h2.1.trans h1.1.symm)
  · apply Finset.disjoint_filter.2
    rintro o _ ⟨h1, _⟩ ⟨h2, _⟩
    exact hxy (by rw [← h1, ← h2])

/-! ### The weights and the invariant -/

/-- The weight of a label after the groups of `D` have been split. -/
def om [DecidableEq G] (n : G → ℕ) (D : Finset G) (x : G × ℕ) : ℕ :=
  if x.1 ∈ D then (if x.2 < n x.1 then 1 else 0) else (if x.2 = 0 then n x.1 else 0)

theorem om_insert_self [DecidableEq G] (n : G → ℕ) (D : Finset G) (g : G) (a : ℕ) :
    om n (insert g D) (g, a) = if a < n g then 1 else 0 := by
  simp [om]

theorem om_insert_ne [DecidableEq G] (n : G → ℕ) (D : Finset G) (g : G) (x : G × ℕ)
    (h : x.1 ≠ g) : om n (insert g D) x = om n D x := by
  simp [om, Finset.mem_insert, h]

theorem om_not_mem [DecidableEq G] (n : G → ℕ) (D : Finset G) (g : G) (hg : g ∉ D) :
    om n D (g, 0) = n g := by
  simp [om, hg]

theorem om_univ [Fintype G] [DecidableEq G] (n : G → ℕ) (x : G × ℕ) :
    om n Finset.univ x = if x.2 < n x.1 then 1 else 0 := by
  simp [om]

/-- The invariant after the groups of `D` have been split. -/
def Inv [Fintype ι] [DecidableEq G] (gp : G → Fin 3) (n : G → ℕ) (c : ι → Fin L → G)
    (D : Finset G) (idx : ι × Fin L → ℕ) : Prop :=
  (∀ o, grp c o ∉ D → idx o = 0) ∧
    ∀ x y : G × ℕ, gp x.1 ≠ gp y.1 → Ecount c idx x y = om n D x * om n D y

theorem inv_empty [Fintype ι] [DecidableEq G] (gp : G → Fin 3) (n : G → ℕ)
    (c : ι → Fin L → G)
    (hcount : ∀ g h, gp g ≠ gp h →
      (Finset.univ.filter fun o : ι × Fin L =>
        (c o.1 o.2 = g ∧ c o.1 (o.2 + 1) = h) ∨ (c o.1 o.2 = h ∧ c o.1 (o.2 + 1) = g)).card
        = n g * n h) :
    Inv gp n c ∅ (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro ⟨g, a⟩ ⟨h, b⟩ hgh
  simp only [om, Finset.notMem_empty, ite_false]
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [ite_true]
    rw [← hcount g h hgh]
    unfold Ecount
    congr 1
    apply Finset.filter_congr
    intro o _
    simp [lab, nx]
  · have hz : Ecount c (fun _ => 0) (g, a) (h, b) = 0 := by
      unfold Ecount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro o _ ho
      simp only [lab, Prod.mk.injEq] at ho
      omega
    rw [hz]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
      simp [hb]
    · simp [ha]

/-! ### One step: splitting the group `g` -/

omit [NeZero L] in
theorem lab_congr (c : ι → Fin L → G) (idx idx' : ι × Fin L → ℕ) (g : G)
    (hsame : ∀ o, grp c o ≠ g → idx' o = idx o) (y : G × ℕ) (hy : y.1 ≠ g)
    (o : ι × Fin L) : lab c idx' o = y ↔ lab c idx o = y := by
  rw [lab_eq_iff, lab_eq_iff]
  by_cases h : grp c o = g
  · constructor
    · rintro ⟨h1, _⟩
      exact absurd (h1.symm.trans h) hy
    · rintro ⟨h1, _⟩
      exact absurd (h1.symm.trans h) hy
  · rw [hsame o h]

theorem ecount_unchanged [Fintype ι] [DecidableEq G] (c : ι → Fin L → G)
    (idx idx' : ι × Fin L → ℕ) (g : G) (hsame : ∀ o, grp c o ≠ g → idx' o = idx o)
    (x y : G × ℕ) (hx : x.1 ≠ g) (hy : y.1 ≠ g) :
    Ecount c idx' x y = Ecount c idx x y := by
  unfold Ecount
  congr 1
  apply Finset.filter_congr
  intro o _
  simp only [lab_congr c idx idx' g hsame x hx, lab_congr c idx idx' g hsame y hy]

/-- The degree condition of `exists_equitable` in the step. -/
theorem hdeg_step [Fintype ι] [DecidableEq ι] [DecidableEq G] (hL : 3 ≤ L) (gp : G → Fin 3) (n : G → ℕ)
    (c : ι → Fin L → G) (hinj : ∀ k, Function.Injective (c k))
    (hpart : ∀ k i, gp (c k i) ≠ gp (c k (i + 1)))
    (D : Finset G) (g : G) (hg : g ∉ D) (idx : ι × Fin L → ℕ) (hI : Inv gp n c D idx)
    (l : G × ℕ) :
    (Finset.univ.filter fun o : {o // grp c o = g} =>
      lab c idx (pv o.1) = l ∨ lab c idx (nx o.1) = l).card =
      n g * (if gp l.1 ≠ gp g then om n D l else 0) := by
  have e : (Finset.univ.filter fun o : {o // grp c o = g} =>
      lab c idx (pv o.1) = l ∨ lab c idx (nx o.1) = l).card =
      (Finset.univ.filter fun o =>
        grp c o = g ∧ (lab c idx (pv o) = l ∨ lab c idx (nx o) = l)).card :=
    card_sub (fun o => grp c o = g) (fun o => lab c idx (pv o) = l ∨ lab c idx (nx o) = l)
  rw [e]
  by_cases hl : gp l.1 = gp g
  · simp only [hl, ne_eq, not_true_eq_false, ite_false, mul_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro o _ ⟨ho, h | h⟩
    · rw [lab_eq_iff] at h
      apply gp_pv_ne gp c hpart o
      rw [h.1, hl, ho]
    · rw [lab_eq_iff] at h
      apply hpart o.1 o.2
      have h1 : c o.1 (o.2 + 1) = l.1 := h.1
      have h2 : c o.1 o.2 = g := ho
      rw [h1, h2, hl]
  · simp only [ne_eq, hl, not_false_eq_true, ite_true]
    have hgl : g ≠ l.1 := fun h => hl (by rw [h])
    have e2 : (Finset.univ.filter fun o =>
        grp c o = g ∧ (lab c idx (pv o) = l ∨ lab c idx (nx o) = l)) =
        Finset.univ.filter fun o =>
          lab c idx o = (g, 0) ∧ (lab c idx (pv o) = l ∨ lab c idx (nx o) = l) := by
      apply Finset.filter_congr
      intro o _
      rw [lab_eq_iff c idx o (g, 0)]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, hI.1 o (by rw [h1]; exact hg)⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [e2, ← ecount_eq_passages hL c hinj idx (g, 0) l hgl,
      hI.2 (g, 0) l (fun h => hl h.symm), om_not_mem n D g hg]

/-- The new count at a split group. -/
theorem ecount_new [Fintype ι] [DecidableEq ι] [DecidableEq G] (hL : 3 ≤ L) (gp : G → Fin 3) (n : G → ℕ)
    (c : ι → Fin L → G) (hinj : ∀ k, Function.Injective (c k))
    (D : Finset G) (g : G) (idx idx' : ι × Fin L → ℕ)
    (hsame : ∀ o, grp c o ≠ g → idx' o = idx o)
    (hcnt : ∀ (y : G × ℕ) (a : ℕ), gp y.1 ≠ gp g →
      (Finset.univ.filter fun o =>
        grp c o = g ∧ idx' o = a ∧ (lab c idx (pv o) = y ∨ lab c idx (nx o) = y)).card =
        if a < n g then om n D y else 0)
    (a : ℕ) (y : G × ℕ) (hy : gp y.1 ≠ gp g) :
    Ecount c idx' (g, a) y = om n (insert g D) (g, a) * om n (insert g D) y := by
  have hyg : y.1 ≠ g := fun h => hy (by rw [h])
  rw [ecount_eq_passages hL c hinj idx' (g, a) y (fun h => hyg h.symm), om_insert_self,
    om_insert_ne n D g y hyg]
  have e : (Finset.univ.filter fun o =>
      lab c idx' o = (g, a) ∧ (lab c idx' (pv o) = y ∨ lab c idx' (nx o) = y)) =
      Finset.univ.filter fun o =>
        grp c o = g ∧ idx' o = a ∧ (lab c idx (pv o) = y ∨ lab c idx (nx o) = y) := by
    apply Finset.filter_congr
    intro o _
    rw [lab_eq_iff, lab_congr c idx idx' g hsame y hyg, lab_congr c idx idx' g hsame y hyg,
      and_assoc]
  rw [e, hcnt y a hy]
  by_cases ha : a < n g
  · simp [ha]
  · simp [ha]

theorem inv_insert [Fintype ι] [DecidableEq ι] [DecidableEq G] (hL : 3 ≤ L) (gp : G → Fin 3) (n : G → ℕ)
    (c : ι → Fin L → G) (hinj : ∀ k, Function.Injective (c k))
    (D : Finset G) (g : G) (idx idx' : ι × Fin L → ℕ) (hI : Inv gp n c D idx)
    (hsame : ∀ o, grp c o ≠ g → idx' o = idx o)
    (hcnt : ∀ (y : G × ℕ) (a : ℕ), gp y.1 ≠ gp g →
      (Finset.univ.filter fun o =>
        grp c o = g ∧ idx' o = a ∧ (lab c idx (pv o) = y ∨ lab c idx (nx o) = y)).card =
        if a < n g then om n D y else 0) :
    Inv gp n c (insert g D) idx' := by
  constructor
  · intro o ho
    rw [Finset.mem_insert, not_or] at ho
    rw [hsame o ho.1]
    exact hI.1 o ho.2
  · intro x y hxy
    by_cases hx : x.1 = g
    · obtain ⟨xg, a⟩ := x
      simp only at hx
      subst hx
      exact ecount_new hL gp n c hinj D xg idx idx' hsame hcnt a y (fun h => hxy h.symm)
    · by_cases hy : y.1 = g
      · obtain ⟨yg, b⟩ := y
        simp only at hy
        subst hy
        rw [ecount_comm, mul_comm]
        exact ecount_new hL gp n c hinj D yg idx idx' hsame hcnt b x hxy
      · rw [ecount_unchanged c idx idx' g hsame x y hx hy, hI.2 x y hxy,
          om_insert_ne n D g x hx, om_insert_ne n D g y hy]

theorem inv_step [Fintype ι] [DecidableEq ι] [DecidableEq G] (hL : 3 ≤ L) (gp : G → Fin 3) (n : G → ℕ)
    (c : ι → Fin L → G) (σ : G → G → Bool)
    (hinj : ∀ k, Function.Injective (c k))
    (hpart : ∀ k i, gp (c k i) ≠ gp (c k (i + 1)))
    (hσ : ∀ k i, σ (c k i) (c k (i - 1)) ≠ σ (c k i) (c k (i + 1)))
    (D : Finset G) (g : G) (hg : g ∉ D) (idx : ι × Fin L → ℕ) (hI : Inv gp n c D idx) :
    ∃ idx', Inv gp n c (insert g D) idx' := by
  have hcol : ∀ o : {o // grp c o = g},
      (fun l : G × ℕ => σ g l.1) (lab c idx (pv o.1)) ≠
        (fun l : G × ℕ => σ g l.1) (lab c idx (nx o.1)) := by
    intro o
    have h := hσ o.1.1 o.1.2
    have h2 : c o.1.1 o.1.2 = g := o.2
    rw [h2] at h
    exact h
  obtain ⟨f, hf1, hf2⟩ := exists_equitable (O := {o // grp c o = g}) (Λ := G × ℕ)
    (fun o => lab c idx (pv o.1)) (fun o => lab c idx (nx o.1)) (fun l => σ g l.1) hcol
    (n g) (fun l => if gp l.1 ≠ gp g then om n D l else 0)
    (hdeg_step hL gp n c hinj hpart D g hg idx hI)
  let idx' : ι × Fin L → ℕ := fun o => if h : grp c o = g then f ⟨o, h⟩ else idx o
  have hpos : ∀ o (h : grp c o = g), idx' o = f ⟨o, h⟩ := fun o h => by simp [idx', h]
  have hsame : ∀ o, grp c o ≠ g → idx' o = idx o := fun o h => by simp [idx', h]
  refine ⟨idx', inv_insert hL gp n c hinj D g idx idx' hI hsame ?_⟩
  intro y a hy
  have e : (Finset.univ.filter fun o : {o // grp c o = g} =>
      idx' o.1 = a ∧ (lab c idx (pv o.1) = y ∨ lab c idx (nx o.1) = y)).card =
      (Finset.univ.filter fun o =>
        grp c o = g ∧ idx' o = a ∧ (lab c idx (pv o) = y ∨ lab c idx (nx o) = y)).card :=
    card_sub (fun o => grp c o = g)
      (fun o => idx' o = a ∧ (lab c idx (pv o) = y ∨ lab c idx (nx o) = y))
  rw [← e]
  have e2 : (Finset.univ.filter fun o : {o // grp c o = g} =>
      idx' o.1 = a ∧ (lab c idx (pv o.1) = y ∨ lab c idx (nx o.1) = y)) =
      Finset.univ.filter fun o : {o // grp c o = g} =>
        f o = a ∧ (lab c idx (pv o.1) = y ∨ lab c idx (nx o.1) = y) := by
    apply Finset.filter_congr
    intro o _
    rw [hpos o.1 o.2]
  rw [e2]
  by_cases ha : a < n g
  · rw [hf2 y a ha]
    simp [ha, hy]
  · simp only [ha, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro o _ ⟨h1, _⟩
    exact ha (h1 ▸ hf1 o)

end SplitCoreAux

open SplitCoreAux in
/-- The splitting lemma (PROOF.md, section 1), in terms of labels: if the group cycles are
simple, change part at every step, turn at every visit, and use each pair of groups in
different parts as often as the product of the two group sizes `n`, then the occurrences can
be given vertex indices so that every pair of labels `(g, a)`, `(h, b)` with `a < n g`,
`b < n h` in different parts is a side exactly once, and no other pair of labels in different
parts is a side. -/
theorem split_core {G ι : Type} [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (gp : G → Fin 3) (n : G → ℕ) (c : ι → Fin L → G) (σ : G → G → Bool)
    (hinj : ∀ k, Function.Injective (c k))
    (hpart : ∀ k i, gp (c k i) ≠ gp (c k (i + 1)))
    (hσ : ∀ k i, σ (c k i) (c k (i - 1)) ≠ σ (c k i) (c k (i + 1)))
    (hcount : ∀ g h, gp g ≠ gp h →
      (Finset.univ.filter fun o : ι × Fin L =>
        (c o.1 o.2 = g ∧ c o.1 (o.2 + 1) = h) ∨ (c o.1 o.2 = h ∧ c o.1 (o.2 + 1) = g)).card
        = n g * n h) :
    ∃ idx : ι × Fin L → ℕ, ∀ x y : G × ℕ, gp x.1 ≠ gp y.1 →
      Ecount c idx x y = (if x.2 < n x.1 then 1 else 0) * (if y.2 < n y.1 then 1 else 0) := by
  have hall : ∀ D : Finset G, ∃ idx, Inv gp n c D idx := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, inv_empty gp n c hcount⟩
    | insert g D hg ih =>
      obtain ⟨idx, hI⟩ := ih
      exact inv_step hL gp n c σ hinj hpart hσ D g hg idx hI
  obtain ⟨idx, hI⟩ := hall Finset.univ
  refine ⟨idx, fun x y hxy => ?_⟩
  rw [hI.2 x y hxy, om_univ, om_univ]


end TripartiteOdd
