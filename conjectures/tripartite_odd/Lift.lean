import conjectures.tripartite_odd.Walks

/-!
# Separating visits and translating (PROOF.md, sections 5 and 8)

A label is a type together with a clone number modulo `m`. `lift` gives each visit of a walk
to a type its own clone (the number of earlier visits to that type in the period), so a walk
with at most `m` visits to each type becomes a walk with different labels. `sh α β` moves the
clone numbers by `α`, `β`, `α + β` in the three parts; over all `m²` choices every pair of
labels in different parts is reached once from each pair of clones.
-/

namespace TripartiteOdd

open Finset

/-- A label: a type and a clone number. -/
abbrev Lab (m : ℕ) : Type := Ty × ZMod m

/-- The number of earlier visits, within the current period, to the type at position `i`. -/
def before (ℓ : ℕ) (w : ℕ → Ty) (i : ℕ) : ℕ := ((range (i % ℓ)).filter fun q => w q = w i).card

/-- The walk on labels: each visit gets the clone numbered by the earlier visits. -/
def lift (m ℓ : ℕ) (w : ℕ → Ty) (i : ℕ) : Lab m := (w i, (before ℓ w i : ZMod m))

/-- Translation of the clone numbers by `α`, `β`, `α + β` in the parts 0, 1, 2. -/
def sh {m : ℕ} (α β : ZMod m) (x : Lab m) : Lab m := (x.1, x.2 + ![α, β, α + β] (tp x.1))

theorem lift_fst (m ℓ : ℕ) (w : ℕ → Ty) (i : ℕ) : (lift m ℓ w i).1 = w i := rfl

theorem sh_fst {m : ℕ} (α β : ZMod m) (x : Lab m) : (sh α β x).1 = x.1 := rfl


private lemma lift_before_lt {ℓ : ℕ} {w : ℕ → Ty} {i j : ℕ} (hij : i < j) (hjℓ : j < ℓ)
    (he : w i = w j) : before ℓ w i < before ℓ w j := by
  unfold before
  rw [Nat.mod_eq_of_lt (hij.trans hjℓ), Nat.mod_eq_of_lt hjℓ, he]
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [hij, he], by simp⟩
  · intro q hq
    simp only [mem_filter, mem_range] at hq ⊢
    exact ⟨hq.1.trans hij, hq.2⟩

private lemma lift_before_lt_vis {ℓ : ℕ} {w : ℕ → Ty} {j : ℕ} (hj : j < ℓ) :
    before ℓ w j < vis ℓ w (w j) := by
  unfold before vis
  rw [Nat.mod_eq_of_lt hj, ← card_filter]
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [hj], by simp⟩
  · intro q hq
    simp only [mem_filter, mem_range] at hq ⊢
    exact ⟨hq.1.trans hj, hq.2⟩

private lemma lift_sum_one {m : ℕ} (P : ZMod m × ZMod m → Prop) [DecidablePred P]
    (x0 : ZMod m × ZMod m) (h : ∀ x, P x ↔ x = x0) [Fintype (ZMod m)] :
    ∑ x : ZMod m × ZMod m, (if P x then 1 else 0 : ℕ) = 1 := by
  simp_rw [h]
  simp

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private lemma lift_key {m : ℕ} [NeZero m] (p p' : Fin 3) (hp : p ≠ p') (c d e f : ZMod m) :
    ∑ x : ZMod m × ZMod m, (if c + ![x.1, x.2, x.1 + x.2] p = e ∧
      d + ![x.1, x.2, x.1 + x.2] p' = f then 1 else 0 : ℕ) = 1 := by
  fin_cases p <;> fin_cases p' <;> simp at hp
  · refine lift_sum_one _ (e - c, f - d) fun x => ?_
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h1 - h2
        | linear_combination h2 - h1
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor <;> ring
  · refine lift_sum_one _ (e - c, f - d - (e - c)) fun x => ?_
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h1 - h2
        | linear_combination h2 - h1
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor <;> ring
  · refine lift_sum_one _ (f - d, e - c) fun x => ?_
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h1 - h2
        | linear_combination h2 - h1
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor <;> ring
  · refine lift_sum_one _ (f - d - (e - c), e - c) fun x => ?_
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h1 - h2
        | linear_combination h2 - h1
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor <;> ring
  · refine lift_sum_one _ (f - d, e - c - (f - d)) fun x => ?_
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h1 - h2
        | linear_combination h2 - h1
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor <;> ring
  · refine lift_sum_one _ (e - c - (f - d), f - d) fun x => ?_
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h1 - h2
        | linear_combination h2 - h1
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor <;> ring

private lemma lift_edge_split {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) (x y : α) :
    edge x y a b = (if x = a ∧ y = b then 1 else 0) + (if x = b ∧ y = a then 1 else 0) := by
  unfold edge
  by_cases h1 : x = a ∧ y = b
  · have h2 : ¬ (x = b ∧ y = a) := fun h2 => hab (h1.1.symm.trans h2.1)
    simp [h1, hab]
  · by_cases h2 : x = b ∧ y = a <;> simp [h1, h2, hab, Ne.symm hab]

private lemma lift_piece {m : ℕ} [NeZero m] (x y g h : Lab m) (hgh : tp g.1 ≠ tp h.1) :
    ∑ s : ZMod m × ZMod m, (if sh s.1 s.2 x = g ∧ sh s.1 s.2 y = h then 1 else 0 : ℕ) =
      if x.1 = g.1 ∧ y.1 = h.1 then 1 else 0 := by
  by_cases hc : x.1 = g.1 ∧ y.1 = h.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine Eq.trans ?_ (lift_key (tp g.1) (tp h.1) hgh x.2 y.2 g.2 h.2)
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [sh, Prod.ext_iff, hc.1, hc.2, true_and]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    refine Finset.sum_eq_zero fun s _ => ?_
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨h1, h2⟩
    exact hc ⟨(sh_fst _ _ x).symm.trans (congrArg Prod.fst h1),
      (sh_fst _ _ y).symm.trans (congrArg Prod.fst h2)⟩

theorem lift_per {ℓ : ℕ} {w : ℕ → Ty} (m : ℕ) (hw : Per ℓ w) : Per ℓ (lift m ℓ w) := by
  intro i
  simp only [lift, before, hw i, Nat.add_mod_right]

/-- If no type is visited more than `m` times, the lifted walk has `ℓ` different labels. -/
theorem lift_inj {m ℓ : ℕ} {w : ℕ → Ty} (hw : Per ℓ w) (hv : ∀ x, vis ℓ w x ≤ m) :
    ∀ i j, i < ℓ → j < ℓ → lift m ℓ w i = lift m ℓ w j → i = j := by
  intro i j hi hj h
  have h1 : w i = w j := congrArg Prod.fst h
  have h2 : ((before ℓ w i : ℕ) : ZMod m) = (before ℓ w j : ℕ) := congrArg Prod.snd h
  have bi : before ℓ w i < m := (lift_before_lt_vis hi).trans_le (hv _)
  have bj : before ℓ w j < m := (lift_before_lt_vis hj).trans_le (hv _)
  have hb : before ℓ w i = before ℓ w j := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt bi, Nat.mod_eq_of_lt bj] at h2
    exact h2
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd hb (lift_before_lt hij hj h1).ne
  · exact hij
  · exact absurd hb.symm (lift_before_lt hij hi h1.symm).ne

theorem sh_injective {m : ℕ} (α β : ZMod m) : Function.Injective (sh α β) := by
  intro x y h
  have h1 : x.1 = y.1 := (sh_fst α β x).symm.trans ((congrArg Prod.fst h).trans (sh_fst α β y))
  have h2 := congrArg Prod.snd h
  simp only [sh] at h2
  rw [h1] at h2
  exact Prod.ext h1 (add_right_cancel h2)

/-- Over all translations, a walk on labels meets a pair of labels in different parts as
often as its walk on types meets their pair of types. -/
theorem translate_count {m : ℕ} [NeZero m] (ℓ : ℕ) (v : ℕ → Lab m) (g h : Lab m)
    (hgh : tp g.1 ≠ tp h.1) :
    ∑ x : ZMod m × ZMod m, ecnt ℓ (fun i => sh x.1 x.2 (v i)) g h =
      ecnt ℓ (fun i => (v i).1) g.1 h.1 := by
  unfold ecnt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  have hne : g.1 ≠ h.1 := fun e => hgh (congrArg tp e)
  have hne' : g ≠ h := fun e => hne (congrArg Prod.fst e)
  simp_rw [lift_edge_split hne']
  rw [lift_edge_split hne, Finset.sum_add_distrib, lift_piece (v i) (v (i + 1)) g h hgh,
    lift_piece (v i) (v (i + 1)) h g (Ne.symm hgh)]

end TripartiteOdd
