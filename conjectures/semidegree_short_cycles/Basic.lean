import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Reflexive relations as maps `V → Finset V`, images of sets, powers, and the potential `f`. -/

namespace KN

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The set reached from `X` by one step of `A`. -/
def im (A : V → Finset V) (X : Finset V) : Finset V := X.biUnion A

/-- `pw G s v`: the points reached from `v` by `s` steps of `G`. -/
def pw (G : V → Finset V) : ℕ → V → Finset V
  | 0 => fun v => {v}
  | s + 1 => fun v => im G (pw G s v)

/-- At most one of `u → v`, `v → u` for `u ≠ v`. -/
def Oriented (H : V → Finset V) : Prop := ∀ u v, v ∈ H u → u ∈ H v → u = v

omit [Fintype V] in
theorem mem_im {A : V → Finset V} {X : Finset V} {y : V} : y ∈ im A X ↔ ∃ x ∈ X, y ∈ A x := by
  simp [im]

omit [Fintype V] in
theorem im_mono {A : V → Finset V} {X Y : Finset V} (h : X ⊆ Y) : im A X ⊆ im A Y := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_im.1 hy
  exact mem_im.2 ⟨x, h hx, hy⟩

omit [Fintype V] in
theorem im_union (A : V → Finset V) (X Y : Finset V) : im A (X ∪ Y) = im A X ∪ im A Y := by
  ext y
  simp only [mem_im, Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, hy⟩
    · exact Or.inl ⟨x, hx, hy⟩
    · exact Or.inr ⟨x, hx, hy⟩
  · rintro (⟨x, hx, hy⟩ | ⟨x, hx, hy⟩)
    · exact ⟨x, Or.inl hx, hy⟩
    · exact ⟨x, Or.inr hx, hy⟩

omit [Fintype V] in
theorem im_single (A : V → Finset V) (v : V) : im A {v} = A v := by
  simp [im]

omit [Fintype V] in
theorem mem_pw_add (G : V → Finset V) (s t : ℕ) (v y : V) :
    y ∈ pw G (s + t) v ↔ ∃ u ∈ pw G s v, y ∈ pw G t u := by
  induction t generalizing y with
  | zero => simp [pw]
  | succ t ih =>
    rw [← add_assoc]
    simp only [pw, mem_im]
    constructor
    · rintro ⟨x, hx, hy⟩
      obtain ⟨u, hu, hx⟩ := (ih x).1 hx
      exact ⟨u, hu, x, hx, hy⟩
    · rintro ⟨u, hu, x, hx, hy⟩
      exact ⟨x, (ih x).2 ⟨u, hu, hx⟩, hy⟩

omit [Fintype V] in
theorem pw_one (G : V → Finset V) (v : V) : pw G 1 v = G v := by
  simp [pw, im_single]

omit [Fintype V] in
theorem im_pw_im (G : V → Finset V) (s : ℕ) (X : Finset V) :
    im (pw G s) (im G X) = im (pw G (s + 1)) X := by
  ext y
  simp only [mem_im]
  constructor
  · rintro ⟨x, ⟨z, hz, hx⟩, hy⟩
    refine ⟨z, hz, ?_⟩
    rw [add_comm, mem_pw_add]
    exact ⟨x, by rwa [pw_one], hy⟩
  · rintro ⟨z, hz, hy⟩
    rw [add_comm, mem_pw_add] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ⟨x, ⟨z, hz, by rwa [pw_one] at hx⟩, hy⟩

omit [Fintype V] in
theorem im_im_pw (G : V → Finset V) (s : ℕ) (X : Finset V) :
    im G (im (pw G s) X) = im (pw G (s + 1)) X := by
  ext y
  simp only [mem_im, pw]
  constructor
  · rintro ⟨x, ⟨z, hz, hx⟩, hy⟩
    exact ⟨z, hz, x, hx, hy⟩
  · rintro ⟨z, hz, x, hx, hy⟩
    exact ⟨x, ⟨z, hz, hx⟩, hy⟩

omit [Fintype V] in
theorem im_pw_zero (G : V → Finset V) (X : Finset V) : im (pw G 0) X = X := by
  ext y; simp [mem_im, pw]

section refl
variable {G : V → Finset V} (hG : ∀ v, v ∈ G v)
include hG

omit [Fintype V] in
theorem self_mem_pw (s : ℕ) (v : V) : v ∈ pw G s v := by
  induction s with
  | zero => simp [pw]
  | succ s ih => exact mem_im.2 ⟨v, ih, hG v⟩

omit [Fintype V] in
theorem pw_mono {s t : ℕ} (h : s ≤ t) (v : V) : pw G s v ⊆ pw G t v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  intro y hy
  exact (mem_pw_add G s d v y).2 ⟨y, hy, self_mem_pw hG d y⟩

omit [Fintype V] in
theorem subset_im_pw (s : ℕ) (X : Finset V) : X ⊆ im (pw G s) X :=
  fun x hx => mem_im.2 ⟨x, hx, self_mem_pw hG s x⟩

end refl

/-- The potential: sum over `s = 1, …, j` of `|X G^s| - |X|`. -/
def f (G : V → Finset V) (j : ℕ) (X : Finset V) : ℤ :=
  ∑ s ∈ Finset.range j, (((im (pw G (s + 1)) X).card : ℤ) - X.card)

omit [Fintype V] in
theorem f_submod (G : V → Finset V) (j : ℕ) (X Y : Finset V) :
    f G j (X ∩ Y) + f G j (X ∪ Y) ≤ f G j X + f G j Y := by
  unfold f
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have h1 := Finset.card_union_add_card_inter (im (pw G (s + 1)) X) (im (pw G (s + 1)) Y)
  have h2 := Finset.card_union_add_card_inter X Y
  have h3 : (im (pw G (s + 1)) (X ∩ Y)).card ≤
      (im (pw G (s + 1)) X ∩ im (pw G (s + 1)) Y).card :=
    Finset.card_le_card (Finset.subset_inter (im_mono Finset.inter_subset_left)
      (im_mono Finset.inter_subset_right))
  rw [im_union]
  zify at h1 h2 h3
  linarith

omit [Fintype V] in
/-- One step of `G` changes the potential by `(|X G^{j+1}| - |X G|) - j (|X G| - |X|)`. -/
theorem f_step (G : V → Finset V) (j : ℕ) (X : Finset V) :
    f G j (im G X) = f G j X + (((im (pw G (j + 1)) X).card : ℤ) - (im G X).card)
      - j * (((im G X).card : ℤ) - X.card) := by
  unfold f
  simp only [im_pw_im, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h := Finset.sum_range_succ (fun s => ((im (pw G (s + 1)) X).card : ℤ)) j
  have h' := Finset.sum_range_succ' (fun s => ((im (pw G (s + 1)) X).card : ℤ)) j
  have h1 : im (pw G (0 + 1)) X = im G X := by
    ext y; simp [mem_im, pw_one]
  rw [h1] at h'
  linarith

end KN
