import Mathlib
import conjectures.white_genus.Statement

/-!
# Orbits of a map on a finite type, and how to count them

`orb f x` is the set of points reached from `x`; `norb f` is the number of different orbits.
For an injective `f` on a finite type the orbits form a partition, and they are counted with
weights: if every orbit has total weight `c`, then `c * norb f` is the total weight.
-/

open Finset

namespace WhiteGenus

section orbits

variable {α : Type} [Fintype α] [DecidableEq α]

open Classical in
/-- The orbit of `x` under `f`: all the points `f^[i] x`. -/
noncomputable def orb (f : α → α) (x : α) : Finset α :=
  univ.filter (fun y => ∃ i : ℕ, f^[i] x = y)

/-- The number of orbits of `f`. -/
noncomputable def norb (f : α → α) : ℕ := (univ.image (orb f)).card

theorem mem_orb {f : α → α} {x y : α} : y ∈ orb f x ↔ ∃ i : ℕ, f^[i] x = y := by
  classical
  simp [orb]

theorem mem_orb_self (f : α → α) (x : α) : x ∈ orb f x := by
  exact mem_orb.2 ⟨0, rfl⟩

theorem iterate_mem_orb (f : α → α) (x : α) (i : ℕ) : f^[i] x ∈ orb f x := by
  exact mem_orb.2 ⟨i, rfl⟩


private theorem orb_subset_of_mem {f : α → α} {x y : α} (h : y ∈ orb f x) :
    orb f y ⊆ orb f x := by
  obtain ⟨i, rfl⟩ := mem_orb.1 h
  intro z hz
  obtain ⟨j, rfl⟩ := mem_orb.1 hz
  rw [← Function.iterate_add_apply]
  exact iterate_mem_orb f x _

private theorem orb_iterate_mul {f : α → α} {x : α} {k : ℕ} (h : f^[k] x = x) (q : ℕ) :
    f^[k * q] x = x := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed h q

private theorem orb_iterate_mod {f : α → α} {x : α} {k : ℕ} (h : f^[k] x = x) (i : ℕ) :
    f^[i] x = f^[i % k] x := by
  conv_lhs => rw [← Nat.mod_add_div i k]
  rw [Function.iterate_add_apply, orb_iterate_mul h]

/-- For an injective map on a finite type, every point comes back. -/
theorem exists_period {f : α → α} (hf : Function.Injective f) (x : α) :
    ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] x)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    apply (hf.iterate i)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, h]
  · refine ⟨i - j, by omega, ?_⟩
    apply (hf.iterate j)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, h]

/-- The orbits of an injective map form a partition. -/
theorem orb_eq_of_mem {f : α → α} (hf : Function.Injective f) {x y : α} (h : y ∈ orb f x) :
    orb f y = orb f x := by
  obtain ⟨i, rfl⟩ := mem_orb.1 h
  obtain ⟨k, hk, hkx⟩ := exists_period hf x
  apply Finset.Subset.antisymm (orb_subset_of_mem h)
  apply orb_subset_of_mem
  refine mem_orb.2 ⟨k * i - i, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hk)]
  exact orb_iterate_mul hkx i

/-- If `x` comes back after `k` steps, its orbit is `x, f x, …, f^[k-1] x`. -/
theorem orb_eq_image {f : α → α} {x : α} {k : ℕ} (hk : 0 < k) (h : f^[k] x = x) :
    orb f x = (range k).image (fun i => f^[i] x) := by
  ext y
  simp only [mem_orb, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i % k, Nat.mod_lt _ hk, (orb_iterate_mod h i).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩

/-- The sum over an orbit that closes after `k` steps, with no repetition before. -/
theorem sum_orb_eq {M : Type} [AddCommMonoid M] {f : α → α} {x : α} {k : ℕ} (hk : 0 < k)
    (h : f^[k] x = x) (hmin : ∀ j, 0 < j → j < k → f^[j] x ≠ x) (w : α → M) :
    ∑ y ∈ orb f x, w y = ∑ i ∈ range k, w (f^[i] x) := by
  rw [orb_eq_image hk h, Finset.sum_image]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  have key : ∀ a b, a < b → b < k → f^[a] x = f^[b] x → False := by
    intro a b hab hb he
    apply hmin (a + (k - b)) (by omega) (by omega)
    rw [Nat.add_comm, Function.iterate_add_apply, he, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hb.le, h]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key i j hlt hj hij
  · exact key j i hlt hi hij.symm

/-- A sum over all points is the sum over the orbits of the sums over each orbit. -/
theorem sum_eq_sum_orbs {M : Type} [AddCommMonoid M] {f : α → α} (hf : Function.Injective f)
    (w : α → M) : ∑ x, w x = ∑ O ∈ univ.image (orb f), ∑ y ∈ O, w y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (orb f)) (g := orb f)
    (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  apply Finset.sum_congr rfl
  intro O hO
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hO
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    rw [← hx]
    exact mem_orb_self f x
  · intro hx
    exact orb_eq_of_mem hf hx

private theorem orb_weight_gen {M : Type} [AddCommMonoid M] {f : α → α}
    (hf : Function.Injective f) (w : α → M) (c : M)
    (hw : ∀ x, ∑ y ∈ orb f x, w y = c) : ∑ x, w x = norb f • c := by
  rw [sum_eq_sum_orbs hf w, norb, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro O hO
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hO
  exact hw z

private theorem orb_norb_rat {f : α → α} (hf : Function.Injective f) :
    ∑ x, (1 : ℚ) / ((orb f x).card : ℚ) = (norb f : ℚ) := by
  rw [orb_weight_gen hf _ (1 : ℚ), nsmul_eq_mul, mul_one]
  intro x
  have hcx : ∀ y ∈ orb f x, (orb f y).card = (orb f x).card := fun y hy => by
    rw [orb_eq_of_mem hf hy]
  rw [Finset.sum_congr rfl (fun y hy => by rw [hcx y hy]), Finset.sum_const, nsmul_eq_mul]
  have : ((orb f x).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x, mem_orb_self f x⟩).ne'
  field_simp

/-- Counting orbits with weights: every orbit has weight `c`. -/
theorem norb_weight {f : α → α} (hf : Function.Injective f) (w : α → ℕ) (c : ℕ)
    (hw : ∀ x, ∑ y ∈ orb f x, w y = c) : c * norb f = ∑ x, w x := by
  rw [orb_weight_gen hf w c hw, smul_eq_mul, Nat.mul_comm]

/-- Every orbit has weight at least `c`. -/
theorem norb_weight_le {f : α → α} (hf : Function.Injective f) (w : α → ℕ) (c : ℕ)
    (hw : ∀ x, c ≤ ∑ y ∈ orb f x, w y) : c * norb f ≤ ∑ x, w x := by
  rw [sum_eq_sum_orbs hf w, norb, Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro O hO
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hO
  exact hw z

/-- Every orbit has weight `c`, except the orbit of `x₀`, which has weight `c + e`. -/
theorem norb_weight_exc {f : α → α} (hf : Function.Injective f) (w : α → ℕ) (c e : ℕ) (x₀ : α)
    (h0 : ∑ y ∈ orb f x₀, w y = c + e)
    (hw : ∀ x, x ∉ orb f x₀ → ∑ y ∈ orb f x, w y = c) : c * norb f + e = ∑ x, w x := by
  have hmem : orb f x₀ ∈ univ.image (orb f) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [sum_eq_sum_orbs hf w, norb, ← Finset.add_sum_erase _ _ hmem, h0]
  have hrest : ∑ O ∈ (univ.image (orb f)).erase (orb f x₀), ∑ y ∈ O, w y
      = ∑ O ∈ (univ.image (orb f)).erase (orb f x₀), c := by
    apply Finset.sum_congr rfl
    intro O hO
    obtain ⟨hne, hO⟩ := Finset.mem_erase.1 hO
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hO
    apply hw z
    intro hz
    exact hne (orb_eq_of_mem hf hz)
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hmem, smul_eq_mul]
  have h1 : 1 ≤ (univ.image (orb f)).card := Finset.card_pos.2 ⟨_, hmem⟩
  obtain ⟨n, hn⟩ : ∃ n, (univ.image (orb f)).card = n + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  rw [hn, Nat.add_sub_cancel]
  ring

/-- Counting orbits from their lengths: if `len x` is the exact period of `x` and it always
divides `L`, then `L * norb f` is the sum of `L / len x`. -/
theorem norb_len {f : α → α} (hf : Function.Injective f) (len : α → ℕ) (L : ℕ)
    (h1 : ∀ x, 0 < len x) (h2 : ∀ x, f^[len x] x = x)
    (h3 : ∀ x j, 0 < j → j < len x → f^[j] x ≠ x) (hL : ∀ x, len x ∣ L) :
    L * norb f = ∑ x, L / len x := by
  apply norb_weight hf (fun x => L / len x) L
  intro x
  rw [sum_orb_eq (h1 x) (h2 x) (h3 x)]
  have hlen : ∀ i, len (f^[i] x) = len x := by
    intro i
    set y := f^[i] x with hy
    have ha : f^[len x] y = y := by
      rw [hy, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h2 x]
    have hb : ∀ j, 0 < j → j < len x → f^[j] y ≠ y := by
      intro j hj0 hj he
      apply h3 x j hj0 hj
      apply hf.iterate i
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      exact he
    rcases lt_trichotomy (len y) (len x) with hlt | heq | hgt
    · exact absurd (h2 y) (hb _ (h1 y) hlt)
    · exact heq
    · exact absurd ha (h3 y _ (h1 x) hgt)
  simp only [hlen, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact Nat.mul_div_cancel' (hL x)

end orbits

section maps

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A map that commutes with `f` and `g` sends orbits to orbits. -/
theorem orb_map {f : α → α} {g : β → β} (ι : α → β) (hι : ∀ x, g (ι x) = ι (f x)) (x : α) :
    orb g (ι x) = (orb f x).image ι := by
  have hit : ∀ i, g^[i] (ι x) = ι (f^[i] x) := by
    intro i
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hι, ih]
  ext y
  simp only [mem_orb, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f^[i] x, ⟨i, rfl⟩, (hit i).symm⟩
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, hit i⟩

/-- Adding points: if `α` sits inside `β` compatibly with `f` and `g`, and every other point
of `β` lies on an orbit of exactly `k` points, then `g` has `(card β - card α) / k` more
orbits than `f`. -/
theorem norb_extend {f : α → α} {g : β → β} (hf : Function.Injective f)
    (hg : Function.Injective g) (ι : α → β) (hinj : Function.Injective ι)
    (hι : ∀ x, g (ι x) = ι (f x)) (k : ℕ) (hk : 0 < k)
    (hc : ∀ y, y ∉ Set.range ι → (orb g y).card = k) :
    k * norb g = k * norb f + (Fintype.card β - Fintype.card α) := by
  have hle : Fintype.card α ≤ Fintype.card β := Fintype.card_le_of_injective ι hinj
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have eg := orb_norb_rat hg
  have ef := orb_norb_rat hf
  have hsplit := (Finset.sum_add_sum_compl (univ.image ι)
    (fun y => (1 : ℚ) / ((orb g y).card : ℚ))).symm
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hsplit
  have hA : ∑ x, (1 : ℚ) / ((orb g (ι x)).card : ℚ) = ∑ x, (1 : ℚ) / ((orb f x).card : ℚ) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [orb_map ι hι x, Finset.card_image_of_injective _ hinj]
  have hB : ∑ y ∈ (univ.image ι)ᶜ, (1 : ℚ) / ((orb g y).card : ℚ)
      = ∑ y ∈ (univ.image ι)ᶜ, (1 : ℚ) / (k : ℚ) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [hc y]
    simpa using hy
  have hcard : ((univ.image ι)ᶜ).card = Fintype.card β - Fintype.card α := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [hA, hB, Finset.sum_const, hcard, nsmul_eq_mul] at hsplit
  rw [ef, eg] at hsplit
  have : ((k * norb g : ℕ) : ℚ) = ((k * norb f + (Fintype.card β - Fintype.card α) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hle]
    rw [hsplit, Nat.cast_sub hle]
    field_simp
  exact_mod_cast this

/-- Two conjugate maps have the same number of orbits. -/
theorem norb_conj {f : α → α} {g : β → β} (e : α ≃ β) (h : ∀ x, g (e x) = e (f x)) :
    norb g = norb f := by
  have hO : ∀ x, orb g (e x) = (orb f x).image e := fun x => orb_map e (fun x => h x) x
  unfold norb
  have him : univ.image (orb g) = (univ.image (orb f)).image (Finset.image e) := by
    ext O
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨orb f (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      rw [← hO, Equiv.apply_symm_apply]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, hO x⟩
  rw [him, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]

end maps

/-- The number of faces is the number of orbits of face tracing. -/
theorem faces_eq {l m n : ℕ} (R : Rot l m n) : R.faces = norb R.next := by
  unfold Rot.faces norb orb
  congr 1
  ext O
  simp

end WhiteGenus
