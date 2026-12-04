import Mathlib
import conjectures.tree_product_linear_growth.Core

/-!
The family of atoms of `PROOF.md`, section 1, as intervals `(start, length)` of the base path.

`rho M = (3/2) * 2^M + 2`, `E M γ = rho^γ`, `S M γ = M * rho^γ` is the length of an atom of
generation `γ` (written `s_γ` in `PROOF.md`), and `E M γ = S M γ / M` is the length of a gap of
level 0 between two atoms of generation `γ`.

An atom of generation `γ + 1` at offset `o` is: a padding of `S M γ` edges, then the cluster of
level `M` of atoms of generation `γ` (laid out as in `Core.lean`: `clusterLen`, with `e = E M γ`),
then a padding of `S M γ` edges.
-/

namespace TPLG

/-- `ρ = (3/2) 2^M + 2`. -/
def rho (M : ℕ) : ℕ := 3 * 2 ^ (M - 1) + 2

/-- `E M γ = ρ^γ`: the length of a gap of level 0 between atoms of generation `γ`. -/
def E (M γ : ℕ) : ℕ := rho M ^ γ

/-- `S M γ = M ρ^γ`: the length (number of edges) of an atom of generation `γ`. -/
def S (M γ : ℕ) : ℕ := M * E M γ

/-- The offsets (left ends) of the `2^j` atoms of the cluster of level `j` that starts at `o`;
the atoms have length `M * e`. Same layout as `AtomProgress` in `Core.lean`. -/
def offs (M e : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, o => {o}
  | j + 1, o => offs M e j o ∪ offs M e j (o + clusterLen M e j + 2 ^ j * e)

/-- All atoms inside the atom of generation `γ` at offset `o` (itself included), as pairs
`(start, length)`. -/
def atomsAt (M : ℕ) : ℕ → ℕ → Finset (ℕ × ℕ)
  | 0, o => {(o, S M 0)}
  | γ + 1, o =>
      insert (o, S M (γ + 1)) ((offs M (E M γ) M (o + S M γ)).biUnion (atomsAt M γ))

/-- The interval `A` lies strictly inside the interval `B` (both as `(start, length)`). -/
def StrictIn (A B : ℕ × ℕ) : Prop := B.1 < A.1 ∧ A.1 + A.2 < B.1 + B.2

/-- Any two distinct members are strictly nested. -/
def NestedChain (𝒞 : Finset (ℕ × ℕ)) : Prop :=
  ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ≠ B → StrictIn A B ∨ StrictIn B A

/-- The interval `A` covers step `q` of the sequence `p`: `q` lies between the values of `p`
at the two ends of `A`. -/
def Cov (p : ℕ → ℕ) (A : ℕ × ℕ) (q : ℕ) : Prop :=
  min (p A.1) (p (A.1 + A.2)) ≤ q ∧ q < max (p A.1) (p (A.1 + A.2))

/-! ### Basic facts (API used by the other files) -/

theorem rho_pos (M : ℕ) : 1 ≤ rho M := by
  unfold rho; omega

theorem E_pos (M γ : ℕ) : 1 ≤ E M γ := by
  unfold E; exact Nat.one_le_pow _ _ (rho_pos M)

theorem E_succ (M γ : ℕ) : E M (γ + 1) = E M γ * rho M := by
  unfold E; rw [pow_succ]

theorem S_pos (M γ : ℕ) (hM : 1 ≤ M) : 1 ≤ S M γ := by
  unfold S; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := E_pos M γ; omega))

/-- Auxiliary copy of `two_mul_clusterLen`, placed before `S_succ`. -/
theorem two_mul_clusterLen_aux (M e j : ℕ) :
    2 * clusterLen M e j = 2 ^ j * (2 * (M * e)) + j * 2 ^ j * e := by
  induction j with
  | zero => simp [clusterLen]
  | succ j ih =>
    rw [cl_succ, pow_succ]
    have : 2 * (2 * clusterLen M e j + 2 ^ j * e) = 2 * (2 * clusterLen M e j) + 2 * 2 ^ j * e := by ring
    rw [this, ih]; ring

/-- An atom of generation `γ + 1` is two paddings and the cluster of level `M`. -/
theorem S_succ (M γ : ℕ) (hM : 1 ≤ M) :
    S M (γ + 1) = 2 * S M γ + clusterLen M (E M γ) M := by
  have h2 := two_mul_clusterLen_aux M (E M γ) M
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hr : rho (m + 1) = 3 * 2 ^ m + 2 := by simp [rho]
  have hS1 : S (m + 1) (γ + 1) = (m + 1) * (E (m + 1) γ * (3 * 2 ^ m + 2)) := by
    rw [S, E_succ, hr]
  rw [hS1, S]
  have : 2 * ((m + 1) * (E (m + 1) γ * (3 * 2 ^ m + 2))) =
      2 * (2 * ((m + 1) * E (m + 1) γ)) + 2 ^ (m + 1) * (2 * ((m + 1) * E (m + 1) γ))
        + (m + 1) * 2 ^ (m + 1) * E (m + 1) γ := by
    rw [pow_succ]; ring
  omega

/-- Closed form of the cluster length. -/
theorem two_mul_clusterLen (M e j : ℕ) :
    2 * clusterLen M e j = 2 ^ j * (2 * (M * e)) + j * 2 ^ j * e := by
  exact two_mul_clusterLen_aux M e j

theorem clusterLen_mono (M e : ℕ) {j j' : ℕ} (h : j ≤ j') :
    clusterLen M e j ≤ clusterLen M e j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cl_succ]; omega

/-- The atoms of a cluster lie inside the cluster. -/
theorem offs_range (M e : ℕ) : ∀ (j o o' : ℕ), o' ∈ offs M e j o →
    o ≤ o' ∧ o' + M * e ≤ o + clusterLen M e j := by
  intro j
  induction j with
  | zero => intro o o' h; simp [offs] at h; subst h; simp [clusterLen]
  | succ j ih =>
    intro o o' h
    simp only [offs, Finset.mem_union] at h
    rw [cl_succ]
    rcases h with h | h
    · have := ih o o' h; omega
    · have := ih _ o' h; omega

/-- Two different atoms of a cluster are separated by a gap of at least `e` edges. -/
theorem offs_sep (M e : ℕ) : ∀ (j o o' o'' : ℕ), o' ∈ offs M e j o → o'' ∈ offs M e j o →
    o' < o'' → o' + M * e + e ≤ o'' := by
  intro j
  induction j with
  | zero => intro o o' o'' h1 h2 h; simp [offs] at h1 h2; omega
  | succ j ih =>
    intro o o' o'' h1 h2 h
    simp only [offs, Finset.mem_union] at h1 h2
    have hp : e ≤ 2 ^ j * e := Nat.le_mul_of_pos_left e (Nat.two_pow_pos j)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ih o o' o'' h1 h2 h
    · have := offs_range M e j o o' h1
      have := offs_range M e j _ o'' h2
      omega
    · have := offs_range M e j o o'' h2
      have := offs_range M e j _ o' h1
      omega
    · exact ih _ o' o'' h1 h2 h

/-- The first sub-cluster of level `j` of a cluster of level `j'`. -/
theorem offs_mono (M e : ℕ) {j j' : ℕ} (h : j ≤ j') (o : ℕ) :
    offs M e j o ⊆ offs M e j' o := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [offs]; exact Finset.subset_union_left)

/-- `AtomProgress` of `Core.lean` in terms of `offs`. -/
theorem atomProgress_iff (M e P : ℕ) (p : ℕ → ℤ) : ∀ (j o : ℕ),
    AtomProgress M e P p j o ↔ ∀ o' ∈ offs M e j o, |p (o' + M * e) - p o'| ≤ (P : ℤ) := by
  intro j
  induction j with
  | zero => intro o; simp [AtomProgress, offs]
  | succ j ih =>
    intro o
    rw [AP_succ, ih, ih]
    simp only [offs, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ o' (h | h)
      · exact h1 o' h
      · exact h2 o' h
    · intro h
      exact ⟨fun o' h' => h o' (Or.inl h'), fun o' h' => h o' (Or.inr h')⟩

theorem self_mem_atomsAt (M γ o : ℕ) : (o, S M γ) ∈ atomsAt M γ o := by
  cases γ with
  | zero => simp [atomsAt]
  | succ γ => simp [atomsAt]

/-- The atoms inside a sub-atom are atoms of the atom. -/
theorem atomsAt_sub (M γ o o' : ℕ) (h : o' ∈ offs M (E M γ) M (o + S M γ)) :
    atomsAt M γ o' ⊆ atomsAt M (γ + 1) o := by
  intro A hA
  rw [atomsAt]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨o', h, hA⟩)

/-- Every atom inside the atom of generation `γ` at `o` lies in `[o, o + S M γ]`. -/
theorem atomsAt_range (M : ℕ) (hM : 1 ≤ M) : ∀ (γ o : ℕ) (A : ℕ × ℕ), A ∈ atomsAt M γ o →
    o ≤ A.1 ∧ A.1 + A.2 ≤ o + S M γ := by
  intro γ
  induction γ with
  | zero => intro o A h; simp [atomsAt] at h; subst h; simp
  | succ γ ih =>
    intro o A h
    rw [atomsAt, Finset.mem_insert, Finset.mem_biUnion] at h
    rcases h with h | ⟨o', ho', hA⟩
    · subst h; simp
    · have h1 := ih o' A hA
      have h2 := offs_range M (E M γ) M _ o' ho'
      have h3 := S_succ M γ hM
      have h4 : M * E M γ = S M γ := rfl
      omega

/-- Every atom has at least one edge. -/
theorem atomsAt_len_pos (M : ℕ) (hM : 1 ≤ M) : ∀ (γ o : ℕ) (A : ℕ × ℕ), A ∈ atomsAt M γ o →
    1 ≤ A.2 := by
  intro γ
  induction γ with
  | zero => intro o A h; simp [atomsAt] at h; subst h; exact S_pos M 0 hM
  | succ γ ih =>
    intro o A h
    rw [atomsAt, Finset.mem_insert, Finset.mem_biUnion] at h
    rcases h with h | ⟨o', _, hA⟩
    · subst h; exact S_pos M _ hM
    · exact ih o' A hA

/-- A sub-atom of the string lies strictly inside its atom. -/
theorem sub_strictIn (M γ o o' : ℕ) (hM : 1 ≤ M) (h : o' ∈ offs M (E M γ) M (o + S M γ)) :
    StrictIn (o', S M γ) (o, S M (γ + 1)) := by
  have h2 := offs_range M (E M γ) M _ o' h
  have h3 := S_succ M γ hM
  have h4 : M * E M γ = S M γ := rfl
  have h5 := S_pos M γ hM
  unfold StrictIn
  simp only
  omega

end TPLG
