import conjectures.grzesik_transitive_triangle.Statement
import Mathlib.Tactic

namespace GrzesikOne

variable {V : Type}

/-- There is a walk of length `n` from `x` to `y`. -/
def W (A : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, A x z ∧ W A n z y

variable {A : V → V → Prop}

theorem W_snoc : ∀ {n : ℕ} {x z y : V}, W A n x z → A z y → W A (n + 1) x y
  | 0, x, z, y, h, hz => by
      have h : x = z := h
      subst h; exact ⟨y, hz, rfl⟩
  | n + 1, x, z, y, ⟨w, hw, h⟩, hz => ⟨w, hw, W_snoc h hz⟩

/-- A walk as a sequence of points. -/
theorem W_seq : ∀ {n : ℕ} {x y : V}, W A n x y →
    ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧ ∀ i < n, A (v i) (v (i + 1))
  | 0, x, y, h => ⟨fun _ => x, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, x, y, ⟨z, hz, h⟩ => by
      obtain ⟨v, h0, hn, hs⟩ := W_seq h
      refine ⟨fun i => Nat.casesOn i x v, rfl, hn, ?_⟩
      intro i hi
      cases i with
      | zero => simpa [h0] using hz
      | succ j => exact hs j (by omega)

/-- A closed walk of length `m ≥ 1` contains a directed cycle of length at most `m`. -/
theorem exists_cycle (D : Digraph V) {m : ℕ} (hm : 1 ≤ m) (v : ℕ → V) (hc : v m = v 0)
    (hs : ∀ i < m, D.Adj (v i) (v (i + 1))) :
    ∃ r, 1 ≤ r ∧ r ≤ m ∧ D.HasDirectedCycle r := by
  classical
  have hex : ∃ r, 1 ≤ r ∧ ∃ v : ℕ → V, v r = v 0 ∧ ∀ i < r, D.Adj (v i) (v (i + 1)) :=
    ⟨m, hm, v, hc, hs⟩
  obtain ⟨h1, u, hu, hus⟩ := Nat.find_spec hex
  have hmin : ∀ r, r < Nat.find hex → ¬ _ := fun r hr => Nat.find_min hex hr
  have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨hm, v, hc, hs⟩
  generalize Nat.find hex = r at h1 hu hus hmin hle
  refine ⟨r, h1, hle, ?_⟩
  have : NeZero r := ⟨by omega⟩
  have key : ∀ i j, i < j → j < r → u i ≠ u j := by
    intro i j hij hj he
    refine hmin (j - i) (by omega) ⟨by omega, fun t => u (i + t), ?_, ?_⟩
    · simp only [Nat.add_zero]
      rw [show i + (j - i) = j by omega, he]
    · intro t ht
      exact hus (i + t) (by omega)
  refine ⟨fun i => u i.val, ?_, ?_⟩
  · intro i j hij
    apply ZMod.val_injective r
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (key _ _ h hj)
    · exact h
    · exact absurd hij.symm (key _ _ h hi)
  · intro i
    have hi := ZMod.val_lt i
    have hv : (i + 1).val = (i.val + 1) % r := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    have := hus i.val hi
    change D.Adj (u i.val) (u (i + 1).val)
    rw [hv]
    by_cases h : i.val + 1 < r
    · rwa [Nat.mod_eq_of_lt h]
    · have h' : i.val + 1 = r := by omega
      rw [h', Nat.mod_self, ← hu]
      rwa [h'] at this

/-- No closed walks of length at most `l`. -/
theorem no_closed_walk (D : Digraph V) {l : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ l → ¬ D.HasDirectedCycle m) (m : ℕ) (hm : 1 ≤ m) (hl : m ≤ l) (x : V) :
    ¬ W D.Adj m x x := by
  intro hw
  obtain ⟨v, h0, hn, hs⟩ := W_seq hw
  obtain ⟨r, h1, h2, h3⟩ := exists_cycle D hm v (by rw [h0, hn]) hs
  exact h r h1 (h2.trans hl) h3

open Classical in
/-- The length of the shortest walk of length at least one, cut off at `N`. -/
noncomputable def dist (A : V → V → Prop) (N : ℕ) (x y : V) : ℕ :=
  sInf {m | 1 ≤ m ∧ (m = N ∨ W A m x y)}

theorem dist_mem {N : ℕ} (hN : 1 ≤ N) (x y : V) :
    1 ≤ dist A N x y ∧ (dist A N x y = N ∨ W A (dist A N x y) x y) :=
  Nat.sInf_mem (s := {m | 1 ≤ m ∧ (m = N ∨ W A m x y)}) ⟨N, hN, Or.inl rfl⟩

theorem dist_le_N {N : ℕ} (hN : 1 ≤ N) (x y : V) : dist A N x y ≤ N :=
  Nat.sInf_le ⟨hN, Or.inl rfl⟩

theorem dist_le {N m : ℕ} {x y : V} (hm : 1 ≤ m) (h : W A m x y) : dist A N x y ≤ m :=
  Nat.sInf_le ⟨hm, Or.inr h⟩

theorem dist_eq_one {N : ℕ} (hN : 2 ≤ N) {x y : V} : dist A N x y = 1 ↔ A x y := by
  constructor
  · intro h
    obtain ⟨_, h2⟩ := dist_mem (A := A) (by omega : 1 ≤ N) x y
    rw [h] at h2
    rcases h2 with h2 | ⟨z, hz, h3⟩
    · omega
    · have h3 : z = y := h3
      rwa [← h3]
  · intro h
    have h1 := dist_le (N := N) le_rfl (⟨y, h, rfl⟩ : W A 1 x y)
    have h2 := (dist_mem (A := A) (by omega : 1 ≤ N) x y).1
    omega

theorem dist_left {N : ℕ} (hN : 1 ≤ N) {x z y : V} (h : A x z) :
    dist A N x y ≤ dist A N z y + 1 := by
  obtain ⟨h1, h2⟩ := dist_mem (A := A) hN z y
  rcases h2 with h2 | h2
  · have := dist_le_N (A := A) hN x y
    omega
  · exact dist_le (by omega) ⟨z, h, h2⟩

theorem dist_right {N : ℕ} (hN : 1 ≤ N) {x z y : V} (h : A z y) :
    dist A N x y ≤ dist A N x z + 1 := by
  obtain ⟨h1, h2⟩ := dist_mem (A := A) hN x z
  rcases h2 with h2 | h2
  · have := dist_le_N (A := A) hN x y
    omega
  · exact dist_le (by omega) (W_snoc h2 h)

theorem dist_closed {N : ℕ} (hN : 1 ≤ N) (hc : ∀ m, 1 ≤ m → m < N → ∀ x, ¬ W A m x x)
    {x y : V} (h : A y x) : N ≤ dist A N x y + 1 := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := dist_mem (A := A) hN x y
  rcases h2 with h2 | h2
  · omega
  · exact hc _ (by omega) (by omega) x (W_snoc h2 h)

end GrzesikOne
