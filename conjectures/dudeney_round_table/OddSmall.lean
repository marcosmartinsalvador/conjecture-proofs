import conjectures.dudeney_round_table.OddDone

/-! The small sizes `h` for which a good order exists but the recipes do not start yet: checked by evaluation. -/

namespace DudeneyRoundTable
namespace Ord

/-- Everything that a good order needs, as a finite check. -/
def Ok (h : ℕ) (u v : ℕ → ℕ) (H : ℕ → ℤ) (st : ℕ → ℕ) : Prop :=
  (∀ j < h, 1 ≤ u (j + 1) ∧ u (j + 1) ≤ h ∧ v (u (j + 1)) = j + 1) ∧
  (∀ b < h, 1 ≤ v (b + 1) ∧ v (b + 1) ≤ h ∧ u (v (b + 1)) = b + 1) ∧
  u (h + 1) = h + 1 ∧ v (h + 1) = h + 1 ∧
  (∀ b < h + 1, v (b + 1) < v (h + 1 - b) → (H (h + 1 - b) - H (b + 1)) % 3 = 1) ∧
  (∀ b < h, v (b + 2) < v (h + 1 - b) → (H (h + 1 - b) - H (b + 2)) % 3 = 1) ∧
  H 1 % 3 = 0 ∧ H ((h + 3) / 2) % 3 = 2 ∧ v ((h + 3) / 2) = 1 ∧ 3 ≤ h ∧ st 0 = 0 ∧
  (∀ i < h / 2, 2 * i + 5 ≤ h →
    ((H (h - i) % 3 = 1 ∨ H (3 + i) % 3 = 1) ∧ st i ≠ 2 ∧ st (i + 1) = 0) ∨
    (H (h - i) % 3 ≠ 1 ∧ H (3 + i) % 3 ≠ 1 ∧ st (i + 1) = (st i + 1) % 3)) ∧
  ((h % 2 = 1 ∧ st ((h - 3) / 2) ≠ 2) ∨ (h % 2 = 0 ∧ st ((h - 3) / 2) ≠ 0)) ∧
  (∀ s < 2 * h + 1, 3 ≤ s → s < 2 * h + (h % 2) → (s ≤ h ∧ s % 2 = h % 2 ∨ h < s ∧ s % 2 ≠ h % 2) →
    ∃ j < h, u (j + 1) + u (j + 2) = s)

instance (h : ℕ) (u v : ℕ → ℕ) (H : ℕ → ℤ) (st : ℕ → ℕ) : Decidable (Ok h u v H st) := by
  unfold Ok
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

theorem Ok.covers {h : ℕ} {u v : ℕ → ℕ} {H : ℕ → ℤ} {st : ℕ → ℕ} (k : Ok h u v H st) : Covers (4 * h + 5) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := k
  have k1' : ∀ j, 1 ≤ j → j ≤ h → 1 ≤ u j ∧ u j ≤ h ∧ v (u j) = j := by
    intro j h1 h2
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact k1 j (by omega)
  have k2' : ∀ j, 1 ≤ j → j ≤ h → 1 ≤ v j ∧ v j ≤ h ∧ u (v j) = j := by
    intro j h1 h2
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact k2 j (by omega)
  let O : Ord h :=
    { u := u, v := v
      u_mem := fun j h1 h2 => ⟨(k1' j h1 h2).1, (k1' j h1 h2).2.1⟩
      v_mem := fun j h1 h2 => ⟨(k2' j h1 h2).1, (k2' j h1 h2).2.1⟩
      vu := fun j h1 h2 => (k1' j h1 h2).2.2
      uv := fun j h1 h2 => (k2' j h1 h2).2.2
      u_top := k3, v_top := k4 }
  refine O.covers
    { H := H, st := st, H1 := k7, Hz := k8, vz := k9, h3 := k10, st0 := k11, st_last := k13, step := ?_
      st_step := ?_, sums := ?_ }
  · intro b b' h1 h2 h1' h2' hs hv
    rcases hs with hs | hs
    · have := k5 (b - 1) (by omega)
      rw [show b - 1 + 1 = b by omega, show h + 1 - (b - 1) = b' by omega] at this
      exact this hv
    · have := k6 (b - 2) (by omega)
      rw [show b - 2 + 2 = b by omega, show h + 1 - (b - 2) = b' by omega] at this
      exact this hv
  · intro i h1 h2
    have := k12 (i - 1) (by omega) (by omega)
    rwa [show h - (i - 1) = h + 1 - i by omega, show 3 + (i - 1) = 2 + i by omega, show i - 1 + 1 = i by omega] at this
  · intro s h1 h2 h3
    obtain ⟨j, hj, hj'⟩ := k14 s (by omega) h1 h2 h3
    exact ⟨j + 1, by omega, by omega, hj'⟩

/-- A list as a function on `1, 2, ...`. -/
def fn {α : Type} [Inhabited α] (l : List α) (j : ℕ) : α := l.getD (j - 1) default

theorem small3 : Covers 17 := by
  have : Ok 3
      (fn [3, 1, 2, 4])
      (fn [2, 3, 1, 4])
      (fn [0, 0, -1, 1])
      (fun i => fn [0] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small8 : Covers 37 := by
  have : Ok 8
      (fn [5, 4, 2, 8, 3, 1, 7, 6, 9])
      (fn [6, 3, 5, 2, 1, 8, 7, 4, 9])
      (fn [0, 0, 2, 2, 2, 3, 3, 1, 1])
      (fun i => fn [0, 0, 1] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small9 : Covers 41 := by
  have : Ok 9
      (fn [6, 1, 2, 3, 7, 9, 5, 4, 8, 10])
      (fn [2, 3, 4, 8, 7, 1, 5, 9, 6, 10])
      (fn [0, 0, 0, 0, 0, -1, -1, 1, 1, 1])
      (fun i => fn [0, 0, 0, 1] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small10 : Covers 45 := by
  have : Ok 10
      (fn [6, 2, 10, 5, 1, 3, 7, 4, 9, 8, 11])
      (fn [5, 2, 6, 8, 4, 1, 7, 10, 9, 3, 11])
      (fn [0, 0, 2, 2, 2, 2, 3, 3, 3, 1, 1])
      (fun i => fn [0, 0, 1, 2] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small12 : Covers 53 := by
  have : Ok 12
      (fn [7, 6, 9, 1, 3, 5, 12, 2, 4, 8, 11, 10, 13])
      (fn [4, 8, 5, 9, 6, 2, 1, 10, 3, 12, 11, 7, 13])
      (fn [0, 0, -2, -2, -2, -4, -4, -3, -3, -1, -1, -1, 1])
      (fun i => fn [0, 0, 0, 0, 1] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small13 : Covers 57 := by
  have : Ok 13
      (fn [8, 3, 2, 1, 6, 7, 9, 11, 13, 5, 4, 10, 12, 14])
      (fn [4, 3, 2, 11, 10, 5, 6, 1, 7, 12, 8, 13, 9, 14])
      (fn [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 1, 1, 1])
      (fun i => fn [0, 0, 0, 1, 0, 0] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small14 : Covers 61 := by
  have : Ok 14
      (fn [8, 7, 14, 9, 10, 2, 4, 6, 11, 5, 3, 1, 13, 12, 15])
      (fn [12, 6, 11, 7, 10, 8, 2, 1, 4, 5, 9, 14, 13, 3, 15])
      (fn [0, 0, 0, 0, 0, -2, -4, -4, -3, -3, -1, 1, 1, -1, 1])
      (fun i => fn [0, 1, 0, 0, 0, 1] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small17 : Covers 73 := by
  have : Ok 17
      (fn [10, 7, 8, 1, 2, 3, 4, 9, 11, 13, 15, 17, 5, 6, 12, 14, 16, 18])
      (fn [4, 5, 6, 7, 13, 14, 2, 3, 8, 1, 9, 15, 10, 16, 11, 17, 12, 18])
      (fn [0, 0, 0, 0, 2, 2, 0, 0, 0, -1, 1, 1, 1, 3, 1, 1, 1, 1])
      (fun i => fn [0, 0, 0, 0, 1, 0, 0, 0] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small20 : Covers 85 := by
  have : Ok 20
      (fn [11, 10, 12, 13, 7, 5, 3, 1, 15, 16, 17, 18, 19, 20, 9, 14, 4, 2, 8, 6, 21])
      (fn [8, 18, 7, 17, 6, 20, 5, 19, 15, 2, 1, 3, 4, 16, 9, 10, 11, 12, 13, 14, 21])
      (fn [0, 0, -2, 0, -2, 0, -2, 0, -2, -4, -4, -3, -3, -1, -1, -1, -1, -1, -1, -1, 1])
      (fun i => fn [0, 0, 1, 0, 1, 0, 1, 0, 1] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small21 : Covers 89 := by
  have : Ok 21
      (fn [12, 14, 8, 11, 13, 15, 17, 19, 21, 9, 6, 7, 10, 1, 2, 3, 4, 5, 16, 18, 20, 22])
      (fn [14, 15, 16, 17, 18, 11, 12, 3, 10, 13, 4, 1, 5, 2, 6, 19, 7, 20, 8, 21, 9, 22])
      (fn [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1])
      (fun i => fn [0, 1, 0, 1, 0, 1, 0, 0, 0, 0] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small22 : Covers 93 := by
  have : Ok 22
      (fn [12, 11, 9, 7, 5, 3, 1, 13, 14, 8, 10, 15, 16, 17, 18, 19, 20, 21, 22, 2, 4, 6, 23])
      (fn [7, 20, 6, 21, 5, 22, 4, 10, 3, 11, 2, 1, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 23])
      (fn [0, 0, -2, 0, -2, 0, -2, -2, -2, -2, -4, -4, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, 1])
      (fun i => fn [0, 0, 1, 0, 1, 0, 0, 0, 0, 1] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small25 : Covers 105 := by
  have : Ok 25
      (fn [14, 16, 18, 7, 8, 9, 10, 3, 2, 1, 6, 5, 4, 17, 19, 21, 23, 25, 13, 15, 11, 12, 20, 22, 24, 26])
      (fn [10, 9, 8, 13, 12, 11, 4, 5, 6, 7, 21, 22, 19, 1, 20, 2, 14, 3, 15, 23, 16, 24, 17, 25, 18, 26])
      (fn [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1])
      (fun i => fn [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small28 : Covers 117 := by
  have : Ok 28
      (fn [15, 14, 12, 10, 8, 16, 17, 11, 9, 7, 5, 3, 1, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 2, 4, 6,
      29])
      (fn [13, 26, 12, 27, 11, 28, 10, 5, 9, 4, 8, 3, 14, 2, 1, 6, 7, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
      29])
      (fn [0, 0, -2, 0, -2, 0, -2, -2, -2, -2, -2, -2, -2, -4, -4, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
      -1, 1])
      (fun i => fn [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] (i + 1)) := by
    decide +kernel
  exact this.covers

theorem small30 : Covers 125 := by
  have : Ok 30
      (fn [16, 14, 12, 19, 20, 21, 1, 3, 5, 7, 9, 11, 13, 30, 29, 28, 27, 26, 25, 24, 23, 22, 15, 17, 18, 10, 8,
      6, 4, 2, 31])
      (fn [7, 30, 8, 29, 9, 28, 10, 27, 11, 26, 12, 3, 13, 2, 23, 1, 24, 25, 4, 5, 6, 22, 21, 20, 19, 18, 17, 16,
      15, 14, 31])
      (fn [0, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, -4, -2, -4, -4, -4, -3, -3, -3, -3, -3, -1, -1, -1, -1, -1, -1,
      -1, -1, -1, 1])
      (fun i => fn [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2] (i + 1)) := by
    decide +kernel
  exact this.covers

end Ord
end DudeneyRoundTable
