import conjectures.tripartite_odd.Walks

/-!
# Lengthening a closed walk by laps of a square (PROOF.md, section 3)

`ext ℓ₀ h β q` is the walk `β` (period `ℓ₀`) with `h` laps of the closed walk `q` (period 4,
starting at `β 1`) inserted right after position 1. Its period is `ℓ₀ + 4 h`.
-/

open Finset

namespace TripartiteOdd

variable {α : Type}

/-- `β 0, β 1 = q 0, q 1, q 2, q 3, q 0, …, q 0, β 2, β 3, …`, with `h` laps of `q`. -/
def ext (ℓ₀ h : ℕ) (β q : ℕ → α) : ℕ → α := fun i =>
  if i % (ℓ₀ + 4 * h) ≤ 1 then β (i % (ℓ₀ + 4 * h))
  else if i % (ℓ₀ + 4 * h) ≤ 1 + 4 * h then q (i % (ℓ₀ + 4 * h) - 1)
  else β (i % (ℓ₀ + 4 * h) - 4 * h)

theorem ext_per (ℓ₀ h : ℕ) (β q : ℕ → α) : Per (ℓ₀ + 4 * h) (ext ℓ₀ h β q) := by
  intro i
  simp only [ext, Nat.add_mod_right]

theorem ext_zero {ℓ₀ : ℕ} (h : ℕ) (β q : ℕ → α) (hℓ : 3 ≤ ℓ₀) : ext ℓ₀ h β q 0 = β 0 := by
  simp [ext]

/-- The inserted part: positions `1, …, 1 + 4 h` follow `q`. -/
theorem ext_lap {ℓ₀ h : ℕ} {β q : ℕ → α} (hℓ : 3 ≤ ℓ₀) (h0 : q 0 = β 1) (j : ℕ)
    (hj : j ≤ 4 * h) : ext ℓ₀ h β q (1 + j) = q j := by
  have hm : (1 + j) % (ℓ₀ + 4 * h) = 1 + j := Nat.mod_eq_of_lt (by omega)
  unfold ext
  rw [hm]
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [if_pos (by omega)]; exact h0.symm
  · rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega

private theorem ext_q_mul {q : ℕ → α} (hq : Per 4 q) (h : ℕ) : q (4 * h) = q 0 := by
  have := hq.add_mul 0 h
  rw [Nat.zero_add, Nat.mul_comm] at this
  exact this

/-- `ext_shift` within one period: `1 ≤ j ≤ ℓ₀ + 1`. -/
private theorem ext_shift_le {ℓ₀ h : ℕ} {β q : ℕ → α} (hβ : Per ℓ₀ β) (hq : Per 4 q)
    (hℓ : 3 ≤ ℓ₀) (h0 : q 0 = β 1) (j : ℕ) (hj : 1 ≤ j) (hj2 : j ≤ ℓ₀ + 1) :
    ext ℓ₀ h β q (j + 4 * h) = β j := by
  rcases Nat.lt_or_ge j ℓ₀ with hlt | hge
  · have hm : (j + 4 * h) % (ℓ₀ + 4 * h) = j + 4 * h := Nat.mod_eq_of_lt (by omega)
    unfold ext
    rw [hm]
    split_ifs with c1 c2
    · congr 1; omega
    · obtain rfl : j = 1 := by omega
      rw [show 1 + 4 * h - 1 = 4 * h by omega, ext_q_mul hq, h0]
    · congr 1; omega
  · rcases Nat.eq_or_lt_of_le hge with he | hgt
    · subst he
      rw [show ℓ₀ + 4 * h = 0 + (ℓ₀ + 4 * h) by omega, ext_per, ext_zero h β q hℓ,
        ← hβ 0, Nat.zero_add]
    · obtain rfl : j = ℓ₀ + 1 := by omega
      have hm : 1 % (ℓ₀ + 4 * h) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [show ℓ₀ + 1 + 4 * h = 1 + (ℓ₀ + 4 * h) by omega, ext_per, Nat.add_comm, hβ]
      unfold ext
      rw [hm, if_pos le_rfl]

/-- Within one period, everything from position 1 on is found again `4 h` places later. -/
theorem ext_shift {ℓ₀ h : ℕ} {β q : ℕ → α} (hβ : Per ℓ₀ β) (hq : Per 4 q) (hℓ : 3 ≤ ℓ₀)
    (h0 : q 0 = β 1) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ ℓ₀ + 1) :
    ext ℓ₀ h β q (j + 4 * h) = β j :=
  ext_shift_le hβ hq hℓ h0 j hj hj'

private theorem ext_turning_of_lt {gp : α → Fin 3} {σ : α → α → Bool} {ℓ : ℕ} {w : ℕ → α}
    (hw : Per ℓ w) (hℓ : 0 < ℓ)
    (H : ∀ i, i < ℓ → gp (w i) ≠ gp (w (i + 1)) ∧ σ (w (i + 1)) (w i) ≠ σ (w (i + 1)) (w (i + 2))) :
    Turning gp σ w := by
  intro i
  have key : ∀ k, w (i % ℓ + k) = w (i + k) := by
    intro k
    rw [← hw.mod (i % ℓ + k), Nat.mod_add_mod, hw.mod]
  have := H (i % ℓ) (Nat.mod_lt _ hℓ)
  rw [key 1, key 2, hw.mod] at this
  exact this

theorem ext_turning {gp : α → Fin 3} {σ : α → α → Bool} {ℓ₀ h : ℕ} {β q : ℕ → α}
    (hβ : Per ℓ₀ β) (hq : Per 4 q) (hℓ : 3 ≤ ℓ₀) (h0 : q 0 = β 1)
    (tβ : Turning gp σ β) (tq : Turning gp σ q)
    (hx : σ (β 1) (β 0) ≠ σ (β 1) (q 1)) : Turning gp σ (ext ℓ₀ h β q) := by
  have hS : ∀ j, 1 ≤ j → j ≤ ℓ₀ + 1 → ext ℓ₀ h β q (j + 4 * h) = β j :=
    fun j hj hj2 => ext_shift_le hβ hq hℓ h0 j hj hj2
  have hL : ∀ j, j ≤ 4 * h → ext ℓ₀ h β q (1 + j) = q j := fun j hj => ext_lap hℓ h0 j hj
  have hZ : ext ℓ₀ h β q 0 = β 0 := ext_zero h β q hℓ
  apply ext_turning_of_lt (ext_per ℓ₀ h β q) (by omega)
  intro p hpn
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · -- no laps: the walk is `β`
    have e : ∀ i, i ≤ ℓ₀ + 1 → ext ℓ₀ 0 β q i = β i := by
      intro i hi2
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hZ
      · have := hS i hi hi2; simpa using this
    rw [e p (by omega), e (p + 1) (by omega), e (p + 2) (by omega)]; exact tβ p
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- the first `q 0`
    rw [hZ, show (0 : ℕ) + 1 = 1 + 0 by rfl, hL 0 (by omega), show (0 : ℕ) + 2 = 1 + 1 by rfl,
      hL 1 (by omega), h0]
    exact ⟨(tβ 0).1, hx⟩
  rcases Nat.lt_or_ge (p + 1) (1 + 4 * h) with hA | hA
  · -- inside the laps
    obtain ⟨j, rfl⟩ : ∃ j, p = 1 + j := ⟨p - 1, by omega⟩
    rw [hL j (by omega), show 1 + j + 1 = 1 + (j + 1) by omega, hL (j + 1) (by omega),
      show 1 + j + 2 = 1 + (j + 2) by omega, hL (j + 2) (by omega)]
    exact tq j
  rcases Nat.eq_or_lt_of_le hA with hB | hB
  · -- the last `q 0`
    have hp' : p = 4 * h := by omega
    subst hp'
    have e0 : ext ℓ₀ h β q (4 * h) = q 3 := by
      rw [show 4 * h = 1 + (4 * h - 1) by omega, hL _ (by omega)]
      have := hq.add_mul 3 (h - 1)
      rw [← this]; congr 1; omega
    have e1 : ext ℓ₀ h β q (4 * h + 1) = q 0 := by
      rw [show 4 * h + 1 = 1 + 4 * h by omega, hL _ le_rfl, ext_q_mul hq]
    have e2 : ext ℓ₀ h β q (4 * h + 2) = β 2 := by
      rw [show 4 * h + 2 = 2 + 4 * h by omega, hS 2 (by omega) (by omega)]
    rw [e0, e1, e2]
    have t3 := tq 3
    rw [show (3 : ℕ) + 1 = 0 + 4 by rfl, hq, show (3 : ℕ) + 2 = 1 + 4 by rfl, hq] at t3
    refine ⟨t3.1, ?_⟩
    have tb := (tβ 0).2
    rw [Nat.zero_add, show (0 : ℕ) + 2 = 2 by rfl] at tb
    rw [h0] at t3 ⊢
    have t3' := t3.2
    revert t3' tb hx
    generalize σ (β 1) (β 0) = A
    generalize σ (β 1) (β 2) = B
    generalize σ (β 1) (q 1) = C
    generalize σ (β 1) (q 3) = D
    decide +revert
  · -- after the laps
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 4 * h := ⟨p - 4 * h, by omega⟩
    rw [hS j (by omega) (by omega), show j + 4 * h + 1 = (j + 1) + 4 * h by omega,
      hS (j + 1) (by omega) (by omega), show j + 4 * h + 2 = (j + 2) + 4 * h by omega,
      hS (j + 2) (by omega) (by omega)]
    exact tβ j

/-- A sum of a function of period 4 over `4 h` places. -/
private theorem ext_sum_laps {M : Type} [AddCommMonoid M] (g : ℕ → M)
    (hg : ∀ i, g (i + 4) = g i) (h : ℕ) :
    ∑ i ∈ range (4 * h), g i = h • ∑ i ∈ range 4, g i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 4 * (h + 1) = 4 * h + 4 by ring, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    clear ih
    induction h with
    | zero => simp
    | succ h ih2 => rw [show 4 * (h + 1) + i = (4 * h + i) + 4 by ring, hg, ih2]

/-- Splitting a sum over one period of `ext`: position 0, the `4 h` lap positions, the rest. -/
private theorem ext_sum_split {M : Type} [AddCommMonoid M] {ℓ₀ h : ℕ} (hℓ : 3 ≤ ℓ₀)
    (f : ℕ → M) :
    ∑ i ∈ range (ℓ₀ + 4 * h), f i =
      f 0 + (∑ j ∈ range (4 * h), f (j + 1) + ∑ i ∈ range (ℓ₀ - 1), f (i + 1 + 4 * h)) := by
  rw [show ℓ₀ + 4 * h = (4 * h + (ℓ₀ - 1)) + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_add, add_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  congr 1; omega

private theorem ext_sum_base {M : Type} [AddCommMonoid M] {ℓ₀ : ℕ} (hℓ : 3 ≤ ℓ₀)
    (f : ℕ → M) : ∑ i ∈ range ℓ₀, f i = f 0 + ∑ i ∈ range (ℓ₀ - 1), f (i + 1) := by
  rw [show ℓ₀ = (ℓ₀ - 1) + 1 by omega, Finset.sum_range_succ', add_comm,
    show ℓ₀ - 1 + 1 - 1 = ℓ₀ - 1 by omega]

theorem ecnt_ext [DecidableEq α] {ℓ₀ h : ℕ} {β q : ℕ → α} (hβ : Per ℓ₀ β) (hq : Per 4 q)
    (hℓ : 3 ≤ ℓ₀) (h0 : q 0 = β 1) (a b : α) :
    ecnt (ℓ₀ + 4 * h) (ext ℓ₀ h β q) a b = ecnt ℓ₀ β a b + h * ecnt 4 q a b := by
  unfold ecnt
  rw [ext_sum_split hℓ, ext_sum_base hℓ]
  have hL : ∀ j, j ≤ 4 * h → ext ℓ₀ h β q (1 + j) = q j := fun j hj => ext_lap hℓ h0 j hj
  have hS : ∀ j, 1 ≤ j → j ≤ ℓ₀ + 1 → ext ℓ₀ h β q (j + 4 * h) = β j :=
    fun j hj hj2 => ext_shift_le hβ hq hℓ h0 j hj hj2
  have p0 : edge (ext ℓ₀ h β q 0) (ext ℓ₀ h β q (0 + 1)) a b = edge (β 0) (β (0 + 1)) a b := by
    rw [ext_zero h β q hℓ, Nat.zero_add, show (1 : ℕ) = 1 + 0 by rfl, hL 0 (by omega), h0]
  have p1 : ∑ j ∈ range (4 * h), edge (ext ℓ₀ h β q (j + 1)) (ext ℓ₀ h β q (j + 1 + 1)) a b =
      ∑ j ∈ range (4 * h), edge (q j) (q (j + 1)) a b := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have e1 := hL j (by omega)
    have e2 := hL (j + 1) (by omega)
    rw [show 1 + j = j + 1 by omega] at e1
    rw [show 1 + (j + 1) = j + 1 + 1 by omega] at e2
    rw [e1, e2]
  have p2 : ∑ i ∈ range (ℓ₀ - 1),
      edge (ext ℓ₀ h β q (i + 1 + 4 * h)) (ext ℓ₀ h β q (i + 1 + 4 * h + 1)) a b =
      ∑ i ∈ range (ℓ₀ - 1), edge (β (i + 1)) (β (i + 1 + 1)) a b := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hS (i + 1) (by omega) (by omega), show i + 1 + 4 * h + 1 = (i + 1 + 1) + 4 * h by omega,
      hS (i + 1 + 1) (by omega) (by omega)]
  rw [p0, p1, p2, ext_sum_laps (fun j => edge (q j) (q (j + 1)) a b)
    (fun i => by
      show edge (q (i + 4)) (q (i + 4 + 1)) a b = _
      rw [show i + 4 + 1 = (i + 1) + 4 by omega, hq, hq]), smul_eq_mul]
  ring

theorem vis_ext [DecidableEq α] {ℓ₀ h : ℕ} {β q : ℕ → α} (hβ : Per ℓ₀ β) (hq : Per 4 q)
    (hℓ : 3 ≤ ℓ₀) (h0 : q 0 = β 1) (x : α) :
    vis (ℓ₀ + 4 * h) (ext ℓ₀ h β q) x = vis ℓ₀ β x + h * vis 4 q x := by
  unfold vis
  rw [ext_sum_split hℓ, ext_sum_base hℓ]
  have hL : ∀ j, j ≤ 4 * h → ext ℓ₀ h β q (1 + j) = q j := fun j hj => ext_lap hℓ h0 j hj
  have hS : ∀ j, 1 ≤ j → j ≤ ℓ₀ + 1 → ext ℓ₀ h β q (j + 4 * h) = β j :=
    fun j hj hj2 => ext_shift_le hβ hq hℓ h0 j hj hj2
  have p1 : ∑ j ∈ range (4 * h), (if ext ℓ₀ h β q (j + 1) = x then 1 else 0) =
      ∑ j ∈ range (4 * h), (if q j = x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have e1 := hL j (by omega)
    rw [show 1 + j = j + 1 by omega] at e1
    rw [e1]
  have p2 : ∑ i ∈ range (ℓ₀ - 1), (if ext ℓ₀ h β q (i + 1 + 4 * h) = x then 1 else 0) =
      ∑ i ∈ range (ℓ₀ - 1), (if β (i + 1) = x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hS (i + 1) (by omega) (by omega)]
  rw [ext_zero h β q hℓ, p1, p2, ext_sum_laps (fun j => if q j = x then 1 else 0)
    (fun i => by show (if q (i + 4) = x then 1 else 0) = _; rw [hq]), smul_eq_mul]
  ring

end TripartiteOdd
