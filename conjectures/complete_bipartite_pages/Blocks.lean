import conjectures.complete_bipartite_pages.LocalStep

/-! The word: block `i` has runs of length `b m q^(s+i)`, and in each period of `b m q^(s-i)` beads
the first `a m q^(s-i)` have the other colour ("dust"). -/

namespace CompleteBipartitePages

/-- Colouring of one block: runs of length `R`, dust `A` out of every `d`. -/
def bc (R d A t : ℕ) : Bool := xor (decide (t / R % 2 = 1)) (decide (t % d < A))

section

variable {R d A : ℕ}

theorem bc_flip (hR : 0 < R) (hd : d ∣ R) (t : ℕ) : bc R d A (R + t) = !bc R d A t := by
  unfold bc
  obtain ⟨k, rfl⟩ := hd
  have h1 : (d * k + t) / (d * k) = 1 + t / (d * k) := by
    rw [Nat.add_div_left _ hR]; omega
  have h2 : (d * k + t) % d = t % d := by rw [Nat.mul_add_mod]
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (t / (d * k)) with h | h
  · have : (1 + t / (d * k)) % 2 = 1 := by omega
    simp [h, this]
  · have : (1 + t / (d * k)) % 2 = 0 := by omega
    simp [h, this]

theorem bc_per (hR : 0 < R) (hd : d ∣ R) (t : ℕ) : bc R d A (2 * R + t) = bc R d A t := by
  rw [two_mul, add_assoc, bc_flip hR hd, bc_flip hR hd, Bool.not_not]

theorem count_bc_double (hR : 0 < R) (hd : d ∣ R) (c : Bool) :
    Nat.count (fun t => bc R d A t = c) (2 * R) = R := by
  rw [two_mul, Nat.count_add]
  have h1 : Nat.count (fun t => bc R d A (R + t) = c) R =
      Nat.count (fun t => ¬ bc R d A t = c) R := by
    congr 1
    funext t
    rw [bc_flip hR hd]
    cases bc R d A t <;> cases c <;> simp
  rw [h1, count_add_count_not]

theorem count_bc_block (hR : 0 < R) (hd : d ∣ R) (c : Bool) (k : ℕ) :
    Nat.count (fun t => bc R d A t = c) (k * (2 * R)) = k * R := by
  have := count_periodic (fun t => bc R d A t = c) (d := 2 * R)
    (fun t => by simp only [bc_per hR hd]) (count_bc_double hR hd c) k 0
  simpa using this

theorem count_bc_bound (hR : 0 < R) (hd : d ∣ R) (c : Bool) (x : ℕ) :
    |(Nat.count (fun t => bc R d A t = c) x : ℝ) - 1 / 2 * x| ≤ R := by
  have := count_bound (fun t => bc R d A t = c) (d := 2 * R) (by omega)
    (fun t => by simp only [bc_per hR hd]) (count_bc_double hR hd c) x
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have e : (R : ℝ) / ((2 * R : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
  rwa [e] at this

theorem bc_cell {e a b k : ℕ} {x x' : ℕ} (h : x / e = x' / e) :
    bc (b * e * k) (b * e) (a * e) x = bc (b * e * k) (b * e) (a * e) x' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [bc]
  have key : ∀ x, bc (b * e * k) (b * e) (a * e) x =
      xor (decide (x / e / (b * k) % 2 = 1)) (decide (x / e % b < a)) := by
    intro x
    unfold bc
    have h1 : x / (b * e * k) = x / e / (b * k) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have h2 : x % (b * e) < a * e ↔ x / e % b < a := by
      rw [mul_comm b e, Nat.mod_mul, mul_comm a e]
      have := Nat.mod_lt x he
      constructor
      · intro h3
        by_contra h4
        have : e * a ≤ e * (x / e % b) := Nat.mul_le_mul_left e (not_lt.1 h4)
        omega
      · intro h3
        have : e * (x / e % b + 1) ≤ e * a := Nat.mul_le_mul_left e h3
        rw [mul_add] at this
        omega
    rw [h1]
    simp only [h2]
  rw [key, key, h]

theorem count_dust_true (hA : A ≤ d) : Nat.count (fun t => decide (t % d < A) = true) d = A := by
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range d).filter (fun t => decide (t % d < A) = true) = Finset.range A := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
    · intro h1; have h2 := h1.trans_le hA; exact ⟨h2, by rwa [Nat.mod_eq_of_lt h2]⟩
  rw [this, Finset.card_range]

theorem count_dust_false (hA : A ≤ d) :
    Nat.count (fun t => decide (t % d < A) = false) d = d - A := by
  have h1 := count_add_count_not (fun t => decide (t % d < A) = true) d
  have h2 : Nat.count (fun t => decide (t % d < A) = false) d =
      Nat.count (fun t => ¬ decide (t % d < A) = true) d := by
    congr 1
    funext t
    simp
  rw [count_dust_true hA] at h1
  omega

theorem count_dust_bound {lam : ℝ} (hd : 0 < d) (hA : A ≤ d) (hl : (A : ℝ) = lam * d) (c : Bool)
    (y : ℕ) :
    |(Nat.count (fun t => decide (t % d < A) = c) y : ℝ) - (bif c then lam else 1 - lam) * y| ≤
      (bif c then lam else 1 - lam) * d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  cases c
  · have := count_bound (fun t => decide (t % d < A) = false) hd (fun t => by simp)
      (count_dust_false hA) y
    have e : ((d - A : ℕ) : ℝ) = (1 - lam) * d := by rw [Nat.cast_sub hA, hl]; ring
    rw [e, mul_div_assoc, div_self hd'.ne', mul_one] at this
    exact this
  · have := count_bound (fun t => decide (t % d < A) = true) hd (fun t => by simp)
      (count_dust_true hA) y
    rw [hl, mul_div_assoc, div_self hd'.ne', mul_one] at this
    exact this

end

/-- Two blocks: `x` runs over a block with runs `Rx = b ex kx` and cells of `ex` beads, and `y` over
a block with runs `Ry` and dust `a ey` out of `b ey`. -/
noncomputable def mkPair (θ lam : ℝ) (a b ex ey kx Ry : ℕ) (hb : 0 < b) (hab : a ≤ b)
    (hl : (a : ℝ) = lam * b) (hex : 0 < ex) (hey : 0 < ey) (hkx : 0 < kx) : Pair θ lam where
  cx := bc (b * ex * kx) (b * ex) (a * ex)
  mn := fun t => decide (t % (b * ey) < a * ey)
  run := fun t => t / Ry
  cell := fun t => t / ex
  d := (b * ey : ℕ)
  R := (b * ex * kx : ℕ)
  d0 := by positivity
  R0 := by positivity
  run_mono := fun _ _ h => Nat.div_le_div_right h
  cell_mono := fun _ _ h => Nat.div_le_div_right h
  hcell := fun _ _ h => bc_cell h
  hcx := fun c x => count_bc_bound (by positivity) (Dvd.intro _ rfl) c x
  hmn := fun c y => count_dust_bound (by positivity) (Nat.mul_le_mul_right _ hab)
    (by push_cast; rw [hl]; ring) c y

end CompleteBipartitePages
