import conjectures.tight_triples_lift.Cover

/-!
# Triples meeting three different groups

Each old point `g` becomes a group of `L` vertices `(g, x)`, `x : ZMod L`. An old cyclic
order `g` of length `m` and a phase `φ` give the lap order
`p ↦ (g (p % m), p / m + φ (p % m))` of length `L * m`: `L` laps of the old order, the
label going up by one from each lap to the next. The phases are functions of the digit of
the position, where the digits are `m % 3` blocks `0,1,2,3` followed by blocks `0,1,2`.
-/

namespace TightLift

/-- The digit of position `i`: `m % 3` blocks `0,1,2,3`, then blocks `0,1,2`. -/
def digit (m i : ℕ) : ℕ :=
  if i % m < 4 * (m % 3) then (i % m) % 4 else (i % m - 4 * (m % 3)) % 3

theorem digit_lt (m i : ℕ) : digit m i < 4 := by
  unfold digit; split_ifs <;> omega

private theorem laps_mod1 (m i : ℕ) (hm : 2 < m) :
    (i + 1) % m = if i % m + 1 < m then i % m + 1 else 0 := by
  have h1 : (i + 1) % m = (i % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hr := Nat.mod_lt i (show 0 < m by omega)
  rw [h1]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i % m + 1 = m := by omega
    rw [this, Nat.mod_self]

private theorem laps_mod2 (m i : ℕ) (hm : 2 < m) :
    (i + 2) % m = if i % m + 2 < m then i % m + 2 else i % m + 2 - m := by
  have h1 : (i + 2) % m = (i % m + 2) % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 2 < m by omega)]
  have hr := Nat.mod_lt i (show 0 < m by omega)
  rw [h1]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Three successive digits are distinct, also across the cyclic cut. -/
theorem digit_distinct (m : ℕ) (hm : 6 ≤ m) (i : ℕ) :
    digit m i ≠ digit m (i + 1) ∧ digit m (i + 1) ≠ digit m (i + 2) ∧
      digit m i ≠ digit m (i + 2) := by
  have hr := Nat.mod_lt i (show 0 < m by omega)
  unfold digit
  rw [laps_mod1 m i (by omega), laps_mod2 m i (by omega)]
  generalize i % m = r at *
  have hc : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hc2 : m % 3 = 2 → 8 ≤ m := by omega
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The lap order. -/
def lapOrder {G : Type*} (m L : ℕ) (g : ℕ → G) (φ : ℕ → ZMod L) (p : ℕ) : G × ZMod L :=
  (g (p % m), ((p / m : ℕ) : ZMod L) + φ (p % m))

theorem lapOrder_ham {G : Type*} (m L : ℕ) [NeZero L] (hm : 0 < m) (g : ℕ → G)
    (hg : IsHam m g) (φ : ℕ → ZMod L) : IsHam (L * m) (lapOrder m L g φ) := by
  refine ⟨fun p => ?_, fun p hp p' hp' h => ?_⟩
  · have h1 : (p + L * m) % m = p % m := by
      rw [Nat.add_mul_mod_self_right]
    have h2 : (p + L * m) / m = p / m + L := by
      rw [Nat.add_mul_div_right _ _ hm]
    simp only [lapOrder, h1, h2, Nat.cast_add, ZMod.natCast_self, add_zero]
  · simp only [lapOrder, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : p % m = p' % m :=
      hg.2 _ (Nat.mod_lt _ hm) _ (Nat.mod_lt _ hm) h1
    rw [hr] at h2
    have h3 : ((p / m : ℕ) : ZMod L) = ((p' / m : ℕ) : ZMod L) := add_right_cancel h2
    have hq : p / m < L := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)
    have hq' : p' / m < L := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp')
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h3
    rw [← Nat.div_add_mod p m, ← Nat.div_add_mod p' m, h3, hr]

/-- A family of phase functions on the digits `0,1,2,3` is solving if every choice of
labels at three distinct digits is attained by some member of the family and some lap. -/
def Solving {A : Type*} (L : ℕ) (Φ : A → ℕ → ZMod L) : Prop :=
  ∀ d0 d1 d2 : ℕ, d0 < 4 → d1 < 4 → d2 < 4 → d0 ≠ d1 → d1 ≠ d2 → d0 ≠ d2 →
    ∀ y0 y1 y2 : ZMod L, ∃ a : A, ∃ l : ZMod L,
      l + Φ a d0 = y0 ∧ l + Φ a d1 = y1 ∧ l + Φ a d2 = y2

/-- The four binary forms: `a = (a0, a1)`, `d = (d0, d1)` in binary, value `a0 d0 + a1 d1`. -/
def phi2 (a : Fin 4) (d : ℕ) : ZMod 2 :=
  ((a.val % 2 * (d % 2) + a.val / 2 * (d / 2 % 2) : ℕ) : ZMod 2)

/-- The 49 quadratics `a d + b d²` over the field with seven elements. -/
def phi7 (ab : ZMod 7 × ZMod 7) (d : ℕ) : ZMod 7 :=
  ab.1 * (d : ZMod 7) + ab.2 * (d : ZMod 7) ^ 2

theorem solving_two : Solving 2 phi2 := by
  intro d0 d1 d2 h0 h1 h2 h01 h12 h02
  revert h01 h12 h02
  interval_cases d0 <;> interval_cases d1 <;> interval_cases d2 <;> decide

private theorem laps_cast7_ne {d e : ℕ} (hd : d < 4) (he : e < 4) (h : d ≠ e) :
    (d : ZMod 7) - (e : ZMod 7) ≠ 0 := by
  rw [sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact h

theorem solving_seven : Solving 7 phi7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro d0 d1 d2 h0 h1 h2 h01 h12 h02 y0 y1 y2
  have e01 := laps_cast7_ne h0 h1 h01
  have e12 := laps_cast7_ne h1 h2 h12
  have e02 := laps_cast7_ne h0 h2 h02
  set x0 : ZMod 7 := (d0 : ZMod 7)
  set x1 : ZMod 7 := (d1 : ZMod 7)
  set x2 : ZMod 7 := (d2 : ZMod 7)
  set s01 := (y0 - y1) / (x0 - x1) with hs01
  set s12 := (y1 - y2) / (x1 - x2) with hs12
  set b := (s01 - s12) / (x0 - x2) with hb
  set a := s01 - b * (x0 + x1) with ha
  have k01 : s01 * (x0 - x1) = y0 - y1 := div_mul_cancel₀ _ e01
  have k12 : s12 * (x1 - x2) = y1 - y2 := div_mul_cancel₀ _ e12
  have kb : b * (x0 - x2) = s01 - s12 := div_mul_cancel₀ _ e02
  clear_value a b s01 s12
  subst ha
  refine ⟨(s01 - b * (x0 + x1), b), y0 - (s01 - b * (x0 + x1)) * x0 - b * x0 ^ 2, ?_, ?_, ?_⟩
  · simp only [phi7]; ring
  · simp only [phi7]
    linear_combination (-1 : ZMod 7) * k01
  · simp only [phi7]
    linear_combination (-1 : ZMod 7) * k01 - k12 - (x2 - x1) * kb

private theorem laps_per_mul {G : Type*} (m : ℕ) (g : ℕ → G) (hg : ∀ j, g (j + m) = g j)
    (x k : ℕ) : g (x + k * m) = g x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hg, ih]

private theorem laps_per_mod {G : Type*} (m : ℕ) (g : ℕ → G) (hg : ∀ j, g (j + m) = g j)
    (x : ℕ) : g (x % m) = g x := by
  conv_rhs => rw [← Nat.mod_add_div x m, Nat.mul_comm]
  exact (laps_per_mul m g hg _ _).symm

private theorem laps_digit_mod (m x : ℕ) : digit m (x % m) = digit m x := by
  unfold digit; rw [Nat.mod_mod]

private theorem laps_entry {G : Type*} (m L : ℕ) (hm : 0 < m) (g : ℕ → G)
    (hg : ∀ j, g (j + m) = g j) (ψ : ℕ → ZMod L) (l j a : ℕ) :
    lapOrder m L g (fun i => ψ (digit m i)) (l * m + j % m + a) =
      (g (j + a), ((l + (j % m + a) / m : ℕ) : ZMod L) + ψ (digit m (j + a))) := by
  have hp : l * m + j % m + a = (j % m + a) + l * m := by ring
  have hj : j + a = (j % m + a) + (j / m) * m := by
    have := Nat.mod_add_div j m
    rw [Nat.mul_comm] at this
    omega
  have h1 : (l * m + j % m + a) % m = (j + a) % m := by
    rw [hp, hj, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  have h2 : (l * m + j % m + a) / m = l + (j % m + a) / m := by
    rw [hp, Nat.add_mul_div_right _ _ hm, Nat.add_comm]
  simp only [lapOrder, h1, h2, laps_per_mod m g hg, laps_digit_mod]

/-- Any labels at three successive positions of the old order occur as a window of some lap
order of the family. -/
theorem lap_window {G A : Type*} [DecidableEq G] (m L : ℕ) [NeZero L] (hm : 6 ≤ m)
    (g : ℕ → G) (hg : ∀ j, g (j + m) = g j) (Φ : A → ℕ → ZMod L) (hΦ : Solving L Φ)
    (j : ℕ) (y0 y1 y2 : ZMod L) :
    ∃ a : A, ∃ p : ℕ, win (lapOrder m L g (fun i => Φ a (digit m i))) p =
      {(g j, y0), (g (j + 1), y1), (g (j + 2), y2)} := by
  have hd := digit_distinct m hm j
  obtain ⟨a, l0, e0, e1, e2⟩ := hΦ (digit m j) (digit m (j + 1)) (digit m (j + 2))
    (digit_lt _ _) (digit_lt _ _) (digit_lt _ _) hd.1 hd.2.1 hd.2.2
    (y0 - (((j % m + 0) / m : ℕ) : ZMod L)) (y1 - (((j % m + 1) / m : ℕ) : ZMod L))
    (y2 - (((j % m + 2) / m : ℕ) : ZMod L))
  refine ⟨a, l0.val * m + j % m, ?_⟩
  have q0 := laps_entry m L (by omega) g hg (Φ a) l0.val j 0
  have q1 := laps_entry m L (by omega) g hg (Φ a) l0.val j 1
  have q2 := laps_entry m L (by omega) g hg (Φ a) l0.val j 2
  simp only [add_zero] at q0 e0
  have f0 : ((l0.val + j % m / m : ℕ) : ZMod L) + Φ a (digit m j) = y0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; linear_combination e0
  have f1 : ((l0.val + (j % m + 1) / m : ℕ) : ZMod L) + Φ a (digit m (j + 1)) = y1 := by
    push_cast; rw [ZMod.natCast_zmod_val]; linear_combination e1
  have f2 : ((l0.val + (j % m + 2) / m : ℕ) : ZMod L) + Φ a (digit m (j + 2)) = y2 := by
    push_cast; rw [ZMod.natCast_zmod_val]; linear_combination e2
  unfold win
  rw [q0, q1, q2, f0, f1, f2]

/-- Every triple that meets three different groups is a window of a lap order. -/
theorem three_cover {G ι A : Type*} [DecidableEq G] (m L : ℕ) [NeZero L] (hm : 6 ≤ m)
    (old : ι → ℕ → G) (hper : ∀ i j, old i (j + m) = old i j)
    (hcov : ∀ S : Finset G, S.card = 3 → ∃ i j, S = win (old i) j)
    (Φ : A → ℕ → ZMod L) (hΦ : Solving L Φ)
    (T : Finset (G × ZMod L)) (hT : T.card = 3)
    (hinj : ∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 → u = v) :
    ∃ (i : ι) (a : A) (p : ℕ),
      T = win (lapOrder m L (old i) (fun x => Φ a (digit m x))) p := by
  have hS : (T.image Prod.fst).card = 3 := by
    rw [Finset.card_image_of_injOn (fun u hu v hv h => hinj u hu v hv h), hT]
  obtain ⟨i, j, hij⟩ := hcov _ hS
  have mem : ∀ k, old i (j + k) ∈ win (old i) j → ∃ u ∈ T, u.1 = old i (j + k) := by
    intro k hk
    rw [← hij, Finset.mem_image] at hk
    exact hk
  obtain ⟨u0, hu0, h0⟩ := mem 0 (by simp [win])
  obtain ⟨u1, hu1, h1⟩ := mem 1 (by simp [win])
  obtain ⟨u2, hu2, h2⟩ := mem 2 (by simp [win])
  simp only [add_zero] at h0
  obtain ⟨a, p, hp⟩ := lap_window m L hm (old i) (hper i) Φ hΦ j u0.2 u1.2 u2.2
  refine ⟨i, a, p, ?_⟩
  rw [hp, ← h0, ← h1, ← h2]
  simp only [Prod.mk.eta]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hT, ← hS, hij]
    have : win (old i) j = ({u0, u1, u2} : Finset (G × ZMod L)).image Prod.fst := by
      simp [win, h0, h1, h2]
    rw [this]
    exact Finset.card_image_le

end TightLift
