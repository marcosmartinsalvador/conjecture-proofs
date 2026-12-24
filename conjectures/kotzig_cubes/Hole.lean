import conjectures.kotzig_cubes.Base

/-! **The new step.** For `d ≥ 5` odd, the complete graph on `2 ^ d * (t + d)` vertices without the
edges inside `2 ^ d * t` of them. Levels: `x < t` (the hole) and all `s` in `ZMod d`. -/

namespace Kotzig

/-- `1` for `x < t` and `0` for the other elements of `ZMod d`. -/
def tau {d : ℕ} (t : ℕ) (x : ZMod d) : ℕ := if x.val < t then 1 else 0

/-- How many directions are used inside the levels `p` and `q`, where `m` is their middle. -/
def alpha {d : ℕ} (r t : ℕ) (p q m : ZMod d) : ℕ :=
  (r * (tau t p + tau t q) + (2 * tau t m + 1) * (d - r)) % d

theorem tau_le {d : ℕ} (t : ℕ) (x : ZMod d) : tau t x ≤ 1 := by unfold tau; split <;> omega

theorem alpha_comm {d : ℕ} (r t : ℕ) (p q m : ZMod d) : alpha r t p q m = alpha r t q p m := by
  unfold alpha; rw [add_comm (tau t p)]

theorem sum_tau {d t : ℕ} [NeZero d] (ht : t ≤ d) : ∑ x : ZMod d, tau t x = t := by
  unfold tau
  rw [← Finset.card_filter, ← Finset.card_map ⟨ZMod.val, ZMod.val_injective d⟩]
  have : (Finset.univ.filter fun a : ZMod d => a.val < t).map ⟨ZMod.val, ZMod.val_injective d⟩
      = Finset.range t := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨(x : ZMod d), ?_, ?_⟩⟩ <;>
      rw [ZMod.val_natCast_of_lt (by omega)]
    exact h
  rw [this, Finset.card_range]

/-- `alpha` mod `d`. -/
theorem alpha_dvd {d r t : ℕ} (hr : r ≤ d) (p q m : ZMod d) :
    (d : ℤ) ∣ (r * (tau t p + tau t q) - (2 * tau t m + 1) * r : ℤ) - alpha r t p q m := by
  unfold alpha
  have h := Nat.div_add_mod (r * (tau t p + tau t q) + (2 * tau t m + 1) * (d - r)) d
  set A := (r * (tau t p + tau t q) + (2 * tau t m + 1) * (d - r)) % d
  set B := (r * (tau t p + tau t q) + (2 * tau t m + 1) * (d - r)) / d
  have h2 : (d : ℤ) * B + A = r * (tau t p + tau t q) + (2 * tau t m + 1) * (d - r) := by
    have := congrArg (Nat.cast (R := ℤ)) h
    push_cast [Nat.cast_sub hr] at this
    exact this
  exact ⟨B - (2 * tau t m + 1), by linear_combination -h2⟩

section
variable {d r t : ℕ} [NeZero d]

/-- The number of classes used inside the level `p`. -/
theorem sum_alpha_dvd (h : Par d r t) (h2 : ZMod d) (hh : 2 * h2 = 1) (p : ZMod d) :
    (d : ℤ) ∣ (r : ℤ) - 1 - ∑ y ∈ Finset.univ.erase p, (alpha r t p (2 * y - p) y : ℤ) := by
  obtain ⟨hd, odd, r0, rd, t0, td, hr, ht⟩ := h
  -- the sums of `tau`
  have s1 : ∑ y ∈ Finset.univ.erase p, (tau t y : ℤ) = t - tau t p := by
    have := Finset.sum_erase_add (Finset.univ : Finset (ZMod d)) (fun y => (tau t y : ℤ))
      (Finset.mem_univ p)
    have h3 : ∑ y : ZMod d, (tau t y : ℤ) = t := by exact_mod_cast sum_tau (d := d) td.le
    rw [h3] at this
    linarith
  have s2 : ∑ y ∈ Finset.univ.erase p, (tau t (2 * y - p) : ℤ) = t - tau t p := by
    rw [← s1]
    refine Finset.sum_nbij' (fun y => 2 * y - p) (fun z => h2 * (z + p)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
      intro h
      apply hy
      have : 2 * y = 2 * p := by linear_combination h
      have h4 := congrArg (h2 * ·) this
      linear_combination h4 - (y - p) * hh
    · intro z hz
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz ⊢
      intro h
      apply hz
      linear_combination 2 * h - (z + p) * hh
    · intro y _; linear_combination y * hh
    · intro z _; linear_combination (z + p) * hh
    · intro y _; rfl
  have s3 : ∑ _y ∈ (Finset.univ : Finset (ZMod d)).erase p, (1 : ℤ) = d - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    simp [Nat.cast_sub (show 1 ≤ d by omega)]
  have h3 : (d : ℤ) ∣ ∑ y ∈ Finset.univ.erase p,
      (((r * (tau t p + tau t (2 * y - p)) - (2 * tau t y + 1) * r : ℤ)) -
        alpha r t p (2 * y - p) y) :=
    Finset.dvd_sum fun y _ => alpha_dvd rd.le _ _ _
  rw [Finset.sum_sub_distrib] at h3
  have h4 : ∑ y ∈ Finset.univ.erase p,
      ((r * (tau t p + tau t (2 * y - p)) - (2 * tau t y + 1) * r : ℤ))
      = r * tau t p * (d - 1) + r * (t - tau t p) - 2 * r * (t - tau t p) - r * (d - 1) := by
    calc _ = r * tau t p * ∑ _y ∈ (Finset.univ : Finset (ZMod d)).erase p, (1 : ℤ)
          + r * ∑ y ∈ Finset.univ.erase p, (tau t (2 * y - p) : ℤ)
          - 2 * r * ∑ y ∈ Finset.univ.erase p, (tau t y : ℤ)
          - r * ∑ _y ∈ (Finset.univ : Finset (ZMod d)).erase p, (1 : ℤ) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [s1, s2, s3]
  rw [h4] at h3
  obtain ⟨a, ha⟩ := h3
  obtain ⟨b, hb⟩ := ht
  exact ⟨a - r * tau t p + r + b, by linear_combination ha + hb⟩

/-! ### The classes that are used -/

/-- The first `n` directions, and the others. -/
abbrev Lt (d n : ℕ) : Finset (Fin d) := Finset.univ.filter fun a => a.val < n
/-- The directions from the `n`-th on. -/
abbrev Ge (d n : ℕ) : Finset (Fin d) := Finset.univ.filter fun a => ¬ a.val < n

/-- Used between the level `x` of the hole and the new level `s`. -/
def UL (r : ℕ) (x s : ZMod d) : Finset (ZMod d × Fin d) :=
  if s = x then (Finset.univ.erase x) ×ˢ Ge d r else {2 * x - s} ×ˢ Lt d r

/-- Used inside the new level `p`. -/
def UP (r t : ℕ) (p : ZMod d) : Finset (ZMod d × Fin d) :=
  Finset.univ.filter fun z => z.1 ≠ p ∧ z.2.val < alpha r t p (2 * z.1 - p) z.1

/-- Used between the new levels `p` and `q` with middle `m`. -/
def UM (r t : ℕ) (p q m : ZMod d) : Finset (ZMod d × Fin d) :=
  (((if p.val < t then {q} ×ˢ Lt d r else ∅) ∪ (if q.val < t then {p} ×ˢ Lt d r else ∅)) ∪
    (if m.val < t then {p, q} ×ˢ Ge d r else ∅)) ∪ {m} ×ˢ Ge d (alpha r t p q m)

omit [NeZero d] in
theorem alpha_lt (hd : 0 < d) (p q m : ZMod d) : alpha r t p q m < d := Nat.mod_lt _ hd

theorem card_UL_ne (hr : r ≤ d) {x s : ZMod d} (h : s ≠ x) : (UL r x s).card = r := by
  rw [UL, ite_eq_right h, Finset.card_product, card_lt hr, Finset.card_singleton, one_mul]

theorem card_UL_eq (hr : r ≤ d) (x : ZMod d) : (UL r x x).card = (d - 1) * (d - r) := by
  rw [UL, ite_eq_left rfl, Finset.card_product, card_ge hr, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]

theorem card_UP (hd : 0 < d) (p : ZMod d) :
    (UP r t p).card = ∑ y ∈ Finset.univ.erase p, alpha r t p (2 * y - p) y := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ.erase p)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have : (UP r t p).filter (fun z => z.1 = y) = {y} ×ˢ Lt d (alpha r t p (2 * y - p) y) := by
      ext ⟨z, a⟩
      simp only [UP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h2⟩
      · rintro ⟨rfl, h2⟩; exact ⟨⟨(Finset.mem_erase.1 hy).1, h2⟩, rfl⟩
    rw [this, Finset.card_product, card_lt (alpha_lt hd _ _ _).le, Finset.card_singleton, one_mul]
  · intro z hz
    simp only [UP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simpa using hz.1

theorem card_UM (hr : r ≤ d) (hd : 0 < d) {p q m : ZMod d} (hpq : p ≠ q) (hp : m ≠ p) (hq : m ≠ q) :
    (UM r t p q m).card
      = r * tau t p + r * tau t q + 2 * (d - r) * tau t m + (d - alpha r t p q m) := by
  unfold UM
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_product, card_ge (alpha_lt hd _ _ _).le, Finset.card_singleton, one_mul]
  · congr 1
    congr 1
    · congr 1
      · unfold tau; split_ifs
        · rw [Finset.card_product, card_lt hr, Finset.card_singleton]; ring
        · simp
      · unfold tau; split_ifs
        · rw [Finset.card_product, card_lt hr, Finset.card_singleton]; ring
        · simp
    · unfold tau; split_ifs
      · rw [Finset.card_product, card_ge hr, Finset.card_pair hpq]; ring
      · simp
  · rw [Finset.disjoint_left]
    rintro ⟨y, a⟩ h1 h2
    split_ifs at h1 h2 <;> simp at h1 h2
    exact hpq (h2.2.trans h1.2.symm)
  · rw [Finset.disjoint_left]
    rintro ⟨y, a⟩ h1 h2
    rw [Finset.mem_union] at h1
    split_ifs at h1 h2 <;> simp at h1 h2 <;> omega
  · rw [Finset.disjoint_left]
    rintro ⟨y, a⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h2
    obtain ⟨rfl, -⟩ := h2
    rw [Finset.mem_union, Finset.mem_union] at h1
    have hp' := hp.symm
    have hq' := hq.symm
    split_ifs at h1 <;> simp [hp, hq, hp', hq'] at h1

/-! ### Enough is left -/

omit [NeZero d] in
theorem Par.five (h : Par 5 r t) : r = 2 ∧ t = 3 := by
  obtain ⟨hd, odd, r0, rd, t0, td, hr, ht⟩ := h
  have : r = 2 := by norm_num at hr; omega
  subst this
  push_cast at ht
  exact ⟨rfl, by omega⟩

omit [NeZero d] in
theorem bound_hole {u : ℕ} (h : Par d r t) (h5 : 5 ≤ d) (hu : u ≤ (d - 1) * (d - 1) + 1)
    (h5' : d = 5 → u ≤ 13) : u * (d - 1) ≤ 2 ^ (d - 1) * (d - 2) + d := by
  have := h.odd
  rcases (show d = 5 ∨ 7 ≤ d by omega) with rfl | h7
  · have := h5' rfl
    norm_num
    omega
  · exact bound_seven h7 this hu

theorem large_UL_eq (h : Par d r t) (h5 : 5 ≤ d) (x : ZMod d) :
    ∃ k, Large d k ∧ 1 ≤ (UL r x x).card ∧ (UL r x x).card + k * d = 2 ^ d := by
  rw [card_UL_eq h.rd.le]
  have hb := bound_hole (u := (d - 1) * (d - r)) h h5
    (Nat.le_succ_of_le (Nat.mul_le_mul_left _ (by have := h.r0; omega))) (by
      rintro rfl; obtain ⟨rfl, rfl⟩ := h.five; norm_num)
  obtain ⟨hd, odd, r0, rd, t0, td, hr, ht⟩ := h
  obtain ⟨k, h1, h2⟩ := exists_large (u := (d - 1) * (d - r)) (by omega) (by
    obtain ⟨a, ha⟩ := hr
    refine ⟨a - d + r + 1, ?_⟩
    push_cast [Nat.cast_sub rd.le, Nat.cast_sub (show 1 ≤ d by omega)]
    linear_combination ha) hb
  exact ⟨k, h1, Nat.mul_pos (by omega) (by omega), h2⟩

theorem large_UL_ne (h : Par d r t) (h5 : 5 ≤ d) {x s : ZMod d} (hs : s ≠ x) :
    ∃ k, Large d k ∧ 1 ≤ (UL r x s).card ∧ (UL r x s).card + k * d = 2 ^ d := by
  rw [card_UL_ne h.rd.le hs]
  have hb := bound_hole (u := r) h h5 (by
    have := h.rd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    have e1 : m + 2 - 1 = m + 1 := by omega
    rw [e1]; nlinarith) (by rintro rfl; have := h.rd; omega)
  obtain ⟨k, h1, h2⟩ := exists_large (u := r) (by omega) h.hr hb
  exact ⟨k, h1, h.r0, h2⟩

theorem five_pure : ∀ p : ZMod 5, ∑ y ∈ Finset.univ.erase p, alpha 2 3 p (2 * y - p) y ≤ 11 := by
  decide

theorem large_UP (h : Par d r t) (h5 : 5 ≤ d) (h2 : ZMod d) (hh : 2 * h2 = 1) (p : ZMod d) :
    ∃ k, Large d k ∧ (UP r t p).card + 1 + k * d = 2 ^ d := by
  have hd0 : 0 < d := by omega
  rw [card_UP hd0]
  refine exists_large (by omega) ?_ (bound_hole h h5 ?_ ?_)
  · obtain ⟨a, ha⟩ := sum_alpha_dvd h h2 hh p
    obtain ⟨b, hb⟩ := h.hr
    refine ⟨a + b, ?_⟩
    push_cast
    linear_combination ha + hb
  · have : ∑ y ∈ Finset.univ.erase p, alpha r t p (2 * y - p) y
        ≤ ∑ _y ∈ Finset.univ.erase p, (d - 1) :=
      Finset.sum_le_sum fun y _ => Nat.le_sub_one_of_lt (alpha_lt hd0 _ _ _)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, smul_eq_mul] at this
    omega
  · rintro rfl
    obtain ⟨rfl, rfl⟩ := h.five
    have := five_pure p
    convert Nat.le_succ_of_le (Nat.succ_le_succ this)

theorem five_mixed : ∀ p q : ZMod 5, p ≠ q → 2 * tau 3 p + 2 * tau 3 q + 2 * (5 - 2) *
    tau 3 (3 * (p + q)) + (5 - alpha 2 3 p q (3 * (p + q))) ≤ 13 := by
  decide

theorem large_UM (h : Par d r t) (h5 : 5 ≤ d) (h2 : ZMod d) (hh : 2 * h2 = 1) {p q : ZMod d}
    (hpq : p ≠ q) (hp : h2 * (p + q) ≠ p) (hq : h2 * (p + q) ≠ q) :
    ∃ k, Large d k ∧ 1 ≤ (UM r t p q (h2 * (p + q))).card ∧
      (UM r t p q (h2 * (p + q))).card + k * d = 2 ^ d := by
  have hd0 : 0 < d := by omega
  have hal := alpha_lt (r := r) (t := t) hd0 p q (h2 * (p + q))
  rw [card_UM h.rd.le hd0 hpq hp hq]
  have hb := bound_hole (u := r * tau t p + r * tau t q + 2 * (d - r) * tau t (h2 * (p + q)) +
      (d - alpha r t p q (h2 * (p + q)))) h h5 ?_ ?_
  · obtain ⟨k, h3, h4⟩ := exists_large (by omega) (by
      obtain ⟨a, ha⟩ := alpha_dvd (t := t) h.rd.le p q (h2 * (p + q))
      obtain ⟨b, hb⟩ := h.hr
      refine ⟨b - 1 - 2 * tau t (h2 * (p + q)) - a, ?_⟩
      push_cast [Nat.cast_sub h.rd.le, Nat.cast_sub hal.le]
      linear_combination hb - ha) hb
    exact ⟨k, h3, by omega, h4⟩
  · have h1 := Nat.mul_le_mul_left r (tau_le t p)
    have h3 := Nat.mul_le_mul_left r (tau_le t q)
    have h4 := Nat.mul_le_mul_left (2 * (d - r)) (tau_le t (h2 * (p + q)))
    have := h.rd
    have h6 : 3 * d ≤ (d - 1) * (d - 1) + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 5 := ⟨d - 5, by omega⟩
      have e1 : m + 5 - 1 = m + 4 := by omega
      rw [e1]; nlinarith
    omega
  · rintro rfl
    obtain ⟨rfl, rfl⟩ := h.five
    have e : h2 = 3 := (by decide : ∀ x : ZMod 5, 2 * x = 1 → x = 3) h2 hh
    subst e
    exact five_mixed p q hpq

/-! ### The blocks -/

/-- Levels: the hole, and the new ones. -/
abbrev Lev (d t : ℕ) := {x : ZMod d // x.val < t} ⊕ ZMod d

/-- Blocks on four levels: a level `x` of the hole, and `s`, `x`, `2 x - s` outside it. -/
abbrev J1 (d t : ℕ) := {j : {x : ZMod d // x.val < t} × ZMod d // j.2 ≠ j.1.1}
/-- Blocks on two new levels. -/
abbrev J2 (d : ℕ) := {j : ZMod d × ZMod d // j.1.val < j.2.val}

/-- The classes of the four-level block `j`. -/
def I1 (r : ℕ) (j : J1 d t) (p q : Lev d t) (z : ZMod d × Fin d) : Prop :=
  z.1 = 2 * j.1.1.1 - j.1.2 ∧
    ((z.2.val < r ∧ ((p = .inl j.1.1 ∧ q = .inr j.1.2) ∨ (p = .inr j.1.2 ∧ q = .inl j.1.1) ∨
        (p = .inr j.1.1.1 ∧ q = .inr (2 * j.1.1.1 - j.1.2)) ∨
        (p = .inr (2 * j.1.1.1 - j.1.2) ∧ q = .inr j.1.1.1))) ∨
      (¬ z.2.val < r ∧ ((p = .inl j.1.1 ∧ q = .inr j.1.1.1) ∨ (p = .inr j.1.1.1 ∧ q = .inl j.1.1) ∨
        (p = .inr j.1.2 ∧ q = .inr (2 * j.1.1.1 - j.1.2)) ∨
        (p = .inr (2 * j.1.1.1 - j.1.2) ∧ q = .inr j.1.2))))

/-- The classes of the two-level block `j`. -/
def I2 (r : ℕ) (h2 : ZMod d) (j : J2 d) (p q : Lev d t) (z : ZMod d × Fin d) : Prop :=
  z.1 = h2 * (j.1.1 + j.1.2) ∧
    ((z.2.val < alpha r t j.1.1 j.1.2 (h2 * (j.1.1 + j.1.2)) ∧ p = q ∧
        (p = .inr j.1.1 ∨ p = .inr j.1.2)) ∨
      (¬ z.2.val < alpha r t j.1.1 j.1.2 (h2 * (j.1.1 + j.1.2)) ∧
        ((p = .inr j.1.1 ∧ q = .inr j.1.2) ∨ (p = .inr j.1.2 ∧ q = .inr j.1.1))))

omit [NeZero d] in
theorem I1_symm {j : J1 d t} {p q : Lev d t} {z : ZMod d × Fin d} (h : I1 r j p q z) :
    I1 r j q p z := by unfold I1 at *; tauto

omit [NeZero d] in
theorem I2_symm {h2 : ZMod d} {j : J2 d} {p q : Lev d t} {z : ZMod d × Fin d}
    (h : I2 r h2 j p q z) : I2 r h2 j q p z := by
  obtain ⟨h1, ⟨h2, rfl, h3⟩ | ⟨h2, h3⟩⟩ := h
  · exact ⟨h1, Or.inl ⟨h2, rfl, h3⟩⟩
  · exact ⟨h1, Or.inr ⟨h2, h3.symm.imp And.symm And.symm⟩⟩

omit [NeZero d] in
theorem I1_ll {j : J1 d t} {x x' : {x : ZMod d // x.val < t}} {z : ZMod d × Fin d} :
    ¬ I1 r j (.inl x) (.inl x') z := by simp [I1]

omit [NeZero d] in
theorem I2_l {h2 : ZMod d} {j : J2 d} {x : {x : ZMod d // x.val < t}} {q : Lev d t}
    {z : ZMod d × Fin d} : ¬ I2 r h2 j (.inl x) q z := by simp [I2]

omit [NeZero d] in
theorem I1_lr {j : J1 d t} {x : {x : ZMod d // x.val < t}} {s : ZMod d} {z : ZMod d × Fin d} :
    I1 r j (.inl x) (.inr s) z ↔ x = j.1.1 ∧ z.1 = 2 * j.1.1.1 - j.1.2 ∧
      ((z.2.val < r ∧ s = j.1.2) ∨ (¬ z.2.val < r ∧ s = j.1.1.1)) := by
  simp only [I1, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, or_false]
  tauto

omit [NeZero d] in
theorem I1_rr {j : J1 d t} {p q : ZMod d} {z : ZMod d × Fin d} :
    I1 r j (.inr p) (.inr q) z ↔ z.1 = 2 * j.1.1.1 - j.1.2 ∧
      ((z.2.val < r ∧ ((p = j.1.1.1 ∧ q = z.1) ∨ (p = z.1 ∧ q = j.1.1.1))) ∨
        (¬ z.2.val < r ∧ ((p = j.1.2 ∧ q = z.1) ∨ (p = z.1 ∧ q = j.1.2)))) := by
  simp only [I1, Sum.inr.injEq, reduceCtorEq, false_and, and_false, false_or]
  constructor
  · rintro ⟨h, h'⟩; rw [← h] at h'; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; rw [← h]; exact ⟨rfl, h'⟩

omit [NeZero d] in
theorem I2_rr {h2 : ZMod d} {j : J2 d} {p q : ZMod d} {z : ZMod d × Fin d} :
    I2 (t := t) r h2 j (.inr p) (.inr q) z ↔ z.1 = h2 * (j.1.1 + j.1.2) ∧
    ((z.2.val < alpha r t j.1.1 j.1.2 (h2 * (j.1.1 + j.1.2)) ∧ p = q ∧
        (p = j.1.1 ∨ p = j.1.2)) ∨
      (¬ z.2.val < alpha r t j.1.1 j.1.2 (h2 * (j.1.1 + j.1.2)) ∧
        ((p = j.1.1 ∧ q = j.1.2) ∨ (p = j.1.2 ∧ q = j.1.1)))) := by
  simp only [I2, Sum.inr.injEq]

/-- All blocks. -/
def II (r : ℕ) (h2 : ZMod d) : J1 d t ⊕ J2 d → Lev d t → Lev d t → ZMod d × Fin d → Prop
  | .inl j => I1 r j
  | .inr j => I2 r h2 j

/-- The used classes. -/
def UU (r : ℕ) (h2 : ZMod d) : Lev d t → Lev d t → Finset (ZMod d × Fin d)
  | .inl _, .inl _ => ∅
  | .inl x, .inr s => UL r x.1 s
  | .inr s, .inl x => UL r x.1 s
  | .inr p, .inr q => if p = q then UP r t p else UM r t p q (h2 * (p + q))

omit [NeZero d] in
theorem half_inj {h2 : ZMod d} (hh : 2 * h2 = 1) {x y : ZMod d} (h : 2 * x = 2 * y) : x = y := by
  linear_combination h2 * h - (x - y) * hh

omit [NeZero d] in
/-- No class is used twice. -/
theorem II_unique {h2 : ZMod d} (hh : 2 * h2 = 1) (p q : Lev d t) (z : ZMod d × Fin d)
    (j j' : J1 d t ⊕ J2 d) (h : II r h2 j p q z) (h' : II r h2 j' p q z) : j = j' := by
  have key1 : ∀ (x : {x : ZMod d // x.val < t}) (s : ZMod d) (j j' : J1 d t ⊕ J2 d),
      II r h2 j (.inl x) (.inr s) z → II r h2 j' (.inl x) (.inr s) z → j = j' := by
    rintro x s (j | j) (j' | j') h h'
    · obtain ⟨rfl, a, -⟩ := I1_lr.1 h
      obtain ⟨b, a', -⟩ := I1_lr.1 h'
      congr 1
      apply Subtype.ext
      refine Prod.ext b ?_
      rw [a, b] at a'
      linear_combination -a'
    · exact absurd h' I2_l
    · exact absurd h I2_l
    · exact absurd h I2_l
  have key2 : ∀ (p q : ZMod d) (j : J1 d t), I1 r j (.inr p) (.inr q) z → p ≠ q ∧ (p = z.1 ∨ q = z.1) := by
    intro p q j h
    obtain ⟨a, b⟩ := I1_rr.1 h
    have hj := j.2
    have n1 : j.1.1.1 ≠ z.1 := fun h => hj (by rw [a] at h; linear_combination h)
    have n2 : j.1.2 ≠ z.1 := fun h => hj (half_inj hh (by rw [a] at h; linear_combination h))
    rcases b with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨n1, Or.inr rfl⟩
    · exact ⟨n1.symm, Or.inl rfl⟩
    · exact ⟨n2, Or.inr rfl⟩
    · exact ⟨n2.symm, Or.inl rfl⟩
  have key3 : ∀ (p q : ZMod d) (j : J2 d), p ≠ q → I2 (t := t) r h2 j (.inr p) (.inr q) z →
      p ≠ z.1 ∧ q ≠ z.1 := by
    intro p q j hpq h
    obtain ⟨a, b⟩ := I2_rr.1 h
    have a' : z.1 = h2 * (p + q) := by
      rcases b with ⟨-, b, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact absurd b hpq
      · exact a
      · rw [a, add_comm]
    constructor
    · intro e; apply hpq; rw [a'] at e; linear_combination 2 * e + (p + q) * hh
    · intro e; apply hpq; rw [a'] at e; linear_combination -2 * e - (p + q) * hh
  rcases p with x | p <;> rcases q with x' | q
  · rcases j with j | j
    · exact absurd h I1_ll
    · exact absurd h I2_l
  · exact key1 _ _ _ _ h h'
  · refine key1 x' p j j' ?_ ?_
    · rcases j with j | j
      · exact I1_symm h
      · exact I2_symm h
    · rcases j' with j | j
      · exact I1_symm h'
      · exact I2_symm h'
  · rcases j with j | j <;> rcases j' with j' | j'
    · congr 1
      have hne := key2 _ _ _ h
      obtain ⟨a, b⟩ := I1_rr.1 h
      obtain ⟨a', b'⟩ := I1_rr.1 h'
      have e1 : j.1.1.1 = j'.1.1.1 ∨ j.1.2 = j'.1.2 := by
        rcases b with ⟨n, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩ | ⟨n, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩ <;>
        rcases b' with ⟨n', ⟨c1, c2⟩ | ⟨c1, c2⟩⟩ | ⟨n', ⟨c1, c2⟩ | ⟨c1, c2⟩⟩ <;>
        first
          | exact absurd n n'
          | exact absurd n' n
          | exact absurd (b1.trans c2.symm) hne.1
          | exact absurd (c1.trans b2.symm) hne.1
          | exact Or.inl (b1.symm.trans c1)
          | exact Or.inl (b2.symm.trans c2)
          | exact Or.inr (b1.symm.trans c1)
          | exact Or.inr (b2.symm.trans c2)
      rw [a] at a'
      have e2 : j.1.1.1 = j'.1.1.1 := by
        rcases e1 with e1 | e1
        · exact e1
        · exact half_inj hh (by rw [e1] at a'; linear_combination a')
      apply Subtype.ext
      refine Prod.ext (Subtype.ext e2) ?_
      rw [e2] at a'
      linear_combination -a'
    · have h1 := key2 _ _ _ h
      have h3 := key3 _ _ _ h1.1 h'
      tauto
    · have h1 := key2 _ _ _ h'
      have h3 := key3 _ _ _ h1.1 h
      tauto
    · congr 1
      obtain ⟨a, b⟩ := I2_rr.1 h
      obtain ⟨a', b'⟩ := I2_rr.1 h'
      have e : j.1.1 + j.1.2 = j'.1.1 + j'.1.2 := by
        rw [a] at a'
        linear_combination 2 * a' - (j.1.1 + j.1.2 - j'.1.1 - j'.1.2) * hh
      apply ordered_unique
      have hj := j.2
      have hj' := j'.2
      have nj : j.1.1 ≠ j.1.2 := fun h => by rw [h] at hj; omega
      have nj' : j'.1.1 ≠ j'.1.2 := fun h => by rw [h] at hj'; omega
      by_cases hpq : p = q
      · have b2 : p = j.1.1 ∨ p = j.1.2 := by
          rcases b with ⟨-, -, b⟩ | ⟨-, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩
          · exact b
          · exact Or.inl b1
          · exact Or.inr b1
        have b2' : p = j'.1.1 ∨ p = j'.1.2 := by
          rcases b' with ⟨-, -, b⟩ | ⟨-, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩
          · exact b
          · exact Or.inl b1
          · exact Or.inr b1
        rcases b2 with b2 | b2 <;> rcases b2' with c2 | c2
        · left; rw [← b2, ← c2] at e ⊢; exact ⟨rfl, add_left_cancel e⟩
        · right; rw [← b2, ← c2] at e ⊢; exact ⟨rfl, by linear_combination e⟩
        · right; rw [← b2, ← c2] at e ⊢; exact ⟨by linear_combination e, rfl⟩
        · left; rw [← b2, ← c2] at e ⊢; exact ⟨add_right_cancel e, rfl⟩
      · rcases b with ⟨-, b, -⟩ | ⟨-, b⟩
        · exact absurd b hpq
        rcases b' with ⟨-, b', -⟩ | ⟨-, b'⟩
        · exact absurd b' hpq
        rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- The used classes, listed. -/
theorem mem_UU {h2 : ZMod d} (hh : 2 * h2 = 1) (p q : Lev d t) (z : ZMod d × Fin d) :
    z ∈ UU r h2 p q ↔ ∃ j, II r h2 j p q z := by
  have key : ∀ (x : {x : ZMod d // x.val < t}) (s : ZMod d),
      z ∈ UL r x.1 s ↔ ∃ j, II r h2 j (.inl x) (.inr s) z := by
    intro x s
    constructor
    · intro h
      unfold UL at h
      split_ifs at h with hs
      · simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and] at h
        have hne : 2 * x.1 - z.1 ≠ x.1 := fun e => h.1 (by linear_combination -e)
        exact ⟨.inl ⟨(x, 2 * x.1 - z.1), hne⟩, I1_lr.2 ⟨rfl, by ring, Or.inr ⟨h.2, hs⟩⟩⟩
      · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, Finset.mem_filter,
          true_and] at h
        exact ⟨.inl ⟨(x, s), hs⟩, I1_lr.2 ⟨rfl, h.1, Or.inl ⟨h.2, rfl⟩⟩⟩
    · rintro ⟨j | j, h⟩
      · obtain ⟨rfl, a, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩ := I1_lr.1 h
        · rw [UL, ite_eq_right j.2]
          simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, Finset.mem_filter,
            true_and]
          exact ⟨a, b⟩
        · rw [UL, ite_eq_left rfl]
          simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_filter, true_and]
          exact ⟨fun e => j.2 (by rw [a] at e; linear_combination -e), b⟩
      · exact absurd h I2_l
  rcases p with x | p <;> rcases q with x' | q
  · simp only [UU, Finset.notMem_empty, false_iff, not_exists]
    rintro (j | j) h
    · exact I1_ll h
    · exact I2_l h
  · exact key x q
  · refine (key x' p).trans (exists_congr fun j => ?_)
    rcases j with j | j
    · exact ⟨I1_symm, I1_symm⟩
    · exact ⟨I2_symm, I2_symm⟩
  · by_cases hpq : p = q
    · subst hpq
      simp only [UU, ite_true, UP, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, b⟩
        have hne : p ≠ 2 * z.1 - p := fun e => a (half_inj hh (by linear_combination -e))
        obtain ⟨j, hj⟩ := exists_ordered hne
        have e : z.1 = h2 * (j.1.1 + j.1.2) := by
          rcases hj with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] <;> linear_combination -z.1 * hh
        refine ⟨.inr j, I2_rr.2 ⟨e, Or.inl ⟨?_, rfl, by tauto⟩⟩⟩
        rw [← e]
        rcases hj with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v]
        · exact b
        · rw [alpha_comm]; exact b
      · rintro ⟨j | j, h⟩
        · exfalso
          obtain ⟨a, b⟩ := I1_rr.1 h
          have hj := j.2
          have n1 : j.1.1.1 ≠ z.1 := fun h => hj (by rw [a] at h; linear_combination h)
          have n2 : j.1.2 ≠ z.1 := fun h => hj (half_inj hh (by rw [a] at h; linear_combination h))
          rcases b with ⟨-, ⟨b, c⟩ | ⟨b, c⟩⟩ | ⟨-, ⟨b, c⟩ | ⟨b, c⟩⟩
          · exact n1 (b.symm.trans c)
          · exact n1 (c.symm.trans b)
          · exact n2 (b.symm.trans c)
          · exact n2 (c.symm.trans b)
        · obtain ⟨a, b⟩ := I2_rr.1 h
          have hj := j.2
          have nj : j.1.1 ≠ j.1.2 := fun h => by rw [h] at hj; omega
          rcases b with ⟨b, -, c⟩ | ⟨b, ⟨c, c'⟩ | ⟨c, c'⟩⟩
          · rw [← a] at b
            rcases c with c | c
            · have e : 2 * z.1 - p = j.1.2 := by
                rw [a, c]; linear_combination (j.1.1 + j.1.2) * hh
              refine ⟨fun h => nj ?_, ?_⟩
              · rw [h] at e; rw [← c, ← e]; ring
              · rw [e, c]; exact b
            · have e : 2 * z.1 - p = j.1.1 := by
                rw [a, c]; linear_combination (j.1.1 + j.1.2) * hh
              refine ⟨fun h => nj ?_, ?_⟩
              · rw [h] at e; rw [← c, ← e]; ring
              · rw [e, c, alpha_comm]; exact b
          · exact absurd (c.symm.trans c') nj
          · exact absurd (c'.symm.trans c) nj
    · simp only [UU, hpq, ite_false, UM, Finset.mem_union]
      constructor
      · rintro (((h | h) | h) | h)
        · split_ifs at h with hp
          · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
              Finset.mem_filter, true_and] at h
            refine ⟨.inl ⟨(⟨p, hp⟩, 2 * p - q), fun e => hpq ?_⟩, I1_rr.2 ⟨?_, Or.inl ⟨h.2, Or.inl
              ⟨rfl, h.1.symm⟩⟩⟩⟩
            · simp only at e; linear_combination e
            · rw [h.1]; ring
          · simp at h
        · split_ifs at h with hq
          · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
              Finset.mem_filter, true_and] at h
            refine ⟨.inl ⟨(⟨q, hq⟩, 2 * q - p), fun e => hpq ?_⟩, I1_rr.2 ⟨?_, Or.inl ⟨h.2, Or.inr
              ⟨h.1.symm, rfl⟩⟩⟩⟩
            · simp only at e; linear_combination -e
            · rw [h.1]; ring
          · simp at h
        · split_ifs at h with hm
          · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_univ, Finset.mem_filter, true_and] at h
            rcases h with ⟨h | h, h'⟩
            · refine ⟨.inl ⟨(⟨h2 * (p + q), hm⟩, q), fun e => hpq ?_⟩, I1_rr.2 ⟨?_, Or.inr ⟨h',
                Or.inr ⟨h.symm, rfl⟩⟩⟩⟩
              · simp only at e; linear_combination -2 * e - (p + q) * hh
              · rw [h]; linear_combination -(p + q) * hh
            · refine ⟨.inl ⟨(⟨h2 * (p + q), hm⟩, p), fun e => hpq ?_⟩, I1_rr.2 ⟨?_, Or.inr ⟨h',
                Or.inl ⟨rfl, h.symm⟩⟩⟩⟩
              · simp only at e; linear_combination 2 * e + (p + q) * hh
              · rw [h]; linear_combination -(p + q) * hh
          · simp at h
        · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
            Finset.mem_filter, true_and] at h
          obtain ⟨j, hj⟩ := exists_ordered hpq
          have e : h2 * (p + q) = h2 * (j.1.1 + j.1.2) := by
            rcases hj with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] ; ring
          refine ⟨.inr j, I2_rr.2 ⟨h.1.trans e, Or.inr ⟨?_, by tauto⟩⟩⟩
          rw [← e]
          rcases hj with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v]
          · exact h.2
          · rw [alpha_comm]; exact h.2
      · rintro ⟨j | j, h⟩
        · left
          obtain ⟨a, b⟩ := I1_rr.1 h
          have hx := j.1.1.2
          rcases b with ⟨n, ⟨b, c⟩ | ⟨b, c⟩⟩ | ⟨n, ⟨b, c⟩ | ⟨b, c⟩⟩
          · left; left
            rw [ite_eq_left (by rw [b]; exact hx)]
            simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
              Finset.mem_filter, true_and]
            exact ⟨c.symm, n⟩
          · left; right
            rw [ite_eq_left (by rw [c]; exact hx)]
            simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
              Finset.mem_filter, true_and]
            exact ⟨b.symm, n⟩
          · right
            have e : h2 * (p + q) = j.1.1.1 := by
              rw [b, c, a]; linear_combination j.1.1.1 * hh
            rw [ite_eq_left (by rw [e]; exact hx)]
            simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_univ, Finset.mem_filter, true_and]
            exact ⟨Or.inr c.symm, n⟩
          · right
            have e : h2 * (p + q) = j.1.1.1 := by
              rw [b, c, a]; linear_combination j.1.1.1 * hh
            rw [ite_eq_left (by rw [e]; exact hx)]
            simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_univ, Finset.mem_filter, true_and]
            exact ⟨Or.inl b.symm, n⟩
        · right
          obtain ⟨a, b⟩ := I2_rr.1 h
          simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
            Finset.mem_filter, true_and]
          rcases b with ⟨-, b, -⟩ | ⟨n, ⟨b, c⟩ | ⟨b, c⟩⟩
          · exact absurd b hpq
          · rw [b, c]; exact ⟨a, n⟩
          · rw [b, c, add_comm j.1.2, alpha_comm]; exact ⟨a, n⟩

/-- **The step with a hole.** -/
theorem dec_hole (h : Par d r t) (h5 : 5 ≤ d) :
    Dec d (gr (d := d) (full fun p q : Lev d t => p.isRight ∨ q.isRight)) := by
  obtain ⟨k, hk, hk1, -, hdk⟩ := h.colours
  obtain ⟨D, hD, hD0, hDi⟩ := exists_bases hk hk1 (ZMod d) (by rw [ZMod.card]; exact hdk h5)
  obtain ⟨h2, hh⟩ : ∃ h2 : ZMod d, 2 * h2 = 1 := by
    refine ⟨((d + 1) / 2 : ℕ), ?_⟩
    have h1 : 2 * ((d + 1) / 2) = d + 1 := by have := h.odd; omega
    have := congrArg (Nat.cast (R := ZMod d)) h1
    push_cast at this ⊢
    rw [this]; simp
  refine complete (fun p q hpq => hpq.symm) hD hD0 (II r h2) ?_ ?_ ?_ (II_unique hh) (UU r h2)
    (mem_UU hh) ?_ ?_
  · rintro (j | j)
    · have hj := j.2
      have n1 : (j.1.1.1 : ZMod d) ≠ 2 * j.1.1.1 - j.1.2 := fun h =>
        hj (by linear_combination h)
      have n2 : j.1.2 ≠ 2 * j.1.1.1 - j.1.2 := fun h =>
        hj (half_inj hh (by linear_combination h))
      refine dec_four (p₀ := Sum.inl j.1.1) (q₀ := Sum.inr j.1.2) (p₁ := Sum.inr j.1.1.1)
        (q₁ := Sum.inr (2 * j.1.1.1 - j.1.2)) (by simp) (by simp) (by simp) (by simpa using hj)
        (by simpa using n2) (by simpa using n1) (hDi (2 * j.1.1.1 - j.1.2)) (fun a => a.val < r) ?_
      intro p q u
      constructor
      · rintro ⟨⟨y, a⟩, rfl, h1, h3⟩
        simp only at h1 h3
        subst h1
        exact ⟨a, rfl, h3⟩
      · rintro ⟨a, rfl, h3⟩
        exact ⟨(_, a), rfl, rfl, h3⟩
    · have hj := j.2
      have nj : j.1.1 ≠ j.1.2 := fun h => by rw [h] at hj; omega
      refine dec_two (p₀ := Sum.inr j.1.1) (q₀ := Sum.inr j.1.2) (by simpa using nj)
        (hDi (h2 * (j.1.1 + j.1.2)))
        (fun a => a.val < alpha r t j.1.1 j.1.2 (h2 * (j.1.1 + j.1.2))) ?_
      intro p q u
      constructor
      · rintro ⟨⟨y, a⟩, rfl, h1, h3⟩
        simp only at h1 h3
        subst h1
        exact ⟨a, rfl, h3⟩
      · rintro ⟨a, rfl, h3⟩
        exact ⟨(_, a), rfl, rfl, h3⟩
  · rintro (j | j) p q z h
    · exact I1_symm h
    · exact I2_symm h
  · rintro (j | j) (x | p) (x' | q) z h
    · exact absurd h I1_ll
    · simp
    · simp
    · simp
    · exact absurd h I2_l
    · simp
    · simp
    · simp
  · rintro (x | p) hp
    · simp at hp
    · simp only [UU, ite_true]
      exact large_UP h h5 h2 hh p
  · have key : ∀ x s : ZMod d,
        ∃ k, Large d k ∧ 1 ≤ (UL r x s).card ∧ (UL r x s).card + k * d = 2 ^ d := by
      intro x s
      by_cases hs : s = x
      · subst hs; exact large_UL_eq h h5 s
      · exact large_UL_ne h h5 hs
    rintro (x | p) (x' | q) hpq hp
    · simp at hp
    · exact key _ _
    · exact key _ _
    · have hpq : p ≠ q := fun h => hpq (by rw [h])
      simp only [UU, hpq, ite_false]
      refine large_UM h h5 h2 hh hpq ?_ ?_
      · intro e; apply hpq; linear_combination -2 * e + (p + q) * hh
      · intro e; apply hpq; linear_combination 2 * e - (p + q) * hh

end

end Kotzig
