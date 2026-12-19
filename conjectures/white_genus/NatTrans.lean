import conjectures.white_genus.Trans
import conjectures.white_genus.TransSplit

/-!
# Translated systems given by formulas on natural numbers

A translated system on `ZMod M` (`TransData M n`, see `Trans.lean`) is in practice given by
piecewise formulas on the natural numbers `0, …, M - 1`. This file fixes that format once
(`NatTrans M n`) and turns it into a `TransData M n` (`NatTrans.toTransData`), so that a new
family only has to check statements about natural numbers.

The fields, for positions `x < M`:

* `Pn`, `Posn`: the list and its inverse;
* `Stepn x`: the step size `P (x + 1) - P x` as a number in `0, …, M - 1` (`step` for
  `x + 1 < M`, `step_wrap` for the closing step);
* `Bare`: the positions without a mark; `Mun` an involution that fixes the marked positions
  and pairs every bare position with a bare position of the opposite step size
  (`Stepn (Mun x) + Stepn x = M`; a bare position may be paired with itself, when its step is
  `M / 2`);
* `Cn`, `Mposn`: the number of the mark at a marked position, and back;
* `unit`: the step at a marked position is coprime to `M`;
* `Taun`, `Tinv`: the cycle certificate, `Mun (Taun x) + 1 = Taun (x + 1)` (`cyc`), closing up
  with `Mun (Taun (M - 1)) + 1 = M` and `Taun 0 = 0`.

`NatTrans0 M n` is the same without the field `unit`; it gives a `TransData0 M n`
(`TransSplit.lean`), used for the systems with one split mark of section 8. `NatTrans M n`
extends it by `unit` and gives a `TransData M n`.
-/

namespace WhiteGenus

/-- Natural-number data for a translated system on `ZMod M` with `n` marks, without the
condition on the steps of the marks. -/
structure NatTrans0 (M n : ℕ) where
  Pn : ℕ → ℕ
  Posn : ℕ → ℕ
  Stepn : ℕ → ℕ
  Mun : ℕ → ℕ
  Taun : ℕ → ℕ
  Tinv : ℕ → ℕ
  Bare : ℕ → Prop
  dec : DecidablePred Bare
  Cn : ℕ → ℕ
  Mposn : ℕ → ℕ
  Pn_lt : ∀ x, x < M → Pn x < M
  Posn_lt : ∀ x, x < M → Posn x < M
  Posn_Pn : ∀ x, x < M → Posn (Pn x) = x
  Pn_Posn : ∀ x, x < M → Pn (Posn x) = x
  step : ∀ x, x + 1 < M → Pn (x + 1) = Pn x + Stepn x ∨ Pn (x + 1) + M = Pn x + Stepn x
  step_wrap : Pn 0 = Pn (M - 1) + Stepn (M - 1) ∨ Pn 0 + M = Pn (M - 1) + Stepn (M - 1)
  Mun_lt : ∀ x, x < M → Mun x < M
  Mun_inv : ∀ x, x < M → Mun (Mun x) = x
  Mun_mark : ∀ x, x < M → ¬ Bare x → Mun x = x
  Mun_bare : ∀ x, x < M → Bare x → Bare (Mun x) ∧ Stepn (Mun x) + Stepn x = M
  Cn_lt : ∀ x, x < M → ¬ Bare x → Cn x < n
  Mposn_Cn : ∀ x, x < M → ¬ Bare x → Mposn (Cn x) = x
  Mposn_lt : ∀ c, c < n → Mposn c < M
  Mposn_mark : ∀ c, c < n → ¬ Bare (Mposn c)
  Cn_Mposn : ∀ c, c < n → Cn (Mposn c) = c
  Taun_lt : ∀ x, x < M → Taun x < M
  Tinv_lt : ∀ x, x < M → Tinv x < M
  Taun_Tinv : ∀ x, x < M → Taun (Tinv x) = x
  cyc : ∀ x, x + 1 < M → Mun (Taun x) + 1 = Taun (x + 1)
  cyc_wrap : Mun (Taun (M - 1)) + 1 = M
  Taun_zero : Taun 0 = 0

/-- Natural-number data for a translated system on `ZMod M` with `n` marks. -/
structure NatTrans (M n : ℕ) extends NatTrans0 M n where
  unit : ∀ x, x < M → ¬ Bare x → Nat.Coprime (Stepn x) M

namespace NatTrans

variable {M n : ℕ}

/-- A function on natural numbers, read on `ZMod M`. -/
def lift (f : ℕ → ℕ) (i : ZMod M) : ZMod M := ((f i.val : ℕ) : ZMod M)

theorem val_cast {y : ℕ} (hy : y < M) : ((y : ℕ) : ZMod M).val = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

variable [NeZero M]

theorem lift_val {f : ℕ → ℕ} (hf : ∀ x, x < M → f x < M) (i : ZMod M) :
    (lift f i).val = f i.val :=
  val_cast (hf _ (ZMod.val_lt i))

theorem lift_lift {f g : ℕ → ℕ} (hf : ∀ x, x < M → f x < M) (hg : ∀ x, x < M → g (f x) = x)
    (i : ZMod M) : lift g (lift f i) = i := by
  unfold lift
  rw [val_cast (hf _ (ZMod.val_lt i)), hg _ (ZMod.val_lt i), ZMod.natCast_zmod_val]

theorem succ_cast (i : ZMod M) : i + 1 = ((i.val + 1 : ℕ) : ZMod M) := by
  push_cast; rw [ZMod.natCast_zmod_val]

theorem succ_val (i : ZMod M) (h : i.val + 1 < M) : (i + 1).val = i.val + 1 := by
  rw [succ_cast i, val_cast h]

theorem succ_wrap (i : ZMod M) (h : i.val + 1 = M) : i + 1 = 0 := by
  rw [succ_cast i, h, ZMod.natCast_self]

end NatTrans

namespace NatTrans0

open NatTrans (lift val_cast lift_val lift_lift succ_cast succ_val succ_wrap)

variable {M n : ℕ} [NeZero M] (D : NatTrans0 M n)

omit [NeZero M] in
private theorem step_cast {a b s : ℕ} (h : a = b + s ∨ a + M = b + s) :
    ((a : ℕ) : ZMod M) - ((b : ℕ) : ZMod M) = ((s : ℕ) : ZMod M) := by
  rcases h with h | h
  · rw [h]; push_cast; ring
  · have h2 : ((a : ℕ) : ZMod M) + ((M : ℕ) : ZMod M) = ((b : ℕ) : ZMod M) + ((s : ℕ) : ZMod M) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod M) h
    rw [ZMod.natCast_self, add_zero] at h2
    rw [h2]; ring

/-- The step of the lifted list at a position. -/
theorem step_eq (i : ZMod M) :
    lift D.Pn (i + 1) - lift D.Pn i = ((D.Stepn i.val : ℕ) : ZMod M) := by
  have hx := ZMod.val_lt i
  rcases Nat.lt_or_ge (i.val + 1) M with h1 | h1
  · unfold lift
    rw [succ_val i h1]
    exact step_cast (D.step _ h1)
  · have h2 : i.val + 1 = M := by omega
    have h3 : i.val = M - 1 := by omega
    unfold lift
    rw [succ_wrap i h2, ZMod.val_zero, h3]
    exact step_cast D.step_wrap

/-- The marks. -/
def mark (i : ZMod M) : Option (Fin n) :=
  haveI := D.dec
  if hb : D.Bare i.val then none else some ⟨D.Cn i.val, D.Cn_lt _ (ZMod.val_lt i) hb⟩

theorem mark_none {i : ZMod M} : D.mark i = none ↔ D.Bare i.val := by
  unfold mark; split_ifs <;> simp [*]

theorem mark_some {i : ZMod M} {c : Fin n} :
    D.mark i = some c ↔ ¬ D.Bare i.val ∧ c.val = D.Cn i.val := by
  unfold mark; split_ifs with hb
  · simp [hb]
  · simp only [hb, not_false_eq_true, true_and, Option.some.injEq]
    constructor
    · intro e; rw [← e]
    · intro e; exact Fin.ext e.symm

/-- The position of a mark. -/
def mpos (c : Fin n) : ZMod M := ((D.Mposn c.val : ℕ) : ZMod M)

omit [NeZero M] in
theorem mpos_val (c : Fin n) : (D.mpos c).val = D.Mposn c.val :=
  val_cast (D.Mposn_lt _ c.isLt)

/-- The translated system of natural-number data (no condition on the steps of the marks). -/
def toTransData0 : TransData0 M n where
  P := lift D.Pn
  pos := lift D.Posn
  mark := D.mark
  mpos := D.mpos
  μ := lift D.Mun
  cy := lift D.Taun
  cyinv := lift D.Tinv
  P_pos b := lift_lift D.Posn_lt D.Pn_Posn b
  pos_P i := lift_lift D.Pn_lt D.Posn_Pn i
  mark_mpos c := by
    rw [D.mark_some, D.mpos_val]
    exact ⟨D.Mposn_mark _ c.isLt, (D.Cn_Mposn _ c.isLt).symm⟩
  mpos_mark i c hc := by
    rw [D.mark_some] at hc
    apply ZMod.val_injective
    rw [D.mpos_val, hc.2, D.Mposn_Cn _ (ZMod.val_lt i) hc.1]
  μ_μ i := lift_lift D.Mun_lt D.Mun_inv i
  μ_mark i c hc := by
    rw [D.mark_some] at hc
    apply ZMod.val_injective
    rw [lift_val D.Mun_lt, D.Mun_mark _ (ZMod.val_lt i) hc.1]
  μ_bare i hi := by
    rw [D.mark_none] at hi
    obtain ⟨h1, h2⟩ := D.Mun_bare _ (ZMod.val_lt i) hi
    refine ⟨?_, ?_⟩
    · rw [D.mark_none, lift_val D.Mun_lt]; exact h1
    · rw [D.step_eq, D.step_eq, lift_val D.Mun_lt]
      have h3 := congrArg (Nat.cast : ℕ → ZMod M) h2
      rw [ZMod.natCast_self] at h3
      exact_mod_cast h3
  cy_cyinv i := lift_lift D.Tinv_lt D.Taun_Tinv i
  cy_succ j := by
    have hx := ZMod.val_lt j
    have e1 : lift D.Mun (lift D.Taun j) + 1 = ((D.Mun (D.Taun j.val) + 1 : ℕ) : ZMod M) := by
      unfold lift
      rw [val_cast (D.Taun_lt _ hx)]
      push_cast; rfl
    rw [e1]
    rcases Nat.lt_or_ge (j.val + 1) M with h1 | h1
    · unfold lift
      rw [succ_val j h1, D.cyc _ h1]
    · have h2 : j.val + 1 = M := by omega
      have h3 : j.val = M - 1 := by omega
      unfold lift
      rw [succ_wrap j h2, ZMod.val_zero, D.Taun_zero, h3, D.cyc_wrap, ZMod.natCast_self,
        Nat.cast_zero]

end NatTrans0

namespace NatTrans

variable {M n : ℕ} [NeZero M]

/-- The translated system of natural-number data. -/
def toTransData (D : NatTrans M n) : TransData M n where
  P := D.toTransData0.P
  pos := D.toTransData0.pos
  mark := D.toTransData0.mark
  mpos := D.toTransData0.mpos
  μ := D.toTransData0.μ
  cy := D.toTransData0.cy
  cyinv := D.toTransData0.cyinv
  P_pos := D.toTransData0.P_pos
  pos_P := D.toTransData0.pos_P
  mark_mpos := D.toTransData0.mark_mpos
  mpos_mark := D.toTransData0.mpos_mark
  μ_μ := D.toTransData0.μ_μ
  μ_mark := D.toTransData0.μ_mark
  μ_bare := D.toTransData0.μ_bare
  cy_cyinv := D.toTransData0.cy_cyinv
  cy_succ := D.toTransData0.cy_succ
  unit c := by
    show IsUnit (lift D.Pn (D.toNatTrans0.mpos c + 1) - lift D.Pn (D.toNatTrans0.mpos c))
    rw [D.toNatTrans0.step_eq, D.toNatTrans0.mpos_val]
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      (D.unit _ (D.Mposn_lt _ c.isLt) (D.Mposn_mark _ c.isLt))

/-- Natural-number data give a rotation system of `K_{M,M,n}` with `M (M + n) / 2 + M n`
faces. -/
theorem tight (D : NatTrans M n) (hn : 1 ≤ n) :
    ∃ R : Rot M M n, 2 * R.faces = M * (M + n) + 2 * (M * n) :=
  TransData.tight hn D.toTransData

end NatTrans

/-! Coprimality of some step sizes with `2 h`, for `h` odd. -/

theorem coprime_odd_two (g : ℕ) (hg : g % 2 = 1) : Nat.Coprime g 2 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega

theorem coprime_pred_double (h : ℕ) (hh : 1 ≤ h) : Nat.Coprime (2 * h - 1) (2 * h) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * h = k + 1 := ⟨2 * h - 1, by omega⟩
  rw [hk]; simp

theorem coprime_half_sub_two (h : ℕ) (ho : h % 2 = 1) (hh : 3 ≤ h) :
    Nat.Coprime (h - 2) (2 * h) := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 2 := ⟨h - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 : Nat.Coprime g 2 := coprime_odd_two g (by omega)
  refine Nat.Coprime.mul_right h2 ?_
  rw [Nat.coprime_self_add_right]; exact h2

theorem coprime_half_add_two (h : ℕ) (ho : h % 2 = 1) : Nat.Coprime (h + 2) (2 * h) := by
  refine Nat.Coprime.mul_right (coprime_odd_two _ (by omega)) ?_
  rw [Nat.coprime_self_add_left]; exact (coprime_odd_two h ho).symm

end WhiteGenus
