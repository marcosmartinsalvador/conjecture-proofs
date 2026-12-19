import conjectures.white_genus.BaseList
import conjectures.white_genus.Trans

/-!
# From a base list to a rotation system of `K_{M,M-1,1}`

`L : BaseList M`, `M ≥ 2`. Plan:

1. `T : TransData M 0` with `P`, `pos`, `μ` of `L`, `mark = fun _ => none`, `mpos = Fin.elim0`
   (so `mark_mpos`, `mpos_mark`, `μ_mark`, `unit` are empty or trivial and `μ_bare` is
   `L.μ_step`). For the certificate: `f = fun x => L.μ x + 1` is injective (`μ` is an
   involution), every position reaches `0` (`L.reach`), so `f` is one cycle of length `M` on
   the `M` positions: the minimal period of `0` is `M` (as in `okf_pred` of `OddK.lean`: the
   orbit of `0` is everything). Take `cy j = f^[j.val] 0`; `cy_succ`: `f (cy j) = cy (j + 1)`
   (for `j.val = M - 1` this is `f^[M] 0 = 0 = cy 0`); `cyinv` by choice (`cy` is onto: from
   `i` one reaches `0`, hence, `i` being periodic, from `0` one reaches `i`, in a number of
   steps that can be reduced mod `M`).
2. `T.good : T.sys.Good`. In row `r` the residue `b` is followed by
   `T.P (T.pos (b - r) + 1) + r` (all positions are bare). For `b ≠ 0` take `i` with
   `P i - P (i + 1) = b` (`L.step`) and `r = - P (i + 1)`: then `b - r = P i`, and the next
   symbol is `P (i + 1) + r = 0`.
3. `diagonals` with `l = M`, `m = M - 1`, `n = 1`, `ρ = ZMod M`, `σ = ZMod M ⊕ Fin 0`, and an
   equivalence `e : ZMod M ⊕ Fin 0 ≃ Fin (M - 1) ⊕ Fin 1` with `e (inl 0) = inr 0` (as in
   `N1.lean`: any equivalence composed with a swap); `D b c` is the row of step 2 for the
   residue `e.symm (inl b)`, which is not `0`.
-/

open Function

namespace WhiteGenus

private theorem c2b_cycle {M : ℕ} [NeZero M] (L : BaseList M) :
    IsPeriodicPt (fun x => L.μ x + 1) M 0 ∧
      ∀ u, ∃ s : ℕ, (fun x => L.μ x + 1)^[s] 0 = u := by
  set f : ZMod M → ZMod M := fun x => L.μ x + 1 with hf
  have hinj : Injective f := by
    intro x y h
    have h' : L.μ x = L.μ y := by simpa [f] using h
    rw [← L.μ_μ x, h', L.μ_μ]
  have hbij : Bijective f := Finite.injective_iff_bijective.mp hinj
  let σ : Equiv.Perm (ZMod M) := Equiv.ofBijective f hbij
  have hN : ∀ x, f^[orderOf σ] x = x := by
    intro x
    have h1 : (σ ^ orderOf σ) x = x := by rw [pow_orderOf_eq_one]; rfl
    rw [← Equiv.Perm.iterate_eq_pow] at h1
    exact h1
  have hNpos : 0 < orderOf σ := orderOf_pos σ
  have hreach : ∀ u, ∃ s : ℕ, f^[s] 0 = u := by
    intro u
    obtain ⟨k, hk⟩ := L.reach u
    refine ⟨orderOf σ * k - k, ?_⟩
    rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hNpos),
      iterate_mul]
    exact iterate_fixed (hN u) k
  have hper0 : IsPeriodicPt f (orderOf σ) 0 := hN 0
  have hpos := hper0.minimalPeriod_pos hNpos
  have hp : minimalPeriod f 0 = M := by
    set p := minimalPeriod f 0 with hp
    let φ : Fin p → ZMod M := fun i => f^[i.val] 0
    have hφi : Injective φ := by
      intro a b hab
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := f) (x := 0) a.isLt b.isLt hab)
    have hφs : Surjective φ := by
      intro u
      obtain ⟨i, hi⟩ := hreach u
      refine ⟨⟨i % p, Nat.mod_lt _ hpos⟩, ?_⟩
      simp only [φ, hp]
      rw [iterate_mod_minimalPeriod_eq]; exact hi
    have := Fintype.card_of_bijective ⟨hφi, hφs⟩
    simpa using this
  refine ⟨?_, hreach⟩
  have h := isPeriodicPt_minimalPeriod f 0
  rw [hp] at h
  exact h

private noncomputable def c2b_T {M : ℕ} [NeZero M] (L : BaseList M) : TransData M 0 where
  P := L.P
  pos := L.pos
  mark := fun _ => none
  mpos := Fin.elim0
  μ := L.μ
  cy := fun j => (fun x => L.μ x + 1)^[j.val] 0
  cyinv := fun i => ((Classical.choose ((c2b_cycle L).2 i) : ℕ) : ZMod M)
  P_pos := L.P_pos
  pos_P := L.pos_P
  mark_mpos := fun c => c.elim0
  mpos_mark := fun _ _ h => by cases h
  μ_μ := L.μ_μ
  μ_mark := fun _ _ h => by cases h
  μ_bare := fun i _ => ⟨rfl, L.μ_step i⟩
  cy_cyinv := by
    intro i
    show (fun x => L.μ x + 1)^[(((Classical.choose ((c2b_cycle L).2 i) : ℕ) : ZMod M)).val] 0 = i
    rw [ZMod.val_natCast, (c2b_cycle L).1.iterate_mod_apply]
    exact Classical.choose_spec ((c2b_cycle L).2 i)
  cy_succ := by
    intro j
    show L.μ ((fun x => L.μ x + 1)^[j.val] 0) + 1 = (fun x => L.μ x + 1)^[(j + 1).val] 0
    have hj : j + 1 = ((j.val + 1 : ℕ) : ZMod M) := by
      rw [Nat.cast_succ, ZMod.natCast_zmod_val]
    rw [hj, ZMod.val_natCast, (c2b_cycle L).1.iterate_mod_apply, iterate_succ_apply']
  unit := fun c => c.elim0

private theorem c2b_row {M : ℕ} [NeZero M] (L : BaseList M) (x : ZMod M) (hx : x ≠ 0) :
    ∃ r, (c2b_T L).sys.a r (Sum.inl x) = Sum.inl 0 := by
  obtain ⟨i, hi⟩ := L.step x hx
  refine ⟨-L.P (i + 1), ?_⟩
  have hp : L.pos (x - -L.P (i + 1)) = i := by
    rw [← hi, sub_neg_eq_add, sub_add_cancel, L.pos_P]
  show Sum.inl (L.P (L.pos (x - -L.P (i + 1)) + 1) + -L.P (i + 1)) = Sum.inl 0
  rw [hp, add_neg_cancel]

/-- A base list on `ZMod M` gives a rotation system of `K_{M,M-1,1}` with all faces triangles
and quadrangles of the right kinds. -/
theorem BaseList.rot {M : ℕ} [NeZero M] (hM : 2 ≤ M) (L : BaseList M) :
    ∃ R : Rot M (M - 1) 1, 2 * R.faces = M * ((M - 1) + 1) + 2 * ((M - 1) * 1) := by
  classical
  have hc1 : Fintype.card (ZMod M ⊕ Fin 0) = Fintype.card (Fin (M - 1) ⊕ Fin 1) := by
    simp only [Fintype.card_sum, ZMod.card, Fintype.card_fin]; omega
  let e1 := Fintype.equivOfCardEq hc1
  let e := e1.trans (Equiv.swap (e1 (Sum.inl 0)) (Sum.inr 0))
  have he0 : e (Sum.inl 0) = Sum.inr 0 := by simp [e]
  have hne : ∀ b, ∃ x : ZMod M, x ≠ 0 ∧ e.symm (Sum.inl b) = Sum.inl x := by
    intro b
    rcases hb : e.symm (Sum.inl b) with x | c
    · refine ⟨x, ?_, rfl⟩
      rintro rfl
      have := congrArg e hb
      rw [Equiv.apply_symm_apply, he0] at this
      cases this
    · exact c.elim0
  have hC : ∀ c : Fin 1, e.symm (Sum.inr c) = Sum.inl 0 := by
    intro c; rw [Subsingleton.elim c 0, ← he0, Equiv.symm_apply_apply]
  have hrow : ∀ b, ∃ r, (c2b_T L).sys.a r (e.symm (Sum.inl b)) = Sum.inl 0 := by
    intro b
    obtain ⟨x, hx, hb⟩ := hne b
    rw [hb]
    exact c2b_row L x hx
  refine diagonals (by omega) (by omega) (by omega) (ZMod.card M) (c2b_T L).sys (c2b_T L).good
    e (fun b _ => Classical.choose (hrow b)) ?_
  intro b c
  rw [hC]
  exact Classical.choose_spec (hrow b)

end WhiteGenus
