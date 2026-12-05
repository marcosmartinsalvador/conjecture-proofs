import conjectures.tilted_r_polynomial_comparison.Descents
import conjectures.tilted_r_polynomial_comparison.Inversions

/-!
# Weights and lengths under `s_k` (Lemma 6 of PROOF.md, equations (3) and (6))

Throughout `α = simple k h`, `s = s_k`, `ω(w) = edgeWt w α` (`0` if `w_k < w_{k+1}`, `α^∨`
otherwise), `d = depthVec u v`, and `r = a_k = a_{k+1}`.

* `depthVec_ss`: Lemma 6(ii), `d(us, vs) = s d`.
* `sAct_depthVec_D`, `sAct_depthVec_A`: equations (3) and (6) of PROOF.md, which combine
  Lemma 6(i) (`⟨α, d⟩ = b(v) - b(u)` with `b(w) = [w_k < r] - [w_{k+1} < r]`) and Lemma 6(iii).
* `Lfun u v = ℓ(v) - ℓ(u) + 2 Σ d(u,v)`: the length `ℓ(u,v)` of a shortest quantum Bruhat graph
  path (proved equal to `qdist` in `Interval.lean`), and its behaviour in the cases of Prop. 8.

Proof tools: by `lessA_iff` the point `r` is lowest for the prefixes of lengths `k, k+1, k+2`
of `(u, v)`, so by `IsLow` (that is, (W)) `d_m = cnt (v[m+1]) r - cnt (u[m+1]) r` for the
coordinates `m = k-1, k, k+1` (for `m = k - 1 < 0` read `0`; coordinate `n - 1` is `0` by
`depthVec_last`); `cnt (w[k+1]) r - cnt (w[k]) r = [w_k < r]`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### Auxiliary facts (local to this file) -/

namespace WeightsAux

/-- `keyR r x = x - r` for `r ≤ x` and `x + n - r` otherwise. -/
theorem w_keyR_eq (r x : Fin n) :
    keyR r x = if r.val ≤ x.val then x.val - r.val else x.val + n - r.val := by
  have hx := x.isLt
  have hr := r.isLt
  unfold keyR
  split_ifs with hrx
  · have e : x.val + n - r.val = (x.val - r.val) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- `b(w) = [w_k < r] - [w_{k+1} < r]` (Lemma 6 of PROOF.md). -/
def bInd (r : Fin n) (w : Perm n) (k : Fin n) (h : k.val + 1 < n) : ℤ :=
  (if (w k).val < r.val then 1 else 0) - (if (w ⟨k.val + 1, h⟩).val < r.val then 1 else 0)

/-- Lemma 6(iii) of PROOF.md, scalar form, for `k ∈ Des_a(w)`. -/
theorem bInd_of_des {a : Fin n → Fin n} {w : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hd : IsDesA a w k h) : bInd (a k) w k h = if w k < w ⟨k.val + 1, h⟩ then 1 else 0 := by
  obtain ⟨-, hd⟩ := hd
  rw [w_keyR_eq, w_keyR_eq] at hd
  have h1 := (w k).isLt
  have h2 := (w ⟨k.val + 1, h⟩).isLt
  have h3 := (a k).isLt
  unfold bInd
  simp only [Fin.lt_def]
  split_ifs at hd ⊢ <;> omega

/-- Lemma 6(iii) of PROOF.md, scalar form, for `k ∈ Asc_a(w)`. -/
theorem bInd_of_asc {a : Fin n → Fin n} {w : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hd : IsAscA a w k h) : bInd (a k) w k h = if w k < w ⟨k.val + 1, h⟩ then 0 else -1 := by
  obtain ⟨-, hd⟩ := hd
  rw [w_keyR_eq, w_keyR_eq] at hd
  have h1 := (w k).isLt
  have h2 := (w ⟨k.val + 1, h⟩).isLt
  have h3 := (a k).isLt
  unfold bInd
  simp only [Fin.lt_def]
  split_ifs at hd ⊢ <;> omega

theorem w_coroot_simple_apply (k : Fin n) (h : k.val + 1 < n) (m : Fin n) :
    coroot (simple k h) m = if m = k then 1 else 0 := by
  unfold coroot simple
  dsimp only
  simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

theorem sum_coroot_simple (k : Fin n) (h : k.val + 1 < n) :
    ∑ m, coroot (simple k h) m = 1 := by
  simp only [w_coroot_simple_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem sAct_apply (k : Fin n) (h : k.val + 1 < n) (lam : Fin n → ℤ) (m : Fin n) :
    sAct k h lam m = lam m - pairing k h lam * (if m = k then 1 else 0) := by
  simp only [sAct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w_coroot_simple_apply]

theorem edgeWt_simple_eq (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    edgeWt w (simple k h) =
      (if w k < w ⟨k.val + 1, h⟩ then 0 else 1 : ℤ) • coroot (simple k h) := by
  show (if w k < w ⟨k.val + 1, h⟩ then 0 else coroot (simple k h)) = _
  split_ifs <;> simp

/-- Lemma 6(iii): `b(w) α^∨ = α^∨ - ω(w) = ω(w s)` for `k ∈ Des_a(w)`. -/
theorem bInd_smul_of_des {a : Fin n → Fin n} {w : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hd : IsDesA a w k h) :
    bInd (a k) w k h • coroot (simple k h) = edgeWt (mulRefl w (simple k h)) (simple k h) := by
  have e : edgeWt (mulRefl w (simple k h)) (simple k h) =
      coroot (simple k h) - edgeWt w (simple k h) :=
    eq_sub_of_add_eq' (edgeWt_simple_add w k h)
  rw [e, edgeWt_simple_eq, bInd_of_des hd]
  split_ifs <;> simp

/-- Lemma 6(iii): `b(w) α^∨ = -ω(w)` for `k ∈ Asc_a(w)`. -/
theorem bInd_smul_of_asc {a : Fin n → Fin n} {w : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hd : IsAscA a w k h) :
    bInd (a k) w k h • coroot (simple k h) = -edgeWt w (simple k h) := by
  rw [edgeWt_simple_eq, bInd_of_asc hd]
  split_ifs <;> simp

/-- `cnt (w[p+1]) r = cnt (w[p]) r + [w_p < r]`. -/
theorem cnt_pre_succ (w : Perm n) (p : Fin n) (r : ℕ) :
    (cnt (pre w (p.val + 1)) r : ℤ) = cnt (pre w p.val) r + if (w p).val < r then 1 else 0 := by
  rw [pre_succ]
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem]
    · push_cast; ring
    · intro hm
      exact not_mem_pre_self w p (Finset.mem_filter.mp hm).1
  · simp

/-- `cnt ((w s)[k+1]) r = cnt (w[k]) r + [w_{k+1} < r]`. -/
theorem cnt_pre_ss (w : Perm n) (k : Fin n) (h : k.val + 1 < n) (r : ℕ) :
    (cnt (pre (mulRefl w (simple k h)) (k.val + 1)) r : ℤ) =
      cnt (pre w k.val) r + if (w ⟨k.val + 1, h⟩).val < r then 1 else 0 := by
  have e : mulRefl w (simple k h) k = w ⟨k.val + 1, h⟩ := mulRefl_apply_fst w (simple k h)
  rw [cnt_pre_succ, pre_mulRefl_simple w k h (by omega), e]

/-- Lemma 6(i) of PROOF.md: `⟨α, d⟩ = b(v) - b(u)`. -/
theorem pairing_depthVec {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hak : a k = a ⟨k.val + 1, h⟩) :
    pairing k h (depthVec u v) = bInd (a k) v k h - bInd (a k) u k h := by
  have H := (lessA_iff a u v).mp huv
  obtain ⟨h0, h1⟩ := H k
  have h2 := (H ⟨k.val + 1, h⟩).2
  rw [← hak] at h2
  have e1 : depthVec u v k =
      (cnt (pre v (k.val + 1)) (a k) : ℤ) - cnt (pre u (k.val + 1)) (a k) := h1
  have e2 : depthVec u v ⟨k.val + 1, h⟩ =
      (cnt (pre v (k.val + 1 + 1)) (a k) : ℤ) - cnt (pre u (k.val + 1 + 1)) (a k) := h2
  have hprev : (if 0 < k.val then
      depthVec u v ⟨k.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ else 0) =
      (cnt (pre v k.val) (a k) : ℤ) - cnt (pre u k.val) (a k) := by
    split_ifs with hk
    · have e : k.val - 1 + 1 = k.val := by omega
      show depth (pre u (k.val - 1 + 1)) (pre v (k.val - 1 + 1)) = _
      rw [e]
      exact h0
    · have e : k.val = 0 := by omega
      rw [e, pre_zero, pre_zero]
      simp
  have c1u := cnt_pre_succ u k (a k)
  have c1v := cnt_pre_succ v k (a k)
  have c2u : (cnt (pre u (k.val + 1 + 1)) (a k) : ℤ) = cnt (pre u (k.val + 1)) (a k) +
      if (u ⟨k.val + 1, h⟩).val < (a k).val then 1 else 0 := cnt_pre_succ u ⟨k.val + 1, h⟩ _
  have c2v : (cnt (pre v (k.val + 1 + 1)) (a k) : ℤ) = cnt (pre v (k.val + 1)) (a k) +
      if (v ⟨k.val + 1, h⟩).val < (a k).val then 1 else 0 := cnt_pre_succ v ⟨k.val + 1, h⟩ _
  unfold pairing
  rw [hprev, e1, e2]
  unfold bInd
  linarith

end WeightsAux

/-- Lemma 6(ii) of PROOF.md: if `u ≲_a v`, `a_k = a_{k+1}` and `us ≲_a vs`, then
`d(us, vs) = s d(u, v)`. (Coordinates `≠ k` are unchanged by `pre_mulRefl_simple`; at
coordinate `k` both sides are computed by (W) at the point `r`, using Lemma 6(i).) -/
theorem depthVec_ss {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hak : a k = a ⟨k.val + 1, h⟩)
    (hss : lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h))) :
    depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h)) = sAct k h (depthVec u v) := by
  funext m
  rw [WeightsAux.sAct_apply]
  by_cases hm : m = k
  · simp only [hm, ↓reduceIte, mul_one]
    rw [WeightsAux.pairing_depthVec huv hak]
    have H1 := ((lessA_iff a _ _).mp hss k).2
    have H2 := ((lessA_iff a u v).mp huv k).2
    have e1 : depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h)) k =
        (cnt (pre (mulRefl v (simple k h)) (k.val + 1)) (a k) : ℤ) -
          cnt (pre (mulRefl u (simple k h)) (k.val + 1)) (a k) := H1
    have e2 : depthVec u v k =
        (cnt (pre v (k.val + 1)) (a k) : ℤ) - cnt (pre u (k.val + 1)) (a k) := H2
    rw [e1, e2]
    have cu := WeightsAux.cnt_pre_ss u k h (a k)
    have cv := WeightsAux.cnt_pre_ss v k h (a k)
    have cu' := WeightsAux.cnt_pre_succ u k (a k)
    have cv' := WeightsAux.cnt_pre_succ v k (a k)
    unfold WeightsAux.bInd
    linarith
  · simp only [hm, ↓reduceIte, mul_zero, sub_zero]
    have hm' : m.val + 1 ≠ k.val + 1 := fun e => hm (Fin.ext (by omega))
    show depth (pre (mulRefl u (simple k h)) (m.val + 1)) (pre (mulRefl v (simple k h)) (m.val + 1))
      = depth (pre u (m.val + 1)) (pre v (m.val + 1))
    rw [pre_mulRefl_simple u k h hm', pre_mulRefl_simple v k h hm']

/-- Equation (3) of PROOF.md: if `u ≲_a v` and `k ∈ Des_a(v) ∩ Des_a(u)`, then
`s d = d - ω(vs) + ω(us)`. (Lemma 6(i), and Lemma 6(iii) for `v` and for `u`:
`b(w) α^∨ = α^∨ - ω(w) = ω(ws)` for `k ∈ Des_a(w)`.) -/
theorem sAct_depthVec_D {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsDesA a u k h) :
    sAct k h (depthVec u v) =
      depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)
        + edgeWt (mulRefl u (simple k h)) (simple k h) := by
  unfold sAct
  rw [WeightsAux.pairing_depthVec huv hv.1, sub_smul, WeightsAux.bInd_smul_of_des hv,
    WeightsAux.bInd_smul_of_des hu]
  abel

/-- Equation (6) of PROOF.md: if `u ≲_a v`, `k ∈ Des_a(v)` and `k ∈ Asc_a(u)`, then
`s d = d - ω(vs) - ω(u)`. (Lemma 6(iii) for `u`: `b(u) α^∨ = -ω(u)` for `k ∈ Asc_a(u)`.) -/
theorem sAct_depthVec_A {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsAscA a u k h) :
    sAct k h (depthVec u v) =
      depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)
        - edgeWt u (simple k h) := by
  unfold sAct
  rw [WeightsAux.pairing_depthVec huv hv.1, sub_smul, WeightsAux.bInd_smul_of_des hv,
    WeightsAux.bInd_smul_of_asc hu]
  abel

/-! ### Lengths -/

/-- `ℓ(v) - ℓ(u) + ⟨2ρ, d(u,v)⟩`: the number of edges of a quantum Bruhat graph path from `u`
to `v` of weight `d(u,v)` (C1 of PROOF.md); `= ℓ(u,v)` by `qdist_eq`. -/
def Lfun (u v : Perm n) : ℤ := (invCount v : ℤ) - invCount u + 2 * ∑ m, depthVec u v m

theorem Lfun_self (u : Perm n) : Lfun u u = 0 := by
  unfold Lfun
  rw [depthVec_self]
  simp

/-- Case (D) of Prop. 8: `ℓ(us, vs) = ℓ(u, v)`. (From `depthVec_ss`, `lessA_ss`, `sum_sAct`,
Lemma 6(i) and `invCount_mulRefl_simple`.) -/
theorem Lfun_D {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsDesA a u k h) :
    Lfun (mulRefl u (simple k h)) (mulRefl v (simple k h)) = Lfun u v := by
  have hss := lessA_ss huv hu
  have hak := hv.1
  unfold Lfun
  rw [depthVec_ss huv hak hss, sum_sAct, WeightsAux.pairing_depthVec huv hak,
    invCount_mulRefl_simple, invCount_mulRefl_simple, WeightsAux.bInd_of_des hv,
    WeightsAux.bInd_of_des hu]
  split_ifs <;> ring

/-- Case (A1) of Prop. 8: `ℓ(us, vs) = ℓ(u, v) - 2`. -/
theorem Lfun_A1 {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsAscA a u k h)
    (hss : lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h))) :
    Lfun (mulRefl u (simple k h)) (mulRefl v (simple k h)) + 2 = Lfun u v := by
  have hak := hv.1
  unfold Lfun
  rw [depthVec_ss huv hak hss, sum_sAct, WeightsAux.pairing_depthVec huv hak,
    invCount_mulRefl_simple, invCount_mulRefl_simple, WeightsAux.bInd_of_des hv,
    WeightsAux.bInd_of_asc hu]
  split_ifs <;> ring

/-- Case (A) of Prop. 8: `ℓ(u, vs) = ℓ(u, v) - 1`. (`u ≲_a vs ≲_a v` by `lift` and
`lessA_of_des`, so `d(u, vs) = d - ω(vs)` by `chain_iff` and `edgeWt_eq_depthVec`.) -/
theorem Lfun_Avs {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsAscA a u k h) :
    Lfun u (mulRefl v (simple k h)) + 1 = Lfun u v := by
  have h1 := (lift huv hv hu).2
  have h2 : lessA a (mulRefl v (simple k h)) v := lessA_of_des hv
  have hc := (chain_iff huv (mulRefl v (simple k h))).mp ⟨h1, h2⟩
  have he := edgeWt_eq_depthVec (mulRefl v (simple k h)) (simple k h)
  rw [mulRefl_mulRefl] at he
  have hd : depthVec u (mulRefl v (simple k h)) =
      depthVec u v - WeightsAux.bInd (a k) v k h • coroot (simple k h) := by
    rw [WeightsAux.bInd_smul_of_des hv, ← he]
    exact eq_sub_of_add_eq hc
  unfold Lfun
  rw [hd]
  simp only [Pi.sub_apply]
  rw [Finset.sum_sub_distrib, invCount_mulRefl_simple, WeightsAux.bInd_of_des hv]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, WeightsAux.sum_coroot_simple]
  split_ifs <;> ring

end TiltedCore
