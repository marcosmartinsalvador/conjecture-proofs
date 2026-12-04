import conjectures.tilted_r_polynomial_comparison.Paths
import conjectures.tilted_r_polynomial_comparison.Weights
import conjectures.tilted_r_polynomial_comparison.ReflOrd

/-!
# Proposition 8 of PROOF.md: the minimal-weight path sum satisfies GGG's rule (3)

Write `P(x, y) = pathSum z L x y (depthVec x y)` (`P_{x,y}` of PROOF.md, at `z`), for a
reflection ordering `L`; by `pathSum_indep` it does not depend on `L`. Fix `u ≲_a v` and
`k ∈ Des_a(v)`, `α = simple k h`, `s = s_k`, `ω(w) = edgeWt w α`, `d = depthVec u v`.

* (D) `k ∈ Des_a(u)`: `P(u, v) = P(us, vs)`.
* (A1) `k ∈ Asc_a(u)` and `us ≲_a vs`: `P(u, v) = P(us, vs) + z P(u, vs)`.
* (A2) `k ∈ Asc_a(u)` and `us ≴_a vs`: `P(u, v) = z P(u, vs)`.

Proof (PROOF.md §3): take `L₁` with `L₁ ++ [α]` a reflection ordering (`exists_ordLast`) and
`L' = α :: s(L₁)` (`conj_isReflOrd`); `α ∉ L₁` and `α ∉ s(L₁)` by `List.Nodup` and
`sRoot_eq_simple_iff`. Write `F(x, y, λ) = pathSum z L₁ x y λ`. By `pathSum_indep` the sums
for `L`, `L₁ ++ [α]` and `L'` agree at minimal weights. Then follow PROOF.md verbatim:
(1) from `pathSum_append_simple`; (3)/(6) are `sAct_depthVec_D`/`sAct_depthVec_A`;
`d(us, vs) = s d` is `depthVec_ss`; (4) `d(us, v) = ω(us) + d` from `chain_iff` (with
`lessA_of_des`, `lessA_trans`) and `edgeWt_eq_depthVec`; (5) by comparing the two
expansions of `P(us, v)` (`pathSum_append_simple`, `pathSum_cons_simple`,
`pathSum_map_sRoot`, `sAct_sAct`, `sAct_edgeWt_simple`, `sAct_add`/`sAct_sub`).
For the vanishing terms use `pathSum_eq_zero_of_not_le`:
in (7), `F(u, v, d - α^∨) = 0` (`edgeWt_simple_add`); in (A1), `F'(u, vs, s d - ω(us)) = 0`
because `d(u, vs) ≤ s d - ω(us)` would give `d(us, u) + d(u, vs) = d(us, vs)`
(`depthVec_triangle`), hence `us ≲_a u` by `chain_iff`, contradicting `lessA_of_des` (for
`us`) and `lessA_antisymm`, as `us ≠ u` (`mulRefl_ne`); in (A2), `F(u, v, d) = F'(us, vs, s d)`
by Lemma 5(c), and `d(us, vs) ≤ s d` would give
`d(u, us) + d(us, vs) + d(vs, v) = d` (by (6) and the triangle inequality), hence
`u ≲_a vs` and then `us ≲_a vs` by `chain_iff` twice, contradicting `hss`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### Set-up: the two special reflection orderings -/

/-- A reflection ordering `L₁ ++ [α]` with `α` last, its conjugate `α :: s(L₁)`, and
`α ∉ L₁`, `α ∉ s(L₁)`. -/
theorem rec_setup (k : Fin n) (h : k.val + 1 < n) :
    ∃ L₁ : List (PosRoot n), IsReflOrd (L₁ ++ [simple k h]) ∧
      IsReflOrd (simple k h :: L₁.map (sRoot k h)) ∧ simple k h ∉ L₁ ∧
      simple k h ∉ L₁.map (sRoot k h) := by
  obtain ⟨L₁, hL1⟩ := exists_ordLast k h
  have hL' := conj_isReflOrd hL1
  have hnm : simple k h ∉ L₁.map (sRoot k h) := (List.nodup_cons.mp hL'.1).1
  refine ⟨L₁, hL1, hL', ?_, hnm⟩
  intro hm
  exact hnm (List.mem_map.mpr ⟨simple k h, hm, sRoot_simple k h⟩)

/-- Lemma 5(c), read backwards: `F'(x, y, λ) = F(xs, ys, sλ)`. -/
theorem rec_map_sRoot' {K : Type*} [CommRing K] (z : K) {k : Fin n} {h : k.val + 1 < n}
    {L₁ : List (PosRoot n)} (hα : simple k h ∉ L₁) (x y : Perm n) (lam : Fin n → ℤ) :
    pathSum z (L₁.map (sRoot k h)) x y lam =
      pathSum z L₁ (mulRefl x (simple k h)) (mulRefl y (simple k h)) (sAct k h lam) := by
  have := pathSum_map_sRoot z hα (mulRefl x (simple k h)) (mulRefl y (simple k h))
    (sAct k h lam)
  rwa [mulRefl_mulRefl, mulRefl_mulRefl, sAct_sAct] at this

/-- `d(ws, w) = ω(ws)`. -/
theorem rec_depthVec_s_self (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    depthVec (mulRefl w (simple k h)) w = edgeWt (mulRefl w (simple k h)) (simple k h) := by
  have := edgeWt_eq_depthVec (mulRefl w (simple k h)) (simple k h)
  rwa [mulRefl_mulRefl] at this

/-- Case A, equation (7): `P(u, v) = F(u, v, d) + z P(u, vs)`. -/
theorem rec_seven (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsAscA a u k h)
    {L₁ : List (PosRoot n)} (hL1 : IsReflOrd (L₁ ++ [simple k h])) (hα : simple k h ∉ L₁)
    {K : Type*} [CommRing K] (z : K) :
    pathSum z L u v (depthVec u v) =
      pathSum z L₁ u v (depthVec u v) +
        z * pathSum z L u (mulRefl v (simple k h)) (depthVec u (mulRefl v (simple k h))) := by
  -- `d(u, vs) = d - ω(vs)`
  have hch : depthVec u (mulRefl v (simple k h)) + depthVec (mulRefl v (simple k h)) v =
      depthVec u v :=
    (chain_iff huv (mulRefl v (simple k h))).mp ⟨(lift huv hv hu).2, lessA_of_des hv⟩
  have hdvs : depthVec u (mulRefl v (simple k h)) =
      depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h) := by
    rw [← hch, rec_depthVec_s_self v k h]; abel
  -- (1)
  have h1 : pathSum z L u v (depthVec u v) =
      pathSum z L₁ u v (depthVec u v) + z * pathSum z L₁ u (mulRefl v (simple k h))
        (depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)) := by
    rw [pathSum_indep h3 hL hL1, pathSum_append_simple z hα]
  -- the vanishing term `F(u, v, d - α^∨) = 0`
  have h0 : pathSum z L₁ u v (depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)
      - edgeWt v (simple k h)) = 0 := by
    apply pathSum_eq_zero_of_not_le
    intro hle
    have hsum := edgeWt_simple_add (mulRefl v (simple k h)) k h
    rw [mulRefl_mulRefl] at hsum
    have hm := hle k
    have hk : coroot (simple k h) k = 1 := by rw [coroot_simple_apply]; simp
    have e : (depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)
        - edgeWt v (simple k h)) k = depthVec u v k - coroot (simple k h) k := by
      rw [← hsum]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [e, hk] at hm
    linarith
  have h2 : pathSum z L u (mulRefl v (simple k h)) (depthVec u (mulRefl v (simple k h))) =
      pathSum z L₁ u (mulRefl v (simple k h))
        (depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)) := by
    rw [pathSum_indep h3 hL hL1, pathSum_append_simple z hα, mulRefl_mulRefl, hdvs, h0]
    ring
  rw [h1, h2]

/-- Proposition 8 (D) of PROOF.md. -/
theorem prop8_D (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsDesA a u k h)
    {K : Type*} [CommRing K] (z : K) :
    pathSum z L u v (depthVec u v) =
      pathSum z L (mulRefl u (simple k h)) (mulRefl v (simple k h))
        (depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h))) := by
  obtain ⟨L₁, hL1, hL', hα, hα'⟩ := rec_setup k h
  -- (3)
  have e3 : sAct k h (depthVec u v) = depthVec u v
      - edgeWt (mulRefl v (simple k h)) (simple k h)
      + edgeWt (mulRefl u (simple k h)) (simple k h) := sAct_depthVec_D huv hv hu
  have hss : depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h)) =
      sAct k h (depthVec u v) := depthVec_ss huv hv.1 (lessA_ss huv hu)
  -- (4)
  have husu : lessA a (mulRefl u (simple k h)) u := lessA_of_des hu
  have hmu : depthVec (mulRefl u (simple k h)) v =
      edgeWt (mulRefl u (simple k h)) (simple k h) + depthVec u v := by
    rw [← (chain_iff (lessA_trans husu huv) u).mp ⟨husu, huv⟩, rec_depthVec_s_self u k h]
  -- (1)
  have h1 : pathSum z L u v (depthVec u v) =
      pathSum z L₁ u v (depthVec u v) + z * pathSum z L₁ u (mulRefl v (simple k h))
        (depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)) := by
    rw [pathSum_indep h3 hL hL1, pathSum_append_simple z hα]
  -- (5): Lemma 3 at `(us, v)`
  have h5 : pathSum z L₁ (mulRefl u (simple k h)) v
        (edgeWt (mulRefl u (simple k h)) (simple k h) + depthVec u v) =
      pathSum z L₁ u (mulRefl v (simple k h))
        (depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h)) := by
    have hI := pathSum_indep h3 hL1 hL' z (mulRefl u (simple k h)) v
    rw [hmu, pathSum_append_simple z hα, pathSum_cons_simple z hα',
      rec_map_sRoot' z hα, rec_map_sRoot' z hα] at hI
    simp only [mulRefl_mulRefl] at hI
    have w1 : edgeWt (mulRefl u (simple k h)) (simple k h) + depthVec u v
        - edgeWt (mulRefl v (simple k h)) (simple k h) = sAct k h (depthVec u v) := by
      rw [e3]; abel
    have w2 : sAct k h (edgeWt (mulRefl u (simple k h)) (simple k h) + depthVec u v) =
        depthVec u v - edgeWt (mulRefl v (simple k h)) (simple k h) := by
      rw [sAct_add, e3, sAct_edgeWt_simple]; abel
    have w3 : edgeWt (mulRefl u (simple k h)) (simple k h) + depthVec u v
        - edgeWt (mulRefl u (simple k h)) (simple k h) = depthVec u v := by abel
    rw [w1, w2, w3] at hI
    exact add_right_cancel hI
  -- `P(us, vs)` through `L'`
  have h6 : pathSum z L (mulRefl u (simple k h)) (mulRefl v (simple k h))
        (depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h))) =
      pathSum z L₁ u v (depthVec u v) + z * pathSum z L₁ (mulRefl u (simple k h)) v
        (edgeWt (mulRefl u (simple k h)) (simple k h) + depthVec u v) := by
    rw [pathSum_indep h3 hL hL', pathSum_cons_simple z hα', rec_map_sRoot' z hα,
      rec_map_sRoot' z hα]
    simp only [mulRefl_mulRefl]
    rw [hss, sAct_sAct, sAct_sub, sAct_sAct, sAct_edgeWt_simple]
    have w : depthVec u v - -edgeWt (mulRefl u (simple k h)) (simple k h) =
        edgeWt (mulRefl u (simple k h)) (simple k h) + depthVec u v := by abel
    rw [w]
  rw [h1, h6, h5]

/-- Proposition 8 (A1) of PROOF.md. -/
theorem prop8_A1 (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsAscA a u k h)
    (hss : lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h)))
    {K : Type*} [CommRing K] (z : K) :
    pathSum z L u v (depthVec u v) =
      pathSum z L (mulRefl u (simple k h)) (mulRefl v (simple k h))
          (depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h))) +
        z * pathSum z L u (mulRefl v (simple k h)) (depthVec u (mulRefl v (simple k h))) := by
  obtain ⟨L₁, hL1, hL', hα, hα'⟩ := rec_setup k h
  rw [rec_seven h3 hL huv hv hu hL1 hα z]
  congr 1
  have hdss : depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h)) =
      sAct k h (depthVec u v) := depthVec_ss huv hv.1 hss
  have h0 : pathSum z (L₁.map (sRoot k h)) u (mulRefl v (simple k h))
      (sAct k h (depthVec u v) - edgeWt (mulRefl u (simple k h)) (simple k h)) = 0 := by
    apply pathSum_eq_zero_of_not_le
    intro hle
    have hdu := rec_depthVec_s_self u k h
    have hA : depthVec (mulRefl u (simple k h)) u + depthVec u (mulRefl v (simple k h)) ≤
        depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h)) := by
      rw [hdss, hdu, Pi.le_def]
      intro m
      have hm := hle m
      simp only [Pi.add_apply, Pi.sub_apply] at hm ⊢
      omega
    have heq := le_antisymm hA (depthVec_triangle _ u _)
    have h2 := ((chain_iff hss u).mpr heq).1
    have hdes : IsDesA a (mulRefl u (simple k h)) k h := (isAscA_iff_isDesA a u k h).mp hu
    have h4 : lessA a u (mulRefl u (simple k h)) := by
      have := lessA_of_des hdes
      rwa [mulRefl_mulRefl] at this
    exact mulRefl_ne u (simple k h) (lessA_antisymm h2 h4)
  rw [pathSum_indep h3 hL hL', pathSum_cons_simple z hα', mulRefl_mulRefl, hdss, h0,
    pathSum_map_sRoot z hα]
  ring

/-- Proposition 8 (A2) of PROOF.md. -/
theorem prop8_A2 (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsAscA a u k h)
    (hss : ¬ lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h)))
    {K : Type*} [CommRing K] (z : K) :
    pathSum z L u v (depthVec u v) =
      z * pathSum z L u (mulRefl v (simple k h)) (depthVec u (mulRefl v (simple k h))) := by
  obtain ⟨L₁, hL1, hL', hα, hα'⟩ := rec_setup k h
  rw [rec_seven h3 hL huv hv hu hL1 hα z]
  suffices hF : pathSum z L₁ u v (depthVec u v) = 0 by rw [hF, zero_add]
  rw [← pathSum_map_sRoot z hα u v (depthVec u v)]
  apply pathSum_eq_zero_of_not_le
  intro hle
  -- (6)
  have e6 : sAct k h (depthVec u v) = depthVec u v
      - edgeWt (mulRefl v (simple k h)) (simple k h) - edgeWt u (simple k h) :=
    sAct_depthVec_A huv hv hu
  have huus : depthVec u (mulRefl u (simple k h)) = edgeWt u (simple k h) :=
    edgeWt_eq_depthVec u (simple k h)
  have hvsv := rec_depthVec_s_self v k h
  have huvs : lessA a u (mulRefl v (simple k h)) := (lift huv hv hu).2
  have hch : depthVec u (mulRefl v (simple k h)) + depthVec (mulRefl v (simple k h)) v =
      depthVec u v := (chain_iff huv (mulRefl v (simple k h))).mp ⟨huvs, lessA_of_des hv⟩
  have hA : depthVec u (mulRefl u (simple k h)) +
      depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h)) ≤
        depthVec u (mulRefl v (simple k h)) := by
    rw [huus, Pi.le_def]
    intro m
    have h1 := hle m
    have h2 := congrFun e6 m
    have h3' := congrFun hch m
    have h4 := congrFun hvsv m
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3' h4 ⊢
    omega
  have heq := le_antisymm hA (depthVec_triangle u (mulRefl u (simple k h)) _)
  exact hss ((chain_iff huvs (mulRefl u (simple k h))).mpr heq).2

end TiltedCore
