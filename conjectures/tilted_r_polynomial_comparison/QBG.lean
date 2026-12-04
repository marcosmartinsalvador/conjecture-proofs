import conjectures.tilted_r_polynomial_comparison.Paths
import conjectures.tilted_r_polynomial_comparison.Weights

/-!
# Quantum Bruhat graph paths versus minimal-weight walks

* `QPath_len`: a quantum Bruhat graph path from `x` to `y` with `m` edges and weight `λ` has
  `m = ℓ(y) - ℓ(x) + 2 Σ λ` (each edge has `eLen = 1`, `eLen_of_qbgEdge`) and `λ ≥ d(x,y)`
  (its edges are tilted Bruhat graph edges with the same weights; `depthVec_triangle`,
  `edgeWt_eq_depthVec`). Together: `m ≥ Lfun x y`.
* For a walk along a reflection ordering, `Σ_{steps} eLen = ℓ(end) - ℓ(start) + 2 Σ weight`
  (telescoping) and the number of steps is `|S|` (`L` has no repetitions). For a walk of
  weight `d(x, y)` this sum is `Lfun x y`; as every `eLen ≥ 1` (`one_le_eLen`),
  `|S| ≤ Lfun x y` (`card_le_Lfun`), and if `|S| = Lfun x y` every step has `eLen = 1`, so is a
  quantum Bruhat graph edge (`qbgEdge_of_eLen`): `qpath_of_card`.
* `pathSum_self`: `P(u, u) = 1` (`Lfun u u = 0`, so only `S = ∅`; PROOF.md §4, rule (1)).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- Length and weight of a quantum Bruhat graph path. -/
theorem QPath_len {x y : Perm n} {m : ℕ} {lam : Fin n → ℤ} (hp : QPath x y m lam) :
    (m : ℤ) = (invCount y : ℤ) - invCount x + 2 * ∑ i, lam i ∧ depthVec x y ≤ lam := by
  induction hp with
  | nil w =>
    refine ⟨by simp, ?_⟩
    rw [depthVec_self]
  | @cons w y m lam d β hq _ ih =>
    obtain ⟨hd, he⟩ := eLen_of_qbgEdge hq
    subst hd
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · unfold eLen at he
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      push_cast
      linarith
    · calc depthVec w y ≤ depthVec w (mulRefl w β) + depthVec (mulRefl w β) y :=
            depthVec_triangle _ _ _
        _ ≤ edgeWt w β + lam := by
            rw [edgeWt_eq_depthVec]
            exact add_le_add le_rfl ih2

/-- One step of `walk`. -/
def qbgStep (S : Finset (PosRoot n)) (p : Perm n × (Fin n → ℤ)) (β : PosRoot n) :
    Perm n × (Fin n → ℤ) :=
  if β ∈ S then (mulRefl p.1 β, p.2 + edgeWt p.1 β) else p

theorem walk_eq_foldl_qbgStep (L : List (PosRoot n)) (S : Finset (PosRoot n)) (x : Perm n) :
    walk L S x = L.foldl (qbgStep S) (x, 0) := rfl

/-- The potential `ℓ(w) + 2 Σ λ` of a state `(w, λ)` of a walk; a step adds `eLen`. -/
def qbgPot (p : Perm n × (Fin n → ℤ)) : ℤ := (invCount p.1 : ℤ) + 2 * ∑ i, p.2 i

theorem qbgPot_qbgStep_mem (S : Finset (PosRoot n)) (p : Perm n × (Fin n → ℤ)) {β : PosRoot n}
    (hβ : β ∈ S) : qbgPot (qbgStep S p β) = qbgPot p + eLen p.1 β := by
  simp only [qbgStep, hβ, ite_true, qbgPot, eLen, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Along a walk, the potential grows by at least the number of steps; if by exactly that
many, every step has `eLen = 1` and the walk is a quantum Bruhat graph path. -/
theorem foldl_qbgStep (S : Finset (PosRoot n)) :
    ∀ (l : List (PosRoot n)) (p : Perm n × (Fin n → ℤ)),
      ((l.filter (fun β => decide (β ∈ S))).length : ℤ) + qbgPot p ≤
          qbgPot (l.foldl (qbgStep S) p) ∧
        (((l.filter (fun β => decide (β ∈ S))).length : ℤ) + qbgPot p =
            qbgPot (l.foldl (qbgStep S) p) →
          QPath p.1 (l.foldl (qbgStep S) p).1 (l.filter (fun β => decide (β ∈ S))).length
            ((l.foldl (qbgStep S) p).2 - p.2))
  | [], p => by
    refine ⟨by simp, fun _ => ?_⟩
    simp only [List.foldl_nil, List.filter_nil, List.length_nil, sub_self]
    exact QPath.nil _
  | β :: l, p => by
    have ih := foldl_qbgStep S l (qbgStep S p β)
    by_cases hβ : β ∈ S
    · have hst := qbgPot_qbgStep_mem S p hβ
      have h1 := one_le_eLen p.1 β
      simp only [List.foldl_cons, List.filter_cons, hβ, decide_true, ite_true,
        List.length_cons]
      push_cast
      refine ⟨by linarith [ih.1], fun heq => ?_⟩
      have hE : eLen p.1 β = 1 := by linarith [ih.1]
      have htail := ih.2 (by linarith)
      have hq := qbgEdge_of_eLen hE
      have hs1 : (qbgStep S p β).1 = mulRefl p.1 β := by simp [qbgStep, hβ]
      rw [hs1] at htail
      have := QPath.cons β hq htail
      convert this using 1
      simp only [qbgStep, hβ, ite_true]
      abel
    · have hs : qbgStep S p β = p := by simp [qbgStep, hβ]
      rw [hs] at ih
      simpa [List.foldl_cons, List.filter_cons, hβ, hs] using ih

/-- For a reflection ordering, the steps of the walk with label set `S` are the elements
of `S`. -/
theorem length_filter_mem_eq_card_qbg {L : List (PosRoot n)} (hL : IsReflOrd L)
    (S : Finset (PosRoot n)) : (L.filter (fun β => decide (β ∈ S))).length = S.card := by
  have hnd : (L.filter (fun β => decide (β ∈ S))).Nodup := hL.1.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext β
  simp [hL.2.1 β]

/-- A minimal-weight walk along a reflection ordering has at most `Lfun x y` edges. -/
theorem card_le_Lfun {L : List (PosRoot n)} (hL : IsReflOrd L) {S : Finset (PosRoot n)}
    {x y : Perm n} (hS : walk L S x = (y, depthVec x y)) : (S.card : ℤ) ≤ Lfun x y := by
  have h := (foldl_qbgStep S L (x, 0)).1
  rw [← walk_eq_foldl_qbgStep, hS, length_filter_mem_eq_card_qbg hL] at h
  simp only [qbgPot, Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero] at h
  unfold Lfun
  linarith

/-- A minimal-weight walk with exactly `Lfun x y` edges is a quantum Bruhat graph path. -/
theorem qpath_of_card {L : List (PosRoot n)} (hL : IsReflOrd L) {S : Finset (PosRoot n)}
    {x y : Perm n} (hS : walk L S x = (y, depthVec x y)) (hc : (S.card : ℤ) = Lfun x y) :
    QPath x y S.card (depthVec x y) := by
  have h := (foldl_qbgStep S L (x, 0)).2
  rw [← walk_eq_foldl_qbgStep, hS, length_filter_mem_eq_card_qbg hL] at h
  simp only [qbgPot, Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero, sub_zero] at h
  apply h
  unfold Lfun at hc
  linarith

/-- `P(u, u) = 1`. -/
theorem pathSum_self {L : List (PosRoot n)} (hL : IsReflOrd L) {K : Type*} [CommRing K]
    (z : K) (u : Perm n) : pathSum z L u u (depthVec u u) = 1 := by
  unfold pathSum
  rw [Finset.sum_eq_single (∅ : Finset (PosRoot n))]
  · rw [walk_empty, depthVec_self]
    simp
  · intro S _ hne
    simp only [ite_eq_right_iff]
    intro hS
    exfalso
    have h1 := card_le_Lfun hL hS
    rw [Lfun_self] at h1
    apply hne
    rw [← Finset.card_eq_zero]
    omega
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

end TiltedCore
