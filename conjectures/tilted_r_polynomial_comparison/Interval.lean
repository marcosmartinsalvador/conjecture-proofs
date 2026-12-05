import conjectures.tilted_r_polynomial_comparison.TopCoeff
import conjectures.tilted_r_polynomial_comparison.QBG

/-!
# `ℓ(u,v)`, the tilted interval, and the interval graph (GGG `def:tilted-bruhat-interval`)

* `qdist_eq`: `ℓ(u,v) = Lfun u v` (`QPath_len` gives `≥`; `exists_minWalk` and
  `qpath_of_card` give a path of length `Lfun u v`).
* `precIn_iff`: `x ⪯ y` in `[u,v]` iff `d(u,x) + d(x,y) + d(y,v) = d(u,v)` (the `ℓ(·)` terms of
  `Lfun` telescope, and `depthVec_triangle` makes the coordinatewise sum inequality an equality
  only when the vectors agree).
* `igSum_eq`: Lemma 2 of PROOF.md: the `L`-increasing paths from `u` to `v` in the tilted
  Bruhat interval graph are exactly the `L`-increasing walks of weight `d(u,v)`. Along a walk
  `u = u_0 → ⋯ → u_r` with edge weights `e_j = d(u_{j-1}, u_j)` (`edgeWt_eq_depthVec`):
  if `Σ e_j = d(u,v)`, the triangle inequality forces `d(u,u_{j-1}) + e_j + d(u_j,v) = d(u,v)`
  for each `j`; conversely these equalities give `d(u, u_j) = e_1 + ⋯ + e_j` by induction, so
  the total weight is `d(u, v)`. (Generalise over the start of the `foldl` in `walk` and
  `inIntervalGraph`.)
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### `ℓ(u,v) = Lfun u v` -/

/-- `ℓ(u,v) = Lfun u v`. -/
theorem qdist_eq (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L) (u v : Perm n) :
    (qdist u v : ℤ) = Lfun u v := by
  obtain ⟨S, hS, hc⟩ := exists_minWalk h3 hL u v
  have hq : QPath u v S.card (depthVec u v) := qpath_of_card hL hS hc
  have hmem : S.card ∈ {m | ∃ lam, QPath u v m lam} := ⟨_, hq⟩
  have hle : qdist u v ≤ S.card := Nat.sInf_le hmem
  obtain ⟨lam, hlam⟩ : qdist u v ∈ {m | ∃ lam, QPath u v m lam} := Nat.sInf_mem ⟨_, hmem⟩
  obtain ⟨hlen, hge⟩ := QPath_len hlam
  have hsum : ∑ i, depthVec u v i ≤ ∑ i, lam i :=
    Finset.sum_le_sum fun i _ => hge i
  have hle' : ((qdist u v : ℕ) : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hle
  unfold Lfun at hc ⊢
  linarith

/-! ### The order `⪯` on `[u,v]` -/

/-- `x ⪯ y` in `[u,v]` in terms of `d`. -/
theorem precIn_iff (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    (u v x y : Perm n) :
    precIn u v x y ↔ depthVec u x + depthVec x y + depthVec y v = depthVec u v := by
  have hle : ∀ i ∈ (univ : Finset (Fin n)),
      depthVec u v i ≤ (depthVec u x + depthVec x y + depthVec y v) i := by
    intro i _
    have h1 := depthVec_triangle u x v i
    have h2 := depthVec_triangle x y v i
    simp only [Pi.add_apply] at h1 h2 ⊢
    linarith
  have hiff := Finset.sum_eq_sum_iff_of_le hle
  have e1 := qdist_eq h3 hL u x
  have e2 := qdist_eq h3 hL x y
  have e3 := qdist_eq h3 hL y v
  have e4 := qdist_eq h3 hL u v
  have hsplit : ∑ i, (depthVec u x + depthVec x y + depthVec y v) i =
      ∑ i, depthVec u x i + ∑ i, depthVec x y i + ∑ i, depthVec y v i := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  unfold precIn
  constructor
  · intro h
    have hz : ((qdist u x + qdist x y + qdist y v : ℕ) : ℤ) = (qdist u v : ℤ) := by
      exact_mod_cast h
    push_cast at hz
    rw [e1, e2, e3, e4] at hz
    unfold Lfun at hz
    have hs : ∑ i, depthVec u v i = ∑ i, (depthVec u x + depthVec x y + depthVec y v) i := by
      rw [hsplit]; linarith
    funext i
    exact ((hiff.mp hs i (mem_univ i))).symm
  · intro h
    have hs : ∑ i, depthVec u v i = ∑ i, (depthVec u x + depthVec x y + depthVec y v) i := by
      rw [h]
    rw [hsplit] at hs
    have hz : ((qdist u x + qdist x y + qdist y v : ℕ) : ℤ) = (qdist u v : ℤ) := by
      push_cast
      rw [e1, e2, e3, e4]
      unfold Lfun
      linarith
    exact_mod_cast hz

/-! ### Lemma 2 of PROOF.md: interval-graph paths are the minimal-weight walks -/

/-- Running a walk from weight `lam` instead of `0` shifts the final weight by `lam`. -/
theorem foldl_walk_shift (l : List (PosRoot n)) (S : Finset (PosRoot n)) (w : Perm n)
    (lam : Fin n → ℤ) :
    l.foldl (fun p β => if β ∈ S then (mulRefl p.1 β, p.2 + edgeWt p.1 β) else p) (w, lam) =
      ((walk l S w).1, lam + (walk l S w).2) := by
  induction l generalizing w lam with
  | nil => simp [walk]
  | cons β l ih =>
    unfold walk at ih ⊢
    simp only [List.foldl_cons]
    by_cases hβ : β ∈ S
    · simp only [hβ, ite_true]
      rw [ih (mulRefl w β) (lam + edgeWt w β), ih (mulRefl w β) (0 + edgeWt w β)]
      simp only [Prod.mk.injEq, true_and, zero_add]
      abel
    · simp only [hβ, ite_false]
      exact ih w lam

/-- The `Prop` component of the fold in `inIntervalGraph` only accumulates conjunctions. -/
theorem foldl_ig_prop (u v : Perm n) (l : List (PosRoot n)) (S : Finset (PosRoot n))
    (w : Perm n) (P : Prop)
    (h : (l.foldl (fun (p : Perm n × Prop) β =>
      if β ∈ S then (mulRefl p.1 β, p.2 ∧ precIn u v p.1 (mulRefl p.1 β)) else p) (w, P)).2) :
    P := by
  induction l generalizing w P with
  | nil => simpa using h
  | cons β l ih =>
    simp only [List.foldl_cons] at h
    by_cases hβ : β ∈ S
    · simp only [hβ, ite_true] at h
      exact (ih _ _ h).1
    · simp only [hβ, ite_false] at h
      exact ih _ _ h

/-- Interval-graph walks have minimal weight (generalised over the start of the folds). -/
theorem foldl_ig_wt (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    (u v : Perm n) (l : List (PosRoot n)) (S : Finset (PosRoot n)) (w : Perm n)
    (lam : Fin n → ℤ) (P : Prop)
    (h : (l.foldl (fun (p : Perm n × Prop) β =>
      if β ∈ S then (mulRefl p.1 β, p.2 ∧ precIn u v p.1 (mulRefl p.1 β)) else p) (w, P)).2)
    (hlam : lam = depthVec u w) :
    (l.foldl (fun p β => if β ∈ S then (mulRefl p.1 β, p.2 + edgeWt p.1 β) else p)
        (w, lam)).2 =
      depthVec u (l.foldl (fun p β => if β ∈ S then (mulRefl p.1 β, p.2 + edgeWt p.1 β) else p)
        (w, lam)).1 := by
  induction l generalizing w lam P with
  | nil => simpa using hlam
  | cons β l ih =>
    simp only [List.foldl_cons] at h ⊢
    by_cases hβ : β ∈ S
    · simp only [hβ, ite_true] at h ⊢
      have hP := foldl_ig_prop u v l S _ _ h
      have hprec := (precIn_iff h3 hL u v w (mulRefl w β)).mp hP.2
      rw [edgeWt_eq_depthVec] at hprec
      apply ih (mulRefl w β) _ _ h
      -- `d(u, w t_β) = d(u, w) + e`
      have t1 := depthVec_triangle u w (mulRefl w β)
      have t2 := depthVec_triangle u (mulRefl w β) v
      rw [edgeWt_eq_depthVec] at t1
      subst hlam
      funext i
      have a1 := t1 i
      have a2 := t2 i
      have a3 := congrFun hprec i
      simp only [Pi.add_apply] at a1 a2 a3 ⊢
      linarith
    · simp only [hβ, ite_false] at h ⊢
      exact ih w lam P h hlam

/-- Minimal-weight walks run in the interval graph (generalised over the start of the
folds). -/
theorem foldl_wt_ig (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    (u v : Perm n) (l : List (PosRoot n)) (S : Finset (PosRoot n)) (w : Perm n)
    (lam : Fin n → ℤ) (P : Prop) (hP : P) (hlam : depthVec u w ≤ lam)
    (h : l.foldl (fun p β => if β ∈ S then (mulRefl p.1 β, p.2 + edgeWt p.1 β) else p)
        (w, lam) = (v, depthVec u v)) :
    (l.foldl (fun (p : Perm n × Prop) β =>
      if β ∈ S then (mulRefl p.1 β, p.2 ∧ precIn u v p.1 (mulRefl p.1 β)) else p) (w, P)).2 := by
  induction l generalizing w lam P with
  | nil => simpa using hP
  | cons β l ih =>
    simp only [List.foldl_cons] at h ⊢
    by_cases hβ : β ∈ S
    · simp only [hβ, ite_true] at h ⊢
      have hsh := foldl_walk_shift l S (mulRefl w β) (lam + edgeWt w β)
      rw [h] at hsh
      simp only [Prod.mk.injEq] at hsh
      obtain ⟨hend, hwt⟩ := hsh
      have hge := walk_wt_ge l S (mulRefl w β)
      rw [← hend] at hge
      have t1 := depthVec_triangle u w (mulRefl w β)
      have t2 := depthVec_triangle u w v
      have t3 := depthVec_triangle w (mulRefl w β) v
      rw [edgeWt_eq_depthVec] at t1 t3
      have hprec : precIn u v w (mulRefl w β) := by
        rw [precIn_iff h3 hL, edgeWt_eq_depthVec]
        funext i
        have a1 := t2 i
        have a2 := t3 i
        have a3 := hge i
        have a4 := congrFun hwt i
        have a5 := hlam i
        simp only [Pi.add_apply] at a1 a2 a3 a4 a5 ⊢
        linarith
      apply ih (mulRefl w β) (lam + edgeWt w β) _ ⟨hP, hprec⟩ _ h
      intro i
      have a1 := t1 i
      have a5 := hlam i
      simp only [Pi.add_apply] at a1 a5 ⊢
      linarith
    · simp only [hβ, ite_false] at h ⊢
      exact ih w lam P hP hlam h

/-- For a reflection ordering, the `L`-increasing paths from `u` to `v` in the interval graph
are the `L`-increasing walks from `u` to `v` of weight `d(u,v)`. -/
theorem walk_ig_iff (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    (S : Finset (PosRoot n)) (u v : Perm n) :
    ((walk L S u).1 = v ∧ inIntervalGraph L S u v) ↔ walk L S u = (v, depthVec u v) := by
  constructor
  · rintro ⟨hv, hig⟩
    have hw := foldl_ig_wt h3 hL u v L S u 0 True hig (depthVec_self u).symm
    have hw' : (walk L S u).2 = depthVec u (walk L S u).1 := hw
    rw [hv] at hw'
    exact Prod.ext hv hw'
  · intro h
    refine ⟨by rw [h], ?_⟩
    exact foldl_wt_ig h3 hL u v L S u 0 True trivial (le_of_eq (depthVec_self u)) h

/-- The path sum of GGG Conj. 6.23 is the minimal-weight path sum `P(u, v)` at
`z = t - t⁻¹` (Lemma 2 of PROOF.md). -/
theorem igSum_eq (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L) {K : Type}
    [CommRing K] (t : Kˣ) (u v : Perm n) :
    igSum t L u v = pathSum ((t : K) - ((t⁻¹ : Kˣ) : K)) L u v (depthVec u v) := by
  unfold igSum pathSum
  rw [toFinset_eq_univ hL, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have key := walk_ig_iff h3 hL S u v
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

end TiltedCore
