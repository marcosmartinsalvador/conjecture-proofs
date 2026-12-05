import conjectures.tilted_r_polynomial_comparison.Gale

/-!
# Path sums: minimal weight, Lemma 3, and the splitting Lemma 5 of PROOF.md

`pathSum z L x y λ = Σ z^{|S|}` over the label sets `S ⊆ L` whose walk (`walk`) goes from `x`
to `y` with total weight `λ`. For a reflection ordering `L` this is `Γ^L_{x,y}[λ]` of PROOF.md
§0 evaluated at `z`. For a list `L₁` that misses `α`, it is `F_{x,y}[λ]` of PROOF.md (§2,
before Lemma 5).

* `walk_wt_ge`: every walk from `x` to `y` has weight `≥ d(x,y)` (Lemma 2 of PROOF.md, first
  clause; by induction along the walk with `depthVec_triangle` and `edgeWt_eq_depthVec`).
* `pathSum_eq_zero_of_not_le`: hence no path has weight `λ` unless `d(x,y) ≤ λ`.
* `pathSum_indep`: Lemma 3 (the hypothesis `Lemma3 n`) at `λ = d(x,y)`, which is a lower
  bound by `walk_wt_ge` applied to the lists `l` with `S = univ`.
* `pathSum_append_simple`, `pathSum_cons_simple`, `pathSum_map_sRoot`: Lemma 5 (a), (b), (c).
* `coeff_pathSum`: at `z = X` in `ℤ[X]` the coefficients are the counts `incCount`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- `Σ_{S ⊆ L} [walk L S x = (y, λ)] z^{|S|}` (`S` ranges over the subsets of the set of
entries of `L`). -/
def pathSum {K : Type*} [CommRing K] (z : K) (L : List (PosRoot n)) (x y : Perm n)
    (lam : Fin n → ℤ) : K :=
  ∑ S ∈ L.toFinset.powerset, if walk L S x = (y, lam) then z ^ S.card else 0


/-! ### The fold of `walk` -/

/-- One step of `walk`: take the edge labelled `β` if `β ∈ S`. -/
def wstep (S : Finset (PosRoot n)) (p : Perm n × (Fin n → ℤ)) (β : PosRoot n) :
    Perm n × (Fin n → ℤ) :=
  if β ∈ S then (mulRefl p.1 β, p.2 + edgeWt p.1 β) else p

theorem walk_eq_foldl (L : List (PosRoot n)) (S : Finset (PosRoot n)) (x : Perm n) :
    walk L S x = L.foldl (wstep S) (x, 0) := rfl

/-- The fold started at `(w, c)` is the fold started at `(w, 0)`, shifted by `c`. -/
theorem foldl_wstep_shift (S : Finset (PosRoot n)) (L : List (PosRoot n)) (w : Perm n)
    (c : Fin n → ℤ) :
    L.foldl (wstep S) (w, c) =
      ((L.foldl (wstep S) (w, 0)).1, c + (L.foldl (wstep S) (w, 0)).2) := by
  induction L generalizing w c with
  | nil => simp
  | cons β L ih =>
    simp only [List.foldl_cons]
    by_cases hβ : β ∈ S
    · simp only [wstep, hβ, ↓reduceIte]
      rw [ih (mulRefl w β) (c + edgeWt w β), ih (mulRefl w β) (0 + edgeWt w β)]
      simp [add_assoc]
    · simp only [wstep, hβ, ↓reduceIte]
      exact ih w c

/-- Only the labels in `L` matter. -/
theorem foldl_wstep_congr {S T : Finset (PosRoot n)} (L : List (PosRoot n))
    (hST : ∀ β ∈ L, (β ∈ S ↔ β ∈ T)) (p : Perm n × (Fin n → ℤ)) :
    L.foldl (wstep S) p = L.foldl (wstep T) p := by
  induction L generalizing p with
  | nil => rfl
  | cons β L ih =>
    simp only [List.foldl_cons]
    have h1 : wstep S p β = wstep T p β := by
      simp only [wstep, hST β (List.mem_cons_self ..)]
    rw [h1]
    exact ih (fun γ hγ => hST γ (List.mem_cons_of_mem _ hγ)) _

theorem walk_congr {S T : Finset (PosRoot n)} (L : List (PosRoot n))
    (hST : ∀ β ∈ L, (β ∈ S ↔ β ∈ T)) (x : Perm n) : walk L S x = walk L T x :=
  foldl_wstep_congr L hST (x, 0)

/-- Walk along `β :: L`. -/
theorem walk_cons (β : PosRoot n) (L : List (PosRoot n)) (S : Finset (PosRoot n))
    (x : Perm n) :
    walk (β :: L) S x = if β ∈ S then
      ((walk L S (mulRefl x β)).1, edgeWt x β + (walk L S (mulRefl x β)).2)
    else walk L S x := by
  rw [walk_eq_foldl, List.foldl_cons]
  by_cases hβ : β ∈ S
  · simp only [wstep, hβ, ↓reduceIte]
    rw [foldl_wstep_shift, zero_add]
    rfl
  · simp only [wstep, hβ, ↓reduceIte]
    rfl

/-- Walk along `L ++ [β]`. -/
theorem walk_append_single (β : PosRoot n) (L : List (PosRoot n)) (S : Finset (PosRoot n))
    (x : Perm n) : walk (L ++ [β]) S x = wstep S (walk L S x) β := by
  rw [walk_eq_foldl, List.foldl_append]
  rfl

/-- `w ↦ w t_β` is injective. -/
theorem mulRefl_inj {w w' : Perm n} (β : PosRoot n) (h : mulRefl w β = mulRefl w' β) :
    w = w' := by
  rw [← mulRefl_mulRefl w β, h, mulRefl_mulRefl]

/-- The empty label set: the walk stays at `x` with weight `0`. -/
theorem walk_empty (L : List (PosRoot n)) (x : Perm n) : walk L ∅ x = (x, 0) := by
  rw [walk_eq_foldl]
  have key : ∀ (l : List (PosRoot n)) (p : Perm n × (Fin n → ℤ)), l.foldl (wstep ∅) p = p := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons β l ih =>
      intro p
      simp only [List.foldl_cons]
      rw [show wstep ∅ p β = p by simp [wstep]]
      exact ih p
  exact key L (x, 0)

/-- A reflection ordering contains every root. -/
theorem toFinset_eq_univ {L : List (PosRoot n)} (hL : IsReflOrd L) : L.toFinset = univ := by
  ext β
  simp [hL.2.1 β]

/-- Every walk from `x` has weight at least `d(x, end)` (Lemma 2 of PROOF.md, first clause). -/
theorem walk_wt_ge (L : List (PosRoot n)) (S : Finset (PosRoot n)) (x : Perm n) :
    depthVec x (walk L S x).1 ≤ (walk L S x).2 := by
  rw [walk_eq_foldl]
  have key : ∀ (l : List (PosRoot n)) (p : Perm n × (Fin n → ℤ)), depthVec x p.1 ≤ p.2 →
      depthVec x (l.foldl (wstep S) p).1 ≤ (l.foldl (wstep S) p).2 := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons β l ih =>
      intro p hp
      simp only [List.foldl_cons]
      apply ih
      by_cases hβ : β ∈ S
      · simp only [wstep, hβ, ↓reduceIte]
        refine le_trans (depthVec_triangle x p.1 (mulRefl p.1 β)) ?_
        rw [edgeWt_eq_depthVec]
        exact add_le_add hp (le_refl _)
      · simp only [wstep, hβ, ↓reduceIte]
        exact hp
  apply key
  simp [depthVec_self]

/-- No path has weight `λ` unless `d(x, y) ≤ λ`. -/
theorem pathSum_eq_zero_of_not_le {K : Type*} [CommRing K] (z : K) (L : List (PosRoot n))
    {x y : Perm n} {lam : Fin n → ℤ} (hlam : ¬ depthVec x y ≤ lam) :
    pathSum z L x y lam = 0 := by
  unfold pathSum
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [ite_eq_right]
  intro hw
  apply hlam
  have := walk_wt_ge L S x
  rw [hw] at this
  exact this


/-- `pathSum` commutes with ring homomorphisms. -/
theorem map_pathSum {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) (z : R)
    (L : List (PosRoot n)) (x y : Perm n) (lam : Fin n → ℤ) :
    f (pathSum z L x y lam) = pathSum (f z) L x y lam := by
  unfold pathSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

/-- `pathSum z` is the evaluation at `z` of `pathSum X` in `ℤ[X]`. -/
theorem pathSum_eq_eval {K : Type*} [CommRing K] (z : K) (L : List (PosRoot n))
    (x y : Perm n) (lam : Fin n → ℤ) :
    pathSum z L x y lam =
      Polynomial.eval₂ (Int.castRingHom K) z
        (pathSum (Polynomial.X : Polynomial ℤ) L x y lam) := by
  have := map_pathSum (Polynomial.eval₂RingHom (Int.castRingHom K) z) Polynomial.X L x y lam
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at this
  exact this.symm

/-- `coeff_pathSum`, proved here so that `pathSum_indep` can use it. -/
theorem coeff_pathSum_aux {L : List (PosRoot n)} (hL : IsReflOrd L) (x y : Perm n)
    (lam : Fin n → ℤ) (m : ℕ) :
    (pathSum (Polynomial.X : Polynomial ℤ) L x y lam).coeff m = incCount L x y lam m := by
  rw [pathSum, toFinset_eq_univ hL, Finset.powerset_univ, Polynomial.finsetSum_coeff]
  simp only [apply_ite (fun p : Polynomial ℤ => p.coeff m), Polynomial.coeff_X_pow,
    Polynomial.coeff_zero]
  rw [incCount, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hw : walk L S x = (y, lam) <;> by_cases hc : S.card = m <;> simp [hw, hc]
  omega

/-- Lemma 3 of PROOF.md, used at the minimal weight `d(x, y)`: the minimal-weight path sum is
the same for all reflection orderings. (Group the sum by `|S|`; the counts agree by `h3`, whose
lower-bound hypothesis is `walk_wt_ge` for the lists `l`, with `S = univ`.) -/
theorem pathSum_indep (h3 : Lemma3 n) {L₁ L₂ : List (PosRoot n)} (h1 : IsReflOrd L₁)
    (h2 : IsReflOrd L₂) {K : Type*} [CommRing K] (z : K) (x y : Perm n) :
    pathSum z L₁ x y (depthVec x y) = pathSum z L₂ x y (depthVec x y) := by
  have hlow : ∀ l : List (PosRoot n), (walk l univ x).1 = y →
      depthVec x y ≤ (walk l univ x).2 := by
    intro l hl
    have := walk_wt_ge l univ x
    rwa [hl] at this
  have hpoly : pathSum (Polynomial.X : Polynomial ℤ) L₁ x y (depthVec x y) =
      pathSum (Polynomial.X : Polynomial ℤ) L₂ x y (depthVec x y) := by
    ext m
    rw [coeff_pathSum_aux h1, coeff_pathSum_aux h2, h3 L₁ L₂ h1 h2 x y _ hlow m]
  rw [pathSum_eq_eval z L₁, pathSum_eq_eval z L₂, hpoly]

/-- Lemma 5(a) for any label `β` missing from `L₁`. -/
theorem pathSum_append_single {K : Type*} [CommRing K] (z : K) {β : PosRoot n}
    {L₁ : List (PosRoot n)} (hβ : β ∉ L₁) (x y : Perm n) (lam : Fin n → ℤ) :
    pathSum z (L₁ ++ [β]) x y lam =
      pathSum z L₁ x y lam +
        z * pathSum z L₁ x (mulRefl y β) (lam - edgeWt (mulRefl y β) β) := by
  have hβ' : β ∉ L₁.toFinset := by simpa using hβ
  have hT : (L₁ ++ [β]).toFinset = insert β L₁.toFinset := by
    ext γ; simp
  unfold pathSum
  rw [hT, Finset.sum_powerset_insert hβ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hβS : β ∉ S := fun h' => hβ' (Finset.mem_powerset.1 hS h')
    rw [walk_append_single]
    simp only [wstep, hβS, ↓reduceIte]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hβS : β ∉ S := fun h' => hβ' (Finset.mem_powerset.1 hS h')
    have hcongr : walk L₁ (insert β S) x = walk L₁ S x := by
      refine walk_congr L₁ (fun γ hγ => ?_) x
      have hγβ : γ ≠ β := fun e => hβ (e ▸ hγ)
      simp [hγβ]
    rw [walk_append_single, hcongr, Finset.card_insert_of_notMem hβS]
    simp only [wstep, Finset.mem_insert_self, ↓reduceIte]
    by_cases hW : walk L₁ S x = (mulRefl y β, lam - edgeWt (mulRefl y β) β)
    · rw [hW, ite_eq_left (rfl : (mulRefl y β, lam - edgeWt (mulRefl y β) β) = _)]
      rw [ite_eq_left (by simp [mulRefl_mulRefl]), pow_succ, mul_comm]
    · rw [ite_eq_right hW, mul_zero, ite_eq_right]
      intro he
      apply hW
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      have e1 : (walk L₁ S x).1 = mulRefl y β := by rw [← h1, mulRefl_mulRefl]
      refine Prod.ext e1 ?_
      rw [← h2, e1]
      simp

/-- Lemma 5(b) for any label `β` missing from `L₁`. -/
theorem pathSum_cons_single {K : Type*} [CommRing K] (z : K) {β : PosRoot n}
    {L₁ : List (PosRoot n)} (hβ : β ∉ L₁) (x y : Perm n) (lam : Fin n → ℤ) :
    pathSum z (β :: L₁) x y lam =
      pathSum z L₁ x y lam +
        z * pathSum z L₁ (mulRefl x β) y (lam - edgeWt x β) := by
  have hβ' : β ∉ L₁.toFinset := by simpa using hβ
  unfold pathSum
  rw [List.toFinset_cons, Finset.sum_powerset_insert hβ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hβS : β ∉ S := fun h' => hβ' (Finset.mem_powerset.1 hS h')
    rw [walk_cons]
    simp only [hβS, ↓reduceIte]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hβS : β ∉ S := fun h' => hβ' (Finset.mem_powerset.1 hS h')
    have hcongr : walk L₁ (insert β S) (mulRefl x β) = walk L₁ S (mulRefl x β) := by
      refine walk_congr L₁ (fun γ hγ => ?_) _
      have hγβ : γ ≠ β := fun e => hβ (e ▸ hγ)
      simp [hγβ]
    rw [walk_cons, Finset.card_insert_of_notMem hβS]
    simp only [Finset.mem_insert_self, ↓reduceIte]
    rw [hcongr]
    by_cases hW : walk L₁ S (mulRefl x β) = (y, lam - edgeWt x β)
    · rw [hW, ite_eq_left (rfl : (y, lam - edgeWt x β) = _)]
      rw [ite_eq_left (by simp), pow_succ, mul_comm]
    · rw [ite_eq_right hW, mul_zero, ite_eq_right]
      intro he
      apply hW
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      refine Prod.ext h1 ?_
      rw [← h2]
      simp

/-- The walk along `s(L)` from `w s` with label set `s(S)`, for `L` avoiding `α_k`: the
image under `s` of the walk along `L` (generalised start). -/
theorem foldl_wstep_map_sRoot (k : Fin n) (h : k.val + 1 < n) (S : Finset (PosRoot n))
    (L : List (PosRoot n)) (hL : ∀ β ∈ L, β ≠ simple k h) (w : Perm n) (c : Fin n → ℤ) :
    (L.map (sRoot k h)).foldl (wstep (S.image (sRoot k h))) (mulRefl w (simple k h), sAct k h c) =
      (mulRefl (L.foldl (wstep S) (w, c)).1 (simple k h),
        sAct k h (L.foldl (wstep S) (w, c)).2) := by
  induction L generalizing w c with
  | nil => rfl
  | cons β L ih =>
    have hβ : β ≠ simple k h := hL β (List.mem_cons_self ..)
    have hL' : ∀ γ ∈ L, γ ≠ simple k h := fun γ hγ => hL γ (List.mem_cons_of_mem _ hγ)
    simp only [List.map_cons, List.foldl_cons]
    by_cases hS : β ∈ S
    · have hS' : sRoot k h β ∈ S.image (sRoot k h) := Finset.mem_image_of_mem _ hS
      simp only [wstep, hS, hS', ↓reduceIte]
      rw [mulRefl_sRoot, edgeWt_sRoot _ _ _ hβ, ← sAct_add]
      exact ih hL' _ _
    · have hS' : sRoot k h β ∉ S.image (sRoot k h) := by
        rwa [(sRoot_injective k h).mem_finset_image]
      simp only [wstep, hS, hS', ↓reduceIte]
      exact ih hL' _ _

theorem walk_map_sRoot (k : Fin n) (h : k.val + 1 < n) {L : List (PosRoot n)}
    (hL : ∀ β ∈ L, β ≠ simple k h) (S : Finset (PosRoot n)) (x : Perm n) :
    walk (L.map (sRoot k h)) (S.image (sRoot k h)) (mulRefl x (simple k h)) =
      (mulRefl (walk L S x).1 (simple k h), sAct k h (walk L S x).2) := by
  have := foldl_wstep_map_sRoot k h S L hL x 0
  rw [sAct_zero] at this
  exact this

/-- Lemma 5(a) of PROOF.md: with `α` last, a path either avoids `α` or ends with the edge
`y s → y` of weight `ω(y s)`. -/
theorem pathSum_append_simple {K : Type*} [CommRing K] (z : K) {k : Fin n} {h : k.val + 1 < n}
    {L₁ : List (PosRoot n)} (hα : simple k h ∉ L₁) (x y : Perm n) (lam : Fin n → ℤ) :
    pathSum z (L₁ ++ [simple k h]) x y lam =
      pathSum z L₁ x y lam +
        z * pathSum z L₁ x (mulRefl y (simple k h))
          (lam - edgeWt (mulRefl y (simple k h)) (simple k h)) := by
  exact pathSum_append_single z hα x y lam

/-- Lemma 5(b) of PROOF.md: with `α` first, a path either avoids `α` or starts with the edge
`x → x s` of weight `ω(x)`. -/
theorem pathSum_cons_simple {K : Type*} [CommRing K] (z : K) {k : Fin n} {h : k.val + 1 < n}
    {L₁ : List (PosRoot n)} (hα : simple k h ∉ L₁) (x y : Perm n) (lam : Fin n → ℤ) :
    pathSum z (simple k h :: L₁) x y lam =
      pathSum z L₁ x y lam +
        z * pathSum z L₁ (mulRefl x (simple k h)) y (lam - edgeWt x (simple k h)) := by
  exact pathSum_cons_single z hα x y lam

/-- Lemma 5(c) of PROOF.md: `S ↦ s(S)` sends the `L₁`-walks from `x` to `y` of weight `λ`
bijectively to the `s(L₁)`-walks from `x s` to `y s` of weight `s λ` (by `mulRefl_sRoot`,
`edgeWt_sRoot`, `sRoot_injective`, `sAct_add`). -/
theorem pathSum_map_sRoot {K : Type*} [CommRing K] (z : K) {k : Fin n} {h : k.val + 1 < n}
    {L₁ : List (PosRoot n)} (hα : simple k h ∉ L₁) (x y : Perm n) (lam : Fin n → ℤ) :
    pathSum z (L₁.map (sRoot k h)) (mulRefl x (simple k h)) (mulRefl y (simple k h))
        (sAct k h lam) = pathSum z L₁ x y lam := by
  have hL : ∀ β ∈ L₁, β ≠ simple k h := fun β hβ e => hα (e ▸ hβ)
  have hT : (L₁.map (sRoot k h)).toFinset = L₁.toFinset.image (sRoot k h) := by
    ext γ; simp
  have hinv : ∀ T : Finset (PosRoot n), (T.image (sRoot k h)).image (sRoot k h) = T := by
    intro T
    rw [Finset.image_image]
    have : sRoot k h ∘ sRoot k h = id := funext (sRoot_sRoot k h)
    rw [this, Finset.image_id]
  have key : ∀ p : Perm n × (Fin n → ℤ),
      (mulRefl p.1 (simple k h), sAct k h p.2) =
        (mulRefl y (simple k h), sAct k h lam) ↔ p = (y, lam) := by
    intro p
    constructor
    · intro he
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      refine Prod.ext (mulRefl_inj _ e1) ?_
      rw [← sAct_sAct k h p.2, e2, sAct_sAct]
    · rintro rfl
      rfl
  unfold pathSum
  rw [hT]
  symm
  refine Finset.sum_nbij' (fun S => S.image (sRoot k h)) (fun S => S.image (sRoot k h))
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powerset] at hS ⊢
    exact Finset.image_subset_image hS
  · intro T hT'
    simp only [Finset.mem_powerset] at hT' ⊢
    have := Finset.image_subset_image (f := sRoot k h) hT'
    rwa [hinv] at this
  · intro S _
    exact hinv S
  · intro T _
    exact hinv T
  · intro S _
    rw [walk_map_sRoot k h hL, Finset.card_image_of_injective _ (sRoot_injective k h)]
    by_cases hW : walk L₁ S x = (y, lam)
    · rw [ite_eq_left hW, ite_eq_left ((key _).2 hW)]
    · rw [ite_eq_right hW, ite_eq_right (fun e => hW ((key _).1 e))]

/-- At `z = X`, the coefficient of `X^m` counts the label sets with `m` elements. -/
theorem coeff_pathSum {L : List (PosRoot n)} (hL : IsReflOrd L) (x y : Perm n)
    (lam : Fin n → ℤ) (m : ℕ) :
    (pathSum (Polynomial.X : Polynomial ℤ) L x y lam).coeff m = incCount L x y lam m := by
  exact coeff_pathSum_aux hL x y lam m

end TiltedCore
