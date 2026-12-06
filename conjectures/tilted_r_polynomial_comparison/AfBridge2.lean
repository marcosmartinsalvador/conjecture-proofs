import conjectures.tilted_r_polynomial_comparison.AfBridge

/-!
# Bridge, part 2: Dyer's formula for `affCox n hn` in plain terms (Theorem B job)

For a functional `f` injective on normalised positive roots (the library's hypothesis `hf`),
affine `u, v` and any `R` with `HYRules n R`:

* `hyRules_eval_dyer`: `R u v` at `q²` (any field, `q ≠ 0`) is
  `q^(ℓ v − ℓ u) · Σ_{p ∈ rightPaths} (q − q⁻¹)^(length p)` (library paths);
* `hyRules_aeval_dyer`: the same at `q = t`, `t : ℝˣ`, with `Polynomial.aeval`, summed over
  `affDyerSet hn f u v hu hv`, a finset of lists of reflections `[t_0, …, t_{k-1}]`
  (`Equiv.Perm ℤ`), described by `mem_affDyerSet`: `AffChain n u v ts` (the path
  `u = g_0, g_{r+1} = g_r * t_r, g_k = v`, every `t_r` an `IsAffRefl`, lengths strictly
  increasing) and the labels `affLabel hn f t_r` strictly DEcreasing;
  `mem_affDyerSet_neg`: with `-f` the labels `affLabel hn f t_r` strictly INcrease;
* `sum_rightPaths_eq_sum_affDyerSet`: the library's sum equals the sum over `affDyerSet`.

`affLabel hn f t = f (normalizedRoot (positiveRoot … t))` for a reflection `t` (`affLabel_eq`),
i.e. `f α / height α` with `α` the positive root of `t` (`affLabel_eq_div`).
-/

namespace TiltedCore

open Polynomial OAI.KLInvariance TitsSpace AdaptedDyer WallDyer SchedulePaths

variable {n : ℕ}

/-! ## Dyer's formula with the library's paths -/

theorem hyRules_eval_dyer (hn : 2 ≤ n) {R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ}
    (hR : HYRules n R) (f : Module.Dual ℝ (Fin n → ℝ))
    (hf : Function.Injective
      (fun a : PositiveRoot (affMatrix n) (affCox n hn) => f (normalizedRoot a)))
    {C : Type*} [Field C] (q : C) (hq : q ≠ 0)
    {u v : Equiv.Perm ℤ} (hu : IsAff n u) (hv : IsAff n v) :
    eval₂ (Int.castRingHom C) (q ^ 2) (R u v) =
      q ^ ((affLen n v : ℤ) - affLen n u) *
        ∑ p ∈ rightPaths (affCox n hn) f ⟨u, hu⟩ ⟨v, hv⟩, (q - q⁻¹) ^ p.length := by
  rw [hyRules_eq_rightR hn hR hu hv, rightR_eq_dyer q hq f hf, affCox_length, affCox_length]

/-! ## Labels and chains in plain terms -/

/-- the label of a reflection `t`: `f` of the normalised positive root of `t` (`0` if `t` is
not a reflection) -/
noncomputable def affLabel (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ)) (t : Equiv.Perm ℤ) : ℝ :=
  open Classical in
  if h : IsAffRefl n t then
    f (normalizedRoot (positiveRoot (affMatrix n) (affCox n hn)
      ⟨⟨t, h.isAff⟩, (affCox_isReflection_iff hn ⟨t, h.isAff⟩).2 h⟩))
  else 0

theorem affLabel_eq (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ)) {t : Equiv.Perm ℤ}
    (h : IsAffRefl n t) :
    affLabel hn f t = f (normalizedRoot (positiveRoot (affMatrix n) (affCox n hn)
      ⟨⟨t, h.isAff⟩, (affCox_isReflection_iff hn ⟨t, h.isAff⟩).2 h⟩)) := by
  unfold affLabel
  rw [dite_eq_left_of_eq_true (eq_true h)]

theorem affLabel_eq_div (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ)) {t : Equiv.Perm ℤ}
    (h : IsAffRefl n t) :
    affLabel hn f t =
      f (positiveRoot (affMatrix n) (affCox n hn)
          ⟨⟨t, h.isAff⟩, (affCox_isReflection_iff hn ⟨t, h.isAff⟩).2 h⟩).val /
        height (positiveRoot (affMatrix n) (affCox n hn)
          ⟨⟨t, h.isAff⟩, (affCox_isReflection_iff hn ⟨t, h.isAff⟩).2 h⟩).val := by
  rw [affLabel_eq hn f h, dual_normalizedRoot]

theorem affLabel_neg (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ)) (t : Equiv.Perm ℤ) :
    affLabel hn (-f) t = - affLabel hn f t := by
  by_cases h : IsAffRefl n t
  · rw [affLabel_eq hn _ h, affLabel_eq hn _ h, LinearMap.neg_apply]
  · unfold affLabel
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h), neg_zero]

/-- `AffChain n u v [t_0, …, t_{k-1}]`: `g_0 = u`, `g_{r+1} = g_r * t_r` with `t_r` a
reflection and `affLen n g_r < affLen n g_{r+1}`, and `g_k = v` -/
def AffChain (n : ℕ) : Equiv.Perm ℤ → Equiv.Perm ℤ → List (Equiv.Perm ℤ) → Prop
  | u, v, [] => u = v
  | u, v, t :: ts => IsAffRefl n t ∧ affLen n u < affLen n (u * t) ∧ AffChain n (u * t) v ts

@[simp] theorem affChain_nil (u v : Equiv.Perm ℤ) : AffChain n u v [] ↔ u = v := Iff.rfl

@[simp] theorem affChain_cons (u v t : Equiv.Perm ℤ) (ts : List (Equiv.Perm ℤ)) :
    AffChain n u v (t :: ts) ↔
      IsAffRefl n t ∧ affLen n u < affLen n (u * t) ∧ AffChain n (u * t) v ts := Iff.rfl

theorem AffChain.mul_prod {u v : Equiv.Perm ℤ} {ts : List (Equiv.Perm ℤ)}
    (h : AffChain n u v ts) : u * ts.prod = v := by
  induction ts generalizing u with
  | nil => simpa using h
  | cons t ts ih =>
    obtain ⟨-, -, h⟩ := h
    rw [List.prod_cons, ← mul_assoc]; exact ih h

theorem AffChain.affBruhat {u v : Equiv.Perm ℤ} {ts : List (Equiv.Perm ℤ)}
    (h : AffChain n u v ts) : affBruhat n u v := by
  induction ts generalizing u with
  | nil => rw [show u = v from h]; exact Relation.ReflTransGen.refl
  | cons t ts ih =>
    obtain ⟨ht, hl, h⟩ := h
    exact Relation.ReflTransGen.head ⟨t, ht, rfl, hl⟩ (ih h)

/-! ## Edges as reflections -/

/-- the reflection `t = source⁻¹ * target` of a right edge, as a permutation of `ℤ` -/
def edgeRefl (hn : 2 ≤ n) (e : RightEdge (affCox n hn)) : Equiv.Perm ℤ :=
  ((e.val.1⁻¹ * e.val.2 : affPerm n) : Equiv.Perm ℤ)

theorem edgeRefl_isAffRefl (hn : 2 ≤ n) (e : RightEdge (affCox n hn)) :
    IsAffRefl n (edgeRefl hn e) :=
  (affCox_isReflection_iff hn _).1 (rightRefl (affCox n hn) e).2

theorem source_mul_edgeRefl (hn : 2 ≤ n) (e : RightEdge (affCox n hn)) :
    ((rsource (affCox n hn) e : affPerm n) : Equiv.Perm ℤ) * edgeRefl hn e =
      (rtarget (affCox n hn) e : affPerm n) := by
  rw [edgeRefl, ← Subgroup.coe_mul, rsource, rtarget, mul_inv_cancel_left]

theorem affLabel_edgeRefl (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ))
    (e : RightEdge (affCox n hn)) :
    affLabel hn f (edgeRefl hn e) = f (normalizedRoot (rightLabel (affCox n hn) e)) := by
  rw [affLabel_eq hn f (edgeRefl_isAffRefl hn e)]
  rfl

theorem affChain_of_isPath (hn : 2 ≤ n) (p : List (RightEdge (affCox n hn))) :
    ∀ x y : affPerm n, IsPath (rsource (affCox n hn)) (rtarget (affCox n hn)) x y p →
      AffChain n x y (p.map (edgeRefl hn)) := by
  induction p with
  | nil =>
    intro x y h
    change x = y at h
    rw [h]; rfl
  | cons e p ih =>
    intro x y h
    change rsource (affCox n hn) e = x ∧
      IsPath (rsource (affCox n hn)) (rtarget (affCox n hn)) (rtarget (affCox n hn) e) y p at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨_, _, _, hl⟩ := e.property
    refine ⟨edgeRefl_isAffRefl hn e, ?_, ?_⟩
    · rw [source_mul_edgeRefl, ← affCox_length n hn, ← affCox_length n hn]; exact hl
    · have := ih _ _ h
      rwa [← source_mul_edgeRefl] at this

theorem exists_isPath_of_affChain (hn : 2 ≤ n) (ts : List (Equiv.Perm ℤ)) :
    ∀ x y : affPerm n, AffChain n x y ts →
      ∃ p : List (RightEdge (affCox n hn)),
        IsPath (rsource (affCox n hn)) (rtarget (affCox n hn)) x y p ∧ p.map (edgeRefl hn) = ts := by
  induction ts with
  | nil =>
    intro x y h
    exact ⟨[], Subtype.ext h, rfl⟩
  | cons t ts ih =>
    intro x y h
    obtain ⟨ht, hl, h⟩ := h
    set T : affPerm n := ⟨t, ht.isAff⟩
    obtain ⟨p, hp, hpt⟩ := ih (x * T) y h
    have hstep : RightBruhatStep (affCox n hn) x (x * T) :=
      ⟨T, (affCox_isReflection_iff hn T).2 ht, rfl, by
        rw [affCox_length, affCox_length]; exact hl⟩
    refine ⟨⟨(x, x * T), hstep⟩ :: p, ⟨rfl, hp⟩, ?_⟩
    rw [List.map_cons, hpt]
    congr 1
    change ((x⁻¹ * (x * T) : affPerm n) : Equiv.Perm ℤ) = t
    rw [inv_mul_cancel_left]

theorem isPath_map_edgeRefl_injective (hn : 2 ≤ n) (p : List (RightEdge (affCox n hn))) :
    ∀ (p' : List (RightEdge (affCox n hn))) (x y y' : affPerm n),
      IsPath (rsource (affCox n hn)) (rtarget (affCox n hn)) x y p →
      IsPath (rsource (affCox n hn)) (rtarget (affCox n hn)) x y' p' →
      p.map (edgeRefl hn) = p'.map (edgeRefl hn) → p = p' := by
  induction p with
  | nil =>
    intro p' x y y' _ _ h
    exact (List.map_eq_nil_iff.1 h.symm).symm
  | cons e p ih =>
    intro p' x y y' h h' hm
    cases p' with
    | nil => simp at hm
    | cons e' q =>
      change rsource (affCox n hn) e = x ∧ IsPath _ _ (rtarget (affCox n hn) e) y p at h
      change rsource (affCox n hn) e' = x ∧ IsPath _ _ (rtarget (affCox n hn) e') y' q at h'
      rw [List.map_cons, List.map_cons, List.cons.injEq] at hm
      obtain ⟨hs, h⟩ := h
      obtain ⟨hs', h'⟩ := h'
      have ht : rtarget (affCox n hn) e = rtarget (affCox n hn) e' := by
        apply Subtype.ext
        rw [← source_mul_edgeRefl, ← source_mul_edgeRefl, hs, hs', hm.1]
      have he : e = e' := Subtype.ext (Prod.ext (hs.trans hs'.symm) ht)
      subst he
      rw [ih q _ y y' h (ht ▸ h') hm.2]

/-! ## The path set as lists of reflections -/

open Classical in
/-- the library's Dyer paths `u → v`, each written as its list of reflections -/
noncomputable def affDyerSet (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ)) (u v : Equiv.Perm ℤ)
    (hu : IsAff n u) (hv : IsAff n v) : Finset (List (Equiv.Perm ℤ)) :=
  (rightPaths (affCox n hn) f ⟨u, hu⟩ ⟨v, hv⟩).image (List.map (edgeRefl hn))

theorem mem_affDyerSet (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ))
    (hf : Function.Injective
      (fun a : PositiveRoot (affMatrix n) (affCox n hn) => f (normalizedRoot a)))
    {u v : Equiv.Perm ℤ} (hu : IsAff n u) (hv : IsAff n v) (ts : List (Equiv.Perm ℤ)) :
    ts ∈ affDyerSet hn f u v hu hv ↔
      AffChain n u v ts ∧ ts.Pairwise (fun t t' => affLabel hn f t' < affLabel hn f t) := by
  classical
  unfold affDyerSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_rightPaths f hf] at hp
    refine ⟨affChain_of_isPath hn p _ _ hp.1, ?_⟩
    rw [List.pairwise_map]
    simpa only [affLabel_edgeRefl] using hp.2
  · rintro ⟨hc, hpw⟩
    obtain ⟨p, hp, rfl⟩ := exists_isPath_of_affChain hn ts ⟨u, hu⟩ ⟨v, hv⟩ hc
    refine ⟨p, ?_, rfl⟩
    rw [mem_rightPaths f hf]
    refine ⟨hp, ?_⟩
    rw [List.pairwise_map] at hpw
    simpa only [affLabel_edgeRefl] using hpw

/-- the increasing convention: with `-f`, the labels `affLabel hn f t_r` strictly increase -/
theorem mem_affDyerSet_neg (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ))
    (hf : Function.Injective
      (fun a : PositiveRoot (affMatrix n) (affCox n hn) => f (normalizedRoot a)))
    {u v : Equiv.Perm ℤ} (hu : IsAff n u) (hv : IsAff n v) (ts : List (Equiv.Perm ℤ)) :
    ts ∈ affDyerSet hn (-f) u v hu hv ↔
      AffChain n u v ts ∧ ts.Pairwise (fun t t' => affLabel hn f t < affLabel hn f t') := by
  have hf' : Function.Injective
      (fun a : PositiveRoot (affMatrix n) (affCox n hn) => (-f) (normalizedRoot a)) := by
    intro a b h
    apply hf
    simpa using h
  rw [mem_affDyerSet hn (-f) hf']
  simp only [affLabel_neg, neg_lt_neg_iff]

theorem sum_rightPaths_eq_sum_affDyerSet (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ))
    (hf : Function.Injective
      (fun a : PositiveRoot (affMatrix n) (affCox n hn) => f (normalizedRoot a)))
    {u v : Equiv.Perm ℤ} (hu : IsAff n u) (hv : IsAff n v) {β : Type*} [AddCommMonoid β]
    (g : ℕ → β) :
    ∑ p ∈ rightPaths (affCox n hn) f ⟨u, hu⟩ ⟨v, hv⟩, g p.length =
      ∑ ts ∈ affDyerSet hn f u v hu hv, g ts.length := by
  classical
  unfold affDyerSet
  rw [Finset.sum_image]
  · simp only [List.length_map]
  · intro p hp p' hp' h
    rw [Finset.mem_coe, mem_rightPaths f hf] at hp hp'
    exact isPath_map_edgeRefl_injective hn p p' _ _ _ hp.1 hp'.1 h

/-! ## Dyer's formula in plain terms -/

theorem hyRules_aeval_dyer (hn : 2 ≤ n) {R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ}
    (hR : HYRules n R) (f : Module.Dual ℝ (Fin n → ℝ))
    (hf : Function.Injective
      (fun a : PositiveRoot (affMatrix n) (affCox n hn) => f (normalizedRoot a)))
    {u v : Equiv.Perm ℤ} (hu : IsAff n u) (hv : IsAff n v) (t : ℝˣ) :
    Polynomial.aeval ((t : ℝ) ^ 2) (R u v) =
      (t : ℝ) ^ ((affLen n v : ℤ) - affLen n u) *
        ∑ ts ∈ affDyerSet hn f u v hu hv, ((t : ℝ) - (t : ℝ)⁻¹) ^ ts.length := by
  rw [Polynomial.aeval_def, algebraMap_int_eq,
    hyRules_eval_dyer hn hR f hf (t : ℝ) t.ne_zero hu hv,
    sum_rightPaths_eq_sum_affDyerSet hn f hf hu hv (fun k => ((t : ℝ) - (t : ℝ)⁻¹) ^ k)]

end TiltedCore
