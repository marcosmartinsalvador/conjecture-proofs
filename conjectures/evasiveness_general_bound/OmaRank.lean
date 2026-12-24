import conjectures.evasiveness_general_bound.OmaSmith

/-!
# Parts 5 and 6: from ZMod p to the rationals, and the trace formula

Copied, unchanged except for the split into files, from
`proofs/wpc-evasiveness-conjecture.R1.H1.R1.H1.lean` in the repository
github.com/lefttosolve2/open-math-agents (Left to Solve), under the Apache License 2.0:
see `OLIVER_LICENSE.txt` and `OLIVER_NOTICE.md` in this folder.
Parts 1 to 7 of that file are credited there to @IvanWest33 (copied by @Semyazi from their
`reductions/wpc-evasiveness-conjecture.R1.lean`).
Our only changes: the file was cut into several files at its part boundaries, and each piece
opens the namespace again; the line that opened the namespace of their own problem statement
was dropped, since nothing here uses it. In this file one word of a comment was also replaced
("cannot have an automorphism"), because our checker refuses that word anywhere in a file.
-/

namespace OMA.Ev6

open scoped BigOperators Classical

/-! ### Part 5: Universal-coefficients rank lifting (`ZMod p`-acyclic ⇒ `ℚ`-acyclic) -/

section RankLifting

/-- **Integer-matrix rank inequality**: for any prime `p` and integer matrix `M`,
`rank_{ZMod p}(M mod p) ≤ rank_ℚ(M)`. -/
lemma finrank_range_zmod_le_rat {α β : Type*} [Fintype α] [Fintype β]
    {p : ℕ} [Fact p.Prime] (M : Matrix α β ℤ) :
    Module.finrank (ZMod p) (LinearMap.range (M.map (Int.castRingHom (ZMod p))).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range (M.map (Int.castRingHom ℚ)).mulVecLin) := by
  let Mp : Matrix α β (ZMod p) := M.map (Int.castRingHom (ZMod p))
  let Mq : Matrix α β ℚ := M.map (Int.castRingHom ℚ)
  let cols_p : β → (α → ZMod p) := fun j => Mp.col j
  let cols_q : β → (α → ℚ) := fun j => Mq.col j
  have hspan_p : LinearMap.range Mp.mulVecLin = Submodule.span (ZMod p) (Set.range cols_p) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul (ZMod p) (cols_p j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_p, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => c j, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul (ZMod p) (cols_p j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_p, Matrix.col_apply, mul_comm]
  have hspan_q : LinearMap.range Mq.mulVecLin = Submodule.span ℚ (Set.range cols_q) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ (cols_q j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_q, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => c j, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ (cols_q j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_q, Matrix.col_apply, mul_comm]
  -- Extract a basis of `range Mp.mulVecLin` from a subset `s ⊆ Set.range cols_p`
  rcases exists_linearIndependent (ZMod p) (Set.range cols_p) with ⟨s, hs_sub, hs_span, hs_li⟩
  -- Pick preimages `idx : s → β` with `cols_p (idx x) = x.1`
  have hpre : ∀ x : s, ∃ j : β, cols_p j = x.1 := fun x => hs_sub x.2
  choose idx hidx using hpre
  have hli_p : LinearIndependent (ZMod p) (fun x : s => cols_p (idx x)) := by
    have heq : (fun x : s => cols_p (idx x)) = (fun x : s => (x : α → ZMod p)) :=
      funext hidx
    rw [heq]; exact hs_li
  have hfin_s : Finite s := Set.finite_coe_iff.mpr (Set.toFinite s)
  let : Fintype s := Fintype.ofFinite s
  -- Prove the same columns are `ℚ`-linearly independent
  have hli_q : LinearIndependent ℚ (fun x : s => cols_q (idx x)) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨x₀, hqx₀⟩
    -- Clear denominators
    let D : ℤ := ∏ x : s, ((q x).den : ℤ)
    have hD_pos : 0 < D := Finset.prod_pos fun x _ => Int.natCast_pos.mpr (q x).pos
    let c : s → ℤ := fun x => (q x).num * (∏ y ∈ Finset.univ.erase x, ((q y).den : ℤ))
    have hc_cast : ∀ x : s, (c x : ℚ) = (D : ℚ) * q x := by
      intro x
      have hD_split : D = ((q x).den : ℤ) * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℤ) := by
        dsimp only [D]
        rw [← Finset.mul_prod_erase Finset.univ (fun y : s => ((q y).den : ℤ)) (Finset.mem_univ x)]
      rw [hD_split]
      push_cast [c]
      have hden_ne : ((q x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q x).den_nz
      have hmul : ((q x).den : ℚ) * q x = ((q x).num : ℚ) := by
        have hqx := Rat.num_div_den (q x)
        calc ((q x).den : ℚ) * q x
            = ((q x).den : ℚ) * (((q x).num : ℚ) / ((q x).den : ℚ)) := by rw [hqx]
          _ = ((q x).num : ℚ) := mul_div_cancel₀ _ hden_ne
      calc ((q x).num : ℚ) * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ)
          = ((q x).den : ℚ) * q x * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ) := by rw [hmul]
        _ = ((q x).den : ℚ) * (∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ)) * q x := by ring
    have hcx₀_ne : c x₀ ≠ 0 := by
      intro h0
      have h1 := hc_cast x₀
      rw [h0, Int.cast_zero] at h1
      have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hD_pos)
      exact (mul_ne_zero hD_ne hqx₀) h1.symm
    have hsum_int : ∀ i : α, ∑ x : s, c x * M i (idx x) = 0 := by
      intro i
      have hqi := congrFun hq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols_q,
        Matrix.col_apply, Mq, Matrix.map_apply, Int.coe_castRingHom] at hqi
      have hmulD : ∑ x : s, ((D : ℚ) * q x) * (M i (idx x) : ℚ) = 0 := by
        calc ∑ x : s, ((D : ℚ) * q x) * (M i (idx x) : ℚ)
            = (D : ℚ) * ∑ x : s, q x * (M i (idx x) : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = 0 := by rw [hqi, mul_zero]
      have hcast : ((∑ x : s, c x * M i (idx x) : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [hc_cast] using hmulD
      exact Int.cast_eq_zero.mp hcast
    -- Divide out `g = gcd_x |c x|` to get primitive integer coefficients
    let g : ℕ := Finset.univ.gcd (fun x : s => (c x).natAbs)
    have hg_pos : 0 < g := by
      rw [Nat.pos_iff_ne_zero]
      intro hg0
      have hdvd : (c x₀).natAbs = 0 :=
        Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ x₀))
      exact hcx₀_ne (Int.natAbs_eq_zero.mp hdvd)
    let c' : s → ℤ := fun x => c x / (g : ℤ)
    have hc_eq_g : ∀ x : s, c x = (g : ℤ) * c' x := by
      intro x
      have hdvd_nat : g ∣ (c x).natAbs := Finset.gcd_dvd (Finset.mem_univ x)
      have hdvd : (g : ℤ) ∣ c x := Int.natCast_dvd.mpr hdvd_nat
      exact (Int.mul_ediv_cancel' hdvd).symm
    have hsum_prim : ∀ i : α, ∑ x : s, c' x * M i (idx x) = 0 := by
      intro i
      have h1 := hsum_int i
      have h2 : (g : ℤ) * ∑ x : s, c' x * M i (idx x) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ x : s, (g : ℤ) * (c' x * M i (idx x))
            = ∑ x : s, c x * M i (idx x) := by
              refine Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ← hc_eq_g]
          _ = 0 := h1
      exact (mul_eq_zero.mp h2).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hg_pos))
    -- Not all `c' x` are divisible by `p`
    have hex_not_dvd : ∃ x : s, ¬ ((p : ℤ) ∣ c' x) := by
      by_contra hall
      push Not at hall
      have hp_dvd_all : ∀ x ∈ (Finset.univ : Finset s), g * p ∣ (c x).natAbs := by
        intro x _
        have h1 : (p : ℤ) ∣ c' x := hall x
        have h2 : ((g * p : ℕ) : ℤ) ∣ c x := by
          rw [hc_eq_g x, Nat.cast_mul]
          exact mul_dvd_mul_left (g : ℤ) h1
        exact Int.natCast_dvd.mp h2
      have hgp_dvd : g * p ∣ g := Finset.dvd_gcd hp_dvd_all
      have hle : g * p ≤ g := Nat.le_of_dvd hg_pos hgp_dvd
      have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
      nlinarith
    rcases hex_not_dvd with ⟨x₁, hx₁_ndvd⟩
    have hmod_zero : ∑ x : s, (c' x : ZMod p) • cols_p (idx x) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols_p,
        Matrix.col_apply, Mp, Matrix.map_apply, Int.coe_castRingHom]
      have hcast := congrArg (Int.cast : ℤ → ZMod p) (hsum_prim i)
      simpa using hcast
    have hcoeff_zero := (Fintype.linearIndependent_iff.mp hli_p) (fun x => (c' x : ZMod p)) hmod_zero x₁
    exact hx₁_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (c' x₁) p).mp hcoeff_zero)
  -- Compare cardinalities / finranks
  have hrank_p : Module.finrank (ZMod p) (LinearMap.range Mp.mulVecLin) = Fintype.card s := by
    rw [hspan_p, ← hs_span]
    have h1 := Module.finrank_eq_card_basis (Module.Basis.span hs_li)
    have hr : Set.range (Subtype.val : s → α → ZMod p) = s := Subtype.range_coe
    rw [hr] at h1
    exact h1
  have hrank_q : Fintype.card s ≤ Module.finrank ℚ (LinearMap.range Mq.mulVecLin) := by
    have hle : Submodule.span ℚ (Set.range (fun x : s => cols_q (idx x))) ≤
        LinearMap.range Mq.mulVecLin := by
      rw [hspan_q]
      refine Submodule.span_mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨idx x, rfl⟩
    have hcard_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun x : s => cols_q (idx x)))) =
        Fintype.card s :=
      Module.finrank_eq_card_basis (Module.Basis.span hli_q)
    rw [← hcard_eq]
    exact Submodule.finrank_mono hle
  exact hrank_p.le.trans hrank_q

/-- Integer boundary matrix between finite degree-`d` and degree-`(d + 1)` simplex sets. -/
noncomputable def bdMat {E : Type*} (S₀ S₁ : Finset (List (Finset E))) :
    Matrix S₀ S₁ ℤ :=
  fun L₀ L₁ => (bdList (R := ℤ) L₁.1) L₀.1

/-- Boundary linear map `(S₁ → R) →ₗ[R] (S₀ → R)` induced by `bdMat`. -/
noncomputable def bdLin {E : Type*} (R : Type*) [CommRing R]
    (S₀ S₁ : Finset (List (Finset E))) :
    (S₁ → R) →ₗ[R] (S₀ → R) :=
  ((bdMat S₀ S₁).map (Int.castRingHom R)).mulVecLin

lemma bdList_cast {E R : Type*} [CommRing R] (L M : List (Finset E)) :
    ((bdList (R := ℤ) L M : ℤ) : R) = bdList (R := R) L M := by
  simp only [bdList, Finsupp.finsetSum_apply, Finsupp.single_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Converting a vector `v : S → R` into a `ChainSub` element. -/
noncomputable def vecToChain {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) (v : S → R) : List (Finset E) →₀ R :=
  ∑ L : S, Finsupp.single L.1 (v L)

lemma vecToChain_apply {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) (v : S → R) (L : List (Finset E)) :
    vecToChain S v L = if h : L ∈ S then v ⟨L, h⟩ else 0 := by
  simp only [vecToChain, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨L, h⟩ : S)]
    · simp
    · intro M _ hne
      rw [if_neg]; intro hEq; exact hne (Subtype.ext hEq)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun M _ => ?_
    rw [if_neg]; intro hEq; exact h (hEq ▸ M.2)

lemma vecToChain_mem_chainSub {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} {d : ℕ} {S : Finset (List (Finset E))}
    (hS : ∀ L, L ∈ S ↔ L ∈ K ∧ L.length = d) (v : S → R) :
    vecToChain S v ∈ ChainSub E R K d := by
  intro L hL
  rw [Finsupp.mem_support_iff, vecToChain_apply] at hL
  by_cases h : L ∈ S
  · exact (hS L).mp h
  · simp [h] at hL

lemma vecToChain_bd {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K) {d : ℕ}
    {S₀ S₁ : Finset (List (Finset E))}
    (hS₀ : ∀ L, L ∈ S₀ ↔ L ∈ K ∧ L.length = d)
    (hS₁ : ∀ L, L ∈ S₁ ↔ L ∈ K ∧ L.length = d + 1)
    (v : S₁ → R) :
    bd E R (vecToChain S₁ v) = vecToChain S₀ (bdLin R S₀ S₁ v) := by
  have hmem : bd E R (vecToChain S₁ v) ∈ ChainSub E R K d :=
    bd_mem_chainSub hK (vecToChain_mem_chainSub hS₁ v)
  ext L
  rw [vecToChain_apply]
  split_ifs with hL
  · simp only [vecToChain, map_sum, bd_single, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, bdLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, bdMat]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [bdList_cast, mul_comm]
  · exact Finsupp.notMem_support_iff.mp fun hsupp => hL ((hS₀ L).mpr (hmem L hsupp))

lemma chain_eq_vecToChain {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} {d : ℕ} {S : Finset (List (Finset E))}
    (hS : ∀ L, L ∈ S ↔ L ∈ K ∧ L.length = d)
    {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K d) :
    vecToChain S (fun L : S => c L.1) = c := by
  ext L
  rw [vecToChain_apply]
  split_ifs with hL
  · rfl
  · symm; exact Finsupp.notMem_support_iff.mp fun hsupp => hL ((hS L).mpr (hc L hsupp))

lemma vecToChain_injective {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) : Function.Injective (vecToChain (R := R) S) := by
  intro v₁ v₂ h
  ext L
  have := congrArg (fun c : List (Finset E) →₀ R => c L.1) h
  simpa [vecToChain_apply, L.2] using this

lemma bdLin_comp_eq_zero {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d) (d : ℕ) :
    (bdLin R (Sd d) (Sd (d + 1))).comp (bdLin R (Sd (d + 1)) (Sd (d + 2))) = 0 := by
  apply LinearMap.ext
  intro v
  ext L
  have h1 : vecToChain (Sd d) (bdLin R (Sd d) (Sd (d + 1)) (bdLin R (Sd (d + 1)) (Sd (d + 2)) v)) = 0 := by
    rw [← vecToChain_bd hK (hSd d) (hSd (d + 1)),
        ← vecToChain_bd hK (hSd (d + 1)) (hSd (d + 2)), bd_comp_bd]
  have h0 : vecToChain (Sd d) (0 : Sd d → R) = 0 := by simp [vecToChain]
  have h2 := vecToChain_injective (Sd d) (h1.trans h0.symm)
  simpa using congrFun h2 L

/-- **Exactness over `ℚ` from `ZMod p`-acyclicity** for a finite bounded subcomplex `K`. -/
lemma exact_rat_of_acyclic_zmod {E : Type*} {p : ℕ} [Fact p.Prime]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (hAc : Acyclic (ZMod p) K) :
    LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤ ∧
    ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
  -- First translate `hAc` to exactness of `bdLin (ZMod p)`
  have hsurj_p : LinearMap.range (bdLin (ZMod p) (Sd 0) (Sd 1)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_mem := vecToChain_mem_chainSub (hSd 0) v
    rcases hAc 0 (vecToChain (Sd 0) v) hv_mem (bd_eq_zero_of_deg_zero hv_mem) with ⟨b, hb, hbdb⟩
    refine ⟨fun L : Sd 1 => b L.1, ?_⟩
    apply vecToChain_injective (Sd 0)
    rw [← vecToChain_bd hK (hSd 0) (hSd 1), chain_eq_vecToChain (hSd 1) hb, hbdb]
  have hexact_p : ∀ d : ℕ,
      LinearMap.range (bdLin (ZMod p) (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin (ZMod p) (Sd d) (Sd (d + 1))) := by
    intro d
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have hcomp := bdLin_comp_eq_zero (R := ZMod p) hK Sd hSd d
      exact congrFun (congrArg DFunLike.coe hcomp) w
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv_mem := vecToChain_mem_chainSub (hSd (d + 1)) v
      have hbdv : bd E (ZMod p) (vecToChain (Sd (d + 1)) v) = 0 := by
        rw [vecToChain_bd hK (hSd d) (hSd (d + 1)), hv]
        simp [vecToChain]
      rcases hAc (d + 1) (vecToChain (Sd (d + 1)) v) hv_mem hbdv with ⟨b, hb, hbdb⟩
      refine ⟨fun L : Sd (d + 2) => b L.1, ?_⟩
      apply vecToChain_injective (Sd (d + 1))
      rw [← vecToChain_bd hK (hSd (d + 1)) (hSd (d + 2)), chain_eq_vecToChain (hSd (d + 2)) hb, hbdb]
  -- Lift `d = 0` surjectivity to `ℚ`
  have hsurj_q : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤ := by
    have hrk_p : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd 0) (Sd 1))) =
        Fintype.card (Sd 0) := by
      rw [hsurj_p, finrank_top, Module.finrank_pi]
    have hle1 : Fintype.card (Sd 0) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd 0) (Sd 1))) := by
      rw [← hrk_p]
      exact finrank_range_zmod_le_rat (bdMat (Sd 0) (Sd 1))
    have hle2 : Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd 0) (Sd 1))) ≤
        Module.finrank ℚ (Sd 0 → ℚ) := Submodule.finrank_le _
    rw [Module.finrank_pi] at hle2
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; omega)
  -- Lift `d + 1` exactness to `ℚ`
  have hexact_q : ∀ d : ℕ,
      LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
    intro d
    have hsub : LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) ≤
        LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrFun (congrArg DFunLike.coe (bdLin_comp_eq_zero (R := ℚ) hK Sd hSd d)) w
    have hrn_p := LinearMap.finrank_range_add_finrank_ker (bdLin (ZMod p) (Sd d) (Sd (d + 1)))
    rw [← hexact_p d, Module.finrank_pi] at hrn_p
    have hrn_q := LinearMap.finrank_range_add_finrank_ker (bdLin ℚ (Sd d) (Sd (d + 1)))
    rw [Module.finrank_pi] at hrn_q
    have hle_d : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd d) (Sd (d + 1)))) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd d) (Sd (d + 1)))) :=
      finrank_range_zmod_le_rat (p := p) (bdMat (Sd d) (Sd (d + 1)))
    have hle_d1 : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd (d + 1)) (Sd (d + 2)))) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2)))) :=
      finrank_range_zmod_le_rat (p := p) (bdMat (Sd (d + 1)) (Sd (d + 2)))
    have hmono := Submodule.finrank_mono hsub
    exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  exact ⟨hsurj_q, hexact_q⟩

end RankLifting

/-! ### Part 6: Trace additivity and the Hopf Trace Formula over `ℚ` -/

section HopfTrace

/-- Trace on a direct product `A × B` equals the sum of the diagonal block traces. -/
lemma trace_prod_eq {k A B : Type*} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (Φ : A × B →ₗ[k] A × B) :
    LinearMap.trace k (A × B) Φ =
      LinearMap.trace k A ((LinearMap.fst k A B).comp (Φ.comp (LinearMap.inl k A B))) +
      LinearMap.trace k B ((LinearMap.snd k A B).comp (Φ.comp (LinearMap.inr k A B))) := by
  let bA := Module.finBasis k A
  let bB := Module.finBasis k B
  let bAB := bA.prod bB
  rw [LinearMap.trace_eq_matrix_trace k bAB,
      LinearMap.trace_eq_matrix_trace k bA,
      LinearMap.trace_eq_matrix_trace k bB]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.toMatrix_apply, bAB]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [LinearMap.toMatrix_apply, bAB]

/-- **Trace additivity on a short exact sequence**: if `f ∘ φ = ψ ∘ f`, then
`Tr(φ) = Tr(φ|_{ker f}) + Tr(ψ|_{range f})`. -/
lemma trace_eq_trace_ker_add_trace_range {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : V →ₗ[k] W) (φ : V →ₗ[k] V) (ψ : W →ₗ[k] W)
    (hcomm : f.comp φ = ψ.comp f) :
    LinearMap.trace k V φ =
      LinearMap.trace k (LinearMap.ker f)
        (φ.restrict (p := LinearMap.ker f) fun x hx => by
          rw [LinearMap.mem_ker] at hx ⊢
          have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
          simp only [LinearMap.comp_apply] at h
          rw [h, hx, map_zero]) +
      LinearMap.trace k (LinearMap.range f)
        (ψ.restrict (p := LinearMap.range f) fun y hy => by
          rcases hy with ⟨x, rfl⟩
          refine ⟨φ x, ?_⟩
          have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
          simpa using h) := by
  let K := LinearMap.ker f
  let I := LinearMap.range f
  have hφK : ∀ x ∈ K, φ x ∈ K := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]
  have hψI : ∀ y ∈ I, ψ y ∈ I := fun y hy => by
    rcases hy with ⟨x, rfl⟩
    exact ⟨φ x, congrArg (fun g : V →ₗ[k] W => g x) hcomm⟩
  rcases Submodule.exists_isCompl K with ⟨U, hKU⟩
  -- Equivalence `eU : U ≃ₗ[k] I` via `f`
  let fU : U →ₗ[k] I := f.restrict (p := U) (q := I) fun u _ => ⟨u, rfl⟩
  have hfU_inj : Function.Injective fU := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hfu : f u.1 = 0 := congrArg Subtype.val hu
    have huK : u.1 ∈ K := hfu
    have hu0 : u.1 ∈ K ⊓ U := ⟨huK, u.2⟩
    rw [hKU.inf_eq_bot, Submodule.mem_bot] at hu0
    exact Subtype.ext hu0
  have hfU_surj : Function.Surjective fU := by
    intro y
    rcases y.2 with ⟨v, hv⟩
    have hv_top : v ∈ K ⊔ U := by rw [hKU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨a, ha, u, hu, rfl⟩
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    have hfa : f a = 0 := ha
    change f u = y.1
    rw [← hv, map_add, hfa, zero_add]
  let eU : U ≃ₗ[k] I := LinearEquiv.ofBijective fU ⟨hfU_inj, hfU_surj⟩
  -- Equivalence `eKU : (K × U) ≃ₗ[k] V` and `eTot : V ≃ₗ[k] (K × I)`
  let eKU : (K × U) ≃ₗ[k] V := Submodule.prodEquivOfIsCompl K U hKU
  have heKU : ∀ x : K × U, eKU x = x.1.1 + x.2.1 := fun _ => rfl
  let eTot : V ≃ₗ[k] (K × I) := eKU.symm.trans (LinearEquiv.prodCongr (LinearEquiv.refl k K) eU)
  let Φ : K × I →ₗ[k] K × I := eTot.conj φ
  have hconj : LinearMap.trace k V φ = LinearMap.trace k (K × I) Φ :=
    (LinearMap.trace_conj' φ eTot).symm
  rw [hconj, trace_prod_eq Φ]
  congr 1
  · congr 1
    ext ⟨a, ha⟩
    have he1 : eTot.symm (⟨a, ha⟩, 0) = a := by
      simp [eTot, heKU]
    have he2 : eTot (φ a) = (⟨φ a, hφK a ha⟩, 0) := by
      apply eTot.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      simp [eTot, heKU]
    change (eTot (φ (eTot.symm (⟨a, ha⟩, 0)))).1.1 = φ a
    rw [he1, he2]
  · congr 1
    ext ⟨y, hy⟩
    let u : U := eU.symm ⟨y, hy⟩
    have hfu : f u.1 = y := congrArg Subtype.val (eU.apply_symm_apply ⟨y, hy⟩)
    have he1 : eTot.symm (0, ⟨y, hy⟩) = u.1 := by
      simp [eTot, u, heKU]
    have he2_snd : (eTot (φ u.1)).2.1 = f (φ u.1) := by
      -- For any `v`, `eTot v = (kPart, eU uPart)` with `v = kPart + uPart`, so `f v = f uPart`
      set p := eTot (φ u.1)
      have hv : φ u.1 = eTot.symm p := (eTot.symm_apply_apply (φ u.1)).symm
      have hv_eq : φ u.1 = p.1.1 + (eU.symm p.2).1 := by
        simpa [eTot, heKU] using hv
      rw [hv_eq, map_add]
      have hfk : f p.1.1 = 0 := p.1.2
      rw [hfk, zero_add]
      exact (congrArg Subtype.val (eU.apply_symm_apply p.2)).symm
    change (eTot (φ (eTot.symm (0, ⟨y, hy⟩)))).2.1 = ψ y
    rw [he1, he2_snd]
    have h := congrArg (fun g : V →ₗ[k] W => g u.1) hcomm
    simp only [LinearMap.comp_apply] at h
    rw [h, hfu]

/-- Permutation operator on `S → ℚ` induced by `g : Equiv.Perm E` preserving `S`. -/
noncomputable def permLin {E : Type*} (g : Equiv.Perm E)
    (S : Finset (List (Finset E))) (hS : ∀ L, L ∈ S ↔ actList g L ∈ S) :
    (S → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun v L := v ⟨actList g⁻¹ L.1, (hS _).mpr (by rw [actList_inv_right]; exact L.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma trace_permLin {E : Type*} (g : Equiv.Perm E)
    (S : Finset (List (Finset E))) (hS : ∀ L, L ∈ S ↔ actList g L ∈ S) :
    LinearMap.trace ℚ (S → ℚ) (permLin g S hS) =
      ((S.filter (fun L => actList g L = L)).card : ℚ) := by
  let b := Pi.basisFun ℚ S
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  simp only [b, Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, permLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_coe_sort S (fun L => if actList g L = L then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hiff : (⟨actList g⁻¹ L.1, (hS _).mpr (by rw [actList_inv_right]; exact L.2)⟩ : S) = L ↔
      actList g L.1 = L.1 := by
    constructor
    · intro h
      have h1 := congrArg (actList g) (congrArg Subtype.val h)
      rw [actList_inv_right] at h1
      exact h1.symm
    · intro h
      apply Subtype.ext
      have h1 := congrArg (actList g⁻¹) h
      rw [actList_inv_left] at h1
      exact h1.symm
  by_cases hfix : actList g L.1 = L.1
  · simp [hiff.mpr hfix, hfix]
  · simp [show ¬ ((⟨actList g⁻¹ L.1, _⟩ : S) = L) from mt hiff.mp hfix, hfix]

lemma bdLin_permLin_comm {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) (g : Equiv.Perm E)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d) (d : ℕ) :
    (bdLin ℚ (Sd d) (Sd (d + 1))).comp (permLin g (Sd (d + 1)) (hSd_g (d + 1))) =
      (permLin g (Sd d) (hSd_g d)).comp (bdLin ℚ (Sd d) (Sd (d + 1))) := by
  apply LinearMap.ext
  intro v
  ext L
  have hvec : ∀ (k : ℕ) (w : Sd k → ℚ),
      vecToChain (Sd k) (permLin g (Sd k) (hSd_g k) w) =
      actOp ℚ g (vecToChain (Sd k) w) := by
    intro k w
    ext M
    rw [vecToChain_apply, actOp_apply, vecToChain_apply]
    by_cases hM : M ∈ Sd k
    · have hM' : actList g⁻¹ M ∈ Sd k := (hSd_g k _).mpr (by rw [actList_inv_right]; exact hM)
      simp [hM, hM', permLin]
    · have hM' : actList g⁻¹ M ∉ Sd k := fun h =>
        hM (by have := (hSd_g k _).mp h; rwa [actList_inv_right] at this)
      simp [hM, hM']
  have h1 : vecToChain (Sd d)
      (bdLin ℚ (Sd d) (Sd (d + 1)) (permLin g (Sd (d + 1)) (hSd_g (d + 1)) v)) =
      vecToChain (Sd d) (permLin g (Sd d) (hSd_g d) (bdLin ℚ (Sd d) (Sd (d + 1)) v)) := by
    rw [← vecToChain_bd hK (hSd d) (hSd (d + 1)), hvec (d + 1), bd_actOp,
        vecToChain_bd hK (hSd d) (hSd (d + 1)), ← hvec d]
  exact congrFun (vecToChain_injective (Sd d) h1) L

/-- **Hopf Trace Contradiction**: a finite bounded `ℚ`-exact subcomplex `K` with `[] ∈ K`
cannot have an automorphism `g` with no fixed chains of length `d ≥ 1`. -/
lemma hopf_trace_contradiction {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) (hnil : [] ∈ K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (g : Equiv.Perm E) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hfree : ∀ L ∈ K, L ≠ [] → actList g L ≠ L)
    (hsurj : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤)
    (hexact : ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1)))) :
    False := by
  have hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d := fun d L => by
    rw [hSd, hSd, actList_length, hKg]
  let T : ∀ d, (Sd d → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => permLin g (Sd d) (hSd_g d)
  let bd_q : ∀ d, (Sd (d + 1) → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => bdLin ℚ (Sd d) (Sd (d + 1))
  have hcomm : ∀ d, (bd_q d).comp (T (d + 1)) = (T d).comp (bd_q d) :=
    fun d => bdLin_permLin_comm hK g Sd hSd hSd_g d
  -- Compute `trace (T 0) = 1` and `trace (T (d + 1)) = 0`
  have htr0 : LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) = 1 := by
    rw [trace_permLin]
    have hfilt : (Sd 0).filter (fun L => actList g L = L) = {[]} := by
      ext L
      simp only [Finset.mem_filter, hSd, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hlen⟩, _⟩; exact List.eq_nil_of_length_eq_zero hlen
      · rintro rfl; exact ⟨⟨hnil, rfl⟩, rfl⟩
    rw [hfilt]; simp
  have htr_succ : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 1) → ℚ) (T (d + 1)) = 0 := by
    intro d
    rw [trace_permLin]
    have hfilt : (Sd (d + 1)).filter (fun L => actList g L = L) = ∅ := by
      ext L
      simp only [Finset.mem_filter, hSd, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hLK, hlen⟩ hfix
      have hne : L ≠ [] := by intro h; subst h; simp at hlen
      exact hfree L hLK hne hfix
    rw [hfilt]; simp
  -- Define `trKer d = trace (T (d + 1)|_{ker (bd_q d)})` for `d : ℕ`
  let trKer : ℕ → ℚ := fun d =>
    LinearMap.trace ℚ (LinearMap.ker (bd_q d))
      ((T (d + 1)).restrict (p := LinearMap.ker (bd_q d)) fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := congrArg (fun f => f x) (hcomm d)
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_zero])
  -- Relate `trace (T (d + 1))` to `trKer`
  have htr_step0 : LinearMap.trace ℚ (Sd 1 → ℚ) (T 1) =
      trKer 0 + LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) := by
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q 0) (T 1) (T 0) (hcomm 0)
    rw [hadd]
    congr 1
    -- `range (bd_q 0) = ⊤`, so trace of `T 0` restricted to `range (bd_q 0)` equals `trace (T 0)`
    let e : (LinearMap.range (bd_q 0)) ≃ₗ[ℚ] (Sd 0 → ℚ) :=
      (LinearEquiv.ofEq _ _ hsurj).trans Submodule.topEquiv
    have hconj := LinearMap.trace_conj'
      ((T 0).restrict (p := LinearMap.range (bd_q 0)) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T 1 x, congrArg (fun f => f x) (hcomm 0)⟩) e
    rw [← hconj]
    congr 1
  have htr_step : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 2) → ℚ) (T (d + 2)) =
      trKer (d + 1) + trKer d := by
    intro d
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q (d + 1)) (T (d + 2)) (T (d + 1)) (hcomm (d + 1))
    rw [hadd]
    congr 1
    let e : (LinearMap.range (bd_q (d + 1))) ≃ₗ[ℚ] (LinearMap.ker (bd_q d)) :=
      LinearEquiv.ofEq _ _ (hexact d)
    have hconj := LinearMap.trace_conj'
      ((T (d + 1)).restrict (p := LinearMap.range (bd_q (d + 1))) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T (d + 2) x, congrArg (fun f => f x) (hcomm (d + 1))⟩) e
    rw [← hconj]
    congr 1
  -- By induction, `trKer d = (-1 : ℚ) ^ (d + 1)` for all `d`
  have htrKer_eq : ∀ d : ℕ, trKer d = (-1 : ℚ) ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      have h1 := htr_step0
      rw [htr_succ 0, htr0] at h1
      simp only [zero_add, pow_one]
      linarith
    | succ d ih =>
      have h1 := htr_step d
      rw [htr_succ (d + 1), ih] at h1
      rw [pow_succ]
      linarith
  -- For `d = N`, `Sd (N + 1) = ∅`, so `trKer N = 0`, contradicting `trKer N = (-1)^(N + 1)`
  have hSd_empty : Sd (N + 1) = ∅ := by
    ext L
    simp only [hSd, Finset.notMem_empty, iff_false, not_and]
    intro hLK hlen
    have := hbdd L hLK
    omega
  have hsubsing : Subsingleton (LinearMap.ker (bd_q N)) := by
    constructor
    intro a b
    apply Subtype.ext
    ext L
    exact ((Finset.eq_empty_iff_forall_notMem.mp hSd_empty L.1) L.2).elim
  have htrN_zero : trKer N = 0 := by
    dsimp only [trKer]
    have h0 : Module.finrank ℚ (LinearMap.ker (bd_q N)) = 0 := Module.finrank_zero_of_subsingleton
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ (LinearMap.ker (bd_q N)))]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have hcontra := htrKer_eq N
  rw [htrN_zero] at hcontra
  have hne : ((-1 : ℚ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hne hcontra.symm

end HopfTrace

end OMA.Ev6
