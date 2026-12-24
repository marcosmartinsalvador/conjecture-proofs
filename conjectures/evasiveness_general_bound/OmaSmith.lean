import conjectures.evasiveness_general_bound.OmaTree

/-!
# Part 4: Smith theory over ZMod p

Copied, unchanged except for the split into files, from
`proofs/wpc-evasiveness-conjecture.R1.H1.R1.H1.lean` in the repository
github.com/lefttosolve2/open-math-agents (Left to Solve), under the Apache License 2.0:
see `OLIVER_LICENSE.txt` and `OLIVER_NOTICE.md` in this folder.
Parts 1 to 7 of that file are credited there to @IvanWest33 (copied by @Semyazi from their
`reductions/wpc-evasiveness-conjecture.R1.lean`).
Our only changes: the file was cut into several files at its part boundaries, and each piece
opens the namespace again; the line that opened the namespace of their own problem statement
was dropped, since nothing here uses it. In this file one lemma name was changed for our Mathlib (`Finsupp.mapDomain_apply` is
`Finsupp.mapDomain_apply_of_injective` there).
-/

namespace OMA.Ev6

open scoped BigOperators Classical

/-! ### Part 4: `𝔽_p`-Smith Theory for order-`p` permutation actions -/

section SmithTheory

variable {E : Type*}

/-- Action of a permutation `g` on faces `Finset E`. -/
def actFace (g : Equiv.Perm E) (A : Finset E) : Finset E :=
  A.map g.toEmbedding

/-- Action of a permutation `g` on chains `List (Finset E)`. -/
def actList (g : Equiv.Perm E) (L : List (Finset E)) : List (Finset E) :=
  L.map (actFace g)

lemma actFace_one (A : Finset E) : actFace (1 : Equiv.Perm E) A = A := by
  ext x
  simp only [actFace, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

lemma actFace_mul (g h : Equiv.Perm E) (A : Finset E) :
    actFace (g * h) A = actFace g (actFace h A) := by
  ext x
  simp only [actFace, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨h a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

lemma actList_one (L : List (Finset E)) : actList (1 : Equiv.Perm E) L = L := by
  simp only [actList]
  have hf : actFace (1 : Equiv.Perm E) = id := funext actFace_one
  rw [hf, List.map_id]

lemma actList_mul (g h : Equiv.Perm E) (L : List (Finset E)) :
    actList (g * h) L = actList g (actList h L) := by
  simp only [actList, List.map_map]
  refine List.map_congr_left fun A _ => actFace_mul g h A

lemma actList_inv_left (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g⁻¹ (actList g L) = L := by
  rw [← actList_mul, inv_mul_cancel, actList_one]

lemma actList_inv_right (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g (actList g⁻¹ L) = L := by
  rw [← actList_mul, mul_inv_cancel, actList_one]

lemma actList_injective (g : Equiv.Perm E) : Function.Injective (actList g) :=
  Function.LeftInverse.injective (actList_inv_left g)

lemma actList_length (g : Equiv.Perm E) (L : List (Finset E)) :
    (actList g L).length = L.length :=
  List.length_map _

lemma actList_eraseIdx (g : Equiv.Perm E) (L : List (Finset E)) (i : ℕ) :
    (actList g L).eraseIdx i = actList g (L.eraseIdx i) :=
  eraseIdx_map_eq (actFace g) L i

lemma actList_pow_fixed {g : Equiv.Perm E} {L : List (Finset E)}
    (hfix : actList g L = L) (n : ℕ) : actList (g ^ n) L = L := by
  induction n with
  | zero => simp [actList_one]
  | succ n ih => rw [pow_succ', actList_mul, ih, hfix]

lemma actList_pow_fixed_inv {g : Equiv.Perm E} {L : List (Finset E)}
    (hfix : actList g L = L) (n : ℕ) : actList (g ^ n)⁻¹ L = L := by
  have h := congrArg (actList (g ^ n)⁻¹) (actList_pow_fixed hfix n)
  rw [actList_inv_left] at h
  exact h.symm

/-- Induced linear operator on `List (Finset E) →₀ R`. -/
noncomputable def actOp (R : Type*) [CommRing R] (g : Equiv.Perm E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.lmapDomain R R (actList g)

lemma actOp_single {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (L : List (Finset E)) (r : R) :
    actOp R g (Finsupp.single L r) = Finsupp.single (actList g L) r :=
  Finsupp.mapDomain_single

lemma actOp_apply {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (c : List (Finset E) →₀ R) (M : List (Finset E)) :
    actOp R g c M = c (actList g⁻¹ M) := by
  have h := Finsupp.mapDomain_apply_of_injective (actList_injective g) c (actList g⁻¹ M)
  simpa [actOp, actList_inv_right] using h

lemma actOp_one {R : Type*} [CommRing R] :
    actOp R (1 : Equiv.Perm E) = LinearMap.id := by
  ext L; simp [actOp_single, actList_one]

lemma actOp_mul {R : Type*} [CommRing R] (g h : Equiv.Perm E)
    (c : List (Finset E) →₀ R) :
    actOp R (g * h) c = actOp R g (actOp R h c) := by
  ext M
  simp only [actOp_apply, mul_inv_rev, actList_mul]

lemma bd_actOp {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (c : List (Finset E) →₀ R) :
    bd E R (actOp R g c) = actOp R g (bd E R c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single L r =>
    rw [actOp_single, bd_single, bd_single, map_smul]
    congr 1
    unfold bdList
    rw [map_sum]
    refine Finset.sum_equiv (finCongr (actList_length g L)) (by simp) fun i _ => ?_
    rw [actOp_single, actList_eraseIdx]
    rfl

lemma actOp_mem_chainSub {R : Type*} [CommRing R] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K d) :
    actOp R g c ∈ ChainSub E R K d := by
  intro M hM
  rw [Finsupp.mem_support_iff, actOp_apply] at hM
  have hinv := hc (actList g⁻¹ M) (Finsupp.mem_support_iff.mpr hM)
  refine ⟨?_, by simpa [actList_length] using hinv.2⟩
  have := (hKg (actList g⁻¹ M)).mp hinv.1
  rwa [actList_inv_right] at this

lemma orbit_injective_of_ne {p : ℕ} [Fact p.Prime] {g : Equiv.Perm E}
    (hgp : g ^ p = 1) {L : List (Finset E)} (hne : actList g L ≠ L) :
    ∀ j₁ < p, ∀ j₂ < p, actList (g ^ j₁) L = actList (g ^ j₂) L → j₁ = j₂ := by
  intro j₁ hj₁ j₂ hj₂ heq
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this j₂ hj₂ j₁ hj₁ heq.symm (by omega)).symm
  by_contra hne_j
  have hdiff_pos : 0 < j₂ - j₁ := by omega
  have hdiff_lt : j₂ - j₁ < p := by omega
  have hfix_d : actList (g ^ (j₂ - j₁)) L = L := by
    have hmul : g ^ j₁ * g ^ (j₂ - j₁) = g ^ j₂ := by
      rw [← pow_add]; congr 1; omega
    have h1 := congrArg (actList (g ^ j₁)⁻¹) heq
    rw [actList_inv_left, ← actList_mul] at h1
    have h2 : (g ^ j₁)⁻¹ * g ^ j₂ = g ^ (j₂ - j₁) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h2] at h1
    exact h1.symm
  -- Since `0 < j₂ - j₁ < p` and `p` is prime, `(j₂ - j₁)` is invertible mod `p`
  have hz_ne : ((j₂ - j₁ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt
  let m : ℕ := (((j₂ - j₁ : ℕ) : ZMod p)⁻¹).val
  have hmod : ((j₂ - j₁) * m) % p = 1 := by
    have hmul_z : (((j₂ - j₁) * m : ℕ) : ZMod p) = 1 := by
      push_cast
      simp only [m, ZMod.natCast_zmod_val]
      exact mul_inv_cancel₀ hz_ne
    have h1 := congrArg ZMod.val hmul_z
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hgpow : g ^ ((j₂ - j₁) * m) = g := by
    have hdiv := Nat.div_add_mod ((j₂ - j₁) * m) p
    rw [hmod] at hdiv
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul, pow_one]
  have hfix1 : actList g L = L := by
    rw [← hgpow, pow_mul]
    exact actList_pow_fixed hfix_d m
  exact hne hfix1

lemma actList_pow_mod {p : ℕ} {g : Equiv.Perm E} (hgp : g ^ p = 1) (n : ℕ) :
    g ^ n = g ^ (n % p) := by
  have hdiv := Nat.div_add_mod n p
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul]

/-- `τ = 1 - g` on `ZMod p`-chains. -/
noncomputable def tauOp (p : ℕ) (g : Equiv.Perm E) :
    (List (Finset E) →₀ ZMod p) →ₗ[ZMod p] (List (Finset E) →₀ ZMod p) :=
  LinearMap.id - actOp (ZMod p) g

/-- `σ = 1 + g + ... + g^{p-1}` on `ZMod p`-chains. -/
noncomputable def sigmaOp (p : ℕ) (g : Equiv.Perm E) :
    (List (Finset E) →₀ ZMod p) →ₗ[ZMod p] (List (Finset E) →₀ ZMod p) :=
  ∑ j ∈ Finset.range p, actOp (ZMod p) (g ^ j)

lemma bd_tauOp (p : ℕ) (g : Equiv.Perm E) (c : List (Finset E) →₀ ZMod p) :
    bd E (ZMod p) (tauOp p g c) = tauOp p g (bd E (ZMod p) c) := by
  simp [tauOp, bd_actOp]

lemma bd_sigmaOp (p : ℕ) (g : Equiv.Perm E) (c : List (Finset E) →₀ ZMod p) :
    bd E (ZMod p) (sigmaOp p g c) = sigmaOp p g (bd E (ZMod p) c) := by
  simp only [sigmaOp, LinearMap.sum_apply, map_sum, bd_actOp]

lemma tauOp_mem_chainSub {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K) {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) :
    tauOp p g c ∈ ChainSub E (ZMod p) K d :=
  Submodule.sub_mem _ hc (actOp_mem_chainSub hKg hc)

lemma sigmaOp_mem_chainSub {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K) {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) :
    sigmaOp p g c ∈ ChainSub E (ZMod p) K d := by
  simp only [sigmaOp, LinearMap.sum_apply]
  have hKgn : ∀ n L, L ∈ K ↔ actList (g ^ n) L ∈ K := by
    intro n
    induction n with
    | zero => intro L; simp [actList_one]
    | succ n ih =>
      intro L
      rw [pow_succ', actList_mul, ← hKg, ih]
  refine Submodule.sum_mem _ fun j _ => actOp_mem_chainSub (hKgn j) hc

lemma actOp_sigmaOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    actOp (ZMod p) g (sigmaOp p g c) = sigmaOp p g c := by
  simp only [sigmaOp, LinearMap.sum_apply, map_sum]
  have h1 : ∀ j, actOp (ZMod p) g (actOp (ZMod p) (g ^ j) c) = actOp (ZMod p) (g ^ (j + 1)) c :=
    fun j => by rw [← actOp_mul, pow_succ']
  simp_rw [h1]
  cases p with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, actOp_one, LinearMap.id_apply, hgp]

lemma tauOp_sigmaOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    tauOp p g (sigmaOp p g c) = 0 := by
  simp [tauOp, actOp_sigmaOp hp hgp]

lemma sigmaOp_tauOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    sigmaOp p g (tauOp p g c) = 0 := by
  simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have hcomm : sigmaOp p g (actOp (ZMod p) g c) = actOp (ZMod p) g (sigmaOp p g c) := by
    simp only [sigmaOp, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← actOp_mul, ← actOp_mul, pow_mul_comm']
  rw [hcomm, actOp_sigmaOp hp hgp, sub_self]

lemma tauOp_apply_fixed {p : ℕ} {g : Equiv.Perm E} (c : List (Finset E) →₀ ZMod p)
    {L : List (Finset E)} (hfix : actList g L = L) :
    tauOp p g c L = 0 := by
  have hinv : actList g⁻¹ L = L := by
    have := congrArg (actList g⁻¹) hfix
    rw [actList_inv_left] at this
    exact this.symm
  simp [tauOp, actOp_apply, hinv]

lemma sigmaOp_apply_fixed {p : ℕ} {g : Equiv.Perm E} (c : List (Finset E) →₀ ZMod p)
    {L : List (Finset E)} (hfix : actList g L = L) :
    sigmaOp p g c L = 0 := by
  simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
    actList_pow_fixed_inv hfix, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

lemma fixed_eq_zero_of_eq_tau {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    {d : ℕ} {f u : List (Finset E) →₀ ZMod p}
    (hf : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d)
    (heq : f = tauOp p g u) : f = 0 := by
  ext L
  by_cases hL : L ∈ f.support
  · have hfix : actList g L = L := (hf L hL).1.2
    rw [heq, tauOp_apply_fixed u hfix]; rfl
  · exact Finsupp.notMem_support_iff.mp hL

lemma fixed_eq_zero_of_eq_sigma {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    {d : ℕ} {f u : List (Finset E) →₀ ZMod p}
    (hf : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d)
    (heq : f = sigmaOp p g u) : f = 0 := by
  ext L
  by_cases hL : L ∈ f.support
  · have hfix : actList g L = L := (hf L hL).1.2
    rw [heq, sigmaOp_apply_fixed u hfix]; rfl
  · exact Finsupp.notMem_support_iff.mp hL

/-- Orbit of `L` under `⟨g⟩` of order dividing `p`. -/
noncomputable def gOrb (p : ℕ) (g : Equiv.Perm E) (L : List (Finset E)) :
    Finset (List (Finset E)) :=
  (Finset.range p).image (fun j => actList (g ^ j) L)

lemma mem_gOrb_self {p : ℕ} (hp : 0 < p) (g : Equiv.Perm E) (L : List (Finset E)) :
    L ∈ gOrb p g L :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp [actList_one]⟩

lemma gOrb_eq_of_mem {p : ℕ} (hp : 0 < p) {g : Equiv.Perm E} (hgp : g ^ p = 1)
    {L M : List (Finset E)} (hM : M ∈ gOrb p g L) :
    gOrb p g M = gOrb p g L := by
  rcases Finset.mem_image.mp hM with ⟨j₀, hj₀, rfl⟩
  ext N
  simp only [gOrb, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + j₀) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← actList_mul, ← pow_add, ← actList_pow_mod hgp]
  · rintro ⟨j, hj, rfl⟩
    have hj₀lt : j₀ < p := Finset.mem_range.mp hj₀
    refine ⟨(j + (p - j₀)) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← actList_mul, ← pow_add]
    have hpow : g ^ ((j + (p - j₀)) % p + j₀) = g ^ j := by
      rw [actList_pow_mod hgp]
      have hmod : ((j + (p - j₀)) % p + j₀) % p = j % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j + (p - j₀) + j₀ = j + p := by omega
        rw [this, Nat.add_mod_right]
      rw [hmod, ← actList_pow_mod hgp]
    rw [hpow]

lemma ker_tau_decomp {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) (htau : tauOp p g c = 0) :
    ∃ f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d,
      ∃ u ∈ ChainSub E (ZMod p) K d, c = f + sigmaOp p g u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : List (Finset E) →₀ ZMod p := c.filter (fun L => actList g L = L)
  let cf : List (Finset E) →₀ ZMod p := c - f
  have hf_mem : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d := by
    intro L hL
    have hne : f L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases hfix : actList g L = L
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show f L = c L from Finsupp.filter_apply_pos _ _ hfix] at hne
      exact ⟨⟨(hc L hcL).1, hfix⟩, (hc L hcL).2⟩
    · exact absurd (Finsupp.filter_apply_neg _ _ hfix) hne
  have hcf_mem : cf ∈ ChainSub E (ZMod p) K d :=
    Submodule.sub_mem _ hc (fun L hL => ⟨(hf_mem L hL).1.1, (hf_mem L hL).2⟩)
  have hcf_free : ∀ L ∈ cf.support, actList g L ≠ L := by
    intro L hL hfix
    have h0 : cf L = 0 := by
      change c L - f L = 0
      rw [show f L = c L from Finsupp.filter_apply_pos _ _ hfix, sub_self]
    exact (Finsupp.mem_support_iff.mp hL) h0
  have hcf_inv : ∀ L, cf (actList g L) = cf L := by
    have htf : tauOp p g f = 0 := by
      ext L
      by_cases hfix : actList g L = L
      · exact tauOp_apply_fixed f hfix
      · have h1 : f L = 0 := Finsupp.filter_apply_neg _ _ hfix
        have hfix' : actList g (actList g⁻¹ L) ≠ actList g⁻¹ L := by
          intro h; apply hfix
          have := congrArg (actList g) h
          rwa [actList_inv_right] at this
        have h2 : f (actList g⁻¹ L) = 0 := Finsupp.filter_apply_neg _ _ hfix'
        simp [tauOp, actOp_apply, h1, h2]
    have htcf : tauOp p g cf = 0 := by simp [cf, htau, htf]
    intro L
    have h0 := congrArg (fun x : List (Finset E) →₀ ZMod p => x (actList g L)) htcf
    simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply, Finsupp.sub_apply, actOp_apply,
      actList_inv_left, Finsupp.zero_apply, sub_eq_zero] at h0
    exact h0
  have hcf_pow : ∀ j L, cf (actList (g ^ j) L) = cf L := by
    intro j
    induction j with
    | zero => intro L; simp [actList_one]
    | succ j ih => intro L; rw [pow_succ', actList_mul, hcf_inv, ih]
  let orbs : Finset (Finset (List (Finset E))) := cf.support.image (gOrb p g)
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
    exact ⟨L, mem_gOrb_self hp g L⟩
  let rep : Finset (List (Finset E)) → List (Finset E) := fun O =>
    if h : O.Nonempty then h.choose else []
  have hrep_mem : ∀ O ∈ orbs, rep O ∈ O := fun O hO => by
    simp only [rep, dif_pos (horb_ne O hO)]
    exact (horb_ne O hO).choose_spec
  let u : List (Finset E) →₀ ZMod p :=
    ∑ O ∈ orbs, Finsupp.single (rep O) (cf (rep O))
  have hu_mem : u ∈ ChainSub E (ZMod p) K d := by
    refine Submodule.sum_mem _ fun O hO => ?_
    rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
    rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
    change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
    rw [← hrep_eq]
    have hKgn : ∀ n M, M ∈ K ↔ actList (g ^ n) M ∈ K := by
      intro n
      induction n with
      | zero => intro M; simp [actList_one]
      | succ n ih => intro M; rw [pow_succ', actList_mul, ← hKg, ih]
    exact single_mem_chainSub ((hKgn j L).mp (hcf_mem L hLsupp).1)
      (by rw [actList_length]; exact (hcf_mem L hLsupp).2)
  have hsig_u : sigmaOp p g u = cf := by
    ext M
    simp only [u, map_sum, Finsupp.finsetSum_apply, sigmaOp, LinearMap.sum_apply,
      actOp_single, Finsupp.single_apply]
    by_cases hM : M ∈ cf.support
    · let OM := gOrb p g M
      have hOM_mem : OM ∈ orbs := Finset.mem_image.mpr ⟨M, hM, rfl⟩
      have hrep_in_OM : rep OM ∈ OM := hrep_mem OM hOM_mem
      have hOM_eq : gOrb p g (rep OM) = OM := gOrb_eq_of_mem hp hgp hrep_in_OM
      have hM_in_rep : M ∈ gOrb p g (rep OM) := by rw [hOM_eq]; exact mem_gOrb_self hp g M
      rcases Finset.mem_image.mp hM_in_rep with ⟨j₀, hj₀, hMj₀⟩
      have hrep_free : actList g (rep OM) ≠ rep OM := by
        intro hfix
        have := actList_pow_fixed hfix j₀
        rw [hMj₀] at this
        rw [← this] at hfix
        exact hcf_free M hM hfix
      -- Only `O = OM` and `j = j₀` contribute
      rw [Finset.sum_eq_single OM]
      · rw [Finset.sum_eq_single j₀]
        · simp only [hMj₀, ↓reduceIte]
          rw [← hMj₀, hcf_pow]
        · intro j hj hne
          rw [if_neg]
          intro heq
          apply hne
          exact orbit_injective_of_ne hgp hrep_free j (Finset.mem_range.mp hj)
            j₀ (Finset.mem_range.mp hj₀) (heq.trans hMj₀.symm)
        · intro hj₀'; exact absurd hj₀ hj₀'
      · intro O hO hne
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        intro heq
        apply hne
        have hM_in_O : M ∈ gOrb p g (rep O) := Finset.mem_image.mpr ⟨j, hj, heq⟩
        have h1 : gOrb p g M = gOrb p g (rep O) := gOrb_eq_of_mem hp hgp hM_in_O
        rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
        have h2 : gOrb p g (rep (gOrb p g L)) = gOrb p g L := gOrb_eq_of_mem hp hgp (hrep_mem _ hO)
        exact h2.symm.trans h1.symm
      · intro hOM'; exact absurd hOM_mem hOM'
    · have hcfM : cf M = 0 := Finsupp.notMem_support_iff.mp hM
      rw [hcfM]
      refine Finset.sum_eq_zero fun O hO => Finset.sum_eq_zero fun j hj => ?_
      split_ifs with heq
      · rw [← heq, hcf_pow] at hcfM
        exact hcfM
      · rfl
  refine ⟨f, hf_mem, u, hu_mem, ?_⟩
  rw [hsig_u]
  simp [cf]

lemma ker_sigma_decomp {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) (hsig : sigmaOp p g c = 0) :
    ∃ f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d,
      ∃ u ∈ ChainSub E (ZMod p) K d, c = f + tauOp p g u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : List (Finset E) →₀ ZMod p := c.filter (fun L => actList g L = L)
  let cf : List (Finset E) →₀ ZMod p := c - f
  have hf_mem : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d := by
    intro L hL
    have hne : f L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases hfix : actList g L = L
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show f L = c L from Finsupp.filter_apply_pos _ _ hfix] at hne
      exact ⟨⟨(hc L hcL).1, hfix⟩, (hc L hcL).2⟩
    · exact absurd (Finsupp.filter_apply_neg _ _ hfix) hne
  have hcf_mem : cf ∈ ChainSub E (ZMod p) K d :=
    Submodule.sub_mem _ hc (fun L hL => ⟨(hf_mem L hL).1.1, (hf_mem L hL).2⟩)
  have hcf_free : ∀ L ∈ cf.support, actList g L ≠ L := by
    intro L hL hfix
    have h0 : cf L = 0 := by
      change c L - f L = 0
      rw [show f L = c L from Finsupp.filter_apply_pos _ _ hfix, sub_self]
    exact (Finsupp.mem_support_iff.mp hL) h0
  have hsf : sigmaOp p g f = 0 := by
    ext L
    by_cases hfix : actList g L = L
    · exact sigmaOp_apply_fixed f hfix
    · simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
        Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne' : actList g (actList (g ^ j)⁻¹ L) ≠ actList (g ^ j)⁻¹ L := by
        intro h; apply hfix
        have h1 := congrArg (actList (g ^ j)) h
        have hcg : g ^ j * g = g * g ^ j := by rw [← pow_succ, pow_succ']
        rw [← actList_mul, ← actList_mul, hcg, mul_assoc, mul_inv_cancel,
          mul_one, actList_inv_right] at h1
        exact h1
      exact Finsupp.filter_apply_neg _ _ hne'
  have hscf : sigmaOp p g cf = 0 := by simp [cf, hsig, hsf]
  have hsum_orb_zero : ∀ x : List (Finset E),
      (∑ j ∈ Finset.range p, cf (actList (g ^ j) x)) = 0 := by
    intro x
    have h0 := congrArg (fun y : List (Finset E) →₀ ZMod p => y x) hscf
    simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
      Finsupp.zero_apply] at h0
    have hbij : (∑ j ∈ Finset.range p, cf (actList (g ^ j) x)) =
        ∑ j ∈ Finset.range p, cf (actList (g ^ j)⁻¹ x) := by
      refine Finset.sum_bij (fun j _ => (p - j) % p) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        by_cases hz1 : j₁ = 0 <;> by_cases hz2 : j₂ = 0
        · omega
        · subst hz1; simp only [Nat.sub_zero, Nat.mod_self] at heq
          have : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
          omega
        · subst hz2; simp only [Nat.sub_zero, Nat.mod_self] at heq
          have : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
          omega
        · have hlt1 : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
          have hlt2 : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
          omega
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        refine ⟨(p - k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
        by_cases hkz : k = 0
        · subst hkz; simp
        · have h1 : (p - k) % p = p - k := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : p - (p - k) = k := by omega
          rw [h2, Nat.mod_eq_of_lt hklt]
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        congr 2
        have hinv_eq : (g ^ ((p - j) % p))⁻¹ = g ^ j := by
          rw [inv_eq_iff_mul_eq_one, ← pow_add, actList_pow_mod hgp]
          have hmod : ((p - j) % p + j) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : p - j + j = p := by omega
            rw [this, Nat.mod_self]
          rw [hmod, pow_zero]
        rw [hinv_eq]
    rw [hbij, h0]
  let orbs : Finset (Finset (List (Finset E))) := cf.support.image (gOrb p g)
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
    exact ⟨L, mem_gOrb_self hp g L⟩
  let rep : Finset (List (Finset E)) → List (Finset E) := fun O =>
    if h : O.Nonempty then h.choose else []
  have hrep_mem : ∀ O ∈ orbs, rep O ∈ O := fun O hO => by
    simp only [rep, dif_pos (horb_ne O hO)]
    exact (horb_ne O hO).choose_spec
  let uOrb : List (Finset E) → (List (Finset E) →₀ ZMod p) := fun x =>
    ∑ m ∈ Finset.range p,
      Finsupp.single (actList (g ^ m) x)
        (∑ i ∈ Finset.range (m + 1), cf (actList (g ^ i) x))
  let u : List (Finset E) →₀ ZMod p := ∑ O ∈ orbs, uOrb (rep O)
  have hu_mem : u ∈ ChainSub E (ZMod p) K d := by
    refine Submodule.sum_mem _ fun O hO => Submodule.sum_mem _ fun m _ => ?_
    rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
    rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
    change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
    rw [← hrep_eq, ← actList_mul, ← pow_add]
    have hKgn : ∀ n M, M ∈ K ↔ actList (g ^ n) M ∈ K := by
      intro n
      induction n with
      | zero => intro M; simp [actList_one]
      | succ n ih => intro M; rw [pow_succ', actList_mul, ← hKg, ih]
    exact single_mem_chainSub ((hKgn (m + j) L).mp (hcf_mem L hLsupp).1)
      (by rw [actList_length]; exact (hcf_mem L hLsupp).2)
  -- Evaluate `tauOp p g (uOrb x)` for any free point `x`
  have htau_uOrb : ∀ x : List (Finset E), actList g x ≠ x →
      tauOp p g (uOrb x) = ∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ m) x) (cf (actList (g ^ m) x)) := by
    intro x hxfree
    let a : ℕ → ZMod p := fun m => ∑ i ∈ Finset.range (m + 1), cf (actList (g ^ i) x)
    have hap : a (p - 1) = 0 := by
      simp only [a]
      have : p - 1 + 1 = p := by omega
      rw [this, hsum_orb_zero x]
    have h1 : tauOp p g (uOrb x) =
        (∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ m) x) (a m)) -
        (∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ (m + 1)) x) (a m)) := by
      simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply]
      dsimp only [uOrb, a]
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [actOp_single, ← actList_mul, pow_succ']
    rw [h1]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨q, hpm⟩
    have haq : a q = 0 := by simpa [hpm] using hap
    have hrange : Finset.range p = Finset.range (q + 1) := by rw [hpm]
    rw [hrange]
    rw [Finset.sum_range_succ' (fun m => Finsupp.single (actList (g ^ m) x) (a m)) q]
    rw [Finset.sum_range_succ (fun m => Finsupp.single (actList (g ^ (m + 1)) x) (a m)) q]
    rw [haq, Finsupp.single_zero, add_zero]
    rw [Finset.sum_range_succ' (fun m => Finsupp.single (actList (g ^ m) x) (cf (actList (g ^ m) x))) q]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finsupp.single_sub]
      congr 1
      simp only [a, Finset.sum_range_succ, add_sub_cancel_left]
    · simp [a]
  have htau_u : tauOp p g u = cf := by
    have horb_free : ∀ O ∈ orbs, actList g (rep O) ≠ rep O := by
      intro O hO hfix
      rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
      rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
      change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
      have hfixL : actList g L = L := by
        have := congrArg (actList (g ^ j)⁻¹) hfix
        have hcg : (g ^ j)⁻¹ * g = g * (g ^ j)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← pow_succ, pow_succ', mul_assoc,
            mul_inv_cancel, mul_one]
        rw [← hrep_eq, ← actList_mul, ← actList_mul, hcg, mul_assoc,
          inv_mul_cancel, mul_one, actList_inv_left] at this
        exact this
      exact hcf_free L hLsupp hfixL
    ext M
    simp only [u, map_sum, Finsupp.finsetSum_apply]
    have hstep : ∀ O ∈ orbs,
        tauOp p g (uOrb (rep O)) M =
        ∑ m ∈ Finset.range p, (Finsupp.single (actList (g ^ m) (rep O)) (cf (actList (g ^ m) (rep O)))) M := by
      intro O hO
      rw [htau_uOrb (rep O) (horb_free O hO), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl hstep]
    simp only [Finsupp.single_apply]
    by_cases hM : M ∈ cf.support
    · let OM := gOrb p g M
      have hOM_mem : OM ∈ orbs := Finset.mem_image.mpr ⟨M, hM, rfl⟩
      have hOM_eq : gOrb p g (rep OM) = OM := gOrb_eq_of_mem hp hgp (hrep_mem OM hOM_mem)
      have hM_in_rep : M ∈ gOrb p g (rep OM) := by rw [hOM_eq]; exact mem_gOrb_self hp g M
      rcases Finset.mem_image.mp hM_in_rep with ⟨j₀, hj₀, hMj₀⟩
      rw [Finset.sum_eq_single OM]
      · rw [Finset.sum_eq_single j₀]
        · simp [hMj₀]
        · intro j hj hne
          rw [if_neg]
          intro heq
          apply hne
          exact orbit_injective_of_ne hgp (horb_free OM hOM_mem) j (Finset.mem_range.mp hj)
            j₀ (Finset.mem_range.mp hj₀) (heq.trans hMj₀.symm)
        · intro hj₀'; exact absurd hj₀ hj₀'
      · intro O hO hne
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        intro heq
        apply hne
        have hM_in_O : M ∈ gOrb p g (rep O) := Finset.mem_image.mpr ⟨j, hj, heq⟩
        have h1 : gOrb p g M = gOrb p g (rep O) := gOrb_eq_of_mem hp hgp hM_in_O
        rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
        have h2 : gOrb p g (rep (gOrb p g L)) = gOrb p g L := gOrb_eq_of_mem hp hgp (hrep_mem _ hO)
        exact h2.symm.trans h1.symm
      · intro hOM'; exact absurd hOM_mem hOM'
    · have hcfM : cf M = 0 := Finsupp.notMem_support_iff.mp hM
      rw [hcfM]
      refine Finset.sum_eq_zero fun O _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · rw [heq, hcfM]
      · rfl
  refine ⟨f, hf_mem, u, hu_mem, ?_⟩
  rw [htau_u]
  simp [cf]

/-- **`𝔽_p`-Smith Theory**: if `g` has order dividing prime `p` and preserves a bounded
`ZMod p`-acyclic subcomplex `K`, then the fixed subcomplex `K^g` is `ZMod p`-acyclic. -/
lemma acyclic_fixed_of_order_p {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hAc : Acyclic (ZMod p) K) :
    Acyclic (ZMod p) { L ∈ K | actList g L = L } := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let Kg : Set (List (Finset E)) := { L ∈ K | actList g L = L }
  have hKg_sub : IsSubcomplex Kg := by
    intro L hL i hi
    refine ⟨hK L hL.1 i hi, ?_⟩
    rw [← actList_eraseIdx, hL.2]
  -- Downward induction on `k` for `d = N + 1 - k`
  let P : ℕ → Prop := fun d =>
    (∀ c ∈ ChainSub E (ZMod p) K d, bd E (ZMod p) (tauOp p g c) = 0 →
      ∃ b ∈ ChainSub E (ZMod p) K (d + 1), bd E (ZMod p) (tauOp p g b) = tauOp p g c) ∧
    (∀ c ∈ ChainSub E (ZMod p) K d, bd E (ZMod p) (sigmaOp p g c) = 0 →
      ∃ b ∈ ChainSub E (ZMod p) K (d + 1), bd E (ZMod p) (sigmaOp p g b) = sigmaOp p g c) ∧
    (∀ f ∈ ChainSub E (ZMod p) Kg d, bd E (ZMod p) f = 0 →
      ∃ b ∈ ChainSub E (ZMod p) Kg (d + 1), bd E (ZMod p) b = f)
  have hzero_above : ∀ d > N, ∀ c ∈ ChainSub E (ZMod p) K d, c = 0 := by
    intro d hd c hc
    ext L
    by_contra hne
    have hL : L ∈ c.support := Finsupp.mem_support_iff.mpr hne
    have h1 := hbdd L (hc L hL).1
    have h2 := (hc L hL).2
    omega
  have hstep : ∀ d, P (d + 1) → P d := by
    intro d ⟨hPt, hPs, _⟩
    refine ⟨?_, ?_, ?_⟩
    · -- Prove `P_τ d`
      intro c hc hbd
      rcases hAc d (tauOp p g c) (tauOp_mem_chainSub hKg hc) hbd with ⟨x, hx, hbdx⟩
      have hbd_sx : bd E (ZMod p) (sigmaOp p g x) = 0 := by
        rw [bd_sigmaOp, hbdx, sigmaOp_tauOp hp hgp]
      rcases hPs x hx hbd_sx with ⟨y, hy, hbdsy⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = tauOp p g c := by
        simp [x', hbdx, bd_comp_bd]
      have hsx' : sigmaOp p g x' = 0 := by
        simp [x', ← bd_sigmaOp, hbdsy]
      rcases ker_sigma_decomp hgp hKg hx'_mem hsx' with ⟨f, hf, b, hb, hx'_eq⟩
      have hrel : bd E (ZMod p) f = tauOp p g (c - bd E (ZMod p) b) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_tauOp] at this
        rw [map_sub, eq_sub_iff_add_eq]
        exact this.symm
      have hbdf_mem : bd E (ZMod p) f ∈ ChainSub E (ZMod p) Kg d := bd_mem_chainSub hKg_sub hf
      have hbdf0 : bd E (ZMod p) f = 0 := fixed_eq_zero_of_eq_tau hbdf_mem hrel
      rw [hbdf0, map_sub, eq_comm, sub_eq_zero] at hrel
      exact ⟨b, hb, by rw [bd_tauOp, hrel.symm]⟩
    · -- Prove `P_σ d`
      intro c hc hbd
      rcases hAc d (sigmaOp p g c) (sigmaOp_mem_chainSub hKg hc) hbd with ⟨x, hx, hbdx⟩
      have hbd_tx : bd E (ZMod p) (tauOp p g x) = 0 := by
        rw [bd_tauOp, hbdx, tauOp_sigmaOp hp hgp]
      rcases hPt x hx hbd_tx with ⟨y, hy, hbdty⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = sigmaOp p g c := by
        simp [x', hbdx, bd_comp_bd]
      have htx' : tauOp p g x' = 0 := by
        simp [x', ← bd_tauOp, hbdty]
      rcases ker_tau_decomp hgp hKg hx'_mem htx' with ⟨f, hf, b, hb, hx'_eq⟩
      have hrel : bd E (ZMod p) f = sigmaOp p g (c - bd E (ZMod p) b) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_sigmaOp] at this
        rw [map_sub, eq_sub_iff_add_eq]
        exact this.symm
      have hbdf_mem : bd E (ZMod p) f ∈ ChainSub E (ZMod p) Kg d := bd_mem_chainSub hKg_sub hf
      have hbdf0 : bd E (ZMod p) f = 0 := fixed_eq_zero_of_eq_sigma hbdf_mem hrel
      rw [hbdf0, map_sub, eq_comm, sub_eq_zero] at hrel
      exact ⟨b, hb, by rw [bd_sigmaOp, hrel.symm]⟩
    · -- Prove `P_fix d`
      intro f hf hbd
      have hfK : f ∈ ChainSub E (ZMod p) K d := fun L hL => ⟨(hf L hL).1.1, (hf L hL).2⟩
      rcases hAc d f hfK hbd with ⟨x, hx, hbdx⟩
      have htf : tauOp p g f = 0 := by
        ext L
        by_cases hfix : actList g L = L
        · exact tauOp_apply_fixed f hfix
        · have h1 : f L = 0 := Finsupp.notMem_support_iff.mp fun hL => hfix (hf L hL).1.2
          have h2 : f (actList g⁻¹ L) = 0 := Finsupp.notMem_support_iff.mp fun hL => by
            apply hfix
            have := congrArg (actList g) (hf (actList g⁻¹ L) hL).1.2
            rwa [actList_inv_right] at this
          simp [tauOp, actOp_apply, h1, h2]
      have hbd_tx : bd E (ZMod p) (tauOp p g x) = 0 := by
        rw [bd_tauOp, hbdx, htf]
      rcases hPt x hx hbd_tx with ⟨y, hy, hbdty⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = f := by simp [x', hbdx, bd_comp_bd]
      have htx' : tauOp p g x' = 0 := by simp [x', ← bd_tauOp, hbdty]
      rcases ker_tau_decomp hgp hKg hx'_mem htx' with ⟨b, hb, u, hu, hx'_eq⟩
      have hrel : f - bd E (ZMod p) b = sigmaOp p g (bd E (ZMod p) u) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_sigmaOp] at this
        exact sub_eq_of_eq_add' this
      have hdiff_mem : f - bd E (ZMod p) b ∈ ChainSub E (ZMod p) Kg d :=
        Submodule.sub_mem _ hf (bd_mem_chainSub hKg_sub hb)
      have hdiff0 : f - bd E (ZMod p) b = 0 := fixed_eq_zero_of_eq_sigma hdiff_mem hrel
      exact ⟨b, hb, (sub_eq_zero.mp hdiff0).symm⟩
  have hP_above : ∀ d > N, P d := by
    intro d hd
    refine ⟨?_, ?_, ?_⟩
    · intro c hc _; rw [hzero_above d hd c hc]; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro c hc _; rw [hzero_above d hd c hc]; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro f hf _
      have hfK : f ∈ ChainSub E (ZMod p) K d := fun L hL => ⟨(hf L hL).1.1, (hf L hL).2⟩
      rw [hzero_above d hd f hfK]; exact ⟨0, Submodule.zero_mem _, by simp⟩
  have hP_all : ∀ k, k ≤ N + 1 → P (N + 1 - k) := by
    intro k
    induction k with
    | zero => intro _; exact hP_above (N + 1) (by omega)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have heq : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
      rw [heq] at hprev
      exact hstep _ hprev
  intro d f hf hbd
  by_cases hd : d ≤ N + 1
  · have hPd := hP_all (N + 1 - d) (by omega)
    have heq : N + 1 - (N + 1 - d) = d := by omega
    rw [heq] at hPd
    exact hPd.2.2 f hf hbd
  · exact (hP_above d (by omega)).2.2 f hf hbd

/-- Iterate `𝔽_p`-Smith Theory over a list of commuting order-`p` permutations. -/
lemma acyclic_fixed_list {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (gs : List (Equiv.Perm E))
    (hgp : ∀ g ∈ gs, g ^ p = 1)
    (hcomm : ∀ g ∈ gs, ∀ h ∈ gs, g * h = h * g)
    (hKg : ∀ g ∈ gs, ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hAc : Acyclic (ZMod p) K) :
    Acyclic (ZMod p) { L ∈ K | ∀ g ∈ gs, actList g L = L } := by
  induction gs generalizing K with
  | nil =>
    have : { L ∈ K | ∀ g ∈ ([] : List (Equiv.Perm E)), actList g L = L } = K := by ext L; simp
    rw [this]; exact hAc
  | cons g gs' ih =>
    let K₁ := { L ∈ K | actList g L = L }
    have hK₁_sub : IsSubcomplex K₁ := by
      intro L hL i hi
      exact ⟨hK L hL.1 i hi, by rw [← actList_eraseIdx, hL.2]⟩
    have hK₁_bdd : ∀ L ∈ K₁, L.length ≤ N := fun L hL => hbdd L hL.1
    have hK₁_ac : Acyclic (ZMod p) K₁ :=
      acyclic_fixed_of_order_p hK hbdd (hgp g (by simp)) (hKg g (by simp)) hAc
    have hK₁_inv : ∀ h ∈ gs', ∀ L, L ∈ K₁ ↔ actList h L ∈ K₁ := by
      intro h hh L
      have hcgh : g * h = h * g := hcomm g (by simp) h (by simp [hh])
      have hK_h := hKg h (by simp [hh]) L
      simp only [K₁]
      constructor
      · rintro ⟨hLK, hfix⟩
        refine ⟨hK_h.mp hLK, ?_⟩
        rw [← actList_mul, hcgh, actList_mul, hfix]
      · rintro ⟨hLK, hfix⟩
        refine ⟨hK_h.mpr hLK, ?_⟩
        rw [← actList_mul, hcgh, actList_mul] at hfix
        exact actList_injective h hfix
    have hres := ih hK₁_sub hK₁_bdd
      (fun h hh => hgp h (by simp [hh]))
      (fun h₁ hh₁ h₂ hh₂ => hcomm h₁ (by simp [hh₁]) h₂ (by simp [hh₂]))
      hK₁_inv hK₁_ac
    have heq : { L ∈ K₁ | ∀ h ∈ gs', actList h L = L } =
        { L ∈ K | ∀ h ∈ g :: gs', actList h L = L } := by
      ext L
      simp only [K₁, List.mem_cons]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun h hh => by rcases hh with rfl | hh'; exacts [h2, h3 h hh']⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 g (Or.inl rfl)⟩, fun h hh => h2 h (Or.inr hh)⟩
    rwa [heq] at hres

end SmithTheory

end OMA.Ev6
