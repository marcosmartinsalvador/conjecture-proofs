import conjectures.evasiveness_general_bound.OmaRank

/-!
# Parts 8 and 9: the Hopf-Lefschetz count, chains of unions of orbits

Copied, unchanged except for the split into files, from
`proofs/wpc-evasiveness-conjecture.R1.H1.R1.H1.lean` in the repository
github.com/lefttosolve2/open-math-agents (Left to Solve), under the Apache License 2.0:
see `OLIVER_LICENSE.txt` and `OLIVER_NOTICE.md` in this folder.
Parts 8 to 11 of that file are credited there to @Semyazi.
Our only changes: the file was cut into several files at its part boundaries, and each piece
opens the namespace again; the line that opened the namespace of their own problem statement
was dropped, since nothing here uses it.
-/

namespace OMA.Ev6

open scoped BigOperators Classical

/-! ### Part 8: Hopf-Lefschetz count of fixed chains -/

section HopfLefschetz

/-- **Hopf-Lefschetz count**: for a finite bounded `ℚ`-exact subcomplex `K` (with `[] ∈ K`
counted in degree `0`) and an automorphism `g` of `K`, the alternating count of `g`-fixed
chains vanishes. -/
lemma hopf_lefschetz {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (g : Equiv.Perm E) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hsurj : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤)
    (hexact : ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1)))) :
    ∑ d ∈ Finset.range (N + 2),
      (-1 : ℚ) ^ d * (((Sd d).filter (fun L => actList g L = L)).card : ℚ) = 0 := by
  have hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d := fun d L => by
    rw [hSd, hSd, actList_length, hKg]
  let T : ∀ d, (Sd d → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => permLin g (Sd d) (hSd_g d)
  let bd_q : ∀ d, (Sd (d + 1) → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => bdLin ℚ (Sd d) (Sd (d + 1))
  have hcomm : ∀ d, (bd_q d).comp (T (d + 1)) = (T d).comp (bd_q d) :=
    fun d => bdLin_permLin_comm hK g Sd hSd hSd_g d
  let f : ℕ → ℚ := fun d => (((Sd d).filter (fun L => actList g L = L)).card : ℚ)
  have htr : ∀ d, LinearMap.trace ℚ (Sd d → ℚ) (T d) = f d := fun d =>
    trace_permLin g (Sd d) (hSd_g d)
  let trKer : ℕ → ℚ := fun d =>
    LinearMap.trace ℚ (LinearMap.ker (bd_q d))
      ((T (d + 1)).restrict (p := LinearMap.ker (bd_q d)) fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := congrArg (fun f => f x) (hcomm d)
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_zero])
  have htr_step0 : LinearMap.trace ℚ (Sd 1 → ℚ) (T 1) =
      trKer 0 + LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) := by
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q 0) (T 1) (T 0) (hcomm 0)
    rw [hadd]
    congr 1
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
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q (d + 1)) (T (d + 2)) (T (d + 1))
      (hcomm (d + 1))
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
  -- Telescoping: `trKer m = (-1)^(m+1) * Σ_{d ≤ m+1} (-1)^d f d`
  have hkey : ∀ m : ℕ, trKer m =
      (-1 : ℚ) ^ (m + 1) * ∑ d ∈ Finset.range (m + 2), (-1 : ℚ) ^ d * f d := by
    intro m
    induction m with
    | zero =>
      have h1 := htr_step0
      rw [htr, htr] at h1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      linarith
    | succ m ih =>
      have h1 := htr_step m
      rw [htr] at h1
      show trKer (m + 1) = (-1 : ℚ) ^ (m + 1 + 1) *
        ∑ d ∈ Finset.range (m + 2 + 1), (-1 : ℚ) ^ d * f d
      rw [Finset.sum_range_succ]
      have hs : ((-1 : ℚ) ^ (m + 1)) * ((-1 : ℚ) ^ (m + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      have e1 : (-1 : ℚ) ^ (m + 1 + 1) = -((-1 : ℚ) ^ (m + 1)) := by rw [pow_succ]; ring
      rw [e1]
      linear_combination (-1 : ℚ) * h1 - ih - f (m + 2) * hs
  -- `Sd (N + 1) = ∅`, so `trKer N = 0`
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
    have h0 : Module.finrank ℚ (LinearMap.ker (bd_q N)) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ (LinearMap.ker (bd_q N)))]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have h := hkey N
  rw [htrN_zero] at h
  have hne : ((-1 : ℚ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h.symm).resolve_left hne

end HopfLefschetz

/-! ### Part 9: Counting strict chains of unions of orbits -/

section ChainCount

variable {X : Type*} [DecidableEq X]

/-- Strict chains `A₁ ⊂ ⋯ ⊂ A_d` of members of `𝒜`, as a finset of lists. -/
def chainsLen : ℕ → Finset (Finset X) → Finset (List (Finset X))
  | 0, _ => {[]}
  | d + 1, 𝒜 =>
    𝒜.biUnion fun A => (chainsLen d (𝒜.filter fun B => A ⊂ B)).image (List.cons A)

lemma mem_chainsLen (d : ℕ) : ∀ (𝒜 : Finset (Finset X)) (L : List (Finset X)),
    L ∈ chainsLen d 𝒜 ↔ L.length = d ∧ L.Pairwise (· ⊂ ·) ∧ ∀ A ∈ L, A ∈ 𝒜 := by
  induction d with
  | zero =>
    intro 𝒜 L
    cases L with
    | nil => simp [chainsLen]
    | cons A L => simp [chainsLen]
  | succ d ih =>
    intro 𝒜 L
    cases L with
    | nil => simp [chainsLen]
    | cons A L =>
      simp only [chainsLen, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq, ih,
        Finset.mem_filter, List.length_cons, List.pairwise_cons, List.mem_cons,
        forall_eq_or_imp, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨B, hB, M, ⟨hlen, hpw, hmem⟩, rfl, rfl⟩
        exact ⟨hlen, ⟨fun C hC => (hmem C hC).2, hpw⟩, hB, fun C hC => (hmem C hC).1⟩
      · rintro ⟨hlen, ⟨hlt, hpw⟩, hA, hmem⟩
        exact ⟨A, hA, L, ⟨hlen, hpw, fun C hC => ⟨hmem C hC, hlt C hC⟩⟩, rfl, rfl⟩

lemma card_chainsLen_succ (d : ℕ) (𝒜 : Finset (Finset X)) :
    (chainsLen (d + 1) 𝒜).card =
      ∑ A ∈ 𝒜, (chainsLen d (𝒜.filter fun B => A ⊂ B)).card := by
  rw [chainsLen, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun A _ =>
      Finset.card_image_of_injective _ List.cons_injective
  · intro A _ B _ hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro L hL1 hL2
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hL1
    obtain ⟨M', _, h⟩ := Finset.mem_image.mp hL2
    exact hAB (List.cons.inj h).1.symm

/-- Alternating count of strict chains of length `< B`. -/
def altSum (B : ℕ) (𝒜 : Finset (Finset X)) : ℤ :=
  ∑ d ∈ Finset.range B, (-1 : ℤ) ^ d * ((chainsLen d 𝒜).card : ℤ)

lemma altSum_succ (B : ℕ) (𝒜 : Finset (Finset X)) :
    altSum (B + 1) 𝒜 = 1 - ∑ A ∈ 𝒜, altSum B (𝒜.filter fun C => A ⊂ C) := by
  have h0 : (chainsLen 0 𝒜).card = 1 := by simp [chainsLen]
  have hterm : ∀ d, (-1 : ℤ) ^ (d + 1) * ((chainsLen (d + 1) 𝒜).card : ℤ) =
      -∑ A ∈ 𝒜, (-1 : ℤ) ^ d * ((chainsLen d (𝒜.filter fun C => A ⊂ C)).card : ℤ) := by
    intro d
    rw [card_chainsLen_succ, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun A _ => by ring
  unfold altSum
  rw [Finset.sum_range_succ', h0, Finset.sum_congr rfl fun d _ => hterm d,
    Finset.sum_neg_distrib, Finset.sum_comm]
  ring

variable {k : ℕ}

/-- Union of the orbits indexed by `T`. -/
def uni (O : Fin k → Finset X) (T : Finset (Fin k)) : Finset X := T.biUnion O

lemma uni_subset_uni_iff (O : Fin k → Finset X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hne : ∀ i, (O i).Nonempty)
    (T T' : Finset (Fin k)) : uni O T ⊆ uni O T' ↔ T ⊆ T' := by
  constructor
  · intro h i hi
    obtain ⟨x, hx⟩ := hne i
    have hxT : x ∈ uni O T := Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (h hxT)
    by_cases hij : i = j
    · exact hij ▸ hj
    · exact absurd hxj (Finset.disjoint_left.mp (hdisj i j hij) hx)
  · intro h
    exact Finset.biUnion_subset_biUnion_of_subset_left O h

lemma uni_ssubset_uni_iff (O : Fin k → Finset X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hne : ∀ i, (O i).Nonempty)
    (T T' : Finset (Fin k)) : uni O T ⊂ uni O T' ↔ T ⊂ T' := by
  rw [ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset,
    uni_subset_uni_iff O hdisj hne, uni_subset_uni_iff O hdisj hne]

/-- Unions of orbit sets lying strictly above `T` in `𝒯`. -/
def upFam (O : Fin k → Finset X) (𝒯 : Finset (Finset (Fin k))) (T : Finset (Fin k)) :
    Finset (Finset X) :=
  (𝒯.filter fun T' => T ⊂ T').image (uni O)

/-- Interval sum: `Σ_{T ⊂ T'' ⊆ T'} (-1)^|T''| = -(-1)^|T|` for `T ⊂ T'`. -/
lemma sum_interval_neg_one_pow {T T' : Finset (Fin k)} (h : T ⊂ T') :
    ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊂ T''), (-1 : ℤ) ^ T''.card =
      -(-1 : ℤ) ^ T.card := by
  have hsplit : ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊆ T''), (-1 : ℤ) ^ T''.card =
      ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊂ T''), (-1 : ℤ) ^ T''.card +
        (-1 : ℤ) ^ T.card := by
    have hset : T'.powerset.filter (fun T'' => T ⊆ T'') =
        insert T (T'.powerset.filter (fun T'' => T ⊂ T'')) := by
      ext T''
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases heq : T'' = T
        · exact Or.inl heq
        · exact Or.inr ⟨h1, ssubset_of_subset_of_ne h2 (Ne.symm heq)⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨h.1, subset_rfl⟩
        · exact ⟨h1, h2.1⟩
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hzero : ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊆ T''), (-1 : ℤ) ^ T''.card = 0 := by
    have himg : T'.powerset.filter (fun T'' => T ⊆ T'') = (T' \ T).powerset.image (T ∪ ·) := by
      ext T''
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨T'' \ T, Finset.sdiff_subset_sdiff h1 subset_rfl, ?_⟩
        exact Finset.union_sdiff_of_subset h2
      · rintro ⟨R, hR, rfl⟩
        refine ⟨Finset.union_subset h.1 (hR.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    rw [himg, Finset.sum_image]
    · have hcard : ∀ R ∈ (T' \ T).powerset, (-1 : ℤ) ^ (T ∪ R).card =
          (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ R.card := by
        intro R hR
        rw [Finset.mem_powerset] at hR
        have hdis : Disjoint T R :=
          Finset.disjoint_of_subset_right hR Finset.disjoint_sdiff
        rw [Finset.card_union_of_disjoint hdis, pow_add]
      rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum,
        Finset.sum_powerset_neg_one_pow_card_of_nonempty, mul_zero]
      obtain ⟨x, hx1, hx2⟩ := Finset.exists_of_ssubset h
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hx2⟩⟩
    · intro R1 hR1 R2 hR2 heq
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hR1 hR2
      have h1 : Disjoint T R1 := Finset.disjoint_of_subset_right hR1 Finset.disjoint_sdiff
      have h2 : Disjoint T R2 := Finset.disjoint_of_subset_right hR2 Finset.disjoint_sdiff
      have := congrArg (· \ T) heq
      simpa [Finset.union_sdiff_left, h1.sdiff_eq_right, h2.sdiff_eq_right] using this
  linarith

/-- The Möbius step of the chain count. -/
lemma moebius_step (𝒯 : Finset (Finset (Fin k)))
    (hdown : ∀ T ∈ 𝒯, ∀ T', T' ⊆ T → T' ∈ 𝒯) (T : Finset (Fin k)) (hT : T ∈ 𝒯) :
    1 - ∑ T'' ∈ 𝒯.filter (fun T' => T ⊂ T'), (-1 : ℤ) ^ T''.card *
        ∑ T' ∈ 𝒯.filter (fun T' => T'' ⊆ T'), (-1 : ℤ) ^ T'.card =
      (-1 : ℤ) ^ T.card * ∑ T' ∈ 𝒯.filter (fun T' => T ⊆ T'), (-1 : ℤ) ^ T'.card := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun T' => 𝒯.filter (fun T'' => T ⊂ T'' ∧ T'' ⊆ T'))
    (t' := 𝒯.filter (fun T' => T ⊂ T'))]
  · have hin : ∀ T' ∈ 𝒯.filter (fun T' => T ⊂ T'),
        ∑ T'' ∈ 𝒯.filter (fun T'' => T ⊂ T'' ∧ T'' ⊆ T'),
          (-1 : ℤ) ^ T''.card * (-1 : ℤ) ^ T'.card =
        -((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T'.card) := by
      intro T' hT'
      rw [Finset.mem_filter] at hT'
      rw [← Finset.sum_mul]
      have hset : 𝒯.filter (fun T'' => T ⊂ T'' ∧ T'' ⊆ T') =
          T'.powerset.filter (fun T'' => T ⊂ T'') := by
        ext T''
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T' hT'.1 T'' h2, h1, h2⟩
      rw [hset, sum_interval_neg_one_pow hT'.2]
      ring
    rw [Finset.sum_congr rfl hin, Finset.sum_neg_distrib]
    -- split off `T' = T` from the right-hand side
    have hset : 𝒯.filter (fun T' => T ⊆ T') = insert T (𝒯.filter (fun T' => T ⊂ T')) := by
      ext T'
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases heq : T' = T
        · exact Or.inl heq
        · exact Or.inr ⟨h1, ssubset_of_subset_of_ne h2 (Ne.symm heq)⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hT, subset_rfl⟩
        · exact ⟨h1, h2.1⟩
    rw [hset, Finset.sum_insert (by simp)]
    have hsq : (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsq]
    ring
  · intro T'' T'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2, h4⟩, h3, ssubset_of_ssubset_of_subset h2 h4⟩
    · rintro ⟨⟨h1, h2, h4⟩, h3, _⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- **Chain count over unions of orbits**. -/
lemma altSum_upFam (O : Fin k → Finset X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hne : ∀ i, (O i).Nonempty)
    (𝒯 : Finset (Finset (Fin k))) (hdown : ∀ T ∈ 𝒯, ∀ T', T' ⊆ T → T' ∈ 𝒯) :
    ∀ (B : ℕ) (T : Finset (Fin k)), T ∈ 𝒯 → k - T.card < B →
      altSum B (upFam O 𝒯 T) =
        (-1 : ℤ) ^ T.card * ∑ T' ∈ 𝒯.filter (fun T' => T ⊆ T'), (-1 : ℤ) ^ T'.card := by
  intro B
  induction B with
  | zero => intro T _ h; omega
  | succ B ih =>
    intro T hT hB
    rw [altSum_succ, ← moebius_step 𝒯 hdown T hT]
    congr 1
    have hinj : Set.InjOn (uni O) ↑(𝒯.filter fun T' => T ⊂ T') := by
      intro a _ b _ hab
      exact Finset.Subset.antisymm ((uni_subset_uni_iff O hdisj hne a b).mp hab.le)
        ((uni_subset_uni_iff O hdisj hne b a).mp hab.ge)
    rw [upFam, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun T'' hT'' => ?_
    have hT''2 := (Finset.mem_filter.mp hT'').2
    have hfilt : ((𝒯.filter fun T' => T ⊂ T').image (uni O)).filter
        (fun C => uni O T'' ⊂ C) = upFam O 𝒯 T'' := by
      ext C
      simp only [upFam, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨T3, ⟨hT3, _⟩, rfl⟩, hlt⟩
        exact ⟨T3, ⟨hT3, (uni_ssubset_uni_iff O hdisj hne T'' T3).mp hlt⟩, rfl⟩
      · rintro ⟨T3, ⟨hT3, hlt⟩, rfl⟩
        exact ⟨⟨T3, ⟨hT3, hT''2.trans hlt⟩, rfl⟩,
          (uni_ssubset_uni_iff O hdisj hne T'' T3).mpr hlt⟩
    rw [hfilt]
    apply ih T'' (Finset.mem_filter.mp hT'').1
    have h1 := Finset.card_lt_card hT''2
    have h2 : T''.card ≤ k := by
      calc T''.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    omega

end ChainCount

end OMA.Ev6
