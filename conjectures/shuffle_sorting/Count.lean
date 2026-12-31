import conjectures.shuffle_sorting.Bf

/-! How many patterns of zeros are possible after one butterfly in each cube. -/

namespace ShuffleSort

open Finset

/-- The ones of a word. -/
def supp {K : ℕ} (v : V K) : Finset (Fin K) := {i | v i = true}

lemma supp_inj {K : ℕ} : Function.Injective (supp (K := K)) := by
  intro u v h
  funext i
  have := Finset.ext_iff.1 h i
  simp only [supp, mem_filter, mem_univ, true_and] at this
  exact Bool.eq_iff_iff.2 this

lemma supp_subset {K : ℕ} {u v : V K} : supp u ⊆ supp v ↔ u ≤ v := by
  constructor
  · intro h i
    rcases hu : u i with _ | _
    · exact Bool.false_le _
    · have := @h i (by simp [supp, hu])
      simp only [supp, mem_filter, mem_univ, true_and] at this
      rw [this]
  · intro h i hi
    simp only [supp, mem_filter, mem_univ, true_and] at hi ⊢
    have := h i
    rw [hi] at this
    exact Bool.eq_true_of_true_le this

lemma supp_card {K : ℕ} (v : V K) : #(supp v) = wt v := rfl

lemma supp_surj {K : ℕ} (s : Finset (Fin K)) : supp (fun i => decide (i ∈ s)) = s := by
  ext i; simp [supp]

/-- An antichain in a cube has at most the middle binomial coefficient. -/
lemma cube_sperner {K : ℕ} (S : Finset (V K)) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → u = v) : #S ≤ K.choose (K / 2) := by
  have h : IsAntichain (· ⊆ ·) (SetLike.coe (S.map ⟨supp, supp_inj⟩)) := by
    intro a ha b hb hab hsub
    simp only [coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact hab (by rw [hS u hu v hv (supp_subset.1 hsub)])
  have := h.sperner
  simpa using this

/-- An antichain high in a cube is small against the down-set below it. -/
lemma cube_lym {K w1 : ℕ} (hw1 : w1 ≤ K) (S D : Finset (V K)) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → u = v)
    (hSw : ∀ v ∈ S, w1 ≤ wt v) (hD : ∀ u v, u ≤ v → v ∈ D → u ∈ D) (hSD : S ⊆ D) :
    #S * ∑ w ∈ range (w1 + 1), K.choose w ≤ #D * K.choose (K / 2) := by
  set 𝒜 := S.map ⟨supp, supp_inj⟩ with h𝒜
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin K))) := by
    intro a ha b hb hab hsub
    simp only [h𝒜, coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact hab (by rw [hS u hu v hv (supp_subset.1 hsub)])
  have hCpos : (0 : ℚ) < K.choose (K / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  -- each level
  have level : ∀ w ∈ range (w1 + 1), #S * K.choose w ≤ #{v ∈ D | wt v = w} * K.choose (K / 2) := by
    intro w hw
    have hwK : w ≤ w1 := by simp at hw; omega
    have h1 := le_card_falling_div_choose (𝕜 := ℚ) (k := K - w) (by simp) hanti
    simp only [Fintype.card_fin, Nat.sub_sub_self (hwK.trans hw1)] at h1
    have hC : (0 : ℚ) < K.choose w := by exact_mod_cast Nat.choose_pos (hwK.trans hw1)
    have h2 : (#S : ℚ) / K.choose (K / 2) ≤ ∑ r ∈ range (K - w + 1), (#(𝒜 # (K - r)) : ℚ) / K.choose (K - r) := by
      have h3 : #S = ∑ r ∈ range (K - w + 1), #(𝒜 # (K - r)) := by
        have h4 : #𝒜 = #S := by simp [h𝒜]
        rw [← h4]
        have := card_eq_sum_card_fiberwise (s := 𝒜) (t := range (K - w + 1)) (f := fun a => K - #a) ?_
        · rw [this]
          refine sum_congr rfl fun r hr => ?_
          congr 1
          ext a
          simp only [mem_filter, mem_slice]
          have ha : #a ≤ K := by simpa using card_le_univ a
          simp at hr
          constructor
          · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
          · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
        · intro a ha
          simp only [h𝒜, coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe] at ha
          obtain ⟨u, hu, rfl⟩ := ha
          have := hSw u hu
          simp only [coe_range, Set.mem_Iio, supp_card]
          omega
      rw [h3]
      push_cast
      rw [sum_div]
      refine sum_le_sum fun r _ => ?_
      have h5 : (0 : ℚ) < K.choose (K - r) := by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
      refine div_le_div_of_nonneg_left (by positivity) h5 ?_
      exact_mod_cast Nat.choose_le_middle _ _
    have h6 : #(falling w 𝒜) ≤ #{v ∈ D | wt v = w} := by
      refine card_le_card_of_surjOn supp ?_
      intro a ha
      rw [mem_coe, mem_falling] at ha
      obtain ⟨⟨t, ht, hat⟩, hc⟩ := ha
      simp only [h𝒜, mem_map, Function.Embedding.coeFn_mk] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      refine ⟨fun i => decide (i ∈ a), ?_, supp_surj a⟩
      simp only [coe_filter, Set.mem_ofPred_eq]
      refine ⟨hD _ u ?_ (hSD hu), ?_⟩
      · rw [← supp_subset, supp_surj]; exact hat
      · rw [← supp_card, supp_surj, hc]
    have h7 := h2.trans h1
    rw [div_le_div_iff₀ hCpos hC] at h7
    have h8 : (#S * K.choose w : ℕ) ≤ #(falling w 𝒜) * K.choose (K / 2) := by exact_mod_cast h7
    exact h8.trans (Nat.mul_le_mul_right _ h6)
  rw [mul_sum]
  refine (sum_le_sum level).trans ?_
  rw [← sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [← card_biUnion]
  · refine card_le_card fun v hv => ?_
    simp only [mem_biUnion, mem_filter] at hv
    obtain ⟨_, _, h, _⟩ := hv
    exact h
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    simp only [mem_filter] at hv hv'
    exact hab (hv.2.symm.trans hv'.2)

/-- Sauer and Shelah, for contents. -/
lemma card_le_of_shatter {α : Type*} [Fintype α] [DecidableEq α] (𝒳 : Finset (α → Bool)) (v : ℕ)
    (h : ∀ S : Finset α, (∀ T ⊆ S, ∃ x ∈ 𝒳, ∀ p ∈ S, (x p = false ↔ p ∈ T)) → #S ≤ v) :
    #𝒳 ≤ ∑ j ∈ range (v + 1), (Fintype.card α).choose j := by
  let Z : (α → Bool) → Finset α := fun x => {p | x p = false}
  have hZ : Function.Injective Z := by
    intro x y hxy
    funext p
    have := Finset.ext_iff.1 hxy p
    simp only [Z, mem_filter, mem_univ, true_and] at this
    rcases hx : x p <;> rcases hy : y p <;> simp_all
  rw [← card_image_of_injective 𝒳 hZ]
  refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
  refine sum_le_sum_of_subset fun j hj => ?_
  rw [mem_Iic] at hj
  rw [mem_range, Nat.lt_succ_iff]
  refine hj.trans (Finset.sup_le fun S hS => h S fun T hT => ?_)
  rw [mem_shatterer] at hS
  obtain ⟨u, hu, hSu⟩ := hS hT
  rw [mem_image] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  refine ⟨x, hx, fun p hp => ?_⟩
  rw [← hSu]
  simp [Z, hp]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Contents that are monotone in each cube. -/
def monoc (I : Type*) [Fintype I] [DecidableEq I] (K : ℕ) : Finset (I × V K → Bool) :=
  {y | ∀ i, ∀ u v : V K, u ≤ v → y (i, v) = false → y (i, u) = false}

lemma card_fiberwise {β : Type*} [DecidableEq β] (S : Finset (I × β)) :
    #S = ∑ i, #{v ∈ S.image Prod.snd | (i, v) ∈ S} := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => by simp)]
  refine sum_congr rfl fun i _ => ?_
  refine card_bij' (fun p _ => p.2) (fun v _ => (i, v)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_filter] at h ⊢
    obtain ⟨h1, rfl⟩ := h
    exact ⟨mem_image_of_mem _ h1, h1⟩
  · intro v h
    simp only [mem_filter] at h ⊢
    exact ⟨h.2, trivial⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_filter] at h
    simp [h.2]
  · intro v _; rfl

/-- All patterns after a butterfly in each cube. -/
lemma card_monoc (K : ℕ) :
    #(monoc I K) ≤ ∑ j ∈ range (Fintype.card I * K.choose (K / 2) + 1), (Fintype.card I * 2 ^ K).choose j := by
  have := card_le_of_shatter (monoc I K) (Fintype.card I * K.choose (K / 2)) ?_
  · simpa using this
  intro S hS
  rw [card_fiberwise]
  refine (sum_le_card_nsmul univ _ (K.choose (K / 2)) fun i _ => ?_).trans (by simp)
  refine cube_sperner _ fun u hu v hv huv => ?_
  simp only [mem_filter] at hu hv
  by_contra hne
  obtain ⟨x, hx, hxS⟩ := hS {(i, v)} (by simpa using hv.2)
  simp only [monoc, mem_filter, mem_univ, true_and] at hx
  have h1 := (hxS _ hv.2).2 (by simp)
  have h2 := (hxS _ hu.2).1 (hx i u v huv h1)
  simp only [mem_singleton, Prod.mk.injEq, true_and] at h2
  exact hne h2

/-- The patterns of the zeros at places of weight at least `w1`, for contents with `m` zeros. -/
lemma card_high {K w1 m v : ℕ} (hw1 : w1 ≤ K) (R : Finset (V K)) (hR : ∀ u ∈ R, w1 ≤ wt u)
    (hv : ∀ s, s * ∑ w ∈ range (w1 + 1), K.choose w ≤ m * K.choose (K / 2) → s ≤ v) :
    #(({y ∈ monoc I K | zr y = m}).image fun y => fun p : {p : I × V K // p.2 ∈ R} => y p.1) ≤
      ∑ j ∈ range (v + 1), (Fintype.card {p : I × V K // p.2 ∈ R}).choose j := by
  refine card_le_of_shatter _ v ?_
  intro S hS
  apply hv
  set S' : Finset (I × V K) := S.map (Function.Embedding.subtype _) with hS'
  have hmem : ∀ p : I × V K, p ∈ S' ↔ ∃ h : p.2 ∈ R, (⟨p, h⟩ : {p : I × V K // p.2 ∈ R}) ∈ S := by
    intro p
    simp [hS']
  have hcard : #S = #S' := by simp [hS']
  rw [hcard]
  -- the whole of `S` is seen by one content
  obtain ⟨x, hx, hxS⟩ := hS S subset_rfl
  simp only [mem_image, mem_filter, monoc, mem_univ, true_and] at hx
  obtain ⟨y, ⟨hy, hym⟩, rfl⟩ := hx
  set Z : Finset (I × V K) := {p | y p = false} with hZ
  have hZm : #Z = m := hym
  have hsub : ∀ p ∈ S', p ∈ Z := by
    intro p hp
    obtain ⟨h, hp'⟩ := (hmem p).1 hp
    have := (hxS _ hp').2 hp'
    simpa [hZ] using this
  rw [card_fiberwise S', ← hZm, card_fiberwise Z, sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine cube_lym hw1 _ _ ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    simp only [mem_filter] at ha hb
    obtain ⟨hbR, hbS⟩ := (hmem _).1 hb.2
    obtain ⟨haR, haS⟩ := (hmem _).1 ha.2
    obtain ⟨x', hx', hxS'⟩ := hS {⟨(i, b), hbR⟩} (by simpa using hbS)
    simp only [mem_image, mem_filter, monoc, mem_univ, true_and] at hx'
    obtain ⟨y', ⟨hy', _⟩, rfl⟩ := hx'
    have h1 := (hxS' _ hbS).2 (by simp)
    have h2 := (hxS' _ haS).1 (hy' i a b hab h1)
    simp only [mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, true_and] at h2
    exact h2
  · intro a ha
    simp only [mem_filter] at ha
    exact hR _ ((hmem _).1 ha.2).1
  · intro a b hab hb
    simp only [mem_filter] at hb ⊢
    have h1 : (i, a) ∈ Z := by
      have h2 := hb.2
      simp only [hZ, mem_filter, mem_univ, true_and] at h2 ⊢
      exact hy i a b hab h2
    exact ⟨mem_image_of_mem _ h1, h1⟩
  · intro a ha
    simp only [mem_filter] at ha ⊢
    have h1 := hsub _ ha.2
    exact ⟨mem_image_of_mem _ h1, h1⟩

/-- The middle binomial coefficient. -/
lemma centralBinom_sq (n : ℕ) : n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h1 : ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
      rw [h]
      calc (2 * (2 * n + 1) * n.centralBinom) ^ 2 * (2 * n + 3)
          = (n.centralBinom ^ 2 * (2 * n + 1)) * (4 * ((2 * n + 1) * (2 * n + 3))) := by ring
        _ ≤ 16 ^ n * (4 * (4 * (n + 1) ^ 2)) := Nat.mul_le_mul ih (by nlinarith)
        _ = _ := by ring
    have h2 : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1)) ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc _ = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
        _ ≤ _ := h1
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

lemma middle_sq (K : ℕ) : K.choose (K / 2) ^ 2 * K ≤ 4 ^ K := by
  rcases Nat.even_or_odd' K with ⟨n, rfl | rfl⟩
  · have h := centralBinom_sq n
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    rw [Nat.centralBinom] at h
    calc _ ≤ (2 * n).choose n ^ 2 * (2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ n := h
      _ = _ := by rw [pow_mul]; norm_num
  · have h := centralBinom_sq (n + 1)
    rw [show (2 * n + 1) / 2 = n by omega]
    have h1 : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.choose_succ_succ]
      rw [Nat.choose_symm_half]; ring
    rw [h1] at h
    have h2 : 4 * ((2 * n + 1).choose n ^ 2 * (2 * n + 1)) ≤ 4 * 4 ^ (2 * n + 1) := by
      calc _ ≤ (2 * (2 * n + 1).choose n) ^ 2 * (2 * (n + 1) + 1) := by
            rw [mul_pow]
            have := Nat.zero_le ((2 * n + 1).choose n ^ 2)
            nlinarith
        _ ≤ 16 ^ (n + 1) := h
        _ = _ := by rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    omega

end ShuffleSort
