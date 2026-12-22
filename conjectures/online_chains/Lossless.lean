import conjectures.online_chains.Divisible

/-! Lemma 2: the sides of a move that do not shrink. -/

namespace OnlineChains
open Finset Topology
open scoped Classical

variable {n : ℕ}

/-- The number of pairs in a relation. -/
noncomputable def sz (G : Rel n) : ℕ := (univ.filter fun p : Fin n × Fin n => G p.1 p.2).card

section size
variable {G₁ G₂ H : Rel n}

theorem sz_le (h2 : IsCore G₂) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) : sz G₁ ≤ sz H := by
  obtain ⟨σ, hσ⟩ := h2.pm
  refine Finset.card_le_card_of_injOn (fun p => (p.1, σ p.2)) ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact hc _ _ _ hp (hσ _)
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simpa using h

/-- (T), first form: `G₁` is a relabelled copy of `H`. -/
theorem copy_iff (heq : sz G₁ = sz H) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i, G₂ i (σ i)) (l m : Fin n) : G₁ l m ↔ H l (σ m) := by
  refine ⟨fun h => hc _ _ _ h (hσ m), fun h => ?_⟩
  have inj : Set.InjOn (fun p : Fin n × Fin n => (p.1, σ p.2))
      (univ.filter fun p : Fin n × Fin n => G₁ p.1 p.2) := by
    rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simpa using h
  have maps : ∀ p ∈ univ.filter (fun p : Fin n × Fin n => G₁ p.1 p.2),
      (p.1, σ p.2) ∈ univ.filter (fun p : Fin n × Fin n => H p.1 p.2) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hc _ _ _ hp (hσ _)
  have := Finset.surj_on_of_inj_on_of_card_le (fun p _ => (p.1, σ p.2)) maps
    (fun a b ha hb h => inj (by simpa using ha) (by simpa using hb) h) (le_of_eq heq.symm)
    (l, σ m) (by simpa using h)
  obtain ⟨⟨a, b⟩, hp, e⟩ := this
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨rfl, rfl⟩ := e
  simpa using hp

/-- (T), second form. -/
theorem col_iff (heq : sz G₁ = sz H) (h2 : IsCore G₂) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t)
    {m t : Fin n} (hmt : G₂ m t) (l : Fin n) : G₁ l m ↔ H l t := by
  obtain ⟨σ, hσ, e⟩ := h2.cov m t hmt
  rw [copy_iff heq hc hσ, e]

end size

section real
variable {G₁ G₂ H : Rel n} {c : Mat n} {M : ℝ}

/-- Lemma 2 (a). -/
theorem averaged (hc : ∀ l m t, G₁ l m → G₂ m t → H l t)
    (hV : Val H c M) (hcn : ∀ l t, 0 ≤ c l t) {D : Mat n} (hD : DS G₂ D) :
    Val G₁ (fun l m => ∑ t, c l t * D m t) M := by
  have pos : ∀ l m, G₁ l m → 0 < ∑ t, c l t * D m t := by
    intro l m h
    have : ∃ t, 0 < D m t := by
      by_contra hcon
      push Not at hcon
      have : ∑ t, D m t ≤ 0 := Finset.sum_nonpos fun t _ => hcon t
      rw [hD.row] at this
      linarith
    obtain ⟨t, ht⟩ := this
    have h2 : G₂ m t := by
      by_contra h2
      rw [hD.supp _ _ h2] at ht
      exact lt_irrefl _ ht
    exact Finset.sum_pos' (fun t _ => mul_nonneg (hcn _ _) (hD.nonneg _ _))
      ⟨t, mem_univ _, mul_pos (hV.pos _ _ (hc _ _ _ h h2)) ht⟩
  refine ⟨pos, hV.Mpos, fun D' hD' => ?_⟩
  refine le_trans ?_ (hV.le _ (hD'.mul hD hc))
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : ∀ m, D' l m / ∑ t, c l t * D m t ≤ ∑ t, D' l m * D m t / c l t := by
    intro m
    by_cases hm : G₁ l m
    · have e : ∑ t, c l t * D m t = ∑ t ∈ univ.filter (fun t => 0 < D m t), c l t * D m t := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with h
        · rfl
        · rw [le_antisymm (not_lt.1 h) (hD.nonneg _ _), mul_zero]
      have q1 : ∑ t ∈ univ.filter (fun t => 0 < D m t), D m t = 1 := by
        rw [Finset.sum_filter, ← hD.row m]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with h
        · rfl
        · exact (le_antisymm (not_lt.1 h) (hD.nonneg _ _)).symm
      have g : ∀ t, 0 < D m t → G₂ m t := fun t ht => by
        by_contra h2
        rw [hD.supp _ _ h2] at ht
        exact lt_irrefl _ ht
      have T := titu (univ.filter (fun t => 0 < D m t)) (D m) (fun t => c l t * D m t)
        (fun t ht => mul_pos (hV.pos _ _ (hc _ _ _ hm (g t (mem_filter.1 ht).2)))
          (mem_filter.1 ht).2) q1
      rw [e, div_eq_mul_one_div]
      refine (mul_le_mul_of_nonneg_left T (hD'.nonneg l m)).trans ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with h
      · refine le_of_eq ?_
        have a1 := h.ne'
        have a2 := (hV.pos _ _ (hc _ _ _ hm (g t h))).ne'
        field_simp
      · exact div_nonneg (mul_nonneg (hD'.nonneg _ _) (hD.nonneg _ _)) (hcn _ _)
    · rw [hD'.supp _ _ hm, zero_div]
      simp
  refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun t _ => ?_)
  rw [Finset.sum_div]

/-- Jensen for squares, with the variance. -/
theorem sq_avg {D : Mat n} (hD : DS G₂ D) (c : Mat n) (l m : Fin n) :
    (∑ t, c l t * D m t) ^ 2 =
      (∑ t, c l t ^ 2 * D m t) - ∑ t, D m t * (c l t - ∑ s, c l s * D m s) ^ 2 := by
  set μ := ∑ s, c l s * D m s with hμ
  have : ∑ t, D m t * (c l t - μ) ^ 2 = (∑ t, c l t ^ 2 * D m t) - 2 * μ * (∑ t, c l t * D m t)
      + μ ^ 2 * ∑ t, D m t := by
    rw [Finset.mul_sum (s := univ) (a := 2 * μ), Finset.mul_sum (s := univ) (a := μ ^ 2),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [this, hD.row, ← hμ]
  ring

theorem sq_total {D : Mat n} (hD : DS G₂ D) (c : Mat n) :
    ∑ l, ∑ m, ∑ t, c l t ^ 2 * D m t = ∑ l, ∑ t, c l t ^ 2 := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, hD.col, mul_one]

/-- Lemma 2 (b), without the gain. -/
theorem averaged_sq {D : Mat n} (hD : DS G₂ D) (c : Mat n) :
    ∑ l, ∑ m, (∑ t, c l t * D m t) ^ 2 ≤ ∑ l, ∑ t, c l t ^ 2 := by
  rw [← sq_total hD c]
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => ?_
  rw [sq_avg hD]
  have := Finset.sum_nonneg fun t (_ : t ∈ univ) =>
    mul_nonneg (hD.nonneg m t) (sq_nonneg (c l t - ∑ s, c l s * D m s))
  linarith

/-- Lemma 2 (b), with the gain. -/
theorem averaged_sq_gain {D : Mat n} (hD : DS G₂ D) (c : Mat n) {l m t t' : Fin n} {d B : ℝ}
    (hd : 0 ≤ d) (hB : 0 < B) (h : d ≤ D m t) (h' : d ≤ D m t') (hB' : B ≤ |c l t - c l t'|) :
    ∑ l, ∑ m, (∑ t, c l t * D m t) ^ 2 ≤ ∑ l, ∑ t, c l t ^ 2 - d * B ^ 2 / 2 := by
  rw [← sq_total hD c]
  have key : ∀ l m, (∑ t, c l t * D m t) ^ 2 ≤ ∑ t, c l t ^ 2 * D m t := by
    intro l m
    rw [sq_avg hD]
    have := Finset.sum_nonneg fun t (_ : t ∈ univ) =>
      mul_nonneg (hD.nonneg m t) (sq_nonneg (c l t - ∑ s, c l s * D m s))
    linarith
  have tt : t ≠ t' := by
    rintro rfl
    simp at hB'
    linarith
  have key' : (∑ t, c l t * D m t) ^ 2 ≤ (∑ t, c l t ^ 2 * D m t) - d * B ^ 2 / 2 := by
    rw [sq_avg hD]
    set μ := ∑ s, c l s * D m s
    have h1 : ∑ s ∈ {t, t'}, D m s * (c l s - μ) ^ 2 ≤ ∑ s, D m s * (c l s - μ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ =>
        mul_nonneg (hD.nonneg _ _) (sq_nonneg _)
    rw [Finset.sum_pair tt] at h1
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (c l t - μ))
    have h3 := mul_le_mul_of_nonneg_right h' (sq_nonneg (c l t' - μ))
    have h4 : B ^ 2 ≤ (c l t - c l t') ^ 2 := by
      rw [← sq_abs (c l t - c l t')]
      exact pow_le_pow_left₀ hB.le hB' 2
    have h5 : B ^ 2 / 2 ≤ (c l t - μ) ^ 2 + (c l t' - μ) ^ 2 := by
      nlinarith [sq_nonneg ((c l t - μ) + (c l t' - μ))]
    have h6 := mul_le_mul_of_nonneg_left h5 hd
    linarith
  have k2 : ∀ l' m', (∑ t, c l' t * D m' t) ^ 2 ≤ (∑ t, c l' t ^ 2 * D m' t) -
      (if l' = l then if m' = m then d * B ^ 2 / 2 else 0 else 0) := by
    intro l' m'
    split_ifs with e1 e2
    · subst e1 e2; exact key'
    · simpa using key l' m'
    · simpa using key l' m'
  refine (Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun m' _ => k2 l' m').trans ?_
  simp [Finset.sum_sub_distrib]

/-- The heart of Lemma 2 (c). -/
theorem degree_bound (hH : IsCore H) (h2 : IsCore G₂) (heq : sz G₁ = sz H)
    (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) (hV : Val H c M) (hcn : ∀ l t, 0 ≤ c l t) :
    (∑ m, ∑ t, if G₂ m t then 1 / ∑ l, c l t else 0) ≤ 1 / M := by
  obtain ⟨q, hq⟩ := hH.pm
  obtain ⟨p, hp⟩ := h2.pm
  set cls : Fin n → Finset (Fin n) := fun t => univ.filter fun t' => ∀ l, H l t' ↔ H l t with hcls
  have mem : ∀ t t', t' ∈ cls t ↔ ∀ l, H l t' ↔ H l t := by simp [hcls]
  have self : ∀ t, t ∈ cls t := fun t => (mem _ _).2 fun l => Iff.rfl
  have symm : ∀ t t', t' ∈ cls t → t ∈ cls t' := fun t t' h => (mem _ _).2 fun l =>
    ((mem _ _).1 h l).symm
  have same : ∀ t t', t' ∈ cls t → cls t' = cls t := by
    intro t t' h
    ext s
    rw [mem, mem]
    exact forall_congr' fun l => iff_congr Iff.rfl ((mem _ _).1 h l)
  have cpos : ∀ t, (0:ℝ) < (cls t).card := fun t => by
    exact_mod_cast Finset.card_pos.2 ⟨t, self t⟩
  have cnt : ∀ t, (univ.filter fun l => q l ∈ cls t).card = (cls t).card := by
    intro t
    refine Finset.card_bij (fun l _ => q l) (fun l hl => (mem_filter.1 hl).2)
      (fun a _ b _ h => q.injective h) (fun b hb => ⟨q.symm b, by simpa using hb, by simp⟩)
  set E : Mat n := fun l t => if q l ∈ cls t then 1 / ((cls t).card : ℝ) else 0 with hE
  have hEDS : DS H E := by
    refine ⟨fun l t => ?_, fun l t h => ?_, fun l => ?_, fun t => ?_⟩
    · simp only [hE]; split_ifs
      · exact (one_div_pos.2 (cpos t)).le
      · exact le_rfl
    · simp only [hE]
      rw [ite_eq_right]
      intro h'
      exact absurd (((mem _ _).1 h' l).1 (hq l)) h
    · have : ∀ t, E l t = if t ∈ cls (q l) then 1 / ((cls (q l)).card : ℝ) else 0 := by
        intro t
        simp only [hE]
        by_cases h : q l ∈ cls t
        · simp only [h, same _ _ h, self t, if_true]
        · have h' : t ∉ cls (q l) := fun h' => h (symm _ _ h')
          simp only [h, h', if_false]
      simp only [this]
      rw [← Finset.sum_filter]
      simp [(cpos (q l)).ne']
    · simp only [hE]
      rw [← Finset.sum_filter, Finset.sum_const, cnt, nsmul_eq_mul, mul_one_div,
        div_self (cpos t).ne']
  have Cpos : ∀ t, 0 < ∑ l, c l t := by
    intro t
    refine Finset.sum_pos' (fun l _ => hcn _ _) ⟨q.symm t, mem_univ _, hV.pos _ _ ?_⟩
    have := hq (q.symm t)
    simpa using this
  have deg : ∀ t, (univ.filter fun m => G₂ m t).card ≤ (cls t).card := by
    intro t
    refine Finset.card_le_card_of_injOn p ?_ (p.injective.injOn)
    intro m hm
    have hm : G₂ m t := by simpa using hm
    exact (mem _ _).2 fun l => (copy_iff heq hc hp l m).symm.trans (col_iff heq h2 hc hm l)
  refine le_trans ?_ (hV.le E hEDS)
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ) (f := fun l t => E l t / c l t)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set S := univ.filter fun l => q l ∈ cls t with hS
  have hSpos : ∀ l ∈ S, 0 < c l t := fun l hl => hV.pos _ _
    (((mem _ _).1 (mem_filter.1 hl).2 l).1 (hq l))
  have T := titu S (fun _ => 1 / ((cls t).card : ℝ)) (fun l => c l t) hSpos
    (by rw [Finset.sum_const, cnt, nsmul_eq_mul, mul_one_div, div_self (cpos t).ne'])
  have Sne : S.Nonempty := by
    rw [← Finset.card_pos, cnt]
    exact_mod_cast cpos t
  have h1 : 1 / ∑ l, c l t ≤ 1 / ∑ l ∈ S, c l t :=
    one_div_le_one_div_of_le (Finset.sum_pos hSpos Sne)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => hcn _ _)
  have h2 : ∑ l, E l t / c l t = ((cls t).card : ℝ) * ∑ l ∈ S, (1 / ((cls t).card : ℝ)) ^ 2 / c l t := by
    rw [Finset.mul_sum, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hE]
    split_ifs with h
    · have := (cpos t).ne'
      field_simp
    · simp
  rw [h2]
  calc _ ≤ ((cls t).card : ℝ) * (1 / ∑ l, c l t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast deg t) (one_div_pos.2 (Cpos t)).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans T) (cpos t).le

end real

end OnlineChains
