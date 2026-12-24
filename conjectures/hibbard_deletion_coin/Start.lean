import conjectures.hibbard_deletion_coin.Order
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The pairs whose stamp is still from the first keys: their number is a number of records of a
random order. -/

namespace Coin

open Finset Function

variable {n T : ℕ}

/-! ### Records of a random order -/

/-- Each member of a set is as often the smallest as any other one. -/
lemma smallest (B : Finset (Fin n)) {a : Fin n} (ha : a ∈ B) :
    B.card * (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ B, τ a ≤ τ x).card = n.factorial := by
  classical
  have h1 : ∀ b ∈ B, (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ B, τ b ≤ τ x).card =
      (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ B, τ a ≤ τ x).card := by
    intro b hb
    have hB : ∀ x ∈ B, Equiv.swap a b x ∈ B := by
      intro x hx
      rcases eq_or_ne x a with rfl | h1
      · rwa [Equiv.swap_apply_left]
      rcases eq_or_ne x b with rfl | h2
      · rwa [Equiv.swap_apply_right]
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine card_bij' (fun τ _ => (Equiv.swap a b).trans τ) (fun τ _ => (Equiv.swap a b).trans τ)
      ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [mem_filter] at hτ ⊢
      refine ⟨mem_univ _, fun x hx => ?_⟩
      simpa using hτ.2 _ (hB x hx)
    · intro τ hτ
      rw [mem_filter] at hτ ⊢
      refine ⟨mem_univ _, fun x hx => ?_⟩
      simpa using hτ.2 _ (hB x hx)
    · intro τ _; ext x; simp
    · intro τ _; ext x; simp
  have h2 : (univ : Finset (Equiv.Perm (Fin n))) =
      B.biUnion fun b => univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ B, τ b ≤ τ x := by
    ext τ
    simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    exact exists_min_image B τ ⟨a, ha⟩
  have h3 : (univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have h6 : (B.biUnion fun b => univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ B, τ b ≤ τ x).card
      = B.card * (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ B, τ a ≤ τ x).card := by
    rw [card_biUnion, sum_congr rfl h1, sum_const, smul_eq_mul]
    intro b hb b' hb' hne
    rw [Function.onFun, disjoint_left]
    intro τ h4 h5
    rw [mem_filter] at h4 h5
    exact hne (τ.injective (le_antisymm (h4.2 b' hb') (h5.2 b hb)))
  exact h6.symm.trans ((congrArg card h2).symm.trans h3)

/-- The number of records of a random order is at most `1 + log n` on average. -/
lemma records (c : Fin n → ℕ) (hc : Injective c) (S : Finset (Fin n)) :
    ∑ τ : Equiv.Perm (Fin n), ((S.filter fun a => ∀ x ∈ S, c x ≤ c a → τ a ≤ τ x).card : ℝ) ≤
      n.factorial * (1 + Real.log n) := by
  classical
  set B : Fin n → Finset (Fin n) := fun a => S.filter fun x => c x ≤ c a with hB
  have hpos : ∀ a ∈ S, 0 < (B a).card := fun a ha =>
    card_pos.2 ⟨a, mem_filter.2 ⟨ha, le_rfl⟩⟩
  have h1 : ∑ τ : Equiv.Perm (Fin n), ((S.filter fun a => ∀ x ∈ S, c x ≤ c a → τ a ≤ τ x).card : ℝ)
      = ∑ a ∈ S, (n.factorial : ℝ) * ((B a).card : ℝ)⁻¹ := by
    have h2 : ∀ τ : Equiv.Perm (Fin n), ((S.filter fun a => ∀ x ∈ S, c x ≤ c a → τ a ≤ τ x).card : ℝ)
        = ∑ a ∈ S, if ∀ x ∈ S, c x ≤ c a → τ a ≤ τ x then (1 : ℝ) else 0 := by
      intro τ; rw [card_filter]; push_cast; rfl
    simp only [h2]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have h3 := smallest (B a) (a := a) (mem_filter.2 ⟨ha, le_rfl⟩)
    have h4 : (∑ τ : Equiv.Perm (Fin n), if ∀ x ∈ S, c x ≤ c a → τ a ≤ τ x then (1 : ℝ) else 0) =
        (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ B a, τ a ≤ τ x).card := by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun τ _ => ?_
      refine if_congr ?_ rfl rfl
      simp only [hB, mem_filter, and_imp]
    rw [h4, ← h3]
    have h5 : ((B a).card : ℝ) ≠ 0 := by exact_mod_cast (hpos a ha).ne'
    push_cast
    field_simp
  rw [h1, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun a => (B a).card) (S : Set (Fin n)) := by
    intro a ha b hb hab
    have key : ∀ a ∈ S, ∀ b ∈ S, c a < c b → (B a).card < (B b).card := by
      intro a ha b hb h
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨b, ?_, ?_⟩)
      · intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans h.le⟩
      · exact mem_filter.2 ⟨hb, le_rfl⟩
      · intro hx
        exact absurd (mem_filter.1 hx).2 (by omega)
    rcases lt_trichotomy (c a) (c b) with h | h | h
    · exact absurd hab (key a ha b hb h).ne
    · exact hc h
    · exact absurd hab (key b hb a ha h).ne'
  calc ∑ a ∈ S, ((B a).card : ℝ)⁻¹ = ∑ k ∈ S.image fun a => (B a).card, (k : ℝ)⁻¹ :=
        (sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hinj).symm
    _ ≤ ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro k hk
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
        refine mem_Icc.2 ⟨hpos a ha, (card_le_univ _).trans ?_⟩
        rw [Fintype.card_fin]
    _ = (harmonic n : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ _ := harmonic_le_one_add_log n

/-! ### The pairs -/

/-- The number of pairs, for random first stamps. -/
lemma first_pairs {c : Fin n → ℕ} {l : List (Fin n × Bool × ℕ)} (hg : Good c l) :
    ∑ τ : Equiv.Perm (Fin n), (cnt (fun x => x < n) (krun c l) (brun n c (fun k => (τ k : ℕ)) l) : ℝ) ≤
      n.factorial * (n * (1 + Real.log n)) := by
  classical
  set A : Fin n → Fin n → Prop := trun c (fun a u => a = u) l with hA
  obtain ⟨hmono, huniq⟩ := trun_mono c l c (fun a u => a = u) hg
    (by rintro a a' _ _ rfl rfl h; exact h.le) (by rintro a _ _ rfl rfl; rfl)
  set S : Fin n → Finset (Fin n) := fun i =>
    univ.filter fun a => ∃ u, A a u ∧ krun c l i ≤ krun c l u with hS
  have h1 : ∀ τ : Equiv.Perm (Fin n),
      (cnt (fun x => x < n) (krun c l) (brun n c (fun k => (τ k : ℕ)) l) : ℝ) ≤
        ∑ i, (((S i).filter fun a => ∀ x ∈ S i, c x ≤ c a → τ a ≤ τ x).card : ℝ) := by
    intro τ
    obtain ⟨h2, h3⟩ := trun_brun (θ := n) (β := fun k => (τ k : ℕ)) (fun k => (τ k).2) l n c
      (fun k => (τ k : ℕ)) (fun a u => a = u) le_rfl (by rintro a _ rfl; exact le_rfl)
      (fun u _ => ⟨u, rfl, rfl⟩)
    have h4 : ∀ q : Fin n × Fin n, ∃ a, brun n c (fun k => (τ k : ℕ)) l q.2 < n → A a q.2 ∧
        brun n c (fun k => (τ k : ℕ)) l q.2 = τ a := by
      intro q
      by_cases h : brun n c (fun k => (τ k : ℕ)) l q.2 < n
      · obtain ⟨a, ha⟩ := h3 q.2 h
        exact ⟨a, fun _ => ha⟩
      · exact ⟨q.2, fun h' => absurd h' h⟩
    rw [← Nat.cast_sum, Nat.cast_le]
    unfold cnt
    rw [← card_sigma]
    choose f hf using h4
    refine card_le_card_of_injOn (fun q => ⟨q.1, f q⟩) ?_ ?_
    · rintro ⟨i, v⟩ hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq
      obtain ⟨h5, h6, h7⟩ := hq
      obtain ⟨h8, h9⟩ := hf (i, v) h6
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and, mem_filter, hS]
      refine ⟨⟨v, h8, h5⟩, ?_⟩
      rintro x ⟨u, hu, hiu⟩ hxa
      have h10 : krun c l u ≤ krun c l v := by
        rcases hxa.lt_or_eq with h | h
        · exact hmono _ _ _ _ hu h8 h
        · have : x = f (i, v) := hg.inj h
          subst this
          rw [huniq _ _ _ hu h8]
      have h11 := h7 u hiu h10
      have h12 := h2 _ _ hu
      rw [Fin.le_def]
      have h13 : brun n c (fun k => (τ k : ℕ)) l v = (τ (f (i, v)) : ℕ) := h9
      have h14 : brun n c (fun k => (τ k : ℕ)) l u ≤ (τ x : ℕ) := h12
      have h15 : brun n c (fun k => (τ k : ℕ)) l v ≤ brun n c (fun k => (τ k : ℕ)) l u := h11
      omega
    · rintro ⟨i, v⟩ hq ⟨i', v'⟩ hq' h
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq hq'
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨rfl, h⟩ := h
      have h8 := (hf (i, v) hq.2.1).1
      have h9 := (hf (i, v') hq'.2.1).1
      rw [h] at h8
      rw [Prod.mk.injEq]
      exact ⟨rfl, huniq _ _ _ h8 h9⟩
  refine (sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun i _ => records c hg.inj (S i)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Other names for the slots. -/
noncomputable def names (T : ℕ) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + T)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr τ (Equiv.refl (Fin T)))).trans finSumFinEquiv

lemma names_left (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    names T τ (Fin.castAdd T k) = Fin.castAdd T (τ k) := by simp [names]

lemma names_right (τ : Equiv.Perm (Fin n)) (k : Fin T) :
    names T τ (Fin.natAdd n k) = Fin.natAdd n k := by simp [names]

lemma one_names (P : ℕ → Prop) (κ : Fin (n + T) → ℕ) (i : Fin T → Fin n) (ε : Fin T → Bool)
    (τ : Equiv.Perm (Fin n)) :
    one false P κ (fun j => τ (i j)) ε = cnt P (krun (fst (κ ∘ names T τ)) (lst (κ ∘ names T τ) i ε))
      (brun n (fst (κ ∘ names T τ)) (fun k => (τ k : ℕ)) (lst (κ ∘ names T τ) i ε)) := by
  have h : Same false τ (fst (κ ∘ names T τ)) (lst (κ ∘ names T τ) i ε) (fst κ)
      (lst κ (fun j => τ (i j)) ε) := by
    refine same_of_rel (ρ := Eq) (by rintro x _ y _ rfl rfl; simp) _ _ _ _ (fun k => ?_) ?_
    · simp only [fst, comp_apply, names_left]
    · unfold lst
      rw [List.forall₂_iff_get]
      refine ⟨by simp, fun j h1 h2 => ?_⟩
      simp [names_right]
  exact (h.ord.cnt (h.brun fun _ => rfl) P).symm

/-- The pairs whose stamp is from the first keys. -/
theorem total_first (o : Way) (n T : ℕ) :
    total false o n T (fun x => x < n) ≤ all n T * (n * (1 + Real.log n)) := by
  classical
  have h1 : ∀ τ : Equiv.Perm (Fin n), total false o n T (fun x => x < n) =
      ∑ σ : Equiv.Perm (Fin (n + T)), ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool, o.sq ε *
        (cnt (fun x => x < n) (krun (fst fun k => (σ k : ℕ)) (lst (fun k => (σ k : ℕ)) i ε))
          (brun n (fst fun k => (σ k : ℕ)) (fun k => (τ k : ℕ))
            (lst (fun k => (σ k : ℕ)) i ε)) : ℝ) := by
    intro τ
    unfold total
    symm
    rw [← Equiv.sum_comp (Equiv.mulRight (names T τ))]
    refine sum_congr rfl fun σ _ => ?_
    exact (sum_congr rfl fun i _ => sum_congr rfl fun ε _ => congrArg (fun q : ℕ => o.sq ε * (q : ℝ))
      (one_names (fun x => x < n) (fun k => (σ k : ℕ)) i ε τ).symm).trans
        (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin T)) τ) fun i => ∑ ε : Fin T → Bool,
          o.sq ε * (one false (fun x => x < n) (fun k => (σ k : ℕ)) i ε : ℝ))
  have h2 : (n.factorial : ℝ) * total false o n T (fun x => x < n) ≤
      n.factorial * (all n T * (n * (1 + Real.log n))) := by
    have h3 : (n.factorial : ℝ) * total false o n T (fun x => x < n) =
        ∑ _τ : Equiv.Perm (Fin n), total false o n T (fun x => x < n) := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [h3, sum_congr rfl fun τ _ => h1 τ, sum_comm]
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (n + T)), ∑ _i : Fin T → Fin n, ∑ ε : Fin T → Bool,
          o.sq ε * ((n.factorial : ℝ) * (n * (1 + Real.log n))) := by
          refine sum_le_sum fun σ _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun i _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun ε _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (first_pairs
            ((fresh_of (κ := fun k => (σ k : ℕ)) (Fin.val_injective.comp σ.injective)).good i ε))
            (o.sq_nonneg ε)
      _ = _ := by
          simp only [o.sq_const, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
            Fintype.card_fun, nsmul_eq_mul, all]
          push_cast
          ring
  exact le_of_mul_le_mul_left h2 (by exact_mod_cast n.factorial_pos)

end Coin
