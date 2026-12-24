import conjectures.union_closed_loglog.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elements can be cut into few blocks so that many members miss the block of many elements: a member of a set `G` is covered by
`2 q` random members of `G` with probability at least one half, when there is no matching of size `q + 1`. -/

namespace UCL
open Finset Real

variable {ι : Type} [DecidableEq ι]

/-- `x` has no element of `S` that all sets of `τ` miss -/
def Cov (X : ι → ℕ → Bool) (S : Finset ℕ) {r : ℕ} (τ : Fin r → ι) (x : ι) : Prop :=
  ∀ k ∈ S, (∀ j, X (τ j) k = false) → X x k = false

instance (X : ι → ℕ → Bool) (S : Finset ℕ) {r : ℕ} (τ : Fin r → ι) (x : ι) : Decidable (Cov X S τ x) := by
  unfold Cov; infer_instance

/-- member `j` has an element of `S` of its own -/
def Priv (X : ι → ℕ → Bool) (S : Finset ℕ) {r : ℕ} (σ : Fin r → ι) (j : Fin r) : Prop :=
  ∃ k ∈ S, X (σ j) k = true ∧ ∀ j', j' ≠ j → X (σ j') k = false

instance (X : ι → ℕ → Bool) (S : Finset ℕ) {r : ℕ} (σ : Fin r → ι) (j : Fin r) : Decidable (Priv X S σ j) := by
  unfold Priv; infer_instance

omit [DecidableEq ι] in
/-- at most `q` members of a tuple have an element of their own -/
lemma card_priv_le {A : Finset ι} {X : ι → ℕ → Bool} {n q r : ℕ} {S : Finset ℕ}
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (hS : ∀ i ∈ S, i < n) (σ : Fin r → ι) (hσ : ∀ j, σ j ∈ A) :
    (univ.filter fun j => Priv X S σ j).card ≤ q := by
  by_contra hcon
  have hc : q + 1 ≤ (univ.filter fun j => Priv X S σ j).card := by omega
  let e := (univ.filter fun j => Priv X S σ j).orderEmbOfCardLe hc
  have he : ∀ j, Priv X S σ (e j) := fun j =>
    (mem_filter.1 (orderEmbOfCardLe_mem _ hc j)).2
  choose s hs h1 h2 using he
  refine hM s (fun j => σ (e j)) (fun j => hS _ (hs j)) (fun j => hσ _) fun j k => ?_
  constructor
  · intro h
    by_contra hjk
    have := h2 k (e j) (fun h => hjk (e.injective h))
    rw [this] at h; exact absurd h (by simp)
  · rintro rfl; exact h1 j

omit [DecidableEq ι] in
/-- a random member of `G` is covered by `2 q` others with probability at least one half -/
lemma sum_cov_ge {A : Finset ι} {X : ι → ℕ → Bool} {n q : ℕ} {S : Finset ℕ}
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (hS : ∀ i ∈ S, i < n) (G : Finset ι) (hG : G ⊆ A) :
    G.card ^ (2 * q) * G.card ≤
      2 * ∑ τ ∈ Fintype.piFinset (fun _ : Fin (2 * q) => G), (G.filter (Cov X S τ)).card := by
  set T := Fintype.piFinset (fun _ : Fin (2 * q + 1) => G) with hT
  have hTc : T.card = G.card ^ (2 * q) * G.card := by
    rw [hT, Fintype.card_piFinset_const, pow_succ]
  -- the symmetry
  have hsym : ∀ j : Fin (2 * q + 1), (T.filter fun σ => Priv X S σ j).card =
      (T.filter fun σ => Priv X S σ 0).card := by
    intro j
    refine card_nbij' (fun σ => σ ∘ Equiv.swap 0 j) (fun σ => σ ∘ Equiv.swap 0 j) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, Set.mem_ofPred_eq, hT, Fintype.mem_piFinset] at hσ ⊢
      refine ⟨fun a => hσ.1 _, ?_⟩
      obtain ⟨k, hk, h1, h2⟩ := hσ.2
      refine ⟨k, hk, by simpa using h1, fun j' hj' => h2 _ fun h => hj' ?_⟩
      have := congrArg (Equiv.swap 0 j) h
      simpa using this
    · intro σ hσ
      simp only [coe_filter, Set.mem_ofPred_eq, hT, Fintype.mem_piFinset] at hσ ⊢
      refine ⟨fun a => hσ.1 _, ?_⟩
      obtain ⟨k, hk, h1, h2⟩ := hσ.2
      refine ⟨k, hk, by simpa using h1, fun j' hj' => h2 _ fun h => hj' ?_⟩
      have := congrArg (Equiv.swap 0 j) h
      simpa using this
    · intro σ _; ext a; simp
    · intro σ _; ext a; simp
  have hdc : ∑ j : Fin (2 * q + 1), (T.filter fun σ => Priv X S σ j).card =
      ∑ σ ∈ T, (univ.filter fun j => Priv X S σ j).card := by
    simp only [card_filter]; rw [sum_comm]
  have h1 : (2 * q + 1) * (T.filter fun σ => Priv X S σ 0).card ≤ T.card * q := by
    calc _ = ∑ j : Fin (2 * q + 1), (T.filter fun σ => Priv X S σ j).card := by
          rw [sum_congr rfl fun j _ => hsym j]; simp
      _ ≤ ∑ σ ∈ T, q := by
          rw [hdc]
          exact sum_le_sum fun σ hσ => card_priv_le hM hS σ fun j => hG (Fintype.mem_piFinset.1 hσ j)
      _ = _ := by simp
  have h2 : 2 * (T.filter fun σ => Priv X S σ 0).card ≤ T.card := by
    by_contra hcon
    have h3 : T.card + 1 ≤ 2 * (T.filter fun σ => Priv X S σ 0).card := by omega
    nlinarith
  -- splitting off the first member
  have h4 : ∑ τ ∈ Fintype.piFinset (fun _ : Fin (2 * q) => G), (G.filter (Cov X S τ)).card =
      (T.filter fun σ => ¬ Priv X S σ 0).card := by
    rw [← card_sigma]
    refine card_nbij' (fun p => Fin.cons p.2 p.1) (fun σ => ⟨fun j => σ j.succ, σ 0⟩) ?_ ?_ ?_ ?_
    · rintro ⟨τ, x⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Fintype.mem_piFinset, mem_filter] at h
      simp only [coe_filter, Set.mem_ofPred_eq, hT, Fintype.mem_piFinset]
      refine ⟨fun a => Fin.cases h.2.1 (fun j => h.1 j) a, ?_⟩
      rintro ⟨k, hk, h5, h6⟩
      have h7 := h.2.2 k hk (fun j => by simpa using h6 j.succ (Fin.succ_ne_zero j))
      simp only [Fin.cons_zero] at h5
      rw [h5] at h7; exact absurd h7 (by simp)
    · intro σ h
      simp only [coe_filter, Set.mem_ofPred_eq, hT, Fintype.mem_piFinset] at h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Fintype.mem_piFinset, mem_filter]
      refine ⟨fun j => h.1 _, h.1 _, fun k hk h5 => ?_⟩
      by_contra h6
      refine h.2 ⟨k, hk, by simpa using h6, fun j' hj' => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj'
      exact h5 j
    · rintro ⟨τ, x⟩ _; simp
    · intro σ _; ext a; refine Fin.cases ?_ (fun j => ?_) a <;> simp
  have h5 := card_filter_add_card_filter_not (s := T) (fun σ => Priv X S σ 0)
  rw [h4, ← hTc]; omega

/-- the greedy choice of the blocks -/
lemma blocks_step {A : Finset ι} {X : ι → ℕ → Bool} {n q : ℕ} {S : Finset ℕ} {t : ℕ → ℝ} {G : ℕ → Finset ι} {p : ℝ}
    (hA : A.Nonempty)
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (hp1 : p ≤ 1)
    (hS : ∀ i ∈ S, i < n) (ht : ∀ i ∈ S, 0 ≤ t i) (hG : ∀ i ∈ S, G i ⊆ A)
    (hG0 : ∀ i ∈ S, ∀ x ∈ G i, X x i = false)
    (hGp : ∀ i ∈ S, p * (A.card : ℝ) ^ (2 * q) ≤ ((G i).card : ℝ) ^ (2 * q)) (J : ℕ) :
    ∀ S' ⊆ S, ∃ b : ℕ → ℕ, (∀ i, b i ≤ J) ∧
      (1 - (1 - p) ^ J) * ∑ i ∈ S', t i * ((G i).card / 2) ≤
        ∑ i ∈ S', t i * ((G i).filter (fun x => ∀ k ∈ S', b k = b i → X x k = false)).card := by
  induction J with
  | zero =>
    intro S' hS'
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    simp only [pow_zero, sub_self, zero_mul]
    exact sum_nonneg fun i hi => mul_nonneg (ht i (hS' hi)) (Nat.cast_nonneg _)
  | succ J ih =>
    intro S' hS'
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - (1 - p) ^ J := ⟨_, rfl⟩
    have hc1 : 0 ≤ 1 - c := by rw [hc]; have := pow_nonneg (sub_nonneg.2 hp1) J; linarith
    have hc' : 1 - (1 - p) ^ (J + 1) = c + p * (1 - c) := by rw [hc]; ring
    set T := Fintype.piFinset (fun _ : Fin (2 * q) => A) with hT
    have hTn : T.Nonempty := by
      obtain ⟨a, ha⟩ := hA
      exact ⟨fun _ => a, Fintype.mem_piFinset.2 fun _ => ha⟩
    have hTc : (T.card : ℝ) = (A.card : ℝ) ^ (2 * q) := by
      rw [hT, Fintype.card_piFinset_const]; push_cast; rfl
    -- the average over the tuple
    have key : ∑ _τ ∈ T, (c + p * (1 - c)) * ∑ i ∈ S', t i * ((G i).card / 2) ≤
        ∑ τ ∈ T, ∑ i ∈ S', t i * (if ∀ j, τ j ∈ G i then (((G i).filter (Cov X S τ)).card : ℝ)
          else (G i).card / 2 * c) := by
      rw [sum_comm, sum_const, nsmul_eq_mul, mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' := hS' hi
      rw [← mul_sum, sum_ite, sum_const, nsmul_eq_mul]
      have e1 : (T.filter fun τ => ∀ j, τ j ∈ G i) = Fintype.piFinset (fun _ : Fin (2 * q) => G i) := by
        ext τ
        simp only [hT, mem_filter, Fintype.mem_piFinset]
        exact ⟨fun h => h.2, fun h => ⟨fun j => hG i hi' (h j), h⟩⟩
      have e2 := sum_cov_ge hM hS (G i) (hG i hi')
      have e2' : ((G i).card : ℝ) ^ (2 * q) * ((G i).card / 2) ≤
          ∑ τ ∈ T.filter (fun τ => ∀ j, τ j ∈ G i), (((G i).filter (Cov X S τ)).card : ℝ) := by
        rw [e1]
        have : (((G i).card : ℝ) ^ (2 * q) * (G i).card) ≤
            2 * ∑ τ ∈ Fintype.piFinset (fun _ : Fin (2 * q) => G i), (((G i).filter (Cov X S τ)).card : ℝ) := by
          exact_mod_cast e2
        linarith
      have e3 : ((T.filter fun τ => ¬ ∀ j, τ j ∈ G i).card : ℝ) = T.card - ((G i).card : ℝ) ^ (2 * q) := by
        have h1 := card_filter_add_card_filter_not (s := T) (fun τ => ∀ j, τ j ∈ G i)
        rw [e1, Fintype.card_piFinset_const] at h1
        have h2 : (((G i).card ^ (2 * q) + (T.filter fun τ => ¬ ∀ j, τ j ∈ G i).card : ℕ) : ℝ) = T.card := by
          rw [h1]
        push_cast at h2; linarith
      rw [e3]
      have e4 := hGp i hi'
      rw [← hTc] at e4
      have e5 : (0 : ℝ) ≤ (G i).card / 2 := by positivity
      have e6 : (T.card : ℝ) * ((c + p * (1 - c)) * ((G i).card / 2)) ≤
          ((G i).card : ℝ) ^ (2 * q) * ((G i).card / 2) +
            (T.card - ((G i).card : ℝ) ^ (2 * q)) * ((G i).card / 2 * c) := by
        have : 0 ≤ (((G i).card : ℝ) ^ (2 * q) - p * T.card) * ((1 - c) * ((G i).card / 2)) :=
          mul_nonneg (by linarith) (mul_nonneg hc1 e5)
        nlinarith
      calc _ = t i * ((T.card : ℝ) * ((c + p * (1 - c)) * ((G i).card / 2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (e6.trans (by linarith)) (ht i hi')
    obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le hTn key
    obtain ⟨b, hb, hb1⟩ := ih (S'.filter fun i => ¬ ∀ j, τ j ∈ G i) ((filter_subset _ _).trans hS')
    refine ⟨fun i => if ∀ j, τ j ∈ G i then J + 1 else b i, fun i => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact le_rfl
      · exact (hb i).trans (Nat.le_succ J)
    rw [hc']
    refine hτ.trans ?_
    rw [← hc, mul_sum] at hb1
    rw [← sum_filter_add_sum_filter_not S' (fun i => ∀ j, τ j ∈ G i),
      ← sum_filter_add_sum_filter_not S' (fun i => ∀ j, τ j ∈ G i)
        (fun i => t i * (((G i).filter _).card : ℝ))]
    refine add_le_add (sum_le_sum fun i hi => ?_) ?_
    · obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
      rw [ite_eq_left hi2]
      refine mul_le_mul_of_nonneg_left ?_ (ht i (hS' hi1))
      norm_cast
      refine card_le_card fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hx1, fun k hk hbk => ?_⟩
      dsimp only at hbk
      rw [ite_eq_left hi2] at hbk
      have hk2 : ∀ j, τ j ∈ G k := by
        by_contra h
        rw [ite_eq_right h] at hbk
        have := hb k; omega
      exact hx2 k (hS' hk) fun j => hG0 k (hS' hk) _ (hk2 j)
    · refine le_trans (le_of_eq ?_) (hb1.trans (sum_le_sum fun i hi => ?_))
      · refine sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (mem_filter.1 hi).2]; ring
      · obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
        refine mul_le_mul_of_nonneg_left ?_ (ht i (hS' hi1))
        norm_cast
        refine card_le_card fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hx1, fun k hk hbk => ?_⟩
        dsimp only at hbk
        rw [ite_eq_right hi2] at hbk
        by_cases hk2 : ∀ j, τ j ∈ G k
        · rw [ite_eq_left hk2] at hbk
          have := hb i; omega
        · rw [ite_eq_right hk2] at hbk
          exact hx2 k (mem_filter.2 ⟨hk, hk2⟩) hbk

theorem good_blocks (A : Finset ι) (X : ι → ℕ → Bool) (n q : ℕ) (θ : ℝ) (S : Finset ℕ) (t : ℕ → ℝ)
    (G : ℕ → Finset ι) (hA : A.Nonempty)
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hS : ∀ i ∈ S, i < n) (ht : ∀ i ∈ S, 0 ≤ t i) (hG : ∀ i ∈ S, G i ⊆ A)
    (hG0 : ∀ i ∈ S, ∀ x ∈ G i, X x i = false) (hGc : ∀ i ∈ S, θ / 2 * A.card ≤ (G i).card) :
    ∃ b : ℕ → ℕ, (∀ i ∈ S, b i ≤ ⌈(2 / θ) ^ (2 * q)⌉₊) ∧
      θ / 16 * A.card * ∑ i ∈ S, t i ≤
        ∑ i ∈ S, t i * ((G i).filter (fun x => ∀ k ∈ S, b k = b i → X x k = false)).card := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (θ / 2) ^ (2 * q) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp]; exact pow_le_one₀ (by positivity) (by linarith)
  have hGp : ∀ i ∈ S, p * (A.card : ℝ) ^ (2 * q) ≤ ((G i).card : ℝ) ^ (2 * q) := fun i hi => by
    rw [hp, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hGc i hi) _
  obtain ⟨b, hb, h⟩ := blocks_step hA hM hp1 hS ht hG hG0 hGp ⌈(2 / θ) ^ (2 * q)⌉₊ S Subset.rfl
  refine ⟨b, fun i _ => hb i, le_trans ?_ h⟩
  have h1 : (1 - p) ^ ⌈(2 / θ) ^ (2 * q)⌉₊ ≤ 1 / 2 := by
    set J := ⌈(2 / θ) ^ (2 * q)⌉₊ with hJ
    have h2 : 1 ≤ p * J := by
      have h3 : (2 / θ) ^ (2 * q) ≤ (J : ℝ) := Nat.le_ceil _
      calc (1 : ℝ) = p * (2 / θ) ^ (2 * q) := by
            rw [hp, ← mul_pow, div_mul_div_comm, mul_comm θ 2, div_self (by positivity), one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hp0.le
    calc (1 - p) ^ J ≤ (exp (-p)) ^ J :=
          pow_le_pow_left₀ (by linarith) (by have := add_one_le_exp (-p); linarith) _
      _ = exp (-(p * J)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ exp (-1) := exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
          rw [exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by have := exp_one_gt_d9; linarith)
  have h4 : 0 ≤ ∑ i ∈ S, t i * ((G i).card / 2 : ℝ) :=
    sum_nonneg fun i hi => mul_nonneg (ht i hi) (by positivity)
  have h5 : θ / 4 * A.card * ∑ i ∈ S, t i ≤ ∑ i ∈ S, t i * ((G i).card / 2 : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (hGc i hi) (ht i hi)
    linarith
  have h6 : 0 ≤ θ * A.card * ∑ i ∈ S, t i := mul_nonneg (by positivity) (sum_nonneg ht)
  calc _ ≤ 1 / 2 * ∑ i ∈ S, t i * ((G i).card / 2 : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h4

end UCL
