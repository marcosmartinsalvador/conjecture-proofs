import conjectures.hibbard_deletion.Orders

/-! From different random keys to the grid model. -/

namespace HD

open Finset Function

variable {n M T : ℕ}

/-- All updates. -/
def ups (n M T : ℕ) : Finset (Fin T → Fin n × ℕ) :=
  Fintype.piFinset fun _ => (univ : Finset (Fin n)) ×ˢ Icc 1 M

lemma mem_ups {p : Fin T → Fin n × ℕ} : p ∈ ups n M T ↔ ∀ j, (p j).2 ∈ Icc 1 M := by
  simp [ups, Fintype.mem_piFinset]

lemma sum_ups (hn : 0 < n) (hM : 0 < M) (T : ℕ) (G : List (Fin n × ℕ) → ℝ) :
    ∑ p ∈ ups n M T, G (List.ofFn p) = ((n : ℝ) * M) ^ T * lav n M T G := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hM' : (M : ℝ) ≠ 0 := by positivity
  induction T generalizing G with
  | zero =>
    have h : ups n M 0 = {fun j => j.elim0} := by
      ext p
      rw [mem_ups, mem_singleton]
      exact ⟨fun _ => funext fun j => j.elim0, fun _ j => j.elim0⟩
    rw [h, sum_singleton]
    simp [lav]
  | succ T ih =>
    have h1 : ∑ p ∈ ups n M (T + 1), G (List.ofFn p) =
        ∑ a ∈ (univ : Finset (Fin n)) ×ˢ Icc 1 M, ∑ p ∈ ups n M T, G (a :: List.ofFn p) := by
      rw [← sum_product']
      refine sum_nbij' (fun p => (p 0, fun j => p j.succ)) (fun q => Fin.cons q.1 q.2) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [mem_ups] at hp
        rw [mem_product, mem_product, mem_ups]
        exact ⟨⟨mem_univ _, hp 0⟩, fun j => hp j.succ⟩
      · intro q hq
        rw [mem_product, mem_product, mem_ups] at hq
        rw [mem_ups]
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hq.1.2
        · simpa using hq.2 j
      · intro p _
        exact Fin.cons_self_tail p
      · intro q _
        simp
      · intro p _
        rw [List.ofFn_succ]
    have h2 : ∀ a : Fin n × ℕ, ∑ p ∈ ups n M T, G (a :: List.ofFn p) =
        ((n : ℝ) * M) ^ T * lav n M T (fun l => G (a :: l)) := fun a => ih fun l => G (a :: l)
    rw [h1, sum_congr rfl fun a _ => h2 a, sum_product, lav]
    simp only [← mul_sum]
    rw [pow_succ]
    field_simp
    rw [mul_sum]
    exact sum_congr rfl fun i _ => (mul_div_cancel₀ _ hM').symm

/-- Split the keys into the first keys and the updates. -/
lemma sum_split (F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ) :
    ∑ K ∈ Fintype.piFinset (fun _ : Fin (n + T) => Icc 1 M), total F K =
      ∑ c ∈ Fintype.piFinset (full n M), ∑ p ∈ ups n M T, F c (List.ofFn p) := by
  unfold total
  rw [← sum_product', ← sum_product']
  refine sum_nbij' (fun x => (fst x.1, fun j => (x.2 j, x.1 (Fin.natAdd n j))))
    (fun y => (Fin.append y.1 fun j => (y.2 j).2, fun j => (y.2 j).1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_product, Fintype.mem_piFinset] at hx
    rw [mem_product, mem_full, mem_ups]
    exact ⟨fun k => hx.1 _, fun j => hx.1 _⟩
  · intro y hy
    rw [mem_product, mem_full, mem_ups] at hy
    rw [mem_product, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, mem_univ _⟩
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simpa using hy.1 a
    · simpa using hy.2 a
  · intro x _
    refine Prod.ext ?_ rfl
    funext k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simp [fst]
    · simp
  · intro y _
    refine Prod.ext ?_ ?_
    · funext k; simp [fst]
    · funext j; simp
  · intro x _
    rfl

/-- All choices of different keys. -/
noncomputable def distinct (N M : ℕ) : Finset (Fin N → ℕ) :=
  open Classical in (Fintype.piFinset fun _ => Icc 1 M).filter Injective

lemma mem_distinct {N : ℕ} {K : Fin N → ℕ} :
    K ∈ distinct N M ↔ Injective K ∧ ∀ k, K k ∈ Icc 1 M := by
  rw [distinct, mem_filter, Fintype.mem_piFinset, and_comm]

/-- Most choices of keys are different. -/
lemma card_distinct {N : ℕ} (hN : 0 < N) (hM : 2 * N ^ 2 ≤ M) :
    (M : ℝ) ^ N ≤ 2 * (distinct N M).card := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hNM : N ≤ M := by nlinarith
  have h1 : M.descFactorial N ≤ (distinct N M).card := by
    have h2 : Fintype.card (Fin N ↪ ↥(Icc 1 M)) = M.descFactorial N := by
      rw [Fintype.card_embedding_eq]; simp
    rw [← h2, ← card_univ]
    refine card_le_card_of_injOn (fun f k => ((f k : ↥(Icc 1 M)) : ℕ)) ?_ ?_
    · intro f _
      exact mem_distinct.2 ⟨fun a b h => f.injective (Subtype.ext h), fun k => (f k).2⟩
    · intro f _ g _ h
      ext k
      exact congrFun h k
  have h2 := Nat.pow_sub_le_descFactorial M N
  have h3 : ((M + 1 - N : ℕ) : ℝ) ^ N ≤ (distinct N M).card := by exact_mod_cast h2.trans h1
  have h4 : (M : ℝ) * (1 - N / M) ≤ ((M + 1 - N : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), mul_sub, mul_one, mul_div_cancel₀ _ hM0'.ne']
    push_cast; linarith
  have hNM' : (N : ℝ) / M ≤ 1 := by rw [div_le_one hM0']; exact_mod_cast hNM
  have h5 : 1 + (N : ℝ) * (-(N / M)) ≤ (1 + -(N / M : ℝ)) ^ N :=
    one_add_mul_le_pow (by linarith) N
  have h6 : (N : ℝ) * (N / M) ≤ 1 / 2 := by
    have : 2 * (N : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
    rw [mul_div_assoc', div_le_iff₀ hM0']; linarith
  have h7 : (1 : ℝ) / 2 ≤ (1 - N / M) ^ N := by
    have : (1 + -(N / M : ℝ)) = 1 - N / M := by ring
    rw [this] at h5; linarith
  have h8 : (M : ℝ) ^ N * (1 / 2) ≤ (distinct N M).card := by
    calc _ ≤ (M : ℝ) ^ N * (1 - N / M) ^ N := by gcongr
      _ = ((M : ℝ) * (1 - N / M)) ^ N := by rw [mul_pow]
      _ ≤ ((M + 1 - N : ℕ) : ℝ) ^ N :=
          pow_le_pow_left₀ (mul_nonneg hM0'.le (by linarith)) h4 _
      _ ≤ _ := h3
  linarith

/-- Sums over different keys are bounded by averages in the model. -/
lemma sum_distinct_le (hn : 0 < n) (hM : 2 * (n + T) ^ 2 ≤ M)
    {F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ} (hF : ∀ c l, 0 ≤ F c l) :
    ∑ K ∈ distinct (n + T) M, total F K ≤
      (distinct (n + T) M).card * (n : ℝ) ^ T * (2 * EE n M T F) := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  set F' : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ := fun c l => if Good c l then F c l else 0 with hF'
  have hF0 : ∀ c l, 0 ≤ F' c l := fun c l => by
    simp only [hF']; split_ifs; exacts [hF _ _, le_rfl]
  have h1 : ∑ K ∈ distinct (n + T) M, total F K ≤
      ∑ K ∈ Fintype.piFinset (fun _ : Fin (n + T) => Icc 1 M), total F' K := by
    calc _ = ∑ K ∈ distinct (n + T) M, total F' K := by
          refine sum_congr rfl fun K hK => sum_congr rfl fun i _ => ?_
          have := (fresh_of (mem_distinct.1 hK).1).good i
          simp only [hF']
          rw [ite_eq_left]
          exact this
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun K _ _ => sum_nonneg fun i _ => hF0 _ _
          exact filter_subset _ _
  have h2 : ∑ K ∈ Fintype.piFinset (fun _ : Fin (n + T) => Icc 1 M), total F' K =
      (M : ℝ) ^ (n + T) * (n : ℝ) ^ T * EE n M T F := by
    rw [sum_split, sum_congr rfl fun c _ => sum_ups hn hM0 T (F' c), ← mul_sum]
    have h3 : ∑ c ∈ Fintype.piFinset (full n M), lav n M T (F' c) = (M : ℝ) ^ n * EE n M T F := by
      unfold EE cav
      have h4 : ∏ k : Fin n, ((full n M k).card : ℝ) = (M : ℝ) ^ n := by
        simp [full, prod_const]
      rw [h4, mul_div_cancel₀ _ (by positivity)]
    rw [h3]; ring
  have h3 := card_distinct (N := n + T) (by omega) hM
  have h4 : 0 ≤ EE n M T F := EE_nonneg fun c l _ _ _ _ => hF c l
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ (2 * (distinct (n + T) M).card) * (n : ℝ) ^ T * EE n M T F := by gcongr
    _ = _ := by ring

variable {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ}

/-- The average depth as an average over different keys. -/
lemma average_eq (hj : BinaryTree.Keeps join) (hb : BinaryTree.Blind join) (hn : 0 < n) :
    averageDepth join n T * ((distinct (n + T) M).card * (n : ℝ) ^ T * n) =
      ∑ K ∈ distinct (n + T) M, total (deep join) K := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hf : ((n + T).factorial : ℝ) ≠ 0 := by positivity
  have h1 := sum_perm (join := join) hb (distinct (n + T) M) fun K => mem_distinct
  have h2 : ∀ σ : Equiv.Perm (Fin (n + T)), ∑ d : Fin T → Fin n,
      ((afterUpdates join n (fun i => if h : i < n + T then σ ⟨i, h⟩ else 0)
        (fun t => if h : t < T then d ⟨t, h⟩ else 0) T).depthSum 0 : ℝ) / n =
      total (deep join) (fun k => (σ k : ℕ)) / n := by
    intro σ
    have h3 := total_eq (n := n) (T := T) hj (κ := fun k => (σ k : ℕ))
      (Fin.val_injective.comp σ.injective)
    rw [← sum_div, ← h3]
    rfl
  unfold averageDepth
  rw [sum_congr rfl fun σ _ => h2 σ, ← sum_div, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h3 : ∑ K ∈ distinct (n + T) M, total (deep join) K =
      (distinct (n + T) M).card * (∑ σ : Equiv.Perm (Fin (n + T)),
        total (deep join) (fun k => (σ k : ℕ))) / (n + T).factorial := by
    rw [eq_div_iff hf, mul_comm, h1]
  rw [h3]
  push_cast
  field_simp

end HD
