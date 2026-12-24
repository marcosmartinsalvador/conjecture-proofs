import conjectures.hibbard_deletion_coin.Link
import conjectures.hibbard_deletion_coin.Runs
import Mathlib.Data.Fintype.CardEmbedding

/-! From random orders to the grid, and from one side to both. -/

namespace Coin

open Finset Function

variable {n T : ℕ}

/-! ### Only the order of the keys matters -/

/-- Runs whose keys correspond to each other are in the same order. -/
lemma same_of_rel {r : Bool} {τ : Equiv.Perm (Fin n)} {ρ : ℕ → ℕ → Prop}
    (hρ : ∀ x x' y y', ρ x x' → ρ y y' → (x < y ↔ if r then y' < x' else x' < y')) :
    ∀ (l l' : List (Fin n × Bool × ℕ)) (c c' : Fin n → ℕ), (∀ k, ρ (c k) (c' (τ k))) →
      List.Forall₂ (fun p p' => p'.1 = τ p.1 ∧ p'.2.1 = xor r p.2.1 ∧ ρ p.2.2 p'.2.2) l l' →
      Same r τ c l c' l' := by
  intro l l' c c' hc h
  induction h generalizing c c' with
  | nil => exact fun x y => hρ _ _ _ _ (hc x) (hc y)
  | @cons p p' l l' hp _ ih =>
    refine ⟨fun x y => hρ _ _ _ _ (hc x) (hc y), hp.1, hp.2.1, ih _ _ fun k => ?_⟩
    rw [hp.1]
    by_cases hk : k = p.1
    · subst hk; simpa using hp.2.2
    · rw [update_of_ne hk, update_of_ne (fun h => hk (τ.injective h))]; exact hc k

lemma one_rel {κ κ' : Fin (n + T) → ℕ} {ρ : ℕ → ℕ → Prop} (hκ : ∀ k, ρ (κ k) (κ' k))
    (hρ : ∀ x x' y y', ρ x x' → ρ y y' → (x < y ↔ x' < y')) (x : Bool) (P : ℕ → Prop) (i : Fin T → Fin n)
    (ε : Fin T → Bool) : one x P κ i ε = one x P κ' i ε := by
  have h : Same false (Equiv.refl (Fin n)) (fst κ) (lst κ i ε) (fst κ') (lst κ' i ε) := by
    refine same_of_rel (ρ := ρ) (by simpa using hρ) _ _ _ _ (fun k => hκ _) ?_
    unfold lst
    rw [List.forall₂_iff_get]
    exact ⟨by simp, fun j h1 h2 => by simpa using hκ _⟩
  exact h.ord.cnt (h.runS x fun _ => rfl) P

lemma oneL_rel {κ κ' : Fin (n + T) → ℕ} {ρ : ℕ → ℕ → Prop} (hκ : ∀ k, ρ (κ k) (κ' k))
    (hρ : ∀ x x' y y', ρ x x' → ρ y y' → (x < y ↔ y' < x')) (x : Bool) (P : ℕ → Prop) (i : Fin T → Fin n)
    (ε : Fin T → Bool) : oneL x P κ i ε = one x P κ' i (fun j => !ε j) := by
  have h : Same true (Equiv.refl (Fin n)) (fst κ) (lst κ i ε) (fst κ')
      (lst κ' i fun j => !ε j) := by
    refine same_of_rel (ρ := ρ) (by simpa using hρ) _ _ _ _ (fun k => hκ _) ?_
    unfold lst
    rw [List.forall₂_iff_get]
    exact ⟨by simp, fun j h1 h2 => by simpa using hκ _⟩
  exact h.ord.cntL (h.runS x fun _ => rfl) P

lemma one_map {e : ℕ → ℕ} (he : StrictMono e) (x : Bool) (P : ℕ → Prop) (κ : Fin (n + T) → ℕ)
    (i : Fin T → Fin n) (ε : Fin T → Bool) : one x P (fun k => e (κ k)) i ε = one x P κ i ε :=
  (one_rel (ρ := fun x x' => x' = e x) (fun _ => rfl)
    (by rintro x _ y _ rfl rfl; exact he.lt_iff_lt.symm) x P i ε).symm

/-! ### Both sides -/

/-- The chance of a row of sides. -/
noncomputable def Way.sq (o : Way) {T : ℕ} (ε : Fin T → Bool) : ℝ := ∏ j : Fin T, (o.at j).wt (ε j)

lemma Way.sq_nonneg (o : Way) {T : ℕ} (ε : Fin T → Bool) : 0 ≤ o.sq ε :=
  prod_nonneg fun _ _ => Way.wt_nonneg _ _

lemma Way.sq_sum (o : Way) (T : ℕ) : ∑ ε : Fin T → Bool, o.sq ε = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin T => (univ : Finset Bool))
    fun j b => (o.at j).wt b).symm
  rw [Fintype.piFinset_univ] at h
  unfold sq
  rw [h]
  exact prod_eq_one fun j _ => (o.at j).wt_sum

lemma Way.sq_const (o : Way) (T : ℕ) (r : ℝ) : ∑ ε : Fin T → Bool, o.sq ε * r = r := by
  rw [← sum_mul, o.sq_sum, one_mul]

lemma Way.sq_sw (o : Way) {T : ℕ} (ε : Fin T → Bool) : o.sw.sq ε = o.sq fun j => !ε j := by
  unfold sq
  refine prod_congr rfl fun j _ => ?_
  rw [← Way.at_succ, Way.at_succ', Way.wt_sw]

lemma Way.sq_succ (o : Way) {T : ℕ} (ε : Fin (T + 1) → Bool) :
    o.sq ε = o.wt (ε 0) * o.sw.sq fun j => ε j.succ := by
  unfold sq
  rw [Fin.prod_univ_succ]
  rfl

/-- The number of all choices. -/
noncomputable def all (n T : ℕ) : ℝ := (n + T).factorial * (n : ℝ) ^ T

/-- The sum over all choices of the number of pairs on one side, averaged over the sides. -/
noncomputable def total (x : Bool) (o : Way) (n T : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (n + T)), ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
    o.sq ε * (one x P (fun k => (σ k : ℕ)) i ε : ℝ)

/-- The other side is the same, with the other side first. -/
lemma total_left (x : Bool) (o : Way) (n T : ℕ) (P : ℕ → Prop) :
    ∑ σ : Equiv.Perm (Fin (n + T)), ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
      o.sq ε * (oneL x P (fun k => (σ k : ℕ)) i ε : ℝ) = total x o.sw n T P := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin (n + T))))]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
  have e : ∀ F : (Fin T → Bool) → ℝ, ∑ ε, F ε = ∑ ε : Fin T → Bool, F (fun j => !ε j) := by
    intro F
    exact (Equiv.sum_comp (Function.Involutive.toPerm (fun (ε : Fin T → Bool) j => !ε j)
      fun ε => by funext j; simp) F).symm
  rw [e]
  refine sum_congr rfl fun ε _ => ?_
  rw [oneL_rel (ρ := fun x x' => x + x' + 1 = n + T) (κ' := fun k => (σ k : ℕ)) ?_ ?_]
  · simp only [Bool.not_not, o.sq_sw]
  · intro k
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  · intro x x' y y' h1 h2; omega

/-- A sum of a function of the tree over all choices, averaged over the sides. -/
noncomputable def treeSum (x : Bool) (o : Way) (n T : ℕ) (Ψ : BinaryTree ℕ → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (n + T)), ∑ d : Fin T → Fin n, ∑ ε : Fin T → Bool,
    o.sq ε * Ψ (afterUpdates (joinOf x) n (fun i => if h : i < n + T then σ ⟨i, h⟩ else 0)
      (fun t => if h : t < T then d ⟨t, h⟩ else 0)
      (fun t => if h : t < T then ε ⟨t, h⟩ else false) T)

lemma all_pos (hn : 0 < n) : 0 < all n T := by unfold all; positivity

/-- The average depth when the sides go as `o` says. -/
noncomputable def avg (x : Bool) (o : Way) (n T : ℕ) : ℝ :=
  ∑ ε : Fin T → Bool, o.sq ε *
    averageDepth (joinOf x) (fun t => if h : t < T then ε ⟨t, h⟩ else false) n T

lemma average_eq (x : Bool) (o : Way) (hn : 0 < n) :
    avg x o n T * (all n T * n) = treeSum x o n T fun t => (t.depthSum 0 : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := all_pos (T := T) hn
  have h1 : (Fintype.card (Equiv.Perm (Fin (n + T))) * Fintype.card (Fin T → Fin n) : ℝ) =
      all n T := by
    unfold all
    rw [Fintype.card_perm, Fintype.card_fun]
    simp
  have h2 : treeSum x o n T (fun t => (t.depthSum 0 : ℝ)) =
      ∑ ε : Fin T → Bool, o.sq ε * ∑ σ : Equiv.Perm (Fin (n + T)), ∑ d : Fin T → Fin n,
        ((afterUpdates (joinOf x) n (fun i => if h : i < n + T then σ ⟨i, h⟩ else 0)
          (fun t => if h : t < T then d ⟨t, h⟩ else 0)
          (fun t => if h : t < T then ε ⟨t, h⟩ else false) T).depthSum 0 : ℝ) := by
    unfold treeSum
    rw [sum_congr rfl fun σ _ => sum_comm, sum_comm]
    simp only [← mul_sum]
  rw [h2]
  unfold avg averageDepth
  rw [h1, sum_mul]
  refine sum_congr rfl fun ε _ => ?_
  simp only [← sum_div]
  field_simp

lemma treeSum_eq (x : Bool) (o : Way) (Ψ : BinaryTree ℕ → ℝ) :
    treeSum x o n T Ψ = ∑ σ : Equiv.Perm (Fin (n + T)), ∑ ε : Fin T → Bool, ∑ i : Fin T → Fin n,
      o.sq ε * Ψ (trt x (insertAll (ext (fst fun k => (σ k : ℕ))) n) (fst fun k => (σ k : ℕ))
        (lst (fun k => (σ k : ℕ)) i ε)) := by
  unfold treeSum
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ε _ => ?_
  rw [← mul_sum, ← mul_sum]
  exact congrArg _
    (sum_depth x Ψ (κ := fun k => (σ k : ℕ)) (Fin.val_injective.comp σ.injective) ε)

lemma treeSum_mono (x : Bool) (o : Way) {Ψ Φ : BinaryTree ℕ → ℝ}
    (h : ∀ t : BinaryTree ℕ, t.keys.length = n → Ψ t ≤ Φ t) :
    treeSum x o n T Ψ ≤ treeSum x o n T Φ := by
  rw [treeSum_eq, treeSum_eq]
  refine sum_le_sum fun σ _ => sum_le_sum fun ε _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h _ ?_) (o.sq_nonneg ε)
  exact (inv_end x (κ := fun k => (σ k : ℕ)) (Fin.val_injective.comp σ.injective) i ε).2

lemma treeSum_const (x : Bool) (o : Way) (a : ℝ) : treeSum x o n T (fun _ => a) = all n T * a := by
  unfold treeSum all
  simp only [o.sq_const, sum_const, card_univ, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The average depth is at most the average number of pairs on one side, when one side is first,
and the same when the other side is first. -/
lemma average_le (x : Bool) (o : Way) (hn : 0 < n) :
    avg x o n T * (all n T * n) ≤
      total x o n T (fun _ => True) + total x o.sw n T (fun _ => True) := by
  rw [average_eq x o hn, treeSum_eq, ← total_left]
  unfold total
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun ε _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (o.sq_nonneg ε)
  exact_mod_cast (inv_end x (κ := fun k => (σ k : ℕ)) (Fin.val_injective.comp σ.injective) i ε).1

/-! ### Random orders and random keys -/

/-- Different keys are the values of an increasing function at a permutation. -/
lemma exists_order {N M : ℕ} {K : Fin N → ℕ} (hK : Injective K) (hM : ∀ k, K k ≤ M) :
    ∃ (e : ℕ → ℕ) (τ : Equiv.Perm (Fin N)), StrictMono e ∧ ∀ k, K k = e (τ k) := by
  classical
  have hcard : (univ.image K).card = N := by
    rw [card_image_of_injective _ hK, card_univ, Fintype.card_fin]
  set o := (univ.image K).orderEmbOfFin hcard with ho
  have h1 : ∀ k, ∃ j, o j = K k := by
    intro k
    have h2 : K k ∈ Set.range o := by
      rw [ho, range_orderEmbOfFin]
      simp
    exact h2
  choose τ0 hτ using h1
  have hinj : Injective τ0 := fun a b hab => hK (by rw [← hτ a, ← hτ b, hab])
  have hle : ∀ j, o j ≤ M := by
    intro j
    have : o j ∈ univ.image K := orderEmbOfFin_mem _ _ _
    obtain ⟨k, _, hk⟩ := mem_image.1 this
    rw [← hk]; exact hM k
  refine ⟨fun x => if h : x < N then o ⟨x, h⟩ else M + 1 + x,
    Equiv.ofBijective τ0 (Finite.injective_iff_bijective.1 hinj), ?_, ?_⟩
  · intro x y hxy
    by_cases hy : y < N
    · have hx : x < N := by omega
      simp only [hx, hy, dite_true]
      exact o.strictMono (by simpa using hxy)
    · by_cases hx : x < N
      · simp only [hx, hy, dite_true, dite_false]
        have := hle ⟨x, hx⟩
        omega
      · simp only [hx, hy, dite_false]; omega
  · intro k
    simp only [Equiv.ofBijective_apply, Fin.is_lt, dite_true, Fin.eta, hτ]

open Classical in
/-- The choices of different keys. -/
noncomputable def distinct (N M : ℕ) : Finset (Fin N → Fin M) := univ.filter Injective

lemma mem_distinct {N M : ℕ} {K : Fin N → Fin M} : K ∈ distinct N M ↔ Injective K := by
  classical
  rw [distinct, mem_filter]; simp

/-- The average over the orders is the average over the different keys. -/
lemma sum_perm {N M : ℕ} (G : (Fin N → ℕ) → ℝ)
    (hG : ∀ e : ℕ → ℕ, StrictMono e → ∀ κ, G (fun k => e (κ k)) = G κ) :
    (N.factorial : ℝ) * ∑ K ∈ distinct N M, G (fun k => (K k : ℕ)) =
      (distinct N M).card * ∑ σ : Equiv.Perm (Fin N), G (fun k => (σ k : ℕ)) := by
  have h1 : ∀ σ : Equiv.Perm (Fin N), ∑ K ∈ distinct N M, G (fun k => (K k : ℕ)) =
      ∑ K ∈ distinct N M, G (fun k => (K (σ k) : ℕ)) := by
    intro σ
    refine sum_nbij' (fun K k => K (σ.symm k)) (fun K k => K (σ k)) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      rw [mem_distinct] at hK ⊢
      exact hK.comp σ.symm.injective
    · intro K hK
      rw [mem_distinct] at hK ⊢
      exact hK.comp σ.injective
    · intro K _; ext k; simp
    · intro K _; ext k; simp
    · intro K _
      congr 1
      ext k; simp
  have h2 : ∀ K ∈ distinct N M, ∑ σ : Equiv.Perm (Fin N), G (fun k => (K (σ k) : ℕ)) =
      ∑ σ : Equiv.Perm (Fin N), G (fun k => (σ k : ℕ)) := by
    intro K hK
    rw [mem_distinct] at hK
    obtain ⟨e, τ, he, hKe⟩ := exists_order (K := fun k => (K k : ℕ))
      (Fin.val_injective.comp hK) (M := M) fun k => (K k).2.le
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin N) => G (fun k => (σ k : ℕ)))]
    refine sum_congr rfl fun σ _ => ?_
    have : (fun k => (K (σ k) : ℕ)) = fun k => e ((Equiv.mulLeft τ σ : Equiv.Perm _) k : ℕ) := by
      ext k; exact hKe (σ k)
    rw [this, hG e he (fun k => ((Equiv.mulLeft τ σ : Equiv.Perm _) k : ℕ))]
  calc _ = ∑ _σ : Equiv.Perm (Fin N), ∑ K ∈ distinct N M, G (fun k => (K k : ℕ)) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ K ∈ distinct N M, G (fun k => (K (σ k) : ℕ)) :=
        sum_congr rfl fun σ _ => h1 σ
    _ = ∑ K ∈ distinct N M, ∑ σ : Equiv.Perm (Fin N), G (fun k => (K (σ k) : ℕ)) := sum_comm
    _ = _ := by rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]

/-- Most choices of keys are different. -/
lemma card_distinct {N M : ℕ} (hN : 0 < N) (hM : 2 * N ^ 2 ≤ M) :
    (M : ℝ) ^ N ≤ 2 * (distinct N M).card := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hNM : N ≤ M := by nlinarith
  have h1 : M.descFactorial N ≤ (distinct N M).card := by
    have h2 : Fintype.card (Fin N ↪ Fin M) = M.descFactorial N := by
      rw [Fintype.card_embedding_eq]; simp
    rw [← h2, ← card_univ]
    refine card_le_card_of_injOn (fun f k => f k) ?_ ?_
    · intro f _
      exact mem_distinct.2 f.injective
    · intro f _ g _ h
      ext k
      exact congrArg Fin.val (congrFun h k)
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

/-! ### The grid -/

variable {M : ℕ}

/-- The places of the keys. -/
def ky (c : Fin n → Fin M) (j : Fin n) : ℕ := n * (c j : ℕ) + j

/-- An update with the place of the new key. -/
def gk (p : Fin n × Bool × Fin M) : Fin n × Bool × ℕ := (p.1, p.2.1, n * (p.2.2 : ℕ) + p.1)

lemma ky_inj (c : Fin n → Fin M) : Injective (ky c) := by
  intro i j h
  unfold ky at h
  have h1 := congrArg (· % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h1
  exact Fin.ext h1

lemma ky_update (c : Fin n → Fin M) (p : Fin n × Bool × Fin M) :
    ky (update c p.1 p.2.2) = update (ky c) (gk p).1 (gk p).2.2 := by
  ext k
  unfold ky gk
  by_cases hk : k = p.1
  · subst hk; simp
  · simp [hk]

lemma ky_crun (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    ky (crun c l) = krun (ky c) (l.map gk) := by
  induction l generalizing c with
  | nil => rfl
  | cons p l ih => rw [crun, ih, ky_update]; rfl

lemma good_grid (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    Good (ky c) (l.map gk) := by
  induction l generalizing c with
  | nil => exact ky_inj c
  | cons p l ih => exact ⟨ky_inj c, by rw [← ky_update]; exact ih _⟩

/-- The number of pairs in the grid. -/
noncomputable def gone (x : Bool) (P : ℕ → Prop) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) : ℝ :=
  cnt P (ky (crun c l)) (runS x n (ky c) (fun k => (k : ℕ)) (l.map gk))

/-- With different levels, the order of the places is the order of the levels. -/
lemma same_grid : ∀ (l : List (Fin n × Bool × Fin M)) (c : Fin n → Fin M),
    Good (fun k => (c k : ℕ)) (l.map fun p => (p.1, p.2.1, (p.2.2 : ℕ))) →
    Same false (Equiv.refl _) (fun k => (c k : ℕ)) (l.map fun p => (p.1, p.2.1, (p.2.2 : ℕ)))
      (ky c) (l.map gk) := by
  have h0 : ∀ c : Fin n → Fin M, Injective (fun k => (c k : ℕ)) →
      SameOrd false (Equiv.refl _) (fun k => (c k : ℕ)) (ky c) := by
    intro c hc x y
    simp only [Bool.false_eq_true, ite_false, Equiv.refl_apply, ky]
    have hx := x.2
    have hy := y.2
    constructor
    · intro h
      have : n * ((c x : ℕ) + 1) ≤ n * (c y : ℕ) := Nat.mul_le_mul_left n h
      rw [Nat.mul_add] at this; omega
    · intro h
      by_contra h1
      push Not at h1
      rcases h1.eq_or_lt with h2 | h2
      · have := hc h2
        subst this; omega
      · have : n * ((c y : ℕ) + 1) ≤ n * (c x : ℕ) := Nat.mul_le_mul_left n h2
        rw [Nat.mul_add] at this; omega
  intro l
  induction l with
  | nil => intro c hg; exact h0 c hg
  | cons p l ih =>
    intro c hg
    have e : update (fun k => (c k : ℕ)) p.1 (p.2.2 : ℕ) =
        fun k => ((update c p.1 p.2.2) k : ℕ) := by
      ext k
      by_cases hk : k = p.1
      · subst hk; simp
      · simp [hk]
    refine ⟨h0 c hg.1, rfl, by simp [gk], ?_⟩
    have h2 := hg.2
    simp only at h2 ⊢
    rw [e] at h2 ⊢
    rw [← ky_update]
    exact ih _ h2

/-- The first keys and the updates of a choice of levels. -/
def gfst (K : Fin (n + T) → Fin M) : Fin n → Fin M := fun k => K (Fin.castAdd T k)

def glst (K : Fin (n + T) → Fin M) (i : Fin T → Fin n) (ε : Fin T → Bool) :
    List (Fin n × Bool × Fin M) := List.ofFn fun j => (i j, ε j, K (Fin.natAdd n j))

lemma one_grid {K : Fin (n + T) → Fin M} (hK : Injective K) (x : Bool) (P : ℕ → Prop) (i : Fin T → Fin n)
    (ε : Fin T → Bool) : (one x P (fun k => (K k : ℕ)) i ε : ℝ) = gone x P (gfst K) (glst K i ε) := by
  have hg := (fresh_of (n := n) (T := T) (κ := fun k => (K k : ℕ))
    (Fin.val_injective.comp hK)).good i ε
  have e1 : lst (fun k => (K k : ℕ)) i ε =
      (glst K i ε).map fun p => (p.1, p.2.1, (p.2.2 : ℕ)) := by
    unfold lst glst; rw [List.map_ofFn]; rfl
  have h := same_grid (glst K i ε) (gfst K) (by rw [← e1]; exact hg)
  unfold one gone
  rw [e1, ky_crun]
  congr 1
  exact h.ord.cnt (h.runS x fun _ => rfl) P

lemma sum_updates [NeZero n] [NeZero M] (o : Way) (G : List (Fin n × Bool × Fin M) → ℝ) (T : ℕ) :
    ∑ p : Fin T → Fin n × Bool × Fin M, (o.sq fun j => (p j).2.1) * G (List.ofFn p) =
      ((n : ℝ) * M) ^ T * lav n M o T G := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  induction T generalizing o G with
  | zero => simp [lav, Way.sq]
  | succ T ih =>
    have e : ∑ p : Fin (T + 1) → Fin n × Bool × Fin M,
        (o.sq fun j => (p j).2.1) * G (List.ofFn p) =
        ∑ a : Fin n × Bool × Fin M, ∑ p : Fin T → Fin n × Bool × Fin M,
          o.wt a.2.1 * ((o.sw.sq fun j => (p j).2.1) * G (a :: List.ofFn p)) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n × Bool × Fin M) _ _ fun q => ?_).symm
      simp [Fin.consEquiv, List.ofFn_succ, o.sq_succ, mul_assoc]
    rw [e, sum_congr rfl fun a _ => by rw [← mul_sum, ih o.sw fun l => G (a :: l)],
      Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (f := fun q : Bool × Fin M => _), lav]
    rw [pow_succ, mul_div_assoc', eq_div_iff hn', sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sum, ← mul_sum]
    field_simp

/-- Sums over all levels, slots and sides are averages in the grid. -/
lemma sum_all [NeZero n] [NeZero M] (o : Way)
    (F : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) :
    ∑ K : Fin (n + T) → Fin M, ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
      o.sq ε * F (gfst K) (glst K i ε) =
      (M : ℝ) ^ (n + T) * (n : ℝ) ^ T *
        cav (fun _ => univ) (fun c => lav n M o T (F c)) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h1 : ∑ K : Fin (n + T) → Fin M, ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
      o.sq ε * F (gfst K) (glst K i ε) =
      ∑ c : Fin n → Fin M, ∑ p : Fin T → Fin n × Bool × Fin M,
        (o.sq fun j => (p j).2.1) * F c (List.ofFn p) := by
    simp only [← Fintype.sum_prod_type']
    refine sum_nbij' (fun x => (gfst x.1, fun j => (x.2.1 j, x.2.2 j, x.1 (Fin.natAdd n j))))
      (fun y => (Fin.append y.1 fun j => (y.2 j).2.2, fun j => (y.2 j).1, fun j => (y.2 j).2.1))
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro x _
      refine Prod.ext ?_ rfl
      funext k
      refine Fin.addCases (fun a => ?_) (fun a => ?_) k
      · simp [gfst]
      · simp
    · intro y _
      refine Prod.ext ?_ ?_
      · funext k; simp [gfst]
      · funext j; simp
    · intro x _; rfl
  rw [h1, sum_congr rfl fun c _ => sum_updates o (F c) T, ← mul_sum]
  unfold cav
  have h2 : Fintype.piFinset (fun _ : Fin n => (univ : Finset (Fin M))) = univ := by
    ext c; simp
  rw [h2]
  simp only [card_univ, Fintype.card_fin, prod_const]
  rw [pow_add, mul_pow]
  field_simp

/-- Sums over random orders are bounded by averages in the grid. -/
lemma total_le [NeZero n] [NeZero M] (hM : 2 * (n + T) ^ 2 ≤ M) (x : Bool) (o : Way)
    (P : ℕ → Prop) : total x o n T P ≤ all n T * (2 * cav (fun _ => univ) (fun c : Fin n → Fin M =>
      lav n M o T (gone x P c))) := by
  classical
  have hn : 0 < n := Nat.pos_of_neZero n
  have h1 := sum_perm (N := n + T) (M := M) (fun κ => ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
    o.sq ε * (one x P κ i ε : ℝ)) (fun e he κ => by simp only [one_map he x])
  have h2 := card_distinct (N := n + T) (by omega) hM
  have h3 : ∑ K ∈ distinct (n + T) M, ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
      o.sq ε * (one x P (fun k => (K k : ℕ)) i ε : ℝ) ≤ ∑ K : Fin (n + T) → Fin M, ∑ i : Fin T → Fin n,
        ∑ ε : Fin T → Bool, o.sq ε * gone x P (gfst K) (glst K i ε) := by
    calc _ = ∑ K ∈ distinct (n + T) M, ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
          o.sq ε * gone x P (gfst K) (glst K i ε) :=
          sum_congr rfl fun K hK => sum_congr rfl fun i _ => sum_congr rfl fun ε _ => by
            rw [one_grid (mem_distinct.1 hK) x P i ε]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun K _ _ =>
          sum_nonneg fun i _ => sum_nonneg fun ε _ =>
            mul_nonneg (o.sq_nonneg ε) (by unfold gone; positivity)
  rw [sum_all o] at h3
  set E := cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o T (gone x P c)) with hE
  have hE0 : 0 ≤ E := by
    refine cav_nonneg fun c _ => ?_
    have := lav_mono (n := n) (M := M) (o := o) (w := T) (G := fun _ => 0) (H := gone x P c)
      fun l _ => by unfold gone; positivity
    rwa [lav_const] at this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have h4 : (0 : ℝ) < (distinct (n + T) M).card := by
    have : (0 : ℝ) < (M : ℝ) ^ (n + T) := by positivity
    linarith
  refine le_of_mul_le_mul_left ?_ h4
  change ((distinct (n + T) M).card : ℝ) * ∑ σ : Equiv.Perm (Fin (n + T)), _ ≤ _
  rw [← h1]
  calc _ ≤ ((n + T).factorial : ℝ) * ((M : ℝ) ^ (n + T) * (n : ℝ) ^ T * E) := by gcongr
    _ ≤ ((n + T).factorial : ℝ) * (2 * (distinct (n + T) M).card * (n : ℝ) ^ T * E) := by
        gcongr
    _ = _ := by unfold all; ring

end Coin
