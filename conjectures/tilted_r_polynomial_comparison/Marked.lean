import conjectures.tilted_r_polynomial_comparison.Paths

/-!
# Lemma 3 from the invariance of marked paths (PROOF.md, proof of Lemma 3, Claim 2)

`MarkedInv n` (Claim 1 of PROOF.md's proof of Lemma 3, a cited theorem) says that the number
of increasing marked paths of a given weight does not depend on the reflection ordering. If
`lam` is a lower bound for the weights of all paths from `x` to `y`, then a marked path from
`x` to `y` of weight `lam` carries the least marks allowed (`0` on an edge of weight `0`, `1`
on the others): its underlying path has weight `≤ lam` (marks only add), hence `= lam`, and
`Σ (m_j - δ_j) β_j^∨ = 0` forces `m_j = δ_j`, because every coroot is nonnegative with a
coordinate equal to `1`. So the marked paths of weight `lam` are the paths of weight `lam`,
and the invariance of the marked counts gives `Lemma3 n`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}


/-- One step of `mwalk`. -/
def mk_step (S : Finset (PosRoot n)) (m : PosRoot n → ℕ) (p : Perm n × (Fin n → ℤ) × Prop)
    (β : PosRoot n) : Perm n × (Fin n → ℤ) × Prop :=
  if β ∈ S then
      (mulRefl p.1 β, p.2.1 + (m β : ℤ) • coroot β,
        p.2.2 ∧ (p.1 β.1.1 < p.1 β.1.2 ∨ 1 ≤ m β))
    else p

theorem mk_mwalk_eq (L : List (PosRoot n)) (S : Finset (PosRoot n)) (m : PosRoot n → ℕ)
    (x : Perm n) : mwalk L S m x = L.foldl (mk_step S m) (x, 0, True) := rfl

theorem mk_step_mem {S : Finset (PosRoot n)} (m : PosRoot n → ℕ) {β : PosRoot n} (h : β ∈ S)
    (p : Perm n × (Fin n → ℤ) × Prop) :
    mk_step S m p β = (mulRefl p.1 β, p.2.1 + (m β : ℤ) • coroot β,
        p.2.2 ∧ (p.1 β.1.1 < p.1 β.1.2 ∨ 1 ≤ m β)) := by
  simp [mk_step, h]

theorem mk_step_not_mem {S : Finset (PosRoot n)} (m : PosRoot n → ℕ) {β : PosRoot n}
    (h : β ∉ S) (p : Perm n × (Fin n → ℤ) × Prop) : mk_step S m p β = p := by
  simp [mk_step, h]

theorem mk_shift (S : Finset (PosRoot n)) (m : PosRoot n → ℕ) (L : List (PosRoot n))
    (w : Perm n) (c : Fin n → ℤ) (P : Prop) :
    L.foldl (mk_step S m) (w, c, P) =
      ((L.foldl (mk_step S m) (w, 0, True)).1, c + (L.foldl (mk_step S m) (w, 0, True)).2.1,
        P ∧ (L.foldl (mk_step S m) (w, 0, True)).2.2) := by
  induction L generalizing w c P with
  | nil => simp
  | cons β L ih =>
    simp only [List.foldl_cons]
    by_cases hβ : β ∈ S
    · rw [mk_step_mem m hβ, mk_step_mem m hβ]
      simp only
      rw [ih _ (c + _) (P ∧ _), ih _ (0 + _) (True ∧ _)]
      simp [add_assoc, and_assoc]
    · rw [mk_step_not_mem m hβ, mk_step_not_mem m hβ]
      exact ih w c P

theorem mk_mwalk_cons_mem {S : Finset (PosRoot n)} (m : PosRoot n → ℕ) {β : PosRoot n}
    (h : β ∈ S) (L : List (PosRoot n)) (x : Perm n) :
    mwalk (β :: L) S m x = ((mwalk L S m (mulRefl x β)).1,
      (m β : ℤ) • coroot β + (mwalk L S m (mulRefl x β)).2.1,
      (x β.1.1 < x β.1.2 ∨ 1 ≤ m β) ∧ (mwalk L S m (mulRefl x β)).2.2) := by
  rw [mk_mwalk_eq, List.foldl_cons, mk_step_mem m h]
  simp only [zero_add, true_and]
  exact mk_shift S m L _ _ _

theorem mk_mwalk_cons_not_mem {S : Finset (PosRoot n)} (m : PosRoot n → ℕ) {β : PosRoot n}
    (h : β ∉ S) (L : List (PosRoot n)) (x : Perm n) :
    mwalk (β :: L) S m x = mwalk L S m x := by
  rw [mk_mwalk_eq, List.foldl_cons, mk_step_not_mem m h]
  rfl

theorem mk_walk_cons_mem {S : Finset (PosRoot n)} {β : PosRoot n} (h : β ∈ S)
    (L : List (PosRoot n)) (x : Perm n) :
    walk (β :: L) S x =
      ((walk L S (mulRefl x β)).1, edgeWt x β + (walk L S (mulRefl x β)).2) := by
  rw [walk_cons]; simp [h]

theorem mk_walk_cons_not_mem {S : Finset (PosRoot n)} {β : PosRoot n} (h : β ∉ S)
    (L : List (PosRoot n)) (x : Perm n) : walk (β :: L) S x = walk L S x := by
  rw [walk_cons]; simp [h]

/-- The least marks. -/
def mk_lmark : List (PosRoot n) → Finset (PosRoot n) → Perm n → PosRoot n → ℕ
  | [], _, _ => fun _ => 0
  | β :: L, S, x => if β ∈ S then
      Function.update (mk_lmark L S (mulRefl x β)) β (if x β.1.1 < x β.1.2 then 0 else 1)
    else mk_lmark L S x

theorem mk_end (L : List (PosRoot n)) (S : Finset (PosRoot n)) (m : PosRoot n → ℕ)
    (x : Perm n) : (mwalk L S m x).1 = (walk L S x).1 := by
  induction L generalizing x with
  | nil => rfl
  | cons β L ih =>
    by_cases hβ : β ∈ S
    · rw [mk_mwalk_cons_mem m hβ, mk_walk_cons_mem hβ]; exact ih _
    · rw [mk_mwalk_cons_not_mem m hβ, mk_walk_cons_not_mem hβ]; exact ih _

theorem mk_coroot_nonneg (β : PosRoot n) (i : Fin n) : 0 ≤ coroot β i := by
  unfold coroot; split_ifs <;> norm_num

theorem mk_coroot_self (β : PosRoot n) : coroot β β.1.1 = 1 := by
  unfold coroot; rw [ite_eq_left ⟨le_refl _, β.2⟩]

theorem mk_edge_le (x : Perm n) (β : PosRoot n) (k : ℕ) (hv : x β.1.1 < x β.1.2 ∨ 1 ≤ k) :
    edgeWt x β ≤ (k : ℤ) • coroot β := by
  intro i
  have h0 := mk_coroot_nonneg β i
  unfold edgeWt
  split_ifs with h
  · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · have hk : 1 ≤ k := hv.resolve_left h
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith

theorem mk_edge_eq (x : Perm n) (β : PosRoot n) (k : ℕ)
    (he : edgeWt x β = (k : ℤ) • coroot β) :
    k = (if x β.1.1 < x β.1.2 then 0 else 1) := by
  have := congrFun he β.1.1
  unfold edgeWt at this
  simp only [Pi.smul_apply, smul_eq_mul, mk_coroot_self, mul_one] at this
  split_ifs at this ⊢ with h
  · simp at this; omega
  · rw [mk_coroot_self] at this; omega

theorem mk_split {a a' b b' : Fin n → ℤ} (ha : a ≤ a') (hb : b ≤ b') (h : a + b = a' + b') :
    a = a' ∧ b = b' := by
  constructor
  · funext i; have := congrFun h i; have := ha i; have := hb i
    simp only [Pi.add_apply] at *; omega
  · funext i; have := congrFun h i; have := ha i; have := hb i
    simp only [Pi.add_apply] at *; omega

/-- (b) -/
theorem mk_least (L : List (PosRoot n)) (S : Finset (PosRoot n)) (m : PosRoot n → ℕ)
    (x : Perm n) (hv : (mwalk L S m x).2.2) :
    (walk L S x).2 ≤ (mwalk L S m x).2.1 ∧
      ((walk L S x).2 = (mwalk L S m x).2.1 → ∀ β ∈ L, β ∈ S → m β = mk_lmark L S x β) := by
  induction L generalizing x with
  | nil => exact ⟨le_refl _, fun _ β hβ => by simp at hβ⟩
  | cons β L ih =>
    by_cases hβ : β ∈ S
    · rw [mk_mwalk_cons_mem m hβ] at hv ⊢
      rw [mk_walk_cons_mem hβ]
      obtain ⟨hv1, hv2⟩ := hv
      obtain ⟨ih1, ih2⟩ := ih (mulRefl x β) hv2
      have he := mk_edge_le x β (m β) hv1
      refine ⟨add_le_add he ih1, fun heq γ hγ hγS => ?_⟩
      obtain ⟨e1, e2⟩ := mk_split he ih1 heq
      simp only [mk_lmark, hβ, ite_true]
      by_cases hγβ : γ = β
      · subst hγβ; rw [Function.update_self]; exact mk_edge_eq x γ _ e1
      · rw [Function.update_of_ne hγβ]
        exact ih2 e2 γ ((List.mem_cons.1 hγ).resolve_left hγβ) hγS
    · rw [mk_mwalk_cons_not_mem m hβ] at hv ⊢
      rw [mk_walk_cons_not_mem hβ]
      obtain ⟨ih1, ih2⟩ := ih x hv
      refine ⟨ih1, fun heq γ hγ hγS => ?_⟩
      have hγβ : γ ≠ β := fun h => hβ (h ▸ hγS)
      simp only [mk_lmark, hβ, ite_false]
      exact ih2 heq γ ((List.mem_cons.1 hγ).resolve_left hγβ) hγS

theorem mk_mwalk_congr (L : List (PosRoot n)) (S : Finset (PosRoot n)) (m m' : PosRoot n → ℕ)
    (hm : ∀ γ ∈ L, m γ = m' γ) (x : Perm n) : mwalk L S m x = mwalk L S m' x := by
  induction L generalizing x with
  | nil => rfl
  | cons β L ih =>
    have hL : ∀ γ ∈ L, m γ = m' γ := fun γ hγ => hm γ (List.mem_cons_of_mem _ hγ)
    by_cases hβ : β ∈ S
    · rw [mk_mwalk_cons_mem m hβ, mk_mwalk_cons_mem m' hβ, ih hL, hm β (List.mem_cons_self ..)]
    · rw [mk_mwalk_cons_not_mem m hβ, mk_mwalk_cons_not_mem m' hβ, ih hL]

/-- (c) -/
theorem mk_lmark_walk (L : List (PosRoot n)) (hL : L.Nodup) (S : Finset (PosRoot n))
    (x : Perm n) :
    (mwalk L S (mk_lmark L S x) x).2.2 ∧
      (mwalk L S (mk_lmark L S x) x).2.1 = (walk L S x).2 := by
  induction L generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons β L ih =>
    obtain ⟨hβL, hL'⟩ := List.nodup_cons.1 hL
    by_cases hβ : β ∈ S
    · rw [mk_mwalk_cons_mem _ hβ, mk_walk_cons_mem hβ]
      simp only [mk_lmark, hβ, ite_true]
      rw [mk_mwalk_congr L S _ (mk_lmark L S (mulRefl x β))
        (fun γ hγ => Function.update_of_ne (fun (h : γ = β) => hβL (h ▸ hγ)) _ _)]
      obtain ⟨i1, i2⟩ := ih hL' (mulRefl x β)
      rw [Function.update_self]
      refine ⟨⟨?_, i1⟩, ?_⟩
      · split_ifs with h
        · exact Or.inl h
        · exact Or.inr le_rfl
      · rw [i2]; congr 1
        unfold edgeWt; split_ifs with h <;> simp
    · rw [mk_mwalk_cons_not_mem _ hβ, mk_walk_cons_not_mem hβ]
      simp only [mk_lmark, hβ, ite_false]
      exact ih hL' x

theorem mk_lmark_off (L : List (PosRoot n)) (S : Finset (PosRoot n)) (x : Perm n)
    (β : PosRoot n) (hβ : β ∉ S) : mk_lmark L S x β = 0 := by
  induction L generalizing x with
  | nil => rfl
  | cons γ L ih =>
    by_cases hγ : γ ∈ S
    · simp only [mk_lmark, hγ, ite_true]
      rw [Function.update_of_ne (fun (h : β = γ) => hβ (h ▸ hγ))]; exact ih _
    · simp only [mk_lmark, hγ, ite_false]; exact ih _

/-- (d) -/
theorem mk_walk_filter (L : List (PosRoot n)) (S : Finset (PosRoot n)) (x : Perm n) :
    walk L S x = walk (L.filter (· ∈ S)) univ x := by
  induction L generalizing x with
  | nil => rfl
  | cons β L ih =>
    by_cases hβ : β ∈ S
    · rw [List.filter_cons_of_pos (by simpa using hβ), mk_walk_cons_mem hβ,
        mk_walk_cons_mem (mem_univ β), ih]
    · rw [List.filter_cons_of_neg (by simpa using hβ), mk_walk_cons_not_mem hβ, ih]

theorem mk_markedPaths_eq (L : List (PosRoot n)) (hL : IsReflOrd L) (x y : Perm n)
    (lam : Fin n → ℤ)
    (hmin : ∀ l : List (PosRoot n), (walk l univ x).1 = y → lam ≤ (walk l univ x).2) (r : ℕ) :
    markedPaths L x y lam r =
      (fun S => (S, mk_lmark L S x)) '' {S | walk L S x = (y, lam) ∧ S.card = r} := by
  ext ⟨S, m⟩
  simp only [markedPaths, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hoff, hend, hwt, hv, hcard⟩
    have hend' : (walk L S x).1 = y := by rw [← mk_end L S m x]; exact hend
    obtain ⟨hle, heq⟩ := mk_least L S m x hv
    have hge : lam ≤ (walk L S x).2 := by
      have := hmin (L.filter (· ∈ S)) (by rw [← mk_walk_filter]; exact hend')
      rwa [← mk_walk_filter] at this
    have hw : (walk L S x).2 = lam := le_antisymm (hwt ▸ hle) hge
    refine ⟨S, ⟨Prod.ext hend' hw, hcard⟩, rfl, ?_⟩
    funext β
    by_cases hβ : β ∈ S
    · exact (heq (hw.trans hwt.symm) β (hL.2.1 β) hβ).symm
    · rw [hoff β hβ, mk_lmark_off L S x β hβ]
  · rintro ⟨T, ⟨hW, hcard⟩, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := mk_lmark_walk L hL.1 T x
    refine ⟨fun β hβ => mk_lmark_off L T x β hβ, ?_, ?_, h1, hcard⟩
    · rw [mk_end, hW]
    · rw [h2, hW]

theorem mk_encard (L : List (PosRoot n)) (hL : IsReflOrd L) (x y : Perm n)
    (lam : Fin n → ℤ)
    (hmin : ∀ l : List (PosRoot n), (walk l univ x).1 = y → lam ≤ (walk l univ x).2) (r : ℕ) :
    (markedPaths L x y lam r).encard = ((incCount L x y lam r : ℕ) : ℕ∞) := by
  rw [mk_markedPaths_eq L hL x y lam hmin r, Function.Injective.encard_image]
  · unfold incCount
    rw [← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext S; simp
  · intro S T h; exact (Prod.mk.inj h).1

/-- Claim 2 in PROOF.md's proof of Lemma 3: the invariance of the marked-path counts implies
Lemma 3. -/
theorem lemma3_of_markedInv (n : ℕ) (h : MarkedInv n) : Lemma3 n := by
  intro L₁ L₂ h1 h2 x y lam hmin r
  have := h L₁ L₂ h1 h2 x y lam r
  rw [mk_encard L₁ h1 x y lam hmin r, mk_encard L₂ h2 x y lam hmin r] at this
  exact_mod_cast this

end TiltedCore
