import conjectures.queue_by_stack.Record

/-!
# What a layout with few queues forces (the graph half of the written proof)
-/

namespace QueueByStack.Forced

open Finset

/-- The rank of `a` under `f`: the number of elements with a smaller value. -/
def rank {α : Type} [Fintype α] (f : α → ℕ) (a : α) : ℕ :=
  (univ.filter fun b => f b < f a).card

lemma rank_lt_iff {α : Type} [Fintype α] {f : α → ℕ} (_hf : Function.Injective f) (a b : α) :
    rank f a < rank f b ↔ f a < f b := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have hsub : (univ.filter fun c => f c < f b) ⊆ (univ.filter fun c => f c < f a) := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      omega
    exact absurd (card_le_card hsub) (not_le.mpr h)
  · intro h
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [h], by simp⟩
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      omega

lemma rank_lt_card {α : Type} [Fintype α] (f : α → ℕ) (a : α) :
    rank f a < Fintype.card α := by
  rw [← card_univ]
  apply card_lt_card
  rw [Finset.filter_ssubset]
  exact ⟨a, mem_univ _, lt_irrefl _⟩

lemma rank_injective {α : Type} [Fintype α] {f : α → ℕ} (hf : Function.Injective f) :
    Function.Injective (rank f) := by
  intro a b hab
  apply hf
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · have := (rank_lt_iff hf a b).mpr h
    omega
  · exact h
  · have := (rank_lt_iff hf b a).mpr h
    omega

lemma rank_le_of_le {α : Type} [Fintype α] {f : α → ℕ} (hf : Function.Injective f) {a b : α}
    (h : f a ≤ f b) : rank f a ≤ rank f b :=
  not_lt.mp (fun hh => absurd ((rank_lt_iff hf b a).mp hh) (not_lt.mpr h))

lemma image_card_le {α β γ : Type} [Fintype α] [Nonempty α] [DecidableEq β] [DecidableEq γ]
    (F : α → β) (G : α → γ) (hFG : ∀ x x', G x = G x' → F x = F x') :
    (univ.image F).card ≤ (univ.image G).card := by
  classical
  have hF : F = (fun g => F (Function.invFun G g)) ∘ G := by
    funext x
    simp only [Function.comp]
    exact (hFG _ _ (Function.invFun_eq (f := G) ⟨x, rfl⟩)).symm
  rw [hF, ← Finset.image_image]
  exact card_image_le

end QueueByStack.Forced

namespace QueueByStack

open Finset Forced

/-- A `q`-queue layout of the tree of copies of the concrete pages gives an ordering `Y` of the
points and colourings with `(2 q)^(2 h + 1) + 1` colours satisfying the constraints. -/
theorem constraints_of_queueLayout (m q h : ℕ) (hq : 0 < q)
    (S : Fin (64 * m) → ZMod (2 ^ m))
    (leaf : Page m → List Bool) (hlen : ∀ p, (leaf p).length = h)
    (hQ : HasQueueLayout (treeGraph h (pageRel m S) leaf) q) :
    ∃ (Y : ZMod (2 ^ m) → ℕ)
      (C : Fin (64 * m) → ZMod (2 ^ m) → Fin ((2 * q) ^ (2 * h + 1) + 1)),
      Constraints m ((2 * q) ^ (2 * h + 1) + 1) S Y C := by
  classical
  obtain ⟨pos, col, hpos, hcol, hnest⟩ := hQ
  obtain ⟨rec, h1, h2, h3⟩ :=
    record_lemma h q hq (pageRel m S) leaf hlen pos col hpos hcol hnest
  set N := (2 * q) ^ (2 * h + 1) with hN
  have hcardR : Fintype.card (Fin (2 * h + 1) → Fin q × Bool) = N := by
    simp [Fintype.card_prod, hN, mul_comm]
  let e := Fintype.equivFinOfCardEq hcardR
  let P : ZMod (2 ^ m) → ℕ := fun x => pos (rootCopy h (Sum.inl x : Base m))
  have hP : Function.Injective P := fun a b hab =>
    Sum.inl_injective (congrArg Prod.snd (hpos hab))
  let Y : ZMod (2 ^ m) → ℕ := rank P
  have hYlt : ∀ x, Y x < 2 ^ m := fun x => by
    have := rank_lt_card P x
    rwa [ZMod.card] at this
  have hYiff : ∀ x x', Y x < Y x' ↔ P x < P x' := rank_lt_iff hP
  let C : Fin (64 * m) → ZMod (2 ^ m) → Fin (N + 1) := fun i x =>
    if S i - x = x then Fin.last N
    else Fin.castSucc (e (rec (Sum.inl i) (Sum.inl x) (Sum.inl (S i - x))))
  -- equal non-special colours give equal records
  have hCrec : ∀ i x x', S i - x ≠ x → S i - x' ≠ x' → C i x = C i x' →
      rec (Sum.inl i) (Sum.inl x) (Sum.inl (S i - x)) =
        rec (Sum.inl i) (Sum.inl x') (Sum.inl (S i - x')) := by
    intro i x x' hx hx' hC
    simp only [C, if_neg hx, if_neg hx'] at hC
    exact e.injective (Fin.castSucc_injective _ hC)
  -- a special colour and a non-special one differ
  have hCfix : ∀ i x x', S i - x = x → C i x = C i x' → S i - x' = x' := by
    intro i x x' hx hC
    by_contra hx'
    simp only [C, if_pos hx, if_neg hx'] at hC
    exact (Fin.castSucc_lt_last _).ne' hC
  refine ⟨Y, C, ?_, hYlt, ?_, ?_, ?_⟩
  · exact rank_injective hP
  · -- increasing
    intro i x x' hC hY
    by_cases hx : S i - x = x
    · have hx' := hCfix i x x' hx hC
      rw [hx, hx']
      exact hY
    have hx' : S i - x' ≠ x' := fun hx' => hx (hCfix i x' x hx' hC.symm)
    have hr := hCrec i x x' hx hx' hC
    have hxx : x ≠ x' := by rintro rfl; exact lt_irrefl _ hY
    have hxs : x ≠ S i - x' := by
      intro hxe
      have hx'e : x' = S i - x := by rw [hxe, sub_sub_cancel]
      apply h2 (Sum.inl i) (Sum.inl x) (Sum.inl (S i - x)) (Or.inl rfl)
        (fun hh => hx (Sum.inl_injective hh).symm)
      rw [hr]
      subst hx'e
      rw [← hxe]
    have := h1 (Sum.inl i) (Sum.inl x) (Sum.inl (S i - x)) (Sum.inl x') (Sum.inl (S i - x'))
      (Or.inl rfl) (Or.inl rfl)
      (fun hh => hx (Sum.inl_injective hh).symm)
      (fun hh => hx' (Sum.inl_injective hh).symm)
      (fun hh => hxx (Sum.inl_injective hh))
      (fun hh => hxs (Sum.inl_injective hh))
      (fun hh => hxs (by
        have := Sum.inl_injective hh
        rw [← this, sub_sub_cancel]))
      (fun hh => hxx (sub_right_injective (Sum.inl_injective hh)))
      hr
    exact (hYiff _ _).mpr (this.mp ((hYiff _ _).mp hY))
  · -- colour of the image
    intro i x x' hC
    by_cases hx : S i - x = x
    · have hx' := hCfix i x x' hx hC
      rw [hx, hx']
      exact hC
    have hx' : S i - x' ≠ x' := fun hx' => hx (hCfix i x' x hx' hC.symm)
    have hr := hCrec i x x' hx hx' hC
    have hy : S i - (S i - x) ≠ S i - x := by rw [sub_sub_cancel]; exact fun hh => hx hh.symm
    have hy' : S i - (S i - x') ≠ S i - x' := by
      rw [sub_sub_cancel]; exact fun hh => hx' hh.symm
    simp only [C, if_neg hy, if_neg hy', sub_sub_cancel]
    congr 2
    exact h3 (Sum.inl i) (Sum.inl x) (Sum.inl (S i - x)) (Sum.inl x') (Sum.inl (S i - x'))
      (fun hh => hx (Sum.inl_injective hh).symm)
      (fun hh => hx' (Sum.inl_injective hh).symm) hr
  · -- support
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hsub : (univ.image fun x : ZMod (2 ^ m) =>
          (x.val / 2 ^ (m - 0), Y x / 2 ^ (m - 0))) ⊆ {(0, 0)} := by
        intro p hp
        simp only [mem_image, mem_univ, true_and] at hp
        obtain ⟨x, rfl⟩ := hp
        simp only [Nat.sub_zero, mem_singleton, Prod.mk.injEq]
        exact ⟨Nat.div_eq_of_lt (ZMod.val_lt x), Nat.div_eq_of_lt (hYlt x)⟩
      calc _ ≤ ({(0, 0)} : Finset (ℕ × ℕ)).card := card_le_card hsub
        _ = 1 := card_singleton _
        _ ≤ 2 * (N + 1) * 2 ^ 0 := by simp only [pow_zero, mul_one]; omega
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    set d := 2 ^ (m - (j' + 1)) with hd
    have hdpos : 0 < d := by positivity
    have hdm : 2 ^ (j' + 1) * d = 2 ^ m := by
      rw [hd, ← pow_add]; congr 1; omega
    let jf : Fin m := ⟨j', by omega⟩
    let Xf : ZMod (2 ^ m) → Fin (2 ^ (jf.val + 1)) := fun x => ⟨x.val / d, by
      show x.val / d < 2 ^ (j' + 1)
      rw [Nat.div_lt_iff_lt_mul hdpos, hdm]
      exact ZMod.val_lt x⟩
    let ρ : Fin (2 ^ (jf.val + 1)) → ℕ := fun a => pos (rootCopy h (Sum.inr ⟨jf, a⟩ : Base m))
    have hsig : ∀ a b : Fin (2 ^ (jf.val + 1)),
        (Sum.inr ⟨jf, a⟩ : Base m) = Sum.inr ⟨jf, b⟩ → a = b := by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective hab)).2
    have hρ : Function.Injective ρ := fun a b hab =>
      hsig a b (congrArg Prod.snd (hpos hab))
    let rk := rank ρ
    have hrk : ∀ a, rk a < 2 ^ (j' + 1) := fun a => by
      have := rank_lt_card ρ a
      rwa [Fintype.card_fin] at this
    let r : ZMod (2 ^ m) → (Fin (2 * h + 1) → Fin q × Bool) := fun x =>
      rec (Sum.inr jf) (Sum.inl x) (Sum.inr ⟨jf, Xf x⟩)
    have hE : ∀ z, pageRel m S (Sum.inr jf) (Sum.inl z) (Sum.inr ⟨jf, Xf z⟩) :=
      fun z => ⟨rfl, rfl⟩
    have key : ∀ x x', r x = r x' → Y x < Y x' → ρ (Xf x) ≤ ρ (Xf x') := by
      intro x x' hr hY
      by_cases hX : Xf x = Xf x'
      · rw [hX]
      have hxx : x ≠ x' := by rintro rfl; exact lt_irrefl _ hY
      have := h1 (Sum.inr jf) (Sum.inl x) (Sum.inr ⟨jf, Xf x⟩) (Sum.inl x')
        (Sum.inr ⟨jf, Xf x'⟩) (Or.inl (hE x)) (Or.inl (hE x')) Sum.inl_ne_inr Sum.inl_ne_inr
        (fun hh => hxx (Sum.inl_injective hh)) Sum.inl_ne_inr Sum.inr_ne_inl
        (fun hh => hX (hsig _ _ hh)) hr
      exact le_of_lt (this.mp ((hYiff x x').mp hY))
    let F : ZMod (2 ^ m) → ℕ × ℕ := fun x => (x.val / d, Y x / d)
    let G : ZMod (2 ^ m) → (Fin (2 * h + 1) → Fin q × Bool) × ℕ := fun x =>
      (r x, rk (Xf x) + Y x / d)
    have hlt_of : ∀ x x', r x = r x' → Y x / d < Y x' / d → rk (Xf x) ≤ rk (Xf x') := by
      intro x x' hr hlt
      have hY : Y x < Y x' := by
        by_contra hc
        push Not at hc
        exact absurd (Nat.div_le_div_right hc) (not_le.mpr hlt)
      exact rank_le_of_le hρ (key x x' hr hY)
    have hFG : ∀ x x', G x = G x' → F x = F x' := by
      intro x x' hG
      simp only [G, Prod.mk.injEq] at hG
      obtain ⟨hr, hs⟩ := hG
      have hYd : Y x / d = Y x' / d := by
        rcases lt_trichotomy (Y x / d) (Y x' / d) with hlt | heq | hgt
        · have := hlt_of x x' hr hlt
          omega
        · exact heq
        · have := hlt_of x' x hr.symm hgt
          omega
      have hrkeq : rk (Xf x) = rk (Xf x') := by omega
      have hX : Xf x = Xf x' := rank_injective hρ hrkeq
      simp only [F, Prod.mk.injEq]
      exact ⟨congrArg Fin.val hX, hYd⟩
    have hGsub : univ.image G ⊆
        (univ : Finset (Fin (2 * h + 1) → Fin q × Bool)) ×ˢ
          range (2 ^ (j' + 1) + 2 ^ (j' + 1)) := by
      intro p hp
      simp only [mem_image, mem_univ, true_and] at hp
      obtain ⟨x, rfl⟩ := hp
      simp only [mem_product, mem_univ, mem_range, true_and, G]
      have h1' := hrk (Xf x)
      have h2' : Y x / d < 2 ^ (j' + 1) := by
        rw [Nat.div_lt_iff_lt_mul hdpos, hdm]
        exact hYlt x
      omega
    calc _ = (univ.image F).card := rfl
      _ ≤ (univ.image G).card := image_card_le F G hFG
      _ ≤ _ := card_le_card hGsub
      _ = N * (2 ^ (j' + 1) + 2 ^ (j' + 1)) := by
        rw [card_product, card_univ, hcardR, card_range]
      _ ≤ 2 * (N + 1) * 2 ^ (j' + 1) := by
        have : N * (2 ^ (j' + 1) + 2 ^ (j' + 1)) = 2 * N * 2 ^ (j' + 1) := by ring
        rw [this]
        apply Nat.mul_le_mul_right
        omega

end QueueByStack
