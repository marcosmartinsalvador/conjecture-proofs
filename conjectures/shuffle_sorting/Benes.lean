import conjectures.shuffle_sorting.Pass

/-! Every fixed permutation of the wires takes at most eight passes. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- The permutation can be done in `T` passes. -/
def PermIn {k : ℕ} (T : ℕ) (σ : V k → V k) : Prop :=
  ∃ l : List (Ops k), l.length = T ∧ ∀ x, runP l x = x ∘ σ

lemma PermIn.comp {k T T' : ℕ} {σ τ : V k → V k} (h : PermIn T σ) (h' : PermIn T' τ) : PermIn (T + T') (σ ∘ τ) := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨l', h3, h4⟩ := h'
  exact ⟨l ++ l', by simp [h1, h3], fun x => by rw [runP_append, h2, h4]; rfl⟩

/-- Descending passes of exchanges. -/
inductive Desc : (k : ℕ) → (V k → V k) → Prop
  | zero : Desc 0 id
  | succ {k : ℕ} (c : V k → Bool) (τ : Bool → V k → V k) (h : ∀ b, Desc k (τ b)) :
      Desc (k + 1) (fun v => Fin.snoc (τ (v (Fin.last k)) (Fin.init v)) (xor (v (Fin.last k)) (c (τ (v (Fin.last k)) (Fin.init v)))))

lemma Desc.permIn {k : ℕ} {σ : V k → V k} (h : Desc k σ) : ∃ o : Ops k, ∀ x, gb k o x = x ∘ σ := by
  induction h with
  | zero => exact ⟨(), fun x => rfl⟩
  | @succ k c τ _ ih =>
    choose o ho using ih
    refine ⟨(fun u => if c u then .swap else .keep, o), fun x => ?_⟩
    funext v
    simp only [gb, ho, Function.comp]
    cases h1 : c (τ (v (Fin.last k)) (Fin.init v)) <;> cases h2 : v (Fin.last k) <;> rw [h2] at h1 <;> simp [side_keep, side_swap, h1]

/-- Ascending passes of exchanges: first the low bits, then the last one. -/
inductive Asc : (k : ℕ) → (V k → V k) → Prop
  | zero : Asc 0 id
  | succ {k : ℕ} (c : V k → Bool) (τ : Bool → V k → V k) (h : ∀ b, Asc k (τ b)) :
      Asc (k + 1) (fun v => Fin.snoc (τ (xor (v (Fin.last k)) (c (Fin.init v))) (Fin.init v)) (xor (v (Fin.last k)) (c (Fin.init v))))

/-- One choice in each pair, on both sides (Hall). -/
lemma exists_choice {k : ℕ} (σ : V (k + 1) → V (k + 1)) (hσ : Function.Injective σ) :
    ∃ c : V k → Bool, Function.Injective fun u => (Fin.init (σ (Fin.snoc u (c u))) : V k) := by
  classical
  let t : V k → Finset (V k) := fun u => univ.image fun b : Bool => (Fin.init (σ (Fin.snoc u b)) : V k)
  have hall : ∀ s : Finset (V k), #s ≤ #(s.biUnion t) := by
    intro s
    have h1 : #(s ×ˢ (univ : Finset Bool)) ≤ #(s.biUnion t ×ˢ (univ : Finset Bool)) := by
      refine card_le_card_of_injOn (fun p => ((Fin.init (σ (Fin.snoc p.1 p.2)) : V k), σ (Fin.snoc p.1 p.2) (Fin.last k))) ?_ ?_
      · intro p hp
        simp only [coe_product, coe_univ, Set.mem_prod, mem_coe, Set.mem_univ, and_true] at hp ⊢
        exact mem_biUnion.2 ⟨p.1, hp, mem_image.2 ⟨p.2, mem_univ _, rfl⟩⟩
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        have h2 : σ (Fin.snoc p.1 p.2) = σ (Fin.snoc q.1 q.2) := by
          rw [← Fin.snoc_init_self (σ (Fin.snoc p.1 p.2)), ← Fin.snoc_init_self (σ (Fin.snoc q.1 q.2)), h.1, h.2]
        exact (snocE k).injective (hσ h2)
    rw [card_product, card_product] at h1
    simpa using h1
  obtain ⟨f, hf1, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have h3 : ∀ u, ∃ b, (Fin.init (σ (Fin.snoc u b)) : V k) = f u := fun u => by
    obtain ⟨b, _, hb⟩ := mem_image.1 (hf2 u); exact ⟨b, hb⟩
  choose c hc using h3
  exact ⟨c, by simpa only [hc] using hf1⟩

/-- Beneš: a descending pass and then an ascending one. -/
theorem benes : ∀ (k : ℕ) (σ : V k → V k), Function.Injective σ → ∃ δ α, Desc k δ ∧ Asc k α ∧ σ = δ ∘ α
  | 0, σ, _ => ⟨id, id, .zero, .zero, by funext v; exact Subsingleton.elim _ _⟩
  | k + 1, σ, hσ => by
    classical
    obtain ⟨c, hc⟩ := exists_choice σ hσ
    -- the half `h` of the middle takes from each pair `u` the output `h + c u`
    let ρ : Bool → V k → V k := fun h u => Fin.init (σ (Fin.snoc u (xor h (c u))))
    have h0 : Function.Injective (ρ false) := by simpa [ρ] using hc
    have h1 : Function.Injective (ρ true) := by
      -- the two outputs of one input pair are never both in the half `true`
      intro u u' h
      by_contra hne
      have hb0 := Finite.injective_iff_surjective.1 h0
      obtain ⟨w, hw⟩ := hb0 (ρ true u)
      -- three different outputs from one input pair
      have key : ∀ a b : V (k + 1), (Fin.init (σ a) : V k) = Fin.init (σ b) → a ≠ b → σ a (Fin.last k) ≠ σ b (Fin.last k) := by
        intro a b h2 h3 h4
        refine h3 (hσ ?_)
        rw [← Fin.snoc_init_self (σ a), ← Fin.snoc_init_self (σ b), h2, h4]
      have e1 := key (Fin.snoc u (xor true (c u))) (Fin.snoc u' (xor true (c u'))) h (fun h2 => hne (by simpa using congrArg Fin.init h2))
      have e2 := key (Fin.snoc w (xor false (c w))) (Fin.snoc u (xor true (c u))) hw (fun h2 => by
        have h3 := congrArg Fin.init h2
        simp only [Fin.init_snoc] at h3
        subst h3
        have h4 := congrFun h2 (Fin.last k)
        simp at h4)
      have e3 := key (Fin.snoc w (xor false (c w))) (Fin.snoc u' (xor true (c u'))) (hw.trans h) (fun h2 => by
        have h3 := congrArg Fin.init h2
        simp only [Fin.init_snoc] at h3
        subst h3
        have h4 := congrFun h2 (Fin.last k)
        simp at h4)
      revert e1 e2 e3
      generalize σ (Fin.snoc u (xor true (c u))) (Fin.last k) = p
      generalize σ (Fin.snoc u' (xor true (c u'))) (Fin.last k) = q
      generalize σ (Fin.snoc w (xor false (c w))) (Fin.last k) = r
      revert p q r; decide
    have hρ : ∀ h, Function.Injective (ρ h) := by intro h; cases h <;> assumption
    choose δ α hδ hα hρe using fun h => benes k (ρ h) (hρ h)
    -- the input pair `w` sends its member `h + e w` to the half `h`
    have hsurj : ∀ w, ∃ u, ρ false u = w := fun w => Finite.injective_iff_surjective.1 h0 w
    choose z hz using hsurj
    let e : V k → Bool := fun w => σ (Fin.snoc (z w) (c (z w))) (Fin.last k)
    have he : ∀ h u, σ (Fin.snoc u (xor h (c u))) = Fin.snoc (ρ h u) (xor h (e (ρ h u))) := by
      intro h u
      rw [← Fin.snoc_init_self (σ (Fin.snoc u (xor h (c u))))]
      congr 1
      cases h
      · have : z (ρ false u) = u := h0 (hz _)
        simp only [e, this, Bool.false_xor]
      · have h2 : (Fin.init (σ (Fin.snoc (z (ρ true u)) (c (z (ρ true u))))) : V k) = ρ true u := by
          have := hz (ρ true u); simpa [ρ] using this
        simp only [e, Bool.true_xor]
        by_contra hcon
        have h3 : σ (Fin.snoc u (!c u)) (Fin.last k) = σ (Fin.snoc (z (ρ true u)) (c (z (ρ true u)))) (Fin.last k) := by
          revert hcon
          generalize σ (Fin.snoc u (!c u)) (Fin.last k) = p
          generalize σ (Fin.snoc (z (ρ true u)) (c (z (ρ true u)))) (Fin.last k) = q
          revert p q; decide
        have h4 : (Fin.snoc u (!c u) : V (k + 1)) = Fin.snoc (z (ρ true u)) (c (z (ρ true u))) := by
          refine hσ ?_
          rw [← Fin.snoc_init_self (σ (Fin.snoc u (!c u))), ← Fin.snoc_init_self (σ (Fin.snoc (z (ρ true u)) (c (z (ρ true u))))), h2, h3]
          simp [ρ]
        have h5 := congrArg Fin.init h4
        simp only [Fin.init_snoc] at h5
        rw [← h5] at h4
        have h6 := congrFun h4 (Fin.last k)
        simp at h6
    refine ⟨_, _, .succ e δ hδ, .succ c α hα, ?_⟩
    funext v
    have h2 := he (xor (v (Fin.last k)) (c (Fin.init v))) (Fin.init v)
    rw [show xor (xor (v (Fin.last k)) (c (Fin.init v))) (c (Fin.init v)) = v (Fin.last k) by simp, Fin.snoc_init_self] at h2
    rw [h2]
    simp only [Function.comp, Fin.snoc_last, Fin.init_snoc]
    rw [hρe]; rfl

lemma Desc.inv {k : ℕ} {σ : V (k + 1) → V (k + 1)} (h : Desc (k + 1) σ) :
    ∃ (c : V k → Bool) (τ : Bool → V k → V k), (∀ b, Desc k (τ b)) ∧
      σ = fun v => Fin.snoc (τ (v (Fin.last k)) (Fin.init v)) (xor (v (Fin.last k)) (c (τ (v (Fin.last k)) (Fin.init v)))) := by
  cases h with
  | succ c τ h => exact ⟨c, τ, h, rfl⟩

/-- First a pass on the high bits, for each value of the lowest bit, and then the lowest bit. -/
lemma Desc.bottom : ∀ (k : ℕ) (c : V k → Bool) (τ : Bool → V k → V k), (∀ b, Desc k (τ b)) →
    Desc (k + 1) (fun w => Fin.cons (xor (w 0) (c (Fin.tail w))) (τ (xor (w 0) (c (Fin.tail w))) (Fin.tail w)) : V (k + 1) → V (k + 1))
  | 0, c, τ, h => by
    have h1 := Desc.succ (k := 0) c (fun _ => id) (fun _ => Desc.zero)
    convert h1 using 1
    funext w i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have e1 : Fin.tail w = (Fin.init w : V 0) := Subsingleton.elim _ _
    have e2 : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
    rw [Fin.cons_zero, e1, e2, Fin.snoc_last]; rfl
  | k + 1, c, τ, h => by
    choose c' τ' h' he using fun b => (h b).inv
    have ih := fun t : Bool => Desc.bottom k (fun m => c (Fin.snoc m t)) (fun b => τ' b t) (fun b => h' b t)
    have h1 := Desc.succ (fun y : V (k + 1) => c' (y 0) (Fin.tail y)) _ ih
    convert h1 using 1
    funext w
    have e1 : (Fin.tail w : V (k + 1)) = Fin.snoc (Fin.tail (Fin.init w : V (k + 1))) (w (Fin.last (k + 1))) := by
      rw [Fin.tail_init_eq_init_tail]
      exact (Fin.snoc_init_self (Fin.tail w : V (k + 1))).symm
    have e2 : w 0 = (Fin.init w : V (k + 1)) 0 := rfl
    rw [he, e1, ← e2]
    simp only [Fin.snoc_last, Fin.init_snoc, Fin.cons_zero, Fin.tail_cons]
    exact Fin.cons_snoc_eq_snoc_cons _ _ _

/-- The reversal of the bits. -/
def flipV {k : ℕ} (v : V k) : V k := fun i => v (Fin.rev i)

@[simp] lemma flipV_flipV {k : ℕ} (v : V k) : flipV (flipV v) = v := by funext i; simp [flipV]

lemma flipV_snoc {k : ℕ} (u : V k) (b : Bool) : flipV (Fin.snoc u b : V (k + 1)) = Fin.cons b (flipV u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flipV]
  · simp only [flipV, Fin.cons_succ, Fin.rev_succ, Fin.snoc_castSucc]

lemma Asc.flip {k : ℕ} {α : V k → V k} (h : Asc k α) : Desc k (flipV ∘ α ∘ flipV) := by
  induction h with
  | zero => convert Desc.zero using 1
  | @succ k c τ _ ih =>
    have h1 := Desc.bottom k (fun m => c (flipV m)) (fun b => flipV ∘ τ b ∘ flipV) ih
    convert h1 using 1
    funext w
    have e1 : (Fin.init (flipV w) : V k) = flipV (Fin.tail w) := by
      funext i; simp only [Fin.init, flipV, Fin.tail, Fin.rev_castSucc]
    have e2 : flipV w (Fin.last k) = w 0 := by simp [flipV]
    simp only [Function.comp, flipV_snoc, e1, e2]

/-- Exclusive-or from the fixed bits to the others. -/
lemma desc_xor : ∀ (k : ℕ) (T : Fin k → Bool) (g : Fin k → V k → Bool), (∀ i v, T i = false → g i v = false) →
    (∀ i u v, (∀ j, T j = false → u j = v j) → g i u = g i v) → Desc k (fun v i => xor (v i) (g i v))
  | 0, _, _, _, _ => by convert Desc.zero using 1
  | k + 1, T, g, h0, h1 => by
    have ih := fun b : Bool => desc_xor k (fun i => T i.castSucc) (fun i u => g i.castSucc (Fin.snoc u b))
      (fun i v hi => h0 _ _ hi) (fun i u v huv => h1 _ _ _ fun j => by
        refine Fin.lastCases (fun _ => by simp) (fun j hj => by simpa using huv j hj) j)
    have h2 := Desc.succ (fun u : V k => g (Fin.last k) (Fin.snoc u false)) _ ih
    convert h2 using 1
    funext v i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      congr 1
      by_cases hT : T (Fin.last k) = false
      · rw [h0 _ _ hT, h0 _ _ hT]
      · refine h1 _ _ _ fun j => Fin.lastCases (fun hj => absurd hj hT) (fun j hj => ?_) j
        rw [Fin.snoc_castSucc, h0 _ _ hj]; simp [Fin.init]
    · simp only [Fin.snoc_castSucc, Fin.snoc_init_self]; rfl

lemma flip_permIn (k : ℕ) : PermIn 3 (flipV : V k → V k) := by
  have key : ∀ S : Fin k → Bool, (∀ i, S i = true → S (Fin.rev i) = false) →
      Desc k (fun v i => xor (v i) (S i && v (Fin.rev i))) := by
    intro S hS
    refine desc_xor k S (fun i v => S i && v (Fin.rev i)) (fun i v hi => by simp [hi]) (fun i u v huv => ?_)
    cases hi : S i
    · rfl
    · rw [huv _ (hS i hi)]
  let A : V k → V k := fun v i => xor (v i) (decide (Fin.rev i < i) && v (Fin.rev i))
  let B : V k → V k := fun v i => xor (v i) (decide (i < Fin.rev i) && v (Fin.rev i))
  have hA : Desc k A := key (fun i => decide (Fin.rev i < i)) (fun i hi => by simp at hi ⊢; exact hi.le)
  have hB : Desc k B := key (fun i => decide (i < Fin.rev i)) (fun i hi => by simp at hi ⊢; exact hi.le)
  have h1 : ∀ {σ : V k → V k}, Desc k σ → PermIn 1 σ := fun h => by
    obtain ⟨o, ho⟩ := h.permIn; exact ⟨[o], rfl, fun x => by simp [ho]⟩
  have h2 : (flipV : V k → V k) = A ∘ B ∘ A := by
    funext v i
    simp only [flipV, A, B, Function.comp, Fin.rev_rev]
    rcases lt_trichotomy i (Fin.rev i) with h | h | h
    · have h' : ¬ Fin.rev i < i := not_lt.2 h.le
      simp only [h, h', decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
      cases v i <;> cases v (Fin.rev i) <;> rfl
    · rw [← h]; simp
    · have h' : ¬ i < Fin.rev i := not_lt.2 h.le
      simp only [h, h', decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
      cases v i <;> cases v (Fin.rev i) <;> rfl
  rw [h2]
  exact (h1 hA).comp ((h1 hB).comp (h1 hA))

/-- **Every permutation takes eight passes.** -/
theorem perm_in_eight {k : ℕ} (σ : V k → V k) (hσ : Function.Injective σ) : PermIn 8 σ := by
  obtain ⟨δ, α, hδ, hα, rfl⟩ := benes k σ hσ
  have h1 : ∀ {σ : V k → V k}, Desc k σ → PermIn 1 σ := fun h => by
    obtain ⟨o, ho⟩ := h.permIn; exact ⟨[o], rfl, fun x => by simp [ho]⟩
  have h2 : α = flipV ∘ (flipV ∘ α ∘ flipV) ∘ flipV := by funext v; simp
  rw [h2]
  exact (h1 hδ).comp ((flip_permIn k).comp ((h1 hα.flip).comp (flip_permIn k)))

end ShuffleSort
