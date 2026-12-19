import Mathlib
import conjectures.tripartite_odd.Statement

namespace TripartiteOdd

/-- A finset of size `m * k` can be cut into `k` chunks of size `m`. -/
lemma exists_chunks {O : Type} [DecidableEq O] (m : ℕ) :
    ∀ (k : ℕ) (F : Finset O), F.card = m * k →
      ∃ g : O → ℕ, (∀ o ∈ F, g o < k) ∧
        ∀ c, c < k → (F.filter fun o => g o = c).card = m := by
  intro k
  induction k with
  | zero =>
    intro F hF
    have hF0 : F = ∅ := by
      apply Finset.card_eq_zero.mp
      simpa using hF
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro o ho
      simp [hF0] at ho
    · intro c hc
      omega
  | succ k ih =>
    intro F hF
    have hmF : m ≤ F.card := by
      rw [hF, Nat.mul_succ]
      omega
    obtain ⟨T, hTF, hT⟩ := Finset.exists_subset_card_eq hmF
    have hd : (F \ T).card = m * k := by
      rw [Finset.card_sdiff_of_subset hTF, hF, hT, Nat.mul_succ]
      omega
    obtain ⟨g, hg1, hg2⟩ := ih (F \ T) hd
    refine ⟨fun o => if o ∈ T then k else g o, ?_, ?_⟩
    · intro o ho
      by_cases h : o ∈ T
      · simp [h]
      · have := hg1 o (Finset.mem_sdiff.2 ⟨ho, h⟩)
        simp only [h, ite_false]
        omega
    · intro c hc
      by_cases hck : c = k
      · subst hck
        have : (F.filter fun o => (if o ∈ T then c else g o) = c) = T := by
          ext o
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ho, h⟩
            by_contra hT'
            have := hg1 o (Finset.mem_sdiff.2 ⟨ho, hT'⟩)
            simp only [hT', ite_false] at h
            omega
          · intro h
            exact ⟨hTF h, by simp [h]⟩
        rw [this, hT]
      · have : (F.filter fun o => (if o ∈ T then k else g o) = c) =
            (F \ T).filter fun o => g o = c := by
          ext o
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨ho, h⟩
            by_cases hT' : o ∈ T
            · simp only [hT', ite_true] at h
              exact absurd h.symm hck
            · simp only [hT', ite_false] at h
              exact ⟨⟨ho, hT'⟩, h⟩
          · rintro ⟨⟨ho, hT'⟩, h⟩
            exact ⟨ho, by simp [hT', h]⟩
        rw [this]
        exact hg2 c (by omega)

/-- Counting the elements whose value lies in a set of occurring values. -/
lemma card_preimage {P A : Type} [Fintype P] [DecidableEq A] (l : P → A) (n : ℕ)
    (hl : ∀ p, (Finset.univ.filter fun q => l q = l p).card = n)
    (S : Finset A) (hS : ∀ a ∈ S, ∃ p, l p = a) :
    (Finset.univ.filter fun p => l p ∈ S).card = n * S.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := l) (t := S) (fun p hp => by simpa using hp)]
  rw [Finset.sum_congr rfl (g := fun _ => n), Finset.sum_const, smul_eq_mul, mul_comm]
  intro a ha
  obtain ⟨p, rfl⟩ := hS a ha
  rw [← hl p]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [h]
  exact ha

/-- A regular bipartite multigraph of positive degree has a perfect matching (Hall). -/
lemma exists_perfect {P A B : Type} [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    (l : P → A) (r : P → B) (m : ℕ)
    (hl : ∀ p, (Finset.univ.filter fun q => l q = l p).card = m + 1)
    (hr : ∀ p, (Finset.univ.filter fun q => r q = r p).card = m + 1) :
    ∃ M : Finset P, (∀ p, (M.filter fun q => l q = l p).card = 1) ∧
      (∀ p, (M.filter fun q => r q = r p).card = 1) := by
  let ι := {a // a ∈ Finset.univ.image l}
  let _ : Fintype ι := inferInstanceAs (Fintype {a // a ∈ Finset.univ.image l})
  let t : ι → Finset B := fun a => (Finset.univ.filter fun p => l p = a.1).image r
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    have hS : (s.image Subtype.val).card = s.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hX := card_preimage l (m + 1) hl (s.image Subtype.val) (by
      intro a ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp x.2
      exact ⟨p, hp⟩)
    have hY := card_preimage r (m + 1) hr (s.biUnion t) (by
      intro b hb
      obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hx
      exact ⟨p, hp⟩)
    have hsub : (Finset.univ.filter fun p => l p ∈ s.image Subtype.val) ⊆
        (Finset.univ.filter fun p => r p ∈ s.biUnion t) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hp
      obtain ⟨x, hx, hxp⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
      exact Finset.mem_image.mpr ⟨p, by simp [hxp], rfl⟩
    have := Finset.card_le_card hsub
    rw [hX, hY, hS] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos m)
  obtain ⟨φ, hφinj, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hex : ∀ x : ι, ∃ p, l p = x.1 ∧ r p = φ x := by
    intro x
    obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp (hφt x)
    exact ⟨p, (Finset.mem_filter.mp hp).2, hpr⟩
  choose ψ hψl hψr using hex
  refine ⟨Finset.univ.image ψ, ?_, ?_⟩
  · intro p
    let x0 : ι := ⟨l p, Finset.mem_image_of_mem l (Finset.mem_univ p)⟩
    rw [Finset.card_eq_one]
    refine ⟨ψ x0, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hq⟩
      have : x = x0 := Subtype.ext (by rw [← hψl x, hq])
      rw [this]
    · rintro rfl
      exact ⟨⟨x0, rfl⟩, hψl x0⟩
  · -- φ is onto the occurring values of `r`
    have hcl := card_preimage l (m + 1) hl (Finset.univ.image l) (by
      intro a ha
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp ha
      exact ⟨p, hp⟩)
    have hcr := card_preimage r (m + 1) hr (Finset.univ.image r) (by
      intro a ha
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp ha
      exact ⟨p, hp⟩)
    have e1 : (Finset.univ.filter fun p => l p ∈ Finset.univ.image l) = Finset.univ := by
      ext p; simp
    have e2 : (Finset.univ.filter fun p => r p ∈ Finset.univ.image r) = Finset.univ := by
      ext p; simp
    rw [e1] at hcl
    rw [e2] at hcr
    have hlr : (Finset.univ.image l).card = (Finset.univ.image r).card := by
      have := hcl.symm.trans hcr
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) this
    have hsub : Finset.univ.image φ ⊆ Finset.univ.image r := by
      intro b hb
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨ψ x, Finset.mem_univ _, hψr x⟩
    have hcard : (Finset.univ.image φ).card = (Finset.univ.image r).card := by
      rw [Finset.card_image_of_injective _ hφinj, Finset.card_univ, ← hlr]
      exact Fintype.card_coe _
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro p
    have hp : r p ∈ Finset.univ.image φ := by
      rw [heq]
      exact Finset.mem_image_of_mem r (Finset.mem_univ p)
    obtain ⟨x0, -, hx0⟩ := Finset.mem_image.mp hp
    rw [Finset.card_eq_one]
    refine ⟨ψ x0, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hq⟩
      have : x = x0 := hφinj (by rw [← hψr x, hq, hx0])
      rw [this]
    · rintro rfl
      exact ⟨⟨x0, rfl⟩, by rw [hψr x0, hx0]⟩

/-- Outside a perfect matching every vertex keeps degree `m`. -/
lemma card_off {P A : Type} [Fintype P] [DecidableEq P] [DecidableEq A] (l : P → A)
    (M : Finset P) (m : ℕ)
    (hl : ∀ p, (Finset.univ.filter fun q => l q = l p).card = m + 1)
    (hM : ∀ p, (M.filter fun q => l q = l p).card = 1) (p : P) :
    (Finset.univ.filter fun q => l q = l p ∧ q ∉ M).card = m := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q => l q = l p) (fun q => q ∈ M)
  rw [Finset.filter_filter, Finset.filter_filter, hl p] at h1
  have h2 : (Finset.univ.filter fun q => l q = l p ∧ q ∈ M) = M.filter fun q => l q = l p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [h2, hM p] at h1
  omega

/-- Counting a filter on the subtype of elements outside `M`. -/
lemma card_filter_subtype {P : Type} [Fintype P] [DecidableEq P] (M : Finset P)
    (Q : P → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun q : {p // p ∉ M} => Q q.1).card =
      (Finset.univ.filter fun p => Q p ∧ p ∉ M).card := by
  apply Finset.card_bij (fun q _ => q.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq, q.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨p, hp.2⟩, by simp [hp.1], rfl⟩

/-- One side of the induction step: the colouring extended by the colour `m` on `M`. -/
lemma side_step {P A : Type} [Fintype P] [DecidableEq P] [DecidableEq A] (l : P → A)
    (M : Finset P) (m : ℕ)
    (hl : ∀ p, (Finset.univ.filter fun q => l q = l p).card = m + 1)
    (hM : ∀ p, (M.filter fun q => l q = l p).card = 1)
    (f' : {p // p ∉ M} → ℕ) (hf'1 : ∀ q, f' q < m)
    (hf'2 : ∀ (p : {p // p ∉ M}) i, i < m →
      (Finset.univ.filter fun q : {p // p ∉ M} => l q.1 = l p.1 ∧ f' q = i).card = 1)
    (p : P) (i : ℕ) (hi : i < m + 1) :
    (Finset.univ.filter fun q => l q = l p ∧
      (if h : q ∈ M then m else f' ⟨q, h⟩) = i).card = 1 := by
  by_cases him : i = m
  · subst him
    rw [← hM p]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hq : q ∈ M
    · simp [hq]
    · have := hf'1 ⟨q, hq⟩
      simp only [hq, dite_false]
      constructor
      · rintro ⟨-, h⟩
        omega
      · intro h
        exact absurd h (by simp)
  · have him' : i < m := by omega
    have hpos : 0 < (Finset.univ.filter fun q => l q = l p ∧ q ∉ M).card := by
      rw [card_off l M m hl hM p]
      omega
    obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq0
    rw [← hf'2 ⟨q0, hq0.2⟩ i him']
    symm
    apply Finset.card_bij (fun q _ => q.1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨by rw [hq.1, hq0.1], ?_⟩
      simp only [q.2, dite_false]
      exact hq.2
    · intro a _ b _ h
      exact Subtype.ext h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      by_cases hqM : q ∈ M
      · simp only [hqM, dite_true] at hq
        omega
      · simp only [hqM, dite_false] at hq
        refine ⟨⟨q, hqM⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hq.1, hq0.1], hq.2⟩

/-- Lemma M: an `m`-regular bipartite multigraph splits into `m` perfect matchings (König). -/
theorem matching_split : ∀ (m : ℕ) {P A B : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
    [DecidableEq B] (l : P → A) (r : P → B),
    (∀ p, (Finset.univ.filter fun q => l q = l p).card = m) →
    (∀ p, (Finset.univ.filter fun q => r q = r p).card = m) →
    ∃ f : P → ℕ, (∀ p, f p < m) ∧
      (∀ p i, i < m → (Finset.univ.filter fun q => l q = l p ∧ f q = i).card = 1) ∧
      (∀ p i, i < m → (Finset.univ.filter fun q => r q = r p ∧ f q = i).card = 1) := by
  intro m
  induction m with
  | zero =>
    intro P A B _ _ _ _ l r hl _
    have hP : ∀ p : P, False := by
      intro p
      have h := hl p
      have : p ∈ Finset.univ.filter fun q => l q = l p := by simp
      rw [Finset.card_eq_zero] at h
      rw [h] at this
      simp at this
    exact ⟨fun _ => 0, fun p => (hP p).elim, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro P A B _ _ _ _ l r hl hr
    obtain ⟨M, hMl, hMr⟩ := exists_perfect l r m hl hr
    have hl' : ∀ p : {p // p ∉ M},
        (Finset.univ.filter fun q : {p // p ∉ M} => l q.1 = l p.1).card = m := by
      intro p
      rw [card_filter_subtype M (fun q => l q = l p.1)]
      exact card_off l M m hl hMl p.1
    have hr' : ∀ p : {p // p ∉ M},
        (Finset.univ.filter fun q : {p // p ∉ M} => r q.1 = r p.1).card = m := by
      intro p
      rw [card_filter_subtype M (fun q => r q = r p.1)]
      exact card_off r M m hr hMr p.1
    obtain ⟨f', hf'1, hf'2, hf'3⟩ := ih (fun q : {p // p ∉ M} => l q.1)
      (fun q : {p // p ∉ M} => r q.1) hl' hr'
    refine ⟨fun q => if h : q ∈ M then m else f' ⟨q, h⟩, ?_, ?_, ?_⟩
    · intro p
      by_cases h : p ∈ M
      · simp [h]
      · have := hf'1 ⟨p, h⟩
        simp only [h, dite_false]
        omega
    · exact side_step l M m hl hMl f' hf'1 hf'2
    · exact side_step r M m hr hMr f' hf'1 hf'3

/-- After splitting labels into chunks, every chunk has degree `m`. -/
lemma chunk_deg {O Λ : Type} [Fintype O] [DecidableEq Λ] (s : O → Λ) (G : Λ → O → ℕ)
    (m : ℕ) (μ : Λ → ℕ) (h1 : ∀ p, G (s p) p < μ (s p))
    (h2 : ∀ p c, c < μ (s p) →
      (Finset.univ.filter fun o => s o = s p ∧ G (s p) o = c).card = m) (p : O) :
    (Finset.univ.filter fun q => (s q, G (s q) q) = (s p, G (s p) p)).card = m := by
  rw [← h2 p (G (s p) p) (h1 p)]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨h, h'⟩
    rw [h] at h'
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    rw [h]
    exact ⟨rfl, h'⟩

/-- Back from chunks to labels: a label sees every colour `μ x` times. -/
lemma side_final {O Λ : Type} [Fintype O] [DecidableEq Λ] (s : O → Λ) (G : Λ → O → ℕ)
    (m : ℕ) (μ : Λ → ℕ) (f : O → ℕ) (x : Λ) (hm : 0 < m)
    (h1 : ∀ o, s o = x → G x o < μ x)
    (h2 : ∀ c, c < μ x → (Finset.univ.filter fun o => s o = x ∧ G x o = c).card = m)
    (hf : ∀ p i, i < m → (Finset.univ.filter fun q =>
      (s q, G (s q) q) = (s p, G (s p) p) ∧ f q = i).card = 1)
    (a : ℕ) (ha : a < m) :
    (Finset.univ.filter fun o => s o = x ∧ f o = a).card = μ x := by
  rw [Finset.card_eq_sum_card_fiberwise (f := G x) (t := Finset.range (μ x)) (by
    intro o ho
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ho
    simpa using h1 o ho.1)]
  rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_range]
  intro c hc
  rw [Finset.mem_range] at hc
  have hpos : 0 < (Finset.univ.filter fun o => s o = x ∧ G x o = c).card := by
    rw [h2 c hc]
    exact hm
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hpx, hpc⟩ := hp
  rw [← hf p a ha]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hpx, hpc]
  constructor
  · rintro ⟨⟨h, h'⟩, h''⟩
    rw [h]
    exact ⟨⟨rfl, h''⟩, h'⟩
  · rintro ⟨⟨h, h'⟩, h''⟩
    rw [h] at h'
    exact ⟨⟨h, h''⟩, h'⟩

lemma bool_other {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Equitable edge colouring of a bipartite multigraph (PROOF.md, section 2). -/
theorem exists_equitable {O Λ : Type} [Fintype O] [DecidableEq O] [DecidableEq Λ]
    (α β : O → Λ) (col : Λ → Bool) (hcol : ∀ o, col (α o) ≠ col (β o))
    (m : ℕ) (μ : Λ → ℕ)
    (hdeg : ∀ l, (Finset.univ.filter fun o => α o = l ∨ β o = l).card = m * μ l) :
    ∃ f : O → ℕ, (∀ o, f o < m) ∧
      ∀ l a, a < m → (Finset.univ.filter fun o => f o = a ∧ (α o = l ∨ β o = l)).card = μ l := by
  by_cases hm : m = 0
  · subst hm
    have hO : ∀ o : O, False := by
      intro o
      have h := hdeg (α o)
      rw [Nat.zero_mul, Finset.card_eq_zero] at h
      have : o ∈ Finset.univ.filter fun o' => α o' = α o ∨ β o' = α o := by simp
      rw [h] at this
      simp at this
    exact ⟨fun _ => 0, fun o => (hO o).elim, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  choose G hG1 hG2 using fun x => exists_chunks m (μ x)
    (Finset.univ.filter fun o => α o = x ∨ β o = x) (hdeg x)
  let α' : O → Λ := fun o => if col (α o) = false then α o else β o
  let β' : O → Λ := fun o => if col (α o) = false then β o else α o
  have hα' : ∀ o, col (α' o) = false := by
    intro o
    have hb := bool_other (hcol o)
    by_cases h : col (α o) = false
    · simp only [α', h, ite_true]
    · have h3 : col (α o) = true := by simpa using h
      show col (if col (α o) = false then α o else β o) = false
      rw [ite_eq_right h, hb, h3]
      rfl
  have hβ' : ∀ o, col (β' o) = true := by
    intro o
    have hb := bool_other (hcol o)
    by_cases h : col (α o) = false
    · simp only [β', h, ite_true, hb, Bool.not_false]
    · have h3 : col (α o) = true := by simpa using h
      show col (if col (α o) = false then β o else α o) = true
      rw [ite_eq_right h, h3]
  have kα : ∀ x o, col x = false → ((α o = x ∨ β o = x) ↔ α' o = x) := by
    intro x o hx
    have hc := hcol o
    by_cases h : col (α o) = false
    · simp only [α', h, ite_true]
      constructor
      · rintro (h' | h')
        · exact h'
        · subst h'
          exact absurd (h.trans hx.symm) hc
      · exact Or.inl
    · simp only [α', h]
      constructor
      · rintro (h' | h')
        · subst h'
          exact absurd hx h
        · exact h'
      · exact Or.inr
  have kβ : ∀ x o, col x = true → ((α o = x ∨ β o = x) ↔ β' o = x) := by
    intro x o hx
    have hc := hcol o
    by_cases h : col (α o) = false
    · simp only [β', h, ite_true]
      constructor
      · rintro (h' | h')
        · subst h'
          rw [h] at hx
          exact absurd hx (by simp)
        · exact h'
      · exact Or.inr
    · simp only [β', h]
      constructor
      · rintro (h' | h')
        · exact h'
        · subst h'
          have h3 : col (α o) = true := by simpa using h
          exact absurd (h3.trans hx.symm) hc
      · exact Or.inl
  -- the chunk facts, transported to one side
  have side : ∀ (s : O → Λ) (b : Bool), (∀ o, col (s o) = b) →
      (∀ x o, col x = b → ((α o = x ∨ β o = x) ↔ s o = x)) →
      (∀ x, col x = b → ∀ o, s o = x → G x o < μ x) ∧
      (∀ x, col x = b → ∀ c, c < μ x →
        (Finset.univ.filter fun o => s o = x ∧ G x o = c).card = m) := by
    intro s b _ hk
    constructor
    · intro x hx o ho
      apply hG1 x o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hk x o hx).mpr ho
    · intro x hx c hc
      rw [← hG2 x c hc, Finset.filter_filter]
      congr 1
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hk x o hx]
  obtain ⟨a1, a2⟩ := side α' false hα' kα
  obtain ⟨b1, b2⟩ := side β' true hβ' kβ
  obtain ⟨f, hf1, hf2, hf3⟩ := matching_split m (fun o => (α' o, G (α' o) o))
    (fun o => (β' o, G (β' o) o))
    (chunk_deg α' G m μ (fun p => a1 _ (hα' p) p rfl) (fun p c hc => a2 _ (hα' p) c hc))
    (chunk_deg β' G m μ (fun p => b1 _ (hβ' p) p rfl) (fun p c hc => b2 _ (hβ' p) c hc))
  refine ⟨f, hf1, fun x a ha => ?_⟩
  cases hx : col x
  · rw [← side_final α' G m μ f x hm0 (a1 x hx) (a2 x hx) hf2 a ha]
    congr 1
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [kα x o hx]
    exact And.comm
  · rw [← side_final β' G m μ f x hm0 (b1 x hx) (b2 x hx) hf3 a ha]
    congr 1
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [kβ x o hx]
    exact And.comm

end TripartiteOdd
