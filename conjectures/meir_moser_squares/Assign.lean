import conjectures.meir_moser_squares.Rounding

/-!
From fractions to a true assignment. `bijection`: places and labels in groups of equal size can be matched so that every
output coordinate is close to its average over the groups. `assignment`: places first choose a group, then a label; the labels that are
left over get one of sixteen default choices.
-/

namespace MeirMoser

open Finset

/-- The average of `f` over a finite set (zero for the empty set). -/
noncomputable def avg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := (∑ a ∈ s, f a) / s.card

theorem avg_abs_le {α ι : Type*} (s : Finset α) (f : α → ι → ℝ) (u : Finset ι) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ s, ∑ i ∈ u, |f a i| ≤ t) : ∑ i ∈ u, |avg s fun a => f a i| ≤ t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [avg] using ht
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  calc ∑ i ∈ u, |avg s fun a => f a i| ≤ ∑ i ∈ u, (∑ a ∈ s, |f a i|) / s.card := by
        refine sum_le_sum fun i _ => ?_
        rw [avg, abs_div, abs_of_pos hc]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    _ = (∑ a ∈ s, ∑ i ∈ u, |f a i|) / s.card := by rw [← sum_div, sum_comm]
    _ ≤ t := by
        rw [div_le_iff₀ hc, mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h

theorem card_mul_avg {α : Type*} (s : Finset α) (f : α → ℝ) : (s.card : ℝ) * avg s f = ∑ a ∈ s, f a := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [avg]; field_simp

/-- **Matching lemma.** -/
theorem bijection {P Λ ι : Type*} [Fintype P] [Fintype Λ] (V : P → Λ → ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hV : ∀ p n, ∀ u : Finset ι, ∑ i ∈ u, |V p n i| ≤ t) (τ : ℕ) :
    ∀ (Γ : Type) [DecidableEq Γ] (g : P → Γ) (γ : Λ → Γ), (∀ c, #{p | g p = c} = #{n | γ n = c}) →
      (∀ c, #{n | γ n = c} ≤ 2 ^ τ) →
      ∃ e : P ≃ Λ, (∀ p, γ (e p) = g p) ∧
        ∀ i, |∑ p, V p (e p) i - ∑ p, avg {n | γ n = g p} fun n => V p n i| ≤ 4 * τ * t := by
  classical
  induction τ with
  | zero =>
    intro Γ _ g γ hc h1
    have hex : ∀ p, ∃ n, γ n = g p := fun p => by
      have : 0 < #{n | γ n = g p} := by rw [← hc]; exact card_pos.2 ⟨p, by simp⟩
      obtain ⟨n, hn⟩ := card_pos.1 this
      exact ⟨n, by simpa using hn⟩
    choose f hf using hex
    have hinj : Function.Injective f := fun p q h => by
      have : #{r | g r = g p} ≤ 1 := by rw [hc]; simpa using h1 (g p)
      exact card_le_one.1 this p (by simp) q (by simp [← hf, h])
    have hsur : Function.Surjective f := fun n => by
      have : 0 < #{p | g p = γ n} := by rw [hc]; exact card_pos.2 ⟨n, by simp⟩
      obtain ⟨p, hp⟩ := card_pos.1 this
      have h2 : #{m | γ m = γ n} ≤ 1 := by simpa using h1 (γ n)
      exact ⟨p, card_le_one.1 h2 _ (by simp at hp; simp [hf, hp]) _ (by simp)⟩
    refine ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, hf, fun i => ?_⟩
    have : ∀ p, avg {n | γ n = g p} (fun n => V p n i) = V p (f p) i := fun p => by
      have h2 : #{m | γ m = g p} ≤ 1 := by simpa using h1 (g p)
      have : ({n | γ n = g p} : Finset Λ) = {f p} :=
        eq_singleton_iff_unique_mem.2 ⟨by simp [hf], fun m hm => card_le_one.1 h2 _ hm _ (by simp [hf])⟩
      rw [this]; simp [avg]
    simp only [this]
    change |∑ p, V p (f p) i - _| ≤ _
    simp
  | succ τ ih =>
    intro Γ _ g γ hc h1
    -- halve every group of labels
    have hhalf : ∀ c, ∃ s ⊆ ({n | γ n = c} : Finset Λ), #s = #{n | γ n = c} / 2 := fun c =>
      exists_subset_card_eq (Nat.div_le_self _ _)
    choose s hs hsc using hhalf
    let δ : Λ → Bool := fun n => decide (n ∈ s (γ n))
    have hA : ∀ c, ({n | (γ n, δ n) = (c, true)} : Finset Λ) = s c := fun c => by
      ext n; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, δ, decide_eq_true_eq]
      constructor
      · rintro ⟨rfl, h⟩; exact h
      · intro h; have := hs c h; simp only [mem_filter, mem_univ, true_and] at this; exact ⟨this, this ▸ h⟩
    have hB : ∀ c, ({n | (γ n, δ n) = (c, false)} : Finset Λ) = ({n | γ n = c} : Finset Λ) \ s c := fun c => by
      ext n; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, δ, decide_eq_false_iff_not, mem_sdiff]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    let N : Γ → ℕ := fun c => #{n | γ n = c}
    have hAc : ∀ c, #({n | (γ n, δ n) = (c, true)} : Finset Λ) = N c / 2 := fun c => by rw [hA, hsc]
    have hBc : ∀ c, #({n | (γ n, δ n) = (c, false)} : Finset Λ) = N c - N c / 2 := fun c => by
      rw [hB, card_sdiff_of_subset (hs c), hsc]
    let mA : P → ι → ℝ := fun p i => avg (s (g p)) fun n => V p n i
    let mB : P → ι → ℝ := fun p i => avg (({n | γ n = g p} : Finset Λ) \ s (g p)) fun n => V p n i
    let x : P → ℝ := fun p => ((N (g p) / 2 : ℕ) : ℝ) / N (g p)
    have hNpos : ∀ p, 0 < N (g p) := fun p => by
      simp only [N]; rw [← hc]; exact card_pos.2 ⟨p, by simp⟩
    have hx0 : ∀ p, 0 ≤ x p := fun p => by positivity
    have hx1 : ∀ p, x p ≤ 1 := fun p => by
      have : (0 : ℝ) < N (g p) := by exact_mod_cast hNpos p
      rw [div_le_one this]; exact_mod_cast Nat.div_le_self _ _
    have hsum : ∀ c, ∑ p with g p = c, x p = ((N c / 2 : ℕ) : ℝ) := fun c => by
      have h2 : ∑ p with g p = c, x p = ∑ p with g p = c, ((N c / 2 : ℕ) : ℝ) / N c :=
        sum_congr rfl fun p hp => by simp only [mem_filter, mem_univ, true_and] at hp; simp only [x, hp]
      rw [h2, sum_const, hc, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (N c) with h | h
      · have h' : #{n | γ n = c} = 0 := h
        rw [h', h]; simp
      · have : (N c : ℝ) ≠ 0 := by exact_mod_cast h.ne'
        change (N c : ℝ) * _ = _; field_simp
    obtain ⟨y, hy, -, hyg, hyC⟩ := rounding g (fun i p => mA p i - mB p i) (2 * t) (by linarith) (fun p u => by
        calc ∑ i ∈ u, |mA p i - mB p i| ≤ ∑ i ∈ u, (|mA p i| + |mB p i|) := sum_le_sum fun i _ => abs_sub _ _
          _ ≤ t + t := by
            rw [sum_add_distrib]
            exact add_le_add (avg_abs_le _ _ _ ht fun n _ => hV p n u) (avg_abs_le _ _ _ ht fun n _ => hV p n u)
          _ = 2 * t := by ring) x hx0 hx1 (fun c => ⟨((N c / 2 : ℕ) : ℤ), by rw [hsum]; norm_cast⟩)
    let g' : P → Γ × Bool := fun p => (g p, decide (y p = 1))
    have hcardA : ∀ c, #({p | g' p = (c, true)} : Finset P) = N c / 2 := fun c => by
      have h2 : ∑ p with g p = c, y p = (#({p | g' p = (c, true)} : Finset P) : ℝ) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_filter]
        refine sum_congr rfl fun p _ => ?_
        rcases hy p with h | h <;> by_cases hgc : g p = c <;> simp [g', h, hgc]
      rw [hyg, hsum] at h2; exact_mod_cast h2.symm
    have hcardB : ∀ c, #({p | g' p = (c, false)} : Finset P) = N c - N c / 2 := fun c => by
      have h2 : #({p | g' p = (c, true)} : Finset P) + #({p | g' p = (c, false)} : Finset P) = N c := by
        change _ = #{n | γ n = c}
        rw [← hc, ← card_union_of_disjoint]
        · congr 1; ext p; simp only [g', mem_union, mem_filter, mem_univ, true_and, Prod.mk.injEq]
          cases decide (y p = 1) <;> simp
        · exact disjoint_filter.2 fun p _ h h' => by rw [h] at h'; simp at h'
      rw [hcardA] at h2; omega
    obtain ⟨e, he, herr⟩ := ih (Γ × Bool) g' (fun n => (γ n, δ n)) (by
        rintro ⟨c, b⟩; cases b
        · rw [hcardB, hBc]
        · rw [hcardA, hAc]) (by
        have h3 : ∀ c, N c ≤ 2 ^ τ * 2 := fun c => by rw [← pow_succ]; exact h1 c
        rintro ⟨c, b⟩; cases b
        · rw [hBc]; have := h3 c; omega
        · rw [hAc]; have := h3 c; omega)
    refine ⟨e, fun p => congrArg Prod.fst (he p), fun i => ?_⟩
    have e1 : ∀ p, avg {n | (γ n, δ n) = g' p} (fun n => V p n i) = mB p i + (mA p i - mB p i) * y p := fun p => by
      rcases hy p with h | h
      · have : g' p = (g p, false) := by simp [g', h]
        rw [this, hB, h]; ring
      · have : g' p = (g p, true) := by simp [g', h]
        rw [this, hA, h]; ring
    have e2 : ∀ p, avg {n | γ n = g p} (fun n => V p n i) = mB p i + (mA p i - mB p i) * x p := fun p => by
      have hN : (N (g p) : ℝ) ≠ 0 := by exact_mod_cast (hNpos p).ne'
      have c1 := card_mul_avg (s (g p)) fun n => V p n i
      have c2 := card_mul_avg (({n | γ n = g p} : Finset Λ) \ s (g p)) fun n => V p n i
      have c3 := card_mul_avg ({n | γ n = g p} : Finset Λ) fun n => V p n i
      rw [← sum_sdiff (hs (g p)), ← c1, ← c2, card_sdiff_of_subset (hs _), hsc, Nat.cast_sub (Nat.div_le_self _ _)] at c3
      change (N (g p) : ℝ) * _ = ((N (g p) : ℝ) - ((N (g p) / 2 : ℕ) : ℝ)) * mB p i + ((N (g p) / 2 : ℕ) : ℝ) * mA p i at c3
      simp only [x]; field_simp; linear_combination c3
    have h4 := herr i
    simp only [e1] at h4
    simp only [e2]
    rw [sum_add_distrib] at h4 ⊢
    have h5 := hyC i
    have : ∑ p, V p (e p) i - (∑ p, mB p i + ∑ p, (mA p i - mB p i) * x p) =
        (∑ p, V p (e p) i - (∑ p, mB p i + ∑ p, (mA p i - mB p i) * y p)) +
        (∑ p, (mA p i - mB p i) * y p - ∑ p, (mA p i - mB p i) * x p) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- Each `a` picks one of its options; every coordinate stays close to its average. -/
theorem choice {A O ι : Type*} [Fintype A] [Fintype O] (x : A → O → ℝ) (h0 : ∀ a o, 0 ≤ x a o) (h1 : ∀ a, ∑ o, x a o = 1)
    (C : ι → A → O → ℝ) (D : ℝ) (hD : 0 ≤ D) (hC : ∀ a o, ∀ s : Finset ι, ∑ i ∈ s, |C i a o| ≤ D) :
    ∃ f : A → O, (∀ a, 0 < x a (f a)) ∧ ∀ i, |∑ a, C i a (f a) - ∑ a, ∑ o, C i a o * x a o| ≤ 2 * D := by
  classical
  have hfib : ∀ (a : A) (F : A × O → ℝ), ∑ p : A × O with p.1 = a, F p = ∑ o, F (a, o) := fun a F => by
    rw [sum_filter, Fintype.sum_prod_type, sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  obtain ⟨y, hy, hyo, hyg, hyC⟩ := rounding (Prod.fst : A × O → A) (fun i p => C i p.1 p.2) D hD (fun p s => hC p.1 p.2 s)
    (fun p => x p.1 p.2) (fun p => h0 _ _)
    (fun p => by rw [← h1 p.1]; exact single_le_sum (f := fun o => x p.1 o) (fun o _ => h0 _ _) (mem_univ p.2))
    (fun a => ⟨1, by rw [hfib]; simpa using h1 a⟩)
  have hy1 : ∀ a, ∑ o, y (a, o) = 1 := fun a => by rw [← hfib a y, hyg, hfib]; exact h1 a
  have hex : ∀ a, ∃ o, y (a, o) = 1 := fun a => by
    by_contra h; push Not at h
    have : ∑ o, y (a, o) = 0 := sum_eq_zero fun o _ => (hy (a, o)).resolve_right (h o)
    rw [hy1] at this; exact one_ne_zero this
  choose f hf using hex
  have hyf : ∀ a o, y (a, o) = if o = f a then 1 else 0 := fun a o => by
    split_ifs with h
    · rw [h, hf]
    · refine (hy (a, o)).resolve_right fun h' => ?_
      have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ {o, f a}) (f := fun o => y (a, o)) fun o _ _ => by
        rcases hy (a, o) with h | h <;> simp [h]
      rw [hy1, sum_pair h, h', hf] at h2; norm_num at h2
  refine ⟨f, fun a => lt_of_le_of_ne (h0 _ _) fun h => ?_, fun i => ?_⟩
  · have := hyo (a, f a) (Or.inl h.symm)
    rw [hf] at this; simp only at this; rw [← h] at this; exact one_ne_zero this
  · have h := hyC i
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simpa [hyf] using h

/-- **Assignment lemma.** Each place `p` picks a group of labels (or `none`: it waits) with probabilities `q p`; then the
places get different labels of their groups, and every label that is left over gets one of sixteen default choices. -/
theorem assignment {P Λ ι : Type*} {Γ : Type} [Fintype P] [Fintype Λ] [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ]
    (γ : Λ → Γ) (t : ℝ) (ht : 0 < t)
    (V : P → Λ → ι → ℝ) (Vd : P → ι → ℝ) (U : Λ → Fin 16 → ι → ℝ)
    (hV : ∀ p n, ∀ u : Finset ι, ∑ i ∈ u, |V p n i| ≤ t) (hVd : ∀ p, ∀ u : Finset ι, ∑ i ∈ u, |Vd p i| ≤ t)
    (hU : ∀ n d, ∀ u : Finset ι, ∑ i ∈ u, |U n d i| ≤ t)
    (q : P → Option Γ → ℝ) (q0 : ∀ p o, 0 ≤ q p o) (q1 : ∀ p, ∑ o, q p o = 1) (τ : ℕ)
    (cap : ∀ c, ∑ p, q p (some c) + 4 ≤ #{n | γ n = c}) (hτ : ∀ c, #{n | γ n = c} ≤ 2 ^ τ) :
    ∃ (σ : P → Option Λ) (h : Λ → Fin 16),
      (∀ p p' n, σ p = some n → σ p' = some n → p = p') ∧ (∀ p, 0 < q p ((σ p).map γ)) ∧
      ∀ i, |(∑ p, (σ p).elim (Vd p i) (fun n => V p n i) + ∑ n with ∀ p, σ p ≠ some n, U n (h n) i) -
        (∑ p, (q p none * Vd p i + ∑ c, q p (some c) * avg {n | γ n = c} fun n => V p n i) +
          ∑ c, ((#{n | γ n = c} : ℝ) - ∑ p, q p (some c)) * avg {n | γ n = c} fun n => avg univ fun d => U n d i)| ≤
        (10 + 4 * τ) * t := by
  classical
  let Ub : Λ → ι → ℝ := fun n i => avg univ fun d => U n d i
  have hUb : ∀ n, ∀ u : Finset ι, ∑ i ∈ u, |Ub n i| ≤ t := fun n u => avg_abs_le _ _ _ ht.le fun d _ => hU n d u
  -- first the groups
  let C : ι ⊕ Γ → P → Option Γ → ℝ := fun i p o => match i, o with
    | .inl i, none => Vd p i
    | .inl i, some c => (avg {n | γ n = c} fun n => V p n i) - avg {n | γ n = c} fun n => Ub n i
    | .inr _, none => 0
    | .inr c', some c => if c' = c then 2 * t else 0
  have hC : ∀ p o, ∀ s : Finset (ι ⊕ Γ), ∑ i ∈ s, |C i p o| ≤ 4 * t := fun p o s => by
    rw [← s.toLeft_disjSum_toRight, sum_disjSum]
    cases o with
    | none => simp only [C, abs_zero, sum_const_zero, add_zero]; linarith [hVd p s.toLeft]
    | some c =>
      have a1 : ∑ i ∈ s.toLeft, |C (.inl i) p (some c)| ≤ t + t := by
        refine (sum_le_sum fun i _ => abs_sub _ _).trans ?_
        rw [sum_add_distrib]
        exact add_le_add (avg_abs_le _ _ _ ht.le fun n _ => hV p n _) (avg_abs_le _ _ _ ht.le fun n _ => hUb n _)
      have a2 : ∑ i ∈ s.toRight, |C (.inr i) p (some c)| ≤ 2 * t := by
        simp only [C, apply_ite abs, abs_zero, sum_ite_eq', abs_of_pos (show (0 : ℝ) < 2 * t by linarith)]
        split_ifs
        · exact le_rfl
        · linarith
      linarith
  obtain ⟨g, hg0, hgC⟩ := choice q q0 q1 C (4 * t) (by linarith) hC
  let cnt : Γ → ℕ := fun c => #{p | g p = some c}
  have hcnt : ∀ c, cnt c ≤ #{n | γ n = c} := fun c => by
    have h := hgC (.inr c)
    have e1 : ∑ p, C (.inr c) p (g p) = 2 * t * cnt c := by
      simp only [cnt, card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      cases hgp : g p with
      | none => simp [C]
      | some c' =>
        rcases eq_or_ne c c' with hcc | hcc
        · simp [C, hcc]
        · simp [C, hcc, Ne.symm hcc]
    have e2 : ∑ p, ∑ o, C (.inr c) p o * q p o = 2 * t * ∑ p, q p (some c) := by
      rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_option]; simp [C]
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < 2 * t)] at h
    have h2 : |(cnt c : ℝ) - ∑ p, q p (some c)| ≤ 4 := by
      by_contra hcon; push Not at hcon; nlinarith
    have h3 := (abs_le.1 h2).2
    exact_mod_cast (show (cnt c : ℝ) ≤ #{n | γ n = c} by linarith [cap c])
  -- then the labels
  let P1 := {p : P // (g p).isSome}
  let Dm := Σ c : Γ, Fin (#{n | γ n = c} - cnt c)
  let g2 : P1 ⊕ Dm → Γ := Sum.elim (fun p => (g p.1).get p.2) (fun d => d.1)
  let V2 : P1 ⊕ Dm → Λ → ι → ℝ := Sum.elim (fun p => V p.1) (fun _ => Ub)
  have hfib : ∀ c, #{x | g2 x = c} = #{n | γ n = c} := fun c => by
    have b1 : #{p : P1 | (g p.1).get p.2 = c} = cnt c := by
      refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p _ p' _ h => Subtype.ext h) (fun p hp => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hp ⊢; rw [← hp, Option.some_get]
      · simp only [mem_filter, mem_univ, true_and] at hp
        exact ⟨⟨p, by simp [hp]⟩, by simp [hp], rfl⟩
    have b2 : #{d : Dm | d.1 = c} = #{n | γ n = c} - cnt c := by
      rw [← Fintype.card_fin (#{n | γ n = c} - cnt c), ← card_univ]
      symm
      refine card_bij (fun k _ => (⟨c, k⟩ : Dm)) (fun k _ => by simp) (fun k _ k' _ h => by simpa [Dm] using h) ?_
      rintro ⟨c', k⟩ hk
      simp only [mem_filter, mem_univ, true_and] at hk; subst hk
      exact ⟨k, mem_univ _, rfl⟩
    have b3 : ({x | g2 x = c} : Finset (P1 ⊕ Dm)) = disjSum {p : P1 | (g p.1).get p.2 = c} {d : Dm | d.1 = c} := by
      ext x; cases x <;> simp [g2]
    rw [b3, card_disjSum, b1, b2, Nat.add_sub_of_le (hcnt c)]
  obtain ⟨e, he, herr⟩ := bijection V2 t ht.le (by
    rintro (p | d) n u
    · exact hV p.1 n u
    · exact hUb n u) τ Γ g2 γ hfib hτ
  let σ : P → Option Λ := fun p => if h : (g p).isSome then some (e (.inl ⟨p, h⟩)) else none
  have hσ1 : ∀ p (h : (g p).isSome), σ p = some (e (.inl ⟨p, h⟩)) := fun p h => by simp [σ, h]
  have hσ0 : ∀ p, g p = none → σ p = none := fun p h => by simp [σ, h]
  let Df : Finset Λ := {n | ∀ p, σ p ≠ some n}
  have hDf : ∀ n, n ∈ Df ↔ ∃ d : Dm, e (.inr d) = n := fun n => by
    simp only [Df, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      rcases hx : e.symm n with p | d
      · exact absurd (by rw [hσ1 p.1 p.2, ← e.apply_symm_apply n, hx]) (h p.1)
      · exact ⟨d, by rw [← hx, e.apply_symm_apply]⟩
    · rintro ⟨d, rfl⟩ p h
      by_cases hp : (g p).isSome
      · rw [hσ1 p hp] at h; have := e.injective (Option.some.inj h); simp at this
      · simp [σ, hp] at h
  -- then the default choices
  obtain ⟨h, -, hhC⟩ := choice (fun (_ : Λ) (_ : Fin 16) => (1 / 16 : ℝ)) (fun _ _ => by norm_num) (fun _ => by simp)
    (fun i n d => if n ∈ Df then U n d i else 0) t ht.le (fun n d s => by
      by_cases hn : n ∈ Df
      · simpa [hn] using hU n d s
      · simp [hn, ht.le])
  refine ⟨σ, h, fun p p' n h1 h2 => ?_, fun p => ?_, fun i => ?_⟩
  · by_cases hp : (g p).isSome <;> by_cases hp' : (g p').isSome <;> simp only [σ, hp, hp', dite_true] at h1 h2
    · have := e.injective (Option.some.inj (h1.trans h2.symm))
      exact congrArg Subtype.val (Sum.inl.inj this)
    all_goals simp at h1 h2
  · cases hp : g p with
    | none => rw [hσ0 p hp]; simpa [hp] using hg0 p
    | some c =>
      have h1 : (g p).isSome := by simp [hp]
      have h2 := he (.inl ⟨p, h1⟩)
      rw [hσ1 p h1, Option.map_some, h2]; simp only [g2, Sum.elim_inl, Option.some_get]; exact hg0 p
  · have E1 := hgC (.inl i)
    have E2 := herr i
    have E3 := hhC i
    let F : Γ → ℝ := fun c => avg {n | γ n = c} fun n => Ub n i
    let A : P → ℝ := fun p => (g p).elim (Vd p i) fun c => avg {n | γ n = c} fun n => V p n i
    let Av : P1 → ℝ := fun p => avg {n | γ n = (g p.1).get p.2} fun n => V p.1 n i
    have D1 : ∑ p, (σ p).elim (Vd p i) (fun n => V p n i) - ∑ p, A p =
        ∑ p : P1, (V p.1 (e (.inl p)) i - Av p) := by
      rw [← sum_sub_distrib, ← Fintype.sum_subtype_add_sum_subtype fun p => ((g p).isSome : Prop)]
      have z : ∑ p : {p // ¬ ((g p).isSome : Prop)}, ((σ p.1).elim (Vd p.1 i) (fun n => V p.1 n i) - A p.1) = 0 :=
        sum_eq_zero fun p _ => by
          have h0 : g p.1 = none := by simpa using p.2
          simp [A, hσ0 _ h0, h0]
      rw [z, add_zero]
      refine sum_congr rfl fun p _ => ?_
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 p.2
      rw [hσ1 p.1 p.2]; simp [A, Av, hc]
    have D2 : ∑ d : Dm, F d.1 = ∑ c, ((#{n | γ n = c} : ℝ) - cnt c) * F c := by
      rw [Fintype.sum_sigma]; refine sum_congr rfl fun c _ => ?_
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [Nat.cast_sub (hcnt c)]
    have D3 : ∑ p, A p = ∑ p, C (.inl i) p (g p) + ∑ c, (cnt c : ℝ) * F c := by
      have : ∑ c, (cnt c : ℝ) * F c = ∑ p, (g p).elim 0 F := by
        simp only [cnt, card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_mul]
        rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
        cases hgp : g p <;> simp
      rw [this, ← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_
      cases hgp : g p <;> simp [A, C, F, hgp]
    have D4 : ∑ d : Dm, Ub (e (.inr d)) i = ∑ n ∈ Df, Ub n i := by
      refine sum_bij (fun d _ => e (.inr d)) (fun d _ => (hDf _).2 ⟨d, rfl⟩) (fun d _ d' _ h => ?_) (fun n hn => ?_) fun _ _ => rfl
      · exact Sum.inr.inj (e.injective h)
      · obtain ⟨d, hd⟩ := (hDf n).1 hn; exact ⟨d, mem_univ _, hd⟩
    have D5 : ∑ p, ∑ o, C (.inl i) p o * q p o =
        ∑ p, (q p none * Vd p i + ∑ c, q p (some c) * avg {n | γ n = c} fun n => V p n i) - ∑ c, (∑ p, q p (some c)) * F c := by
      simp only [sum_mul]; rw [sum_comm (s := univ (α := Γ)), ← sum_sub_distrib]; refine sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_option, add_sub_assoc, ← sum_sub_distrib]
      simp only [C, F]; congr 1
      · ring
      · exact sum_congr rfl fun c _ => by ring
    have D6 : ∑ n, ∑ d, (if n ∈ Df then U n d i else 0) * (1 / 16 : ℝ) = ∑ n ∈ Df, Ub n i := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ Df)]
      rw [sum_eq_zero (s := filter (fun n => n ∉ Df) univ) fun n hn => by simp [(mem_filter.1 hn).2], add_zero, filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun n hn => ?_
      simp only [hn, ite_true, Ub, avg, ← sum_mul]; simp; ring
    have D7 : ∑ n, (if n ∈ Df then U n (h n) i else 0) = ∑ n ∈ Df, U n (h n) i := by simp
    rw [D6, D7] at E3
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at E2
    simp only [V2, g2, Sum.elim_inl, Sum.elim_inr] at E2
    change |_ - (∑ p, Av p + ∑ d : Dm, F d.1)| ≤ _ at E2
    rw [D4, D2] at E2
    rw [D5] at E1
    rw [sum_sub_distrib] at D1
    simp only [sub_mul, sum_sub_distrib] at E2 ⊢
    refine (congrArg abs ?_).trans_le (((abs_add_three _ _ _).trans (add_le_add (add_le_add E1 E2) E3)).trans_eq (by ring))
    linear_combination D1 + D3

end MeirMoser
