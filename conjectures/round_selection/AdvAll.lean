import conjectures.round_selection.AdvStep

/-!
All rounds of the adversary for the middle place.
-/

namespace Rounds

open Finset

variable {n : ℕ}

lemma card_levels {B : Finset (Fin n)} {lv : Fin n → ℕ} {V a : ℕ}
    (hlev : ∀ l < V, #{x ∈ B | lv x = l} = a) (hlv : ∀ x ∈ B, lv x < V) : #B = V * a := by
  rw [card_eq_sum_card_fiberwise (f := lv) (t := range V) fun x hx => mem_coe.mpr (mem_range.mpr (hlv x hx)),
    sum_congr rfl fun l hl => hlev l (mem_range.mp hl)]
  simp

/-- One round. -/
theorem state_succ {k : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ) {e : ℕ}
    (he : ∀ i σ, (Q i σ).edgeSet.ncard ≤ e) {t i V a g : ℕ} (hi : i < k + 1) (h : State Q t i V a g)
    {Δ c V' a' K : ℕ} (hV : 0 < V) (ha : 0 < a) (hΔ0 : 0 < Δ) (hΔ : 4 * e ≤ Δ * (V * a)) (hc : 2 * Δ < c)
    (hw0 : 0 < V' * a')
    (hC : c + 4 * (V' * a') * (1 + g) ≤ V * a) (hK1 : (c + 2 * Δ) ^ (4 * (V' * a')) ≤ K * c ^ (4 * (V' * a')))
    (hK2 : c ^ (4 * (V' * a')) ≤ K * (c - 2 * Δ) ^ (4 * (V' * a'))) (hB : 2 * K * (1 + V' * a' + a' * Δ) ≤ a) :
    State Q t (i + 1) V' a' (8 * K) := by
  classical
  obtain ⟨b, A, B, lv, R, m, σ0, h0, hmid, hdis, hone, htr, hRA, hAc, hlev, hlv, hfew, hpl, hsame⟩ := h
  set H := Q ⟨i, hi⟩ σ0 with hH
  have hHσ : ∀ σ, Fam b B lv R σ → Q ⟨i, hi⟩ σ = H := fun σ hσ =>
    (h1 _ _ _ fun j hj => hsame j (Fin.lt_def.mp hj) σ0 σ h0 hσ).symm
  obtain ⟨l, hl, X, hX, Y, f, r, R', hYB, hXc, hXg, hfree, hno, htr', hRX, hr, hadj, hflev, hflt, hfp, hfew'⟩ :=
    choose_parts H (fun x h => lt_irrefl _ (h0.rel x x h)) (he _ _) hV ha hlev hlv hfew hΔ0 hΔ hc hw0 hC hK1 hK2 hB
  have hBc := card_levels hlev hlv
  have hlow : #{x ∈ B | lv x < l} ≤ V * a := hBc ▸ card_le_card (filter_subset _ _)
  have e1 : 4 * (V' * a') * (1 + g) = 4 * (V' * a') + 4 * (V' * a') * g := by ring
  obtain ⟨b', hb1, hb2, hb3, hb4, hb5, hb6⟩ := arrange (c := t - 2 * (V' * a')) h0 hmid hdis htr hRA hX hYB hfree hXg
    (by rw [hXc]; omega) (by rw [hXc, hAc]; omega)
  have hXY : Disjoint X Y := by
    rw [disjoint_left]; intro x hx hy; exact disjoint_left.mp hdis (hX hx) (hYB x hy).1
  obtain ⟨σ1, hσ1⟩ := order_of_key b' (fun x => if x ∈ X then r x else f x)
  have hsub : ∀ σ, Fam b' Y f R' σ → Fam b B lv R σ := fun σ hσ =>
    ⟨fun x y h => hσ.blk x y (hb3 x y h), fun x hx y hy h => hσ.blk x y (hb4 x hx y hy h), fun x y h => hσ.blk x y (hb5 x y h)⟩
  refine ⟨b', X, Y, f, R', n, σ1, ⟨fun x y h => hσ1 x y (Or.inl h), fun x hx y hy h => ?_, fun x y h => ?_⟩, hb1, hXY, hb2,
    htr', hRX, hXc, hflev, hflt, hfew', ?_, ?_⟩
  · refine hσ1 x y (Or.inr ⟨((hb1 x).mpr (Or.inr hx)).trans ((hb1 y).mpr (Or.inr hy)).symm, ?_⟩)
    rw [ite_eq_right (disjoint_right.mp hXY hx), ite_eq_right (disjoint_right.mp hXY hy)]; exact h
  · obtain ⟨hx, hy⟩ := hRX x y h
    refine hσ1 x y (Or.inr ⟨((hb1 x).mpr (Or.inl hx)).trans ((hb1 y).mpr (Or.inl hy)).symm, ?_⟩)
    rw [ite_eq_left hx, ite_eq_left hy]; exact hr x y h
  · rw [hb6]; omega
  · intro j hj σ τ hσ hτ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hsame j h σ τ (hsub σ hσ) (hsub τ hτ)
    · have ej : j = ⟨i, hi⟩ := Fin.ext h
      rw [ej, hHσ σ (hsub σ hσ)]
      intro x y hxy
      rcases lt_trichotomy (b' x) (b' y) with h | h | h
      · exact iff_of_true (hσ.blk x y h) (hτ.blk x y h)
      · have hx : b' x = n := (hb2 x y h).resolve_left hxy.ne
        have hR : ∀ u v, R' u v → (σ u < σ v ↔ τ u < τ v) ∧ (σ v < σ u ↔ τ v < τ u) := fun u v h =>
          ⟨iff_of_true (hσ.rel u v h) (hτ.rel u v h), iff_of_false (hσ.rel u v h).asymm (hτ.rel u v h).asymm⟩
        rcases (hb1 x).mp hx with hx' | hx' <;> rcases (hb1 y).mp (h ▸ hx) with hy' | hy'
        · rcases hadj x hx' y hy' hxy with h' | h'
          · exact (hR _ _ h').1
          · exact (hR _ _ h').2
        · exact absurd hxy (hno x hx' y hy')
        · exact absurd hxy.symm (hno y hy' x hx')
        · rcases lt_or_gt_of_ne (hfp x hx' y hy' hxy) with h' | h'
          · exact iff_of_true (hσ.lev x hx' y hy' h') (hτ.lev x hx' y hy' h')
          · exact iff_of_false (hσ.lev y hy' x hx' h').asymm (hτ.lev y hy' x hx' h').asymm
      · exact iff_of_false (hσ.blk y x h).asymm (hτ.blk y x h).asymm

/-- The last round. -/
theorem state_last {k : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ) {t : Fin n}
    (h2 : ∀ σ τ, (∀ i, SameAnswers (Q i σ) σ τ) → σ.symm t = τ.symm t) {e : ℕ}
    (he : ∀ i σ, (Q i σ).edgeSet.ncard ≤ e) {V a g : ℕ} (h : State Q t k V a g) (hg : 1 + g ≤ V * a) :
    2 * (V * a) * (V * a) ≤ e := by
  classical
  obtain ⟨b, A, B, lv, R, m, σ0, h0, hmid, hdis, hone, htr, hRA, hAc, hlev, hlv, hfew, hpl, hsame⟩ := h
  have hBc := card_levels hlev hlv
  set H := Q (Fin.last k) σ0 with hH
  have hHσ : ∀ σ, Fam b B lv R σ → Q (Fin.last k) σ = H := fun σ hσ =>
    (h1 _ _ _ fun j hj => hsame j (by simpa using Fin.lt_def.mp hj) σ0 σ h0 hσ).symm
  set A0 : Finset (Fin n) := {x ∈ A | #{y ∈ A | R x y ∨ R y x} ≤ g} with hA0
  have hirr : ∀ x, ¬ R x x := fun x h => lt_irrefl _ (h0.rel x x h)
  have key : ∀ x ∈ A0, ∀ y ∈ B, H.Adj x y := by
    intro x hx y hy
    by_contra hno
    obtain ⟨hxA, hxg⟩ := mem_filter.mp hx
    have hxy : x ≠ y := fun h => disjoint_left.mp hdis hxA (h ▸ hy)
    have hlow : #{z ∈ B | lv z < lv y} ≤ V * a := hBc ▸ card_le_card (filter_subset _ _)
    obtain ⟨b', hb1, hb2, hb3, hb4, hb5, hb6⟩ := arrange (X := {x}) (Y := {y}) (l := lv y) (g := g) (c := t) h0 hmid hdis htr hRA
      (by simpa using hxA) (by simpa using hy) (by simpa using hirr x) (by simpa using hxg)
      (by rw [card_singleton]; omega) (by rw [card_singleton, hAc]; omega)
    simp only [mem_singleton] at hb1
    have hsub : ∀ σ : Equiv.Perm (Fin n), (∀ u v, b' u < b' v → σ u < σ v) → Fam b B lv R σ := fun σ hσ =>
      ⟨fun u v h => hσ u v (hb3 u v h), fun u hu v hv h => hσ u v (hb4 u hu v hv h), fun u v h => hσ u v (hb5 u v h)⟩
    have hplace : ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n), (∀ u v, b' u < b' v → σ u < σ v) → σ u < σ v →
        (∀ z, b' z = n ↔ z = u ∨ z = v) → σ.symm t = u := by
      intro σ u v hσ huv hU
      rw [Equiv.symm_apply_eq]
      refine Fin.ext ?_
      rw [← card_below_self σ u, ← hb6]
      congr 1; ext z
      simp only [mem_filter, mem_univ, true_and]
      have hu := (hU u).mpr (Or.inl rfl)
      constructor
      · intro h; exact hσ z u (by omega)
      · intro h
        by_contra h'
        rcases (not_lt.mp h').eq_or_lt with h3 | h3
        · rcases (hU z).mp h3.symm with rfl | rfl
          · exact lt_irrefl _ h
          · exact lt_asymm h huv
        · exact lt_asymm h (hσ u z (by omega))
    obtain ⟨σ, hσ⟩ := order_of_key b' (fun z => if z = x then 0 else 1)
    obtain ⟨τ, hτ⟩ := order_of_key b' (fun z => if z = x then 1 else 0)
    have ex := (hb1 x).mpr (Or.inl rfl)
    have ey := (hb1 y).mpr (Or.inr rfl)
    have s1 : σ x < σ y := hσ x y (Or.inr ⟨ex.trans ey.symm, by simp [hxy.symm]⟩)
    have s2 : τ y < τ x := hτ y x (Or.inr ⟨ey.trans ex.symm, by simp [hxy.symm]⟩)
    have p1 := hplace σ x y (fun u v h => hσ u v (Or.inl h)) s1 hb1
    have p2 := hplace τ y x (fun u v h => hτ u v (Or.inl h)) s2 fun z => (hb1 z).trans or_comm
    have f1 := hsub σ fun u v h => hσ u v (Or.inl h)
    have f2 := hsub τ fun u v h => hτ u v (Or.inl h)
    refine hxy (p1.symm.trans ((h2 σ τ fun j => ?_).trans p2))
    rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with h | h
    · exact hsame j h σ τ f1 f2
    · have ej : j = Fin.last k := Fin.ext h
      rw [ej, hHσ σ f1]
      intro u v huv
      rcases lt_trichotomy (b' u) (b' v) with h | h | h
      · exact iff_of_true (hσ u v (Or.inl h)) (hτ u v (Or.inl h))
      · have hu : b' u = n := (hb2 u v h).resolve_left huv.ne
        rcases (hb1 u).mp hu with rfl | rfl <;> rcases (hb1 v).mp (h ▸ hu) with rfl | rfl
        · exact absurd huv (H.irrefl)
        · exact absurd huv hno
        · exact absurd huv.symm hno
        · exact absurd huv (H.irrefl)
      · exact iff_of_false (hσ v u (Or.inl h)).asymm (hτ v u (Or.inl h)).asymm
  have h3 : #(A0 ×ˢ B) ≤ H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
      exact (SimpleGraph.mem_edgeSet _).mpr (key _ h1 _ h2)
    · intro p hp q hq h
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
      obtain ⟨h1', h2'⟩ := mem_product.mp (mem_coe.mp hq)
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Prod.ext h h'
      · rw [h] at h1; exact absurd h2' (disjoint_left.mp hdis (mem_filter.mp h1).1)
  rw [card_product, hBc] at h3
  exact (Nat.mul_le_mul_right _ hfew).trans (h3.trans (he _ _))

/-- The start. -/
theorem state_zero {k : ℕ} (Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)) :
    State Q (n / 2) 0 1 (n / 8) 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, s = n / 8 := ⟨_, rfl⟩
  rw [← hs]
  set d := n / 2 - 2 * s with hd
  have hcount : ∀ u v : ℕ, u ≤ v → v ≤ n → #{x : Fin n | u ≤ (x : ℕ) ∧ (x : ℕ) < v} = v - u := by
    intro u v _ hv
    rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
    congr 1; ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩
  refine ⟨fun x => if (x : ℕ) < d then x else if (x : ℕ) < d + 5 * s then n else n + 1 + x,
    univ.filter fun x : Fin n => d ≤ (x : ℕ) ∧ (x : ℕ) < d + 4 * s,
    univ.filter fun x : Fin n => d + 4 * s ≤ (x : ℕ) ∧ (x : ℕ) < d + 5 * s, fun _ => 0,
    fun _ _ => False, n, 1, ⟨fun x y h => ?_, fun _ _ _ _ h => absurd h (lt_irrefl _), fun _ _ h => h.elim⟩, fun x => ?_, ?_,
    fun x y h => ?_, fun _ _ _ h => h.elim, fun _ _ h => h.elim, ?_, fun l hl => ?_, fun _ _ => one_pos, ?_, ?_, fun j hj => ?_⟩
  · have := x.isLt; have := y.isLt
    rw [Fin.lt_def]
    simp only [Equiv.Perm.coe_one, id]
    split_ifs at h <;> omega
  · have := x.isLt
    simp only [mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  · rw [disjoint_left]; intro x h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
  · have := x.isLt; have := y.isLt
    rw [Fin.ext_iff]
    simp only at h ⊢
    split_ifs at h ⊢ <;> omega
  · rw [hcount _ _ (by omega) (by omega)]; omega
  · have hl0 : l = 0 := by omega
    subst hl0
    rw [filter_true_of_mem fun _ _ => rfl, hcount _ _ (by omega) (by omega)]; omega
  · rw [filter_true_of_mem fun x _ => by simp, hcount _ _ (by omega) (by omega)]; omega
  · have := hcount 0 d (by omega) (by omega)
    have e : #{x : Fin n | (if (x : ℕ) < d then (x : ℕ) else if (x : ℕ) < d + 5 * s then n else n + 1 + x) < n} = d := by
      rw [Nat.sub_zero] at this
      refine Eq.trans ?_ this
      congr 1; ext x
      have := x.isLt
      simp only [mem_filter, mem_univ, true_and]
      split_ifs <;> omega
    rw [e]; omega
  · exact absurd hj (Nat.not_lt_zero _)

end Rounds
