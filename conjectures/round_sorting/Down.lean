import conjectures.round_sorting.Refine

/-!
All rounds for the adversary, with the numbers left free.
-/

namespace Rounds

open Finset

variable {n : ℕ}

/-- Where the adversary stands after `i` rounds: `V`, `a` as in `Shape`, and good blocks with many things. -/
def State {k : ℕ} (Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)) (sd : Fin n → Bool) (i V a : ℕ) : Prop :=
  ∃ (L : Type) (_ : LinearOrder L) (b : Fin n → L) (lv : Fin n → ℕ) (I : Finset L), Shape b sd lv I V a ∧
    n / 4 ≤ 32 ^ i * (#I * V * a) ∧
    ∀ j : Fin (k + 1), (j : ℕ) < i → ∀ σ τ, Fam b sd lv σ → Fam b sd lv τ → SameAnswers (Q j σ) σ τ

lemma state_zero {k : ℕ} (Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)) (hn : 4 ≤ n) :
    ∃ sd, State Q sd 0 1 (n / 4) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = n / 4 := ⟨_, rfl⟩
  rw [← hm]
  have hm0 : 0 < m := by omega
  have h0 : ∀ c < 4, #{x : Fin n | (x : ℕ) / m = c} = m := by
    intro c hc
    refine Eq.trans ?_ (level_count (a := m) hc)
    rw [← card_map Fin.valEmbedding]
    congr 1; ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, hx⟩
      rw [Nat.div_eq_iff hm0] at hx
      have : c * m ≤ 3 * m := Nat.mul_le_mul_right _ (by omega)
      omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨i, by omega⟩, h2, rfl⟩
  refine ⟨fun x => decide (2 ≤ (x : ℕ) / m), ℕ, inferInstance, fun _ => 0,
    fun x => if (x : ℕ) / m < 2 then (x : ℕ) / m else (x : ℕ) / m - 2, {0}, ?_, by simp [hm], by simp⟩
  intro β hβ s l hl
  rw [mem_singleton] at hβ
  subst hβ
  rcases s with _ | _
  · refine Eq.trans ?_ (h0 l (by omega))
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_le]
    constructor
    · rintro ⟨h1, h2⟩; rwa [ite_eq_left h1] at h2
    · intro h; have : (x : ℕ) / m < 2 := by omega
      exact ⟨this, by rw [ite_eq_left this]; exact h⟩
  · refine Eq.trans ?_ (h0 (l + 2) (by omega))
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [ite_eq_right (by omega)] at h2; omega
    · intro h; exact ⟨by omega, by rw [ite_eq_right (by omega)]; omega⟩

/-- One round. -/
lemma state_succ {k : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ) {e : ℕ}
    (he : ∀ i σ, (Q i σ).edgeSet.ncard ≤ e) {sd : Fin n → Bool} {i V a : ℕ} (hi : i < k + 1) (h : State Q sd i V a)
    {Δ δ g V' a' K J : ℕ} (hV : 0 < V) (ha : 0 < a) (hδ0 : 0 < δ) (hΔ0 : 0 < Δ) (hδ : δ < g) (hVδ : Δ ≤ V * δ)
    (hΔ : 32 ^ i * (32 * e) ≤ Δ * (n / 4))
    (hK : g ^ (2 * V' * a') ≤ K * (g - δ) ^ (2 * V' * a'))
    (hA : 4 * (J * (2 * V' * a') + (g + 2 * V' * a' + a' * Δ)) ≤ 3 * a)
    (hB : 4 * (J * (2 * V' * a') + K * (1 + 2 * V' * a' + a' * Δ)) ≤ 3 * a) (hJ : a ≤ 16 * (J * (V' * a'))) :
    State Q sd (i + 1) V' a' := by
  classical
  obtain ⟨L, _, b, lv, I, hS, hmass, hsame⟩ := h
  obtain ⟨σ0, h0⟩ := fam_nonempty b sd lv
  set H := Q ⟨i, hi⟩ σ0 with hH
  have hHσ : ∀ σ, Fam b sd lv σ → Q ⟨i, hi⟩ σ = H := fun σ hσ =>
    (h1 _ _ _ fun j hj => hsame j (Fin.lt_def.mp hj) σ0 σ h0 hσ).symm
  have he2 : 32 * H.edgeSet.ncard ≤ Δ * (#I * V * a) := by
    have a1 : 32 ^ i * (32 * H.edgeSet.ncard) ≤ 32 ^ i * (Δ * (#I * V * a)) := by
      calc _ ≤ 32 ^ i * (32 * e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (he _ _))
        _ ≤ Δ * (n / 4) := hΔ
        _ ≤ Δ * (32 ^ i * (#I * V * a)) := Nat.mul_le_mul_left _ hmass
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left a1 (by positivity)
  have he1 : 16 * H.edgeSet.ncard ≤ V * δ * (#I * V * a) := by
    have := Nat.mul_le_mul_right (#I * V * a) hVδ
    omega
  obtain ⟨b', lv', I', hS', hI', hm1, hm2, hed⟩ := refine_step hS H hV ha hδ0 hΔ0 hδ he1 he2 hK hA hB
  refine ⟨_, inferInstance, b', lv', I', hS', ?_, ?_⟩
  · have a1 : #I * V * a ≤ 32 * (#I' * V' * a') := by
      calc #I * V * a ≤ #I * V * (16 * (J * (V' * a'))) := Nat.mul_le_mul_left _ hJ
        _ = 16 * (#I * V * J) * (V' * a') := by ring
        _ ≤ 16 * (2 * #I') * (V' * a') := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hI')
        _ = _ := by ring
    calc n / 4 ≤ 32 ^ i * (#I * V * a) := hmass
      _ ≤ 32 ^ i * (32 * (#I' * V' * a')) := Nat.mul_le_mul_left _ a1
      _ = _ := by ring
  · have hsub : ∀ σ, Fam b' sd lv' σ → Fam b sd lv σ := fun σ hσ =>
      ⟨fun x y h => hσ.blk x y (hm1 x y h), fun x y h h' h'' => hσ.blk x y (hm2 x y h h' h'')⟩
    intro j hj σ τ hσ hτ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hsame j h σ τ (hsub σ hσ) (hsub τ hτ)
    · have ej : j = ⟨i, hi⟩ := Fin.ext h
      rw [ej, hHσ σ (hsub σ hσ)]
      intro x y hxy
      rcases lt_trichotomy (b' x) (b' y) with h | h | h
      · exact iff_of_true (hσ.blk x y h) (hτ.blk x y h)
      · obtain ⟨e1, e2⟩ := hed x y hxy h
        rcases lt_or_gt_of_ne e2 with e3 | e3
        · exact iff_of_true (hσ.lev x y h e1 e3) (hτ.lev x y h e1 e3)
        · exact iff_of_false (hσ.lev y x h.symm e1.symm e3).asymm (hτ.lev y x h.symm e1.symm e3).asymm
      · exact iff_of_false (hσ.blk y x h).asymm (hτ.blk y x h).asymm

/-- The last round. -/
lemma state_last {k : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ)
    (h2 : ∀ σ τ, (∀ i, SameAnswers (Q i σ) σ τ) → σ = τ) {e : ℕ}
    (he : ∀ i σ, (Q i σ).edgeSet.ncard ≤ e) {sd : Fin n → Bool} {V a : ℕ} (h : State Q sd k V a) :
    n / 4 * (4 * (V * a)) ≤ 32 ^ k * e := by
  classical
  obtain ⟨L, _, b, lv, I, hS, hmass, hsame⟩ := h
  obtain ⟨σ, hσ⟩ := must_ask h1 h2 (b := b) (sd := sd) (lv := lv) fun j hj => hsame j (by simpa using Fin.lt_def.mp hj)
  set H := Q (Fin.last k) σ
  set C : L → Bool → Finset (Fin n) := fun β s => {x | b x = β ∧ sd x = s ∧ lv x < 2 * V} with hC
  have hCc : ∀ β ∈ I, ∀ s, #(C β s) = 2 * V * a := by
    intro β hβ s
    have a1 : C β s = (range (2 * V)).biUnion fun l => {x | b x = β ∧ sd x = s ∧ lv x = l} := by
      ext x; simp only [hC, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨_, h3, h1, h2, rfl⟩
      · rintro ⟨l, h3, h1, h2, rfl⟩; exact ⟨h1, h2, h3⟩
    rw [a1, card_biUnion]
    · rw [sum_congr rfl fun l hl => hS β hβ s l (mem_range.mp hl)]; simp
    · intro l _ l' _ hll
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_univ, true_and] at hx hx'
      exact hll (hx.2.2.symm.trans hx'.2.2)
  set P : Finset (Fin n × Fin n) := I.biUnion fun β => C β false ×ˢ C β true with hP
  have hPc : #P = #I * (2 * V * a) ^ 2 := by
    rw [hP, card_biUnion]
    · rw [sum_congr rfl fun β hβ => show #(C β false ×ˢ C β true) = (2 * V * a) ^ 2 by
        rw [card_product, hCc β hβ, hCc β hβ, sq]]
      simp
    · intro β _ β' _ hββ
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      simp only [hC, mem_product, mem_filter, mem_univ, true_and] at hx hx'
      exact hββ (hx.1.1.symm.trans hx'.1.1)
  have h3 : #P ≤ H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
    · intro p hp
      simp only [hP, hC, coe_biUnion, Set.mem_iUnion, mem_coe, mem_product, mem_filter, mem_univ, true_and] at hp
      obtain ⟨β, _, ⟨h1, h2, _⟩, ⟨h3, h4, _⟩⟩ := hp
      exact (SimpleGraph.mem_edgeSet _).mpr (hσ _ _ (h1.trans h3.symm) h2 h4)
    · intro p hp q hq h
      simp only [hP, hC, coe_biUnion, Set.mem_iUnion, mem_coe, mem_product, mem_filter, mem_univ, true_and] at hp hq
      obtain ⟨β, _, ⟨h1, h2, _⟩, ⟨h3, h4, _⟩⟩ := hp
      obtain ⟨β', _, ⟨h1', h2', _⟩, ⟨h3', h4', _⟩⟩ := hq
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Prod.ext h h'
      · rw [h, h4'] at h2; exact absurd h2 (by simp)
  have h4 : #I * (2 * V * a) ^ 2 ≤ e := hPc ▸ h3.trans (he _ _)
  calc n / 4 * (4 * (V * a)) ≤ 32 ^ k * (#I * V * a) * (4 * (V * a)) := Nat.mul_le_mul_right _ hmass
    _ = 32 ^ k * (#I * (2 * V * a) ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h4

end Rounds
