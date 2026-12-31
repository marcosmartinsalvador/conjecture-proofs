import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Many half-size sets, any two of which are far apart; and the family of sets showing every
pattern often. -/

namespace ProductDimension

theorem sum_pow_le (n k : ℕ) (hn : 1 ≤ n) : ∑ i ∈ Finset.range k, n ^ i ≤ (n + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    calc _ ≤ (n + 1) ^ k + (n + 1) ^ k := add_le_add ih h1
      _ = (n + 1) ^ k * 2 := by ring
      _ ≤ (n + 1) ^ k * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem card_small_le (n k : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun s : Finset (Fin n) => s.card < k)).card ≤ (n + 1) ^ k := by
  classical
  refine le_trans ?_ (sum_pow_le n k hn)
  have h1 : Finset.univ.filter (fun s : Finset (Fin n) => s.card < k) ⊆
      (Finset.range k).biUnion (fun i => Finset.powersetCard i Finset.univ) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨s.card, hs, Finset.subset_univ _, rfl⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.card_powersetCard]
  simpa using Nat.choose_le_pow n i

/-- Greedy choice of half-size sets with `|A \ B| ≥ k`. -/
theorem exists_code (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) : ∃ F : Finset (Finset (Fin (2 * h))),
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → k ≤ (A \ B).card) ∧
      4 ^ h ≤ F.card * (2 * h + 1) ^ (2 * k + 1) := by
  classical
  let H : Finset (Finset (Fin (2 * h))) := Finset.powersetCard h Finset.univ
  let good : Finset (Finset (Finset (Fin (2 * h)))) :=
    H.powerset.filter (fun F => ∀ A ∈ F, ∀ B ∈ F, A ≠ B → k ≤ (A \ B).card)
  have hgood : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image good Finset.card hgood
  have hFH : F ⊆ H := Finset.mem_powerset.1 (Finset.mem_filter.1 hF).1
  have hFc := (Finset.mem_filter.1 hF).2
  refine ⟨F, hFc, ?_⟩
  have hcard : ∀ A ∈ H, A.card = h := fun A hA => (Finset.mem_powersetCard.1 hA).2
  have hsym : ∀ A ∈ H, ∀ B ∈ H, (A \ B).card = (B \ A).card := by
    intro A hA B hB
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    rw [hcard A hA] at h1
    rw [hcard B hB] at h2
    omega
  -- every half-size set is close to one of `F`
  have hclose : ∀ A ∈ H, ∃ B ∈ F, (A \ B).card < k := by
    intro A hA
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hAF : A ∉ F := fun hAF => by
      have := hcon A hAF
      simp at this
      omega
    have hins : insert A F ∈ good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hA hFH), ?_⟩
      intro X hX Y hY hXY
      rcases Finset.mem_insert.1 hX with rfl | hX'
      · rcases Finset.mem_insert.1 hY with rfl | hY'
        · exact absurd rfl hXY
        · exact hcon Y hY'
      · rcases Finset.mem_insert.1 hY with rfl | hY'
        · rw [hsym X (hFH hX') Y hA]; exact hcon X hX'
        · exact hFc X hX' Y hY' hXY
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hAF] at this
    omega
  choose! g hgF hgk using hclose
  let S : Finset (Finset (Fin (2 * h))) := Finset.univ.filter (fun s => s.card < k)
  have hS : S.card ≤ (2 * h + 1) ^ k := card_small_le (2 * h) k (by omega)
  have hle : H.card ≤ (F ×ˢ (S ×ˢ S)).card := by
    refine Finset.card_le_card_of_injOn (fun A => (g A, A \ g A, g A \ A)) ?_ ?_
    · intro A hA
      have hA' : A ∈ H := hA
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨hgF A hA', hgk A hA', ?_⟩
      rw [← hsym A hA' (g A) (hFH (hgF A hA'))]
      exact hgk A hA'
    · intro A _ B _ hAB
      simp only [Prod.mk.injEq] at hAB
      obtain ⟨h1, h2, h3⟩ := hAB
      ext x
      have e2 := Finset.ext_iff.1 h2 x
      have e3 := Finset.ext_iff.1 h3 x
      rw [← h1] at e2 e3
      simp only [Finset.mem_sdiff] at e2 e3
      tauto
  rw [Finset.card_product, Finset.card_product] at hle
  have hHc : H.card = h.centralBinom := by
    simp [H, Finset.card_powersetCard, Nat.centralBinom]
  have h4 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom h
  calc 4 ^ h ≤ (2 * h + 1) * h.centralBinom := h4
    _ ≤ (2 * h + 1) * (F.card * ((2 * h + 1) ^ k * (2 * h + 1) ^ k)) := by
        rw [← hHc]
        exact Nat.mul_le_mul_left _ (hle.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hS hS)))
    _ = _ := by ring

/-- The coordinates: `2h` free ones, `k` where all sets agree on "in", `k` on "out". -/
abbrev Coord (h k : ℕ) : Type := Fin (2 * h) ⊕ (Fin k ⊕ Fin k)

theorem card_coord (h k : ℕ) : Fintype.card (Coord h k) = 2 * h + 2 * k := by
  simp [two_mul]

theorem exists_patterns (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    ∃ (l : ℕ) (c : Fin l → Coord h k → Bool),
      4 ^ h ≤ l * (2 * h + 1) ^ (2 * k + 1) ∧
      ∀ j j' a b, (j = j' → a = b) → ∀ X : Finset (Coord h k), X.card < k →
        ∃ i, i ∉ X ∧ c j i = a ∧ c j' i = b := by
  classical
  obtain ⟨F, hF, hcard⟩ := exists_code h k hh hk
  let e := F.equivFin
  let A : Fin F.card → Finset (Fin (2 * h)) := fun j => (e.symm j).1
  have hA : ∀ j j', j ≠ j' → k ≤ (A j \ A j').card := by
    intro j j' hjj
    refine hF _ (e.symm j).2 _ (e.symm j').2 (fun h => hjj ?_)
    exact e.symm.injective (Subtype.ext h)
  let c : Fin F.card → Coord h k → Bool := fun j =>
    Sum.elim (fun x => decide (x ∈ A j)) (Sum.elim (fun _ => true) (fun _ => false))
  refine ⟨F.card, c, hcard, ?_⟩
  -- a set of at least `k` coordinates is not inside `X`
  have esc : ∀ X : Finset (Coord h k), X.card < k → ∀ Y : Finset (Coord h k), k ≤ Y.card →
      ∃ i ∈ Y, i ∉ X := by
    intro X hX Y hY
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have := Finset.card_le_card (show Y ⊆ X from hcon)
    omega
  intro j j' a b hab X hX
  cases a <;> cases b
  · obtain ⟨i, hi, hiX⟩ := esc X hX (Finset.univ.image (fun x : Fin k => Sum.inr (Sum.inr x)))
      (by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨_, hiX, rfl, rfl⟩
  · have hne : j' ≠ j := fun h => by simpa using hab h.symm
    obtain ⟨i, hi, hiX⟩ := esc X hX ((A j' \ A j).image Sum.inl)
      (by rw [Finset.card_image_of_injective _ Sum.inl_injective]; exact hA _ _ hne)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    have := Finset.mem_sdiff.1 hx
    exact ⟨_, hiX, by simp [c, this.2], by simp [c, this.1]⟩
  · have hne : j ≠ j' := fun h => by simpa using hab h
    obtain ⟨i, hi, hiX⟩ := esc X hX ((A j \ A j').image Sum.inl)
      (by rw [Finset.card_image_of_injective _ Sum.inl_injective]; exact hA _ _ hne)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    have := Finset.mem_sdiff.1 hx
    exact ⟨_, hiX, by simp [c, this.1], by simp [c, this.2]⟩
  · obtain ⟨i, hi, hiX⟩ := esc X hX (Finset.univ.image (fun x : Fin k => Sum.inr (Sum.inl x)))
      (by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨_, hiX, rfl, rfl⟩

end ProductDimension
