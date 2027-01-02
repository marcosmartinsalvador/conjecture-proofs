import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! A relation on the cube in which every point has few partners, all of them near, has a narrow path
decomposition: cut the cube in two halves along the coordinate that few pairs cross, and go on. -/

namespace SubcubicTreewidth

/-- The set `W` has a path decomposition for the relation `K` with bags of at most `k` elements. -/
def PD {V : Type} (K : V → V → Prop) (W : Finset V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : ℕ → Finset V), (∀ i, X i ⊆ W) ∧ (∀ v ∈ W, ∃ i < m, v ∈ X i) ∧
    (∀ v ∈ W, ∀ w ∈ W, K v w → ∃ i < m, v ∈ X i ∧ w ∈ X i) ∧
    (∀ v i j l, i ≤ j → j ≤ l → l < m → v ∈ X i → v ∈ X l → v ∈ X j) ∧
    ∀ i, (X i).card ≤ k

/-- Two path decompositions are put one after the other; a set `S` that meets every crossing pair is
added to all bags. -/
theorem PD.glue {V : Type} [DecidableEq V] {K : V → V → Prop} (hK : ∀ v w, K v w → K w v)
    {W₀ W₁ S : Finset V} {k : ℕ} (h₀ : PD K W₀ k) (h₁ : PD K W₁ k) (hd : Disjoint W₀ W₁)
    (hS : S ⊆ W₀ ∪ W₁) (hc : ∀ v ∈ W₀, ∀ w ∈ W₁, K v w → v ∈ S ∨ w ∈ S) :
    PD K (W₀ ∪ W₁) (k + S.card) := by
  obtain ⟨m₀, X₀, s₀, v₀, e₀, c₀, k₀⟩ := h₀
  obtain ⟨m₁, X₁, s₁, v₁, e₁, c₁, k₁⟩ := h₁
  let X : ℕ → Finset V := fun i => (if i < m₀ then X₀ i else X₁ (i - m₀)) ∪ S
  have low : ∀ i < m₀, X i = X₀ i ∪ S := fun i hi => by simp [X, hi]
  have high : ∀ i, X (m₀ + i) = X₁ i ∪ S := fun i => by simp [X]
  have cov : ∀ v ∈ W₀ ∪ W₁, ∃ i < m₀ + m₁, v ∈ X i := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨i, hi, hvi⟩ := v₀ v h
      exact ⟨i, by omega, by rw [low i hi]; exact Finset.mem_union_left _ hvi⟩
    · obtain ⟨i, hi, hvi⟩ := v₁ v h
      exact ⟨m₀ + i, by omega, by rw [high i]; exact Finset.mem_union_left _ hvi⟩
  have inS : ∀ v ∈ S, ∀ i, v ∈ X i := fun v hv i => Finset.mem_union_right _ hv
  have cross : ∀ v ∈ W₀, ∀ w ∈ W₁, K v w → ∃ i < m₀ + m₁, v ∈ X i ∧ w ∈ X i := by
    intro v hv w hw hvw
    rcases hc v hv w hw hvw with h | h
    · obtain ⟨i, hi, hwi⟩ := cov w (Finset.mem_union_right _ hw)
      exact ⟨i, hi, inS v h i, hwi⟩
    · obtain ⟨i, hi, hvi⟩ := cov v (Finset.mem_union_left _ hv)
      exact ⟨i, hi, hvi, inS w h i⟩
  refine ⟨m₀ + m₁, X, ?_, cov, ?_, ?_, ?_⟩
  · intro i
    refine Finset.union_subset ?_ hS
    split_ifs
    · exact (s₀ i).trans Finset.subset_union_left
    · exact (s₁ _).trans Finset.subset_union_right
  · intro v hv w hw hvw
    rcases Finset.mem_union.1 hv with h | h <;> rcases Finset.mem_union.1 hw with h' | h'
    · obtain ⟨i, hi, h1, h2⟩ := e₀ v h w h' hvw
      exact ⟨i, by omega, by rw [low i hi]; exact ⟨Finset.mem_union_left _ h1,
        Finset.mem_union_left _ h2⟩⟩
    · exact cross v h w h' hvw
    · obtain ⟨i, hi, h1, h2⟩ := cross w h' v h (hK _ _ hvw)
      exact ⟨i, hi, h2, h1⟩
    · obtain ⟨i, hi, h1, h2⟩ := e₁ v h w h' hvw
      exact ⟨m₀ + i, by omega, by rw [high i]; exact ⟨Finset.mem_union_left _ h1,
        Finset.mem_union_left _ h2⟩⟩
  · intro v i j l hij hjl hl hi hl'
    by_cases hvS : v ∈ S
    · exact inS v hvS j
    have out : ∀ i, v ∈ X i → (i < m₀ ∧ v ∈ X₀ i) ∨ (m₀ ≤ i ∧ v ∈ X₁ (i - m₀)) := by
      intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · split_ifs at h with h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨not_lt.1 h', h⟩
      · exact absurd h hvS
    rcases out i hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases out l hl' with ⟨a', b'⟩ | ⟨a', b'⟩
    · rw [low j (by omega)]
      exact Finset.mem_union_left _ (c₀ v i j l hij hjl a' b b')
    · exact absurd (s₁ _ b') (Finset.disjoint_left.1 hd (s₀ _ b))
    · omega
    · have := high (j - m₀)
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [this]
      exact Finset.mem_union_left _ (c₁ v _ _ _ (by omega) (by omega) (by omega) b b')
  · intro i
    refine (Finset.card_union_le _ _).trans ?_
    split_ifs
    · exact Nat.add_le_add_right (k₀ i) _
    · exact Nat.add_le_add_right (k₁ _) _

theorem PD.mono {V : Type} {K : V → V → Prop} {W : Finset V} {k k' : ℕ} (h : PD K W k)
    (hk : k ≤ k') : PD K W k' := by
  obtain ⟨m, X, a, b, c, d, e⟩ := h
  exact ⟨m, X, a, b, c, d, fun i => (e i).trans hk⟩

/-- The points that agree with `z` outside `F`. -/
def sub {d : ℕ} (F : Finset (Fin d)) (z : Fin d → Bool) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x => ∀ i, i ∉ F → x i = z i

theorem mem_sub {d : ℕ} {F : Finset (Fin d)} {z x : Fin d → Bool} :
    x ∈ sub F z ↔ ∀ i, i ∉ F → x i = z i := by simp [sub]

theorem sub_split {d : ℕ} {F : Finset (Fin d)} {i : Fin d} (hi : i ∈ F) (z : Fin d → Bool) :
    sub F z = sub (F.erase i) (Function.update z i false) ∪
      sub (F.erase i) (Function.update z i true) ∧
    Disjoint (sub (F.erase i) (Function.update z i false))
      (sub (F.erase i) (Function.update z i true)) := by
  have key : ∀ b x, x ∈ sub (F.erase i) (Function.update z i b) ↔ x ∈ sub F z ∧ x i = b := by
    intro b x
    simp only [mem_sub, Finset.mem_erase, not_and]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, by simpa using h i (fun h => absurd rfl h)⟩
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simpa [hji] using h j fun _ => hj
    · rintro ⟨h, hb⟩ j hj
      by_cases hji : j = i
      · subst hji; simpa using hb
      · simpa [hji] using h j (hj hji)
  constructor
  · ext x
    rw [Finset.mem_union, key, key]
    cases x i <;> simp
  · rw [Finset.disjoint_left]
    intro x h1 h2
    have h1 := ((key _ _).1 h1).2
    have h2 := ((key _ _).1 h2).2
    rw [h1] at h2; simp at h2

theorem card_sub {d : ℕ} : ∀ (m : ℕ) (F : Finset (Fin d)) (_ : F.card = m) (z : Fin d → Bool),
    (sub F z).card = 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro F hF z
    rw [Finset.card_eq_zero] at hF
    subst hF
    have : sub ∅ z = {z} := by
      ext x; simp [mem_sub, funext_iff]
    rw [this]; simp
  | succ m ih =>
    intro F hF z
    obtain ⟨i, hi⟩ : F.Nonempty := by rw [← Finset.card_pos]; omega
    have hc : (F.erase i).card = m := by rw [Finset.card_erase_of_mem hi]; omega
    rw [(sub_split hi z).1, Finset.card_union_of_disjoint (sub_split hi z).2, ih _ hc, ih _ hc]
    ring

/-- The bag size that the recursion gives for a cube with `m` free coordinates. -/
def width (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => width c m + c * 2 ^ m / (m + 1)

theorem cube_PD {d r Δ : ℕ} (K : (Fin d → Bool) → (Fin d → Bool) → Prop)
    (hK : ∀ v w, K v w → K w v) (hr : ∀ v w, K v w → hammingDist v w ≤ r)
    (hΔ : ∀ v, {w | K v w}.ncard ≤ Δ) :
    ∀ (m : ℕ) (F : Finset (Fin d)) (_ : F.card = m) (z : Fin d → Bool),
      PD K (sub F z) (width (r * Δ) m) := by
  classical
  intro m
  induction m with
  | zero =>
    intro F hF z
    rw [Finset.card_eq_zero] at hF
    subst hF
    have : sub ∅ z = {z} := by ext x; simp [mem_sub, funext_iff]
    rw [this]
    refine ⟨1, fun _ => {z}, fun _ => le_refl _, fun v hv => ⟨0, by simp, hv⟩,
      fun v hv w hw _ => ⟨0, by simp, hv, hw⟩, fun _ _ _ _ _ _ _ h _ => h, fun _ => by simp [width]⟩
  | succ m ih =>
    intro F hF z
    set Q := sub F z with hQ
    have hQc : Q.card = 2 ^ (m + 1) := card_sub _ F hF z
    -- the points with `x i = b` that have a partner on the other side
    let S : Fin d × Bool → Finset (Fin d → Bool) := fun p =>
      Q.filter fun x => x p.1 = p.2 ∧ ∃ y ∈ Q, K x y ∧ y p.1 ≠ p.2
    have hsum : ∑ p ∈ F ×ˢ (Finset.univ : Finset Bool), (S p).card ≤ 2 ^ (m + 1) * (r * Δ) := by
      have h1 : ∑ p ∈ F ×ˢ (Finset.univ : Finset Bool), (S p).card =
          ∑ x ∈ Q, ((F ×ˢ (Finset.univ : Finset Bool)).filter fun p => x ∈ S p).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp only [S, Finset.mem_filter]; tauto
      rw [h1, ← hQc, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x _ => ?_
      let N : Finset (Fin d → Bool) := Finset.univ.filter fun y => K x y
      have hN : N.card ≤ Δ := by
        have := hΔ x
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
      have h2 : ((F ×ˢ (Finset.univ : Finset Bool)).filter fun p => x ∈ S p) ⊆
          N.biUnion fun y => (Finset.univ.filter fun i => x i ≠ y i).image fun i => (i, x i) := by
        rintro ⟨i, b⟩ hp
        simp only [S, Finset.mem_filter] at hp
        obtain ⟨-, -, hb, y, -, hxy, hy⟩ := hp
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, N]
        refine ⟨y, hxy, i, ?_, by rw [hb]⟩
        rw [hb]; exact fun h => hy h.symm
      calc _ ≤ _ := Finset.card_le_card h2
        _ ≤ ∑ y ∈ N, ((Finset.univ.filter fun i => x i ≠ y i).image fun i => (i, x i)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ N, r := by
          refine Finset.sum_le_sum fun y hy => Finset.card_image_le.trans ?_
          exact hr x y (Finset.mem_filter.1 hy).2
        _ = N.card * r := by simp
        _ ≤ r * Δ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hN
    obtain ⟨⟨i, b⟩, hp, hle⟩ : ∃ p ∈ F ×ˢ (Finset.univ : Finset Bool),
        (S p).card ≤ r * Δ * 2 ^ m / (m + 1) := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ p ∈ F ×ˢ (Finset.univ : Finset Bool), r * Δ * 2 ^ m < (m + 1) * (S p).card := by
        intro p hp
        have := hcon p hp
        rw [Nat.div_lt_iff_lt_mul (by omega)] at this
        rwa [mul_comm (S p).card] at this
      have hne : (F ×ˢ (Finset.univ : Finset Bool)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_product, hF]; simp
      have h2 := Finset.sum_lt_sum_of_nonempty hne h1
      rw [Finset.sum_const, Finset.card_product, hF, ← Finset.mul_sum, smul_eq_mul] at h2
      have h3 := Nat.mul_le_mul_left (m + 1) hsum
      simp only [Finset.card_univ, Fintype.card_bool] at h2
      have h4 : (m + 1) * 2 * (r * Δ * 2 ^ m) = (m + 1) * (2 ^ (m + 1) * (r * Δ)) := by ring
      omega
    have hi : i ∈ F := (Finset.mem_product.1 hp).1
    have hc : (F.erase i).card = m := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨hs, hd⟩ := sub_split hi z
    have hval : ∀ b' x, x ∈ sub (F.erase i) (Function.update z i b') → x i = b' := by
      intro b' x hx
      simpa using mem_sub.1 hx i (by simp)
    have := PD.glue (S := S (i, b)) hK (ih _ hc (Function.update z i false))
      (ih _ hc (Function.update z i true)) hd
      (by rw [← hs]; exact Finset.filter_subset _ _)
      (by
        intro v hv w hw hvw
        have v1 := hval _ v hv
        have w1 := hval _ w hw
        have vQ : v ∈ Q := by rw [hQ, hs]; exact Finset.mem_union_left _ hv
        have wQ : w ∈ Q := by rw [hQ, hs]; exact Finset.mem_union_right _ hw
        cases b
        · left
          exact Finset.mem_filter.2 ⟨vQ, v1, w, wQ, hvw, by simp [w1]⟩
        · right
          exact Finset.mem_filter.2 ⟨wQ, w1, v, vQ, hK _ _ hvw, by simp [v1]⟩)
    rw [hQ, hs]
    exact this.mono (Nat.add_le_add_left hle _)

theorem width_le (c : ℕ) : ∀ m, m * width c m ≤ m + 2 * c * 2 ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1) * width c (m + 1) ≤ (m + 1) * width c m + c * 2 ^ m := by
      rw [width, Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
    refine h1.trans ?_
    rcases m with _ | _ | m
    · simp [width]; omega
    · simp [width]; omega
    · set w := width c (m + 2)
      have h2 : (m + 2) * ((m + 2 + 1) * w + c * 2 ^ (m + 2)) ≤
          (m + 2) * (m + 2 + 1 + 2 * c * 2 ^ (m + 2 + 1)) := by
        have h3 := Nat.mul_le_mul_left (m + 2 + 1) ih
        rw [pow_succ 2 (m + 2)]
        nlinarith [Nat.zero_le (m * (c * 2 ^ (m + 2)))]
      exact Nat.le_of_mul_le_mul_left h2 (by omega)

end SubcubicTreewidth
