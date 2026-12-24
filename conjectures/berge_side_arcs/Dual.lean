import Mathlib

/-!
Best labels and a matching. For any relation `H` on a finite set `V` and any `k`, there are
labels `a, b` with `0 ≤ a`, `b ≤ k`, `b w ≤ a u` for `H u w`, `b v ≤ a v + 1`, and a bijection
`f` of `V ⊕ V` along which every condition holds with equality.
-/

namespace BergeSideArcs

open Finset Classical

variable {V : Type} [Fintype V]

/-- The conditions on the labels. -/
structure Feas (H : V → V → Prop) (k : ℕ) (a b : V → ℤ) : Prop where
  a0 : ∀ v, 0 ≤ a v
  bk : ∀ v, b v ≤ k
  arc : ∀ u w, H u w → b w ≤ a u
  one : ∀ v, b v ≤ a v + 1

/-- The pairs for which the condition holds with equality. -/
def Tight (H : V → V → Prop) (k : ℕ) (a b : V → ℤ) : V ⊕ V → V ⊕ V → Prop
  | Sum.inl u, Sum.inl w => (H u w ∧ b w = a u) ∨ (u = w ∧ b u = a u + 1)
  | Sum.inl u, Sum.inr _ => a u = 0
  | Sum.inr _, Sum.inl w => b w = k
  | Sum.inr _, Sum.inr _ => True

theorem exists_best (H : V → V → Prop) (k : ℕ) :
    ∃ a b, Feas H k a b ∧ ∀ a' b', Feas H k a' b' → ∑ v, (b' v - a' v) ≤ ∑ v, (b v - a v) := by
  have hne : ∃ z : ℤ, ∃ a b, Feas H k a b ∧ ∑ v, (b v - a v) = z :=
    ⟨_, 0, 0, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩
  have hbd : ∃ B : ℤ, ∀ z : ℤ, (∃ a b, Feas H k a b ∧ ∑ v, (b v - a v) = z) → z ≤ B := by
    refine ⟨Fintype.card V, ?_⟩
    rintro z ⟨a, b, h, rfl⟩
    calc ∑ v, (b v - a v) ≤ ∑ _v : V, (1 : ℤ) :=
          Finset.sum_le_sum fun v _ => by have := h.one v; omega
      _ = Fintype.card V := by simp
  obtain ⟨z, ⟨a, b, h, hz⟩, hmax⟩ := Int.exists_greatest_of_bdd hbd hne
  exact ⟨a, b, h, fun a' b' h' => hz ▸ hmax _ ⟨a', b', h', rfl⟩⟩

theorem sum_ind (S : Finset V) : ∑ v, (if v ∈ S then (1 : ℤ) else 0) = S.card := by
  simp

theorem exists_match (H : V → V → Prop) (k : ℕ) :
    ∃ a b, Feas H k a b ∧ ∃ f : V ⊕ V → V ⊕ V, Function.Injective f ∧
      ∀ x, Tight H k a b x (f x) := by
  obtain ⟨a, b, h, hmax⟩ := exists_best H k
  refine ⟨a, b, h, ?_⟩
  let N : V ⊕ V → Finset (V ⊕ V) := fun x => univ.filter fun y => Tight H k a b x y
  have hall : ∀ S : Finset (V ⊕ V), S.card ≤ (S.biUnion N).card := by
    intro S
    by_contra hlt
    push Not at hlt
    set SV : Finset V := univ.filter fun v => Sum.inl v ∈ S with hSV
    set NV : Finset V := univ.filter fun v => Sum.inl v ∈ S.biUnion N with hNV
    have hcN : NV.card + (univ.filter fun v : V => Sum.inr v ∈ S.biUnion N).card
        = (S.biUnion N).card := by
      rw [← Finset.card_toLeft_add_card_toRight (u := S.biUnion N)]
      congr 1 <;> congr 1 <;> ext v <;> simp [hNV]
    have hcS : SV.card + (univ.filter fun v : V => Sum.inr v ∈ S).card = S.card := by
      rw [← Finset.card_toLeft_add_card_toRight (u := S)]
      congr 1 <;> congr 1 <;> ext v <;> simp [hSV]
    have key : ∀ u ∈ SV, ∀ w, w ∉ NV → ¬ Tight H k a b (Sum.inl u) (Sum.inl w) := by
      intro u hu w hw ht
      apply hw
      simp only [hNV, mem_filter, mem_univ, true_and, mem_biUnion]
      exact ⟨Sum.inl u, by simpa [hSV] using hu, mem_filter.2 ⟨mem_univ _, ht⟩⟩
    by_cases hT : ∃ t : V, Sum.inr t ∈ S
    · obtain ⟨t, ht⟩ := hT
      have hr : (univ.filter fun v : V => Sum.inr v ∈ S.biUnion N) = univ := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, iff_true]
        exact ⟨Sum.inr t, ht, mem_filter.2 ⟨mem_univ _, trivial⟩⟩
      have hle : (univ.filter fun v : V => Sum.inr v ∈ S).card ≤ (univ : Finset V).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [hr] at hcN
      have hgt : NV.card < SV.card := by omega
      have hbk : ∀ w, w ∉ NV → b w ≠ k := by
        intro w hw hb
        apply hw
        simp only [hNV, mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨Sum.inr t, ht, mem_filter.2 ⟨mem_univ _, hb⟩⟩
      have hf : Feas H k (fun v => a v + 1 - if v ∈ SV then 1 else 0)
          (fun v => b v + 1 - if v ∈ NV then 1 else 0) := by
        refine ⟨fun v => ?_, fun v => ?_, fun u w huw => ?_, fun v => ?_⟩
        · have := h.a0 v; split_ifs <;> omega
        · have := h.bk v; have := hbk v; split_ifs with h1
          · omega
          · have := hbk v h1; omega
        · have h1 := h.arc u w huw
          by_cases hu : u ∈ SV <;> by_cases hw : w ∈ NV <;> simp only [hu, hw, ite_true, ite_false]
          · omega
          · have h2 := key u hu w hw
            simp only [Tight, not_or, not_and] at h2
            have := h2.1 huw
            omega
          · omega
          · omega
        · have h1 := h.one v
          by_cases hu : v ∈ SV <;> by_cases hw : v ∈ NV <;> simp only [hu, hw, ite_true, ite_false]
          · omega
          · have h2 := key v hu v hw
            simp only [Tight, not_or, not_and] at h2
            have := h2.2 trivial
            omega
          · omega
          · omega
      have := hmax _ _ hf
      have e : ∑ v, ((b v + 1 - if v ∈ NV then (1 : ℤ) else 0) -
          (a v + 1 - if v ∈ SV then 1 else 0)) = ∑ v, (b v - a v) - NV.card + SV.card := by
        rw [← sum_ind NV, ← sum_ind SV, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      have hgt' : (NV.card : ℤ) < SV.card := by exact_mod_cast hgt
      linarith
    · push Not at hT
      have hS0 : (univ.filter fun v : V => Sum.inr v ∈ S).card = 0 := by
        rw [Finset.card_eq_zero]; ext v; simp [hT v]
      have ha1 : ∀ u ∈ SV, a u ≠ 0 := by
        intro u hu ha
        have hr : (univ.filter fun v : V => Sum.inr v ∈ S.biUnion N) = univ := by
          ext v
          simp only [mem_filter, mem_univ, true_and, mem_biUnion, iff_true]
          exact ⟨Sum.inl u, by simpa [hSV] using hu, mem_filter.2 ⟨mem_univ _, ha⟩⟩
        rw [hr] at hcN
        have : SV.card ≤ (univ : Finset V).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have hgt : NV.card < SV.card := by omega
      have hf : Feas H k (fun v => a v - if v ∈ SV then 1 else 0)
          (fun v => b v - if v ∈ NV then 1 else 0) := by
        refine ⟨fun v => ?_, fun v => ?_, fun u w huw => ?_, fun v => ?_⟩
        · have h1 := h.a0 v; split_ifs with h2
          · have := ha1 v h2; omega
          · omega
        · have := h.bk v; split_ifs with h1 <;> omega
        · have h1 := h.arc u w huw
          by_cases hu : u ∈ SV <;> by_cases hw : w ∈ NV <;> simp only [hu, hw, ite_true, ite_false]
          · omega
          · have h2 := key u hu w hw
            simp only [Tight, not_or, not_and] at h2
            have := h2.1 huw
            omega
          · omega
          · omega
        · have h1 := h.one v
          by_cases hu : v ∈ SV <;> by_cases hw : v ∈ NV <;> simp only [hu, hw, ite_true, ite_false]
          · omega
          · have h2 := key v hu v hw
            simp only [Tight, not_or, not_and] at h2
            have := h2.2 trivial
            omega
          · omega
          · omega
      have := hmax _ _ hf
      have e : ∑ v, ((b v - if v ∈ NV then (1 : ℤ) else 0) -
          (a v - if v ∈ SV then 1 else 0)) = ∑ v, (b v - a v) - NV.card + SV.card := by
        rw [← sum_ind NV, ← sum_ind SV, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      have hgt' : (NV.card : ℤ) < SV.card := by exact_mod_cast hgt
      linarith
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 hall
  exact ⟨f, hf, fun x => (mem_filter.1 (hfN x)).2⟩

end BergeSideArcs
