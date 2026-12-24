import conjectures.meir_moser_squares.Frame
import conjectures.meir_moser_squares.Bins

/-!
One stage, the placing part: filling all rows, and filling the strips cut from the columns.
-/

namespace MeirMoser

open Finset

theorem map_eq_sum {α β : Type*} (D : Finset α) (f : α → β) : D.val.map f = ∑ n ∈ D, {f n} := by
  rw [Finset.sum, ← Multiset.sum_map_singleton (D.val.map f), Multiset.map_map]; rfl

/-- Long side first. -/
noncomputable def ord (s : ℝ × ℝ) : ℝ × ℝ := (max s.1 s.2, min s.1 s.2)

theorem FMove.ord (s : ℝ × ℝ) : FMove {s} ∅ {ord s} := by
  obtain ⟨a, c⟩ := s
  rcases le_total a c with h | h
  · have : MeirMoser.ord (a, c) = (c, a) := by simp [MeirMoser.ord, h]
    rw [this]; exact FMove.swap a c
  · have : MeirMoser.ord (a, c) = (a, c) := by simp [MeirMoser.ord, h]
    rw [this]; exact FMove.refl _

theorem FMove.map_ord (S : Multiset (ℝ × ℝ)) : FMove S ∅ (S.map MeirMoser.ord) := by
  induction S using Multiset.induction_on with
  | empty => simpa using FMove.refl 0
  | cons s S ih =>
    have := (FMove.ord s).add ih (disjoint_empty_left _)
    simpa using this

theorem fill_rows {I : Type*} [Fintype I] (W H : I → ℝ) (F : I → Finset ℕ) (hd : Pairwise fun x y => Disjoint (F x) (F y))
    (hH : ∀ x, ∀ n ∈ F x, 1 / (n : ℝ) ≤ H x) (hW : ∀ x, ∑ n ∈ F x, 1 / (n : ℝ) ≤ W x) :
    FMove (∑ x, {(W x, H x)}) (univ.biUnion F)
      (∑ x, {(W x - ∑ n ∈ F x, 1 / (n : ℝ), H x)} + ∑ x, (F x).val.map fun n : ℕ => (1 / (n : ℝ), H x - 1 / n)) := by
  rw [← sum_add_distrib]
  refine FMove.sum univ _ _ F (fun x _ => ?_) (fun x _ y _ h => hd h)
  have := FMove.row (F x) (hH x) (W x) (hW x)
  rwa [← Multiset.singleton_add] at this

/-- Fill strips of the heights `b κ`, `κ ∈ T`. The label `n` goes to a strip of height `b (κ n)`. -/
theorem fill_strips {v β : ℝ} (T : Finset ℕ) (hT : ∀ e ∈ T, 1 ≤ e ∧ b e ≤ β) (hβ : 0 ≤ β) (hv : β < v) (D : Finset ℕ) (κ : ℕ → ℕ)
    (hκ : ∀ n ∈ D, κ n ∈ T ∧ 1 / (n : ℝ) ≤ b (κ n)) :
    ∃ (c : ℕ → ℕ) (E : Multiset (ℝ × ℝ)), FMove (∑ e ∈ T, Multiset.replicate (c e) (v, b e)) D
        (E + D.val.map fun n : ℕ => (1 / (n : ℝ), b (κ n) - 1 / n)) ∧
      (∀ e ∈ E, 0 ≤ e.2 ∧ e.2 ≤ e.1 ∧ e.2 ≤ β) ∧
      (E.map Prod.fst).sum ≤ #T * (v + β) + β / (v - β) * ∑ n ∈ D, 1 / (n : ℝ) := by
  classical
  have h1 : ∀ e, ∃ (r0 : ℝ) (E : Multiset ℝ), e ∈ T → (0 ≤ r0 ∧ r0 ≤ v ∧ (∀ r ∈ E, 0 ≤ r ∧ r ≤ b e) ∧
      FMove (Multiset.replicate (E.card + 1) (v, b e)) {n ∈ D | κ n = e}
        ((r0, b e) ::ₘ E.map (fun r => (r, b e)) + ({n ∈ D | κ n = e}).val.map fun n : ℕ => (1 / (n : ℝ), b e - 1 / n))) := fun e => by
    by_cases he : e ∈ T
    · obtain ⟨r0, E, h⟩ := FMove.strips (H := b e) (v := v) ((hT e he).2.trans hv.le) (hβ.trans hv.le) {n ∈ D | κ n = e} (fun n hn => by
        obtain ⟨a1, a2⟩ := mem_filter.1 hn
        have := (hκ n a1).2; rwa [a2] at this)
      exact ⟨r0, E, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h he⟩
  choose r0 E h using h1
  have hD : T.biUnion (fun e => {n ∈ D | κ n = e}) = D := by
    ext n; simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨e, _, h1, _⟩ => h1, fun hn => ⟨κ n, (hκ n hn).1, hn, rfl⟩⟩
  have hdis : (T : Set ℕ).PairwiseDisjoint fun e => {n ∈ D | κ n = e} := fun e _ e' _ hne => by
    show Disjoint _ _
    rw [disjoint_left]; intro n h1 h2
    exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  let Q : ℕ → Multiset (ℝ × ℝ) := fun e => (r0 e, b e) ::ₘ (E e).map (fun r => (r, b e))
  have hm := FMove.sum T _ _ _ (fun e he => (h e he).2.2.2) hdis
  rw [hD, sum_add_distrib] at hm
  have hgap : ∑ e ∈ T, ({n ∈ D | κ n = e}).val.map (fun n : ℕ => (1 / (n : ℝ), b e - 1 / n)) = D.val.map fun n : ℕ => (1 / (n : ℝ), b (κ n) - 1 / n) := by
    have e1 : ∀ e ∈ T, ({n ∈ D | κ n = e}).val.map (fun n : ℕ => (1 / (n : ℝ), b e - 1 / n)) =
        ∑ n ∈ D with κ n = e, {(1 / (n : ℝ), b (κ n) - 1 / (n : ℝ))} := fun e _ => by
      rw [map_eq_sum]
      exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]
    rw [sum_congr rfl e1, sum_fiberwise_of_maps_to (fun n hn => (hκ n hn).1), map_eq_sum]
  rw [hgap] at hm
  refine ⟨fun e => (E e).card + 1, (∑ e ∈ T, Q e).map ord, ?_, ?_, ?_⟩
  · exact hm.trans_empty ((FMove.map_ord _).frame _)
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 he
    obtain ⟨e, heT, hs⟩ := Multiset.mem_sum.1 hs
    obtain ⟨a1, a2, a3, -⟩ := h e heT
    have hb := hT e heT
    have hb0 := b_pos hb.1
    rcases Multiset.mem_cons.1 hs with rfl | hs
    · exact ⟨le_min a1 hb0.le, min_le_max, (min_le_right _ _).trans hb.2⟩
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hs
      exact ⟨le_min (a3 r hr).1 hb0.le, min_le_max, (min_le_right _ _).trans hb.2⟩
  · have key : ∀ e ∈ T, ((E e).card : ℝ) * b e ≤ β / (v - β) * ∑ n ∈ D with κ n = e, 1 / (n : ℝ) := fun e he => by
      obtain ⟨a1, a2, a3, a4⟩ := h e he
      have hb := hT e he
      have hb0 := b_pos hb.1
      have h1 := (a4 0).1
      rw [add_zero, add_zero, area_add, area_cons] at h1
      simp only [area, Multiset.map_replicate, Multiset.sum_replicate, Multiset.map_map, Function.comp_def, nsmul_eq_mul] at h1
      have h2 : ((E e).map fun r => r * b e).sum ≤ (E e).card * (b e * b e) := by
        have := Multiset.sum_map_le_sum_map (s := E e) (fun r => r * b e) (fun _ => b e * b e) fun r hr => mul_le_mul_of_nonneg_right (a3 r hr).2 hb0.le
        simpa using this
      have h3 : (({n ∈ D | κ n = e}).val.map fun n : ℕ => 1 / (n : ℝ) * (b e - 1 / n)).sum = (∑ n ∈ D with κ n = e, 1 / (n : ℝ)) * b e - sqArea {n ∈ D | κ n = e} := by
        rw [sqArea, sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun n _ => by ring
      rw [h3] at h1
      push_cast at h1
      have h4 : ((E e).card : ℝ) * (v - b e) * b e ≤ (∑ n ∈ D with κ n = e, 1 / (n : ℝ)) * b e := by nlinarith [mul_le_mul_of_nonneg_right a2 hb0.le]
      have h5 := le_of_mul_le_mul_right h4 hb0
      have hc : (0 : ℝ) ≤ (E e).card := by positivity
      have hvb : 0 < v - β := by linarith
      have h6 : ((E e).card : ℝ) * (v - β) ≤ ∑ n ∈ D with κ n = e, 1 / (n : ℝ) := by nlinarith [hb.2]
      rw [div_mul_eq_mul_div, le_div_iff₀ hvb]
      calc ((E e).card : ℝ) * b e * (v - β) = b e * ((E e).card * (v - β)) := by ring
        _ ≤ β * ∑ n ∈ D with κ n = e, 1 / (n : ℝ) := mul_le_mul hb.2 h6 (by positivity) hβ
    have e1 : (((∑ e ∈ T, Q e).map ord).map Prod.fst).sum = ∑ e ∈ T, (((Q e).map ord).map Prod.fst).sum := by
      have : ∀ S : Multiset (ℝ × ℝ), ((S.map ord).map Prod.fst).sum =
          (Multiset.sumAddMonoidHom.comp ((Multiset.mapAddMonoidHom Prod.fst).comp (Multiset.mapAddMonoidHom ord))) S := fun S => rfl
      simp only [this, map_sum]
    rw [e1]
    have e2 : ∀ e ∈ T, (((Q e).map ord).map Prod.fst).sum ≤ (v + β) + ((E e).card : ℝ) * b e := fun e he => by
      obtain ⟨a1, a2, a3, a4⟩ := h e he
      have hb := hT e he
      have hb0 := b_pos hb.1
      simp only [Q, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp_def, ord]
      have h1 : max (r0 e) (b e) ≤ v + β := max_le (by linarith) (by linarith [hb.2])
      have h2 : ((E e).map fun r => max r (b e)).sum ≤ (E e).card * b e := by
        have := Multiset.sum_map_le_sum_map (s := E e) (fun r => max r (b e)) (fun _ => b e) fun r hr => max_le (a3 r hr).2 le_rfl
        simpa using this
      linarith
    refine (sum_le_sum e2).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    calc _ ≤ ∑ e ∈ T, β / (v - β) * ∑ n ∈ D with κ n = e, 1 / (n : ℝ) := sum_le_sum key
      _ = _ := by rw [← mul_sum, sum_fiberwise_of_maps_to (fun n hn => (hκ n hn).1)]

end MeirMoser
