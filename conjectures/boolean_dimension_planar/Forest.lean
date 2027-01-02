import Mathlib

/-!
PROOF.md, part B: the graph of pieces is a forest, and the depth modulo 3 is a colouring.
`β` is the set of pieces, `p` and `q` give the two classes of a piece.
-/

namespace BDP

open Finset

universe u v

variable {β : Type u} {P Q : Type v} [DecidableEq β] [DecidableEq P] [DecidableEq Q]

/-- If every class of `p` and of `q` that meets `Y` meets it at least twice, then there is a nonzero
even set. -/
theorem even_set (p : β → P) (q : β → Q) (Y : Finset β) (hY : Y.Nonempty)
    (hp : ∀ x ∈ Y, ∃ y ∈ Y, y ≠ x ∧ p y = p x) (hq : ∀ x ∈ Y, ∃ y ∈ Y, y ≠ x ∧ q y = q x) :
    ∃ x : β → ZMod 2, (∃ b ∈ Y, x b ≠ 0) ∧ (∀ b ∉ Y, x b = 0) ∧
      (∀ a, ∑ b ∈ Y with p b = a, x b = 0) ∧ (∀ a, ∑ b ∈ Y with q b = a, x b = 0) := by
  classical
  have card2 : ∀ {R : Type v} [DecidableEq R] (r : β → R),
      (∀ x ∈ Y, ∃ y ∈ Y, y ≠ x ∧ r y = r x) → 2 * (Y.image r).card ≤ Y.card := by
    intro R _ r hr
    have h1 : Y.card = ∑ a ∈ Y.image r, (Y.filter (fun b => r b = a)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem r hx)
    rw [h1, mul_comm, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, hne, hxy⟩ := hr x hx
    have : ({x, y} : Finset β) ⊆ Y.filter (fun b => r b = r x) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [hx]
      · simp [hy, hxy]
    calc 2 = ({x, y} : Finset β).card := (Finset.card_pair hne.symm).symm
      _ ≤ _ := Finset.card_le_card this
  have c1 := card2 p hp
  have c2 := card2 q hq
  obtain ⟨y0, hy0⟩ := hY
  let I := {a // a ∈ (Y.image p).erase (p y0)}
  let J := {a // a ∈ Y.image q}
  let φ : ({b // b ∈ Y} → ZMod 2) →ₗ[ZMod 2] ((I ⊕ J) → ZMod 2) :=
    LinearMap.pi (fun i => match i with
      | .inl a => ∑ b : {b // b ∈ Y}, if p b.1 = a.1 then LinearMap.proj b else 0
      | .inr a => ∑ b : {b // b ∈ Y}, if q b.1 = a.1 then LinearMap.proj b else 0)
  have hcard : Fintype.card (I ⊕ J) < Fintype.card {b // b ∈ Y} := by
    have e1 : Fintype.card I = (Y.image p).card - 1 := by
      simp only [I, Fintype.card_coe]
      exact Finset.card_erase_of_mem (Finset.mem_image_of_mem p hy0)
    have e2 : Fintype.card J = (Y.image q).card := by simp [J]
    have e3 : Fintype.card {b // b ∈ Y} = Y.card := by simp
    have e4 : 0 < (Y.image p).card := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem p hy0⟩
    rw [Fintype.card_sum, e1, e2, e3]
    omega
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact hcard
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hx' : φ x = 0 := hx
  let X : β → ZMod 2 := fun b => if h : b ∈ Y then x ⟨b, h⟩ else 0
  have hsum : ∀ (T : β → Prop) [DecidablePred T],
      ∑ b ∈ Y with T b, X b = ∑ b : {b // b ∈ Y}, if T b.1 then x b else 0 := by
    intro T _
    rw [Finset.sum_filter, ← Finset.sum_coe_sort Y]
    apply Finset.sum_congr rfl
    intro b _
    simp [X]
  have hJ : ∀ a, ∑ b ∈ Y with q b = a, X b = 0 := by
    intro a
    by_cases ha : a ∈ Y.image q
    · have := congrFun hx' (.inr ⟨a, ha⟩)
      rw [hsum]
      have h2 := this
      simp only [φ, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply] at h2
      refine Eq.trans ?_ h2
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
      intro b hb hba
      exact ha (hba ▸ Finset.mem_image_of_mem q hb)
  have hI : ∀ a, a ≠ p y0 → ∑ b ∈ Y with p b = a, X b = 0 := by
    intro a hne
    by_cases ha : a ∈ Y.image p
    · have := congrFun hx' (.inl ⟨a, Finset.mem_erase.2 ⟨hne, ha⟩⟩)
      rw [hsum]
      have h2 := this
      simp only [φ, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply] at h2
      refine Eq.trans ?_ h2
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
      intro b hb hba
      exact ha (hba ▸ Finset.mem_image_of_mem p hb)
  have htot : ∑ b ∈ Y, X b = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := Y.image q)
      (fun b hb => Finset.mem_image_of_mem q hb)]
    exact Finset.sum_eq_zero (fun a _ => hJ a)
  have hI0 : ∑ b ∈ Y with p b = p y0, X b = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Y.image p)
      (fun b hb => Finset.mem_image_of_mem p hb),
      ← Finset.add_sum_erase _ _ (Finset.mem_image_of_mem p hy0)] at htot
    rw [Finset.sum_eq_zero (s := (Y.image p).erase (p y0))
      (fun a ha => hI a (Finset.ne_of_mem_erase ha)), add_zero] at htot
    exact htot
  refine ⟨X, ?_, ?_, ?_, hJ⟩
  · by_contra hcon
    push Not at hcon
    apply hx0
    funext b
    have := hcon b.1 b.2
    simpa [X] using this
  · intro b hb; simp [X, hb]
  · intro a
    by_cases h : a = p y0
    · subst h; exact hI0
    · exact hI a h

/-- Depth modulo 3 in a forest whose edges are the elements of `β`. -/
theorem forest_col [Fintype β] (p : β → P) (q : β → Q)
    (h : ∀ x : β → ZMod 2, (∀ a, ∑ b with p b = a, x b = 0) → (∀ a, ∑ b with q b = a, x b = 0) →
      ∀ b, x b = 0) :
    ∃ c : β → ZMod 3, ∀ x y z, p x = p y → q y = q z → x ≠ y → y ≠ z → c x ≠ c z := by
  classical
  have key : ∀ n, ∀ Y : Finset β, Y.card = n → ∃ (D : β → ZMod 3) (o : β → Bool),
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → q x = q y →
        (o x = true ∧ o y = true ∧ D x = D y) ∨ (o x = true ∧ o y = false ∧ D x = D y + 1) ∨
        (o x = false ∧ o y = true ∧ D y = D x + 1)) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → p x = p y →
        (o x = false ∧ o y = false ∧ D x = D y) ∨ (o x = false ∧ o y = true ∧ D x = D y + 1) ∨
        (o x = true ∧ o y = false ∧ D y = D x + 1)) := by
    intro n
    induction n with
    | zero =>
      intro Y hY
      rw [Finset.card_eq_zero] at hY
      subst hY
      exact ⟨fun _ => 0, fun _ => true, by simp, by simp⟩
    | succ n ih =>
      intro Y hY
      have hne : Y.Nonempty := Finset.card_pos.1 (by omega)
      -- a piece that is alone in one of its two classes
      have leaf : (∃ x ∈ Y, ∀ y ∈ Y, y ≠ x → p y ≠ p x) ∨ (∃ x ∈ Y, ∀ y ∈ Y, y ≠ x → q y ≠ q x) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨x, ⟨b, hb, hb0⟩, hx0, hxp, hxq⟩ := even_set p q Y hne hcon.1 hcon.2
        apply hb0
        apply h x
        · intro a
          rw [← hxp a]
          symm
          apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
          intro c hc hc'
          apply hx0
          intro hcY
          exact hc' (Finset.mem_filter.2 ⟨hcY, (Finset.mem_filter.1 hc).2⟩)
        · intro a
          rw [← hxq a]
          symm
          apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
          intro c hc hc'
          apply hx0
          intro hcY
          exact hc' (Finset.mem_filter.2 ⟨hcY, (Finset.mem_filter.1 hc).2⟩)
      -- extend the depth to one more piece
      have ext : ∀ (x : β) (R : Type v) (r : β → R) (D : β → ZMod 3) (o : β → Bool) (t : Bool),
          (∀ u ∈ Y.erase x, ∀ v ∈ Y.erase x, u ≠ v → r u = r v →
            (o u = t ∧ o v = t ∧ D u = D v) ∨ (o u = t ∧ o v = !t ∧ D u = D v + 1) ∨
            (o u = !t ∧ o v = t ∧ D v = D u + 1)) →
          ∃ d : ZMod 3, ∀ v ∈ Y.erase x, r v = r x →
            (o v = t ∧ d = D v) ∨ (o v = !t ∧ d = D v + 1) := by
        intro x R r D o t hr
        by_cases h1 : ∃ y ∈ Y.erase x, r y = r x ∧ o y = !t
        · obtain ⟨y, hy, hyx, hoy⟩ := h1
          refine ⟨D y + 1, fun v hv hvx => ?_⟩
          by_cases hvy : v = y
          · subst hvy; exact Or.inr ⟨hoy, rfl⟩
          · rcases hr v hv y hy hvy (hvx.trans hyx.symm) with ⟨_, h3, _⟩ | ⟨h2, _, h4⟩ | ⟨_, h3, _⟩
            · rw [hoy] at h3; simp at h3
            · exact Or.inl ⟨h2, h4.symm⟩
            · rw [hoy] at h3; simp at h3
        · push Not at h1
          have h2 : ∀ v ∈ Y.erase x, r v = r x → o v = t := by
            intro v hv hvx
            have := h1 v hv hvx
            cases t <;> cases hov : o v <;> simp_all
          by_cases h3 : ∃ y ∈ Y.erase x, r y = r x
          · obtain ⟨y, hy, hyx⟩ := h3
            refine ⟨D y, fun v hv hvx => Or.inl ⟨h2 v hv hvx, ?_⟩⟩
            by_cases hvy : v = y
            · rw [hvy]
            · rcases hr v hv y hy hvy (hvx.trans hyx.symm) with ⟨_, _, h4⟩ | ⟨_, h4, _⟩ | ⟨h4, _, _⟩
              · exact h4.symm
              · rw [h2 y hy hyx] at h4; simp at h4
              · rw [h2 v hv hvx] at h4; simp at h4
          · push Not at h3
            exact ⟨0, fun v hv hvx => absurd hvx (h3 v hv)⟩
      rcases leaf with ⟨x, hx, hxl⟩ | ⟨x, hx, hxl⟩
      · obtain ⟨D, o, h1, h2⟩ := ih (Y.erase x) (by rw [Finset.card_erase_of_mem hx]; omega)
        obtain ⟨d, hd⟩ := ext x Q q D o true (by simpa using h1)
        refine ⟨Function.update D x d, Function.update o x true, ?_, ?_⟩
        · intro u hu v hv huv huq
          by_cases hux : u = x
          · subst hux
            have hv' : v ∈ Y.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
            have := hd v hv' huq.symm
            simp only [Function.update_self, Function.update_of_ne huv.symm]
            rcases this with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨by simp, a, b⟩
            · exact Or.inr (Or.inl ⟨by simp, by simpa using a, b⟩)
          · by_cases hvx : v = x
            · subst hvx
              have hu' : u ∈ Y.erase v := Finset.mem_erase.2 ⟨huv, hu⟩
              have := hd u hu' huq
              simp only [Function.update_self, Function.update_of_ne huv]
              rcases this with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inl ⟨a, by simp, b.symm⟩
              · exact Or.inr (Or.inr ⟨by simpa using a, by simp, b⟩)
            · simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
              exact h1 u (Finset.mem_erase.2 ⟨hux, hu⟩) v (Finset.mem_erase.2 ⟨hvx, hv⟩) huv huq
        · intro u hu v hv huv hup
          by_cases hux : u = x
          · subst hux; exact absurd hup.symm (hxl v hv huv.symm)
          · by_cases hvx : v = x
            · subst hvx; exact absurd hup (hxl u hu huv)
            · simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
              exact h2 u (Finset.mem_erase.2 ⟨hux, hu⟩) v (Finset.mem_erase.2 ⟨hvx, hv⟩) huv hup
      · obtain ⟨D, o, h1, h2⟩ := ih (Y.erase x) (by rw [Finset.card_erase_of_mem hx]; omega)
        obtain ⟨d, hd⟩ := ext x P p D o false (by simpa using h2)
        refine ⟨Function.update D x d, Function.update o x false, ?_, ?_⟩
        · intro u hu v hv huv hup
          by_cases hux : u = x
          · subst hux; exact absurd hup.symm (hxl v hv huv.symm)
          · by_cases hvx : v = x
            · subst hvx; exact absurd hup (hxl u hu huv)
            · simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
              exact h1 u (Finset.mem_erase.2 ⟨hux, hu⟩) v (Finset.mem_erase.2 ⟨hvx, hv⟩) huv hup
        · intro u hu v hv huv huq
          by_cases hux : u = x
          · subst hux
            have hv' : v ∈ Y.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
            have := hd v hv' huq.symm
            simp only [Function.update_self, Function.update_of_ne huv.symm]
            rcases this with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨by simp, a, b⟩
            · exact Or.inr (Or.inl ⟨by simp, by simpa using a, b⟩)
          · by_cases hvx : v = x
            · subst hvx
              have hu' : u ∈ Y.erase v := Finset.mem_erase.2 ⟨huv, hu⟩
              have := hd u hu' huq
              simp only [Function.update_self, Function.update_of_ne huv]
              rcases this with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inl ⟨a, by simp, b.symm⟩
              · exact Or.inr (Or.inr ⟨by simpa using a, by simp, b⟩)
            · simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
              exact h2 u (Finset.mem_erase.2 ⟨hux, hu⟩) v (Finset.mem_erase.2 ⟨hvx, hv⟩) huv huq
  obtain ⟨D, o, h1, h2⟩ := key _ Finset.univ rfl
  refine ⟨D, fun x y z hxy hyz nxy nyz => ?_⟩
  have a1 := h2 x (Finset.mem_univ _) y (Finset.mem_univ _) nxy hxy
  have a2 := h1 y (Finset.mem_univ _) z (Finset.mem_univ _) nyz hyz
  generalize D x = dx at *
  generalize D y = dy at *
  generalize D z = dz at *
  generalize o x = ox at *
  generalize o y = oy at *
  generalize o z = oz at *
  clear key h1 h2
  revert a1 a2
  revert dx dy dz ox oy oz
  decide

end BDP
