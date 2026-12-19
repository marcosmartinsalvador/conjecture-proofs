import conjectures.queue_power.Model

namespace QueuePower
open Finset
variable {R C : Type} {E : R → C → Prop} {q U n : ℕ}

/-- An alternative to longest-chain ranks. Count the distinct oriented
queue colours of all strict predecessors. An edge's own colour is
absent from that set, but present in the set of any strict successor. -/
theorem rankLayout (h : Layout E q) (posU : 0 < U) (cap : 2*q ≤ U) :
    ∃ o : Ranked E U, ∀ x y, E x y → (o.rank x y).val < 2*q := by
  classical
  obtain ⟨p,c,inj,lt,ok⟩ := h
  let X (x : R) := p (.inl x)
  let Y (y : C) := p (.inr y)
  let code (x : R) (y : C) := if X x < Y y then c x y else c x y + q
  have bound : ∀ x y, E x y → code x y < 2*q := by
    intro x y he
    have := lt x y he
    unfold code
    split <;> omega
  have diff : ∀ x y u v, E x y → E u v → X x < X u → Y v < Y y →
      code x y ≠ code u v := by
    intro x y u v hxy huv xx yy
    have ne : ∀ r s, X r ≠ Y s := by
      intro r s e
      have bad := inj e
      cases bad
    have n1 := ne x y
    have n2 := ne u v
    have h1 := lt x y hxy
    have h2 := lt u v huv
    have h3 := ok x y u v hxy huv
    have h4 := ok u v x y huv hxy
    change c x y = c u v → ¬(min (X x) (Y y) < min (X u) (Y v) ∧
        max (X u) (Y v) < max (X x) (Y y)) at h3
    change c u v = c x y → ¬(min (X u) (Y v) < min (X x) (Y y) ∧
        max (X x) (Y y) < max (X u) (Y v)) at h4
    unfold code
    split_ifs <;> omega
  let pred (x : R) (y : C) := (range (2*q)).filter fun t =>
    ∃ u v, E u v ∧ X x < X u ∧ Y v < Y y ∧ code u v = t
  have missing : ∀ x y, E x y → code x y ∉ pred x y := by
    intro x y hxy has
    obtain ⟨_,u,v,huv,xx,yy,eq⟩ := mem_filter.mp has
    exact diff x y u v hxy huv xx yy eq.symm
  have small : ∀ x y, E x y → (pred x y).card < 2*q := by
    intro x y he
    have hs : pred x y ⊂ range (2*q) :=
      ⟨filter_subset _ _, fun sub => missing x y he (sub (mem_range.mpr (bound x y he)))⟩
    simpa using card_lt_card hs
  have sub : ∀ x y u v, X x ≤ X u → Y v < Y y → pred u v ⊆ pred x y := by
    intro x y u v xx yy t ht
    obtain ⟨inRange,r,s,hrs,h1,h2,eq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨inRange,r,s,hrs,xx.trans_lt h1,h2.trans yy,eq⟩
  let f (x : R) (y : C) : Fin U :=
    if e : E x y then ⟨(pred x y).card,(small x y e).trans_le cap⟩ else ⟨0,posU⟩
  have val : ∀ x y, E x y → (f x y).val = (pred x y).card := by
    intro x y he
    simp [f, he]
  have ix : Function.Injective X := fun _ _ e => Sum.inl.inj (inj e)
  have iy : Function.Injective Y := fun _ _ e => Sum.inr.inj (inj e)
  refine ⟨⟨X,Y,ix,iy,f,?_,?_⟩, ?_⟩
  · intro x y v hy hv hlt
    change (f x y).val ≤ (f x v).val
    rw [val x y hy, val x v hv]
    exact card_le_card (sub x v x y le_rfl hlt)
  · intro u v x y huv hxy yy eq
    by_contra! xx
    have proper : pred u v ⊂ pred x y := by
      refine ⟨sub x y u v xx.le yy, fun reverse => missing u v huv (reverse ?_)⟩
      exact mem_filter.mpr ⟨mem_range.mpr (bound u v huv), u,v,huv,xx,yy,rfl⟩
    have := card_lt_card proper
    rw [← val u v huv, ← val x y hxy, eq] at this
    exact lt_irrefl _ this
  · intro x y he
    change (f x y).val < 2*q
    rw [val x y he]
    exact small x y he

theorem lower (rich : Rich E U n) (posU : 0 < U) (cap : n ≤ U)
    (h : Layout E q) : n ≤ 2*q := by
  by_contra! bad
  obtain ⟨o, ho⟩ := rankLayout h posU (by omega)
  obtain ⟨y,S,hs,hit⟩ := rich o (fun _ => ⟨0,posU⟩) (fun _ _ _ => le_rfl)
  let f (t : Fin U) := t.val
  have hi : Function.Injective f := fun _ _ e => Fin.ext e
  have sub : S.image f ⊆ range (2*q) := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨x,v,he,_,rfl⟩ := hit t ht
    exact mem_range.mpr (ho x v he)
  have := card_le_card sub
  rw [card_image_of_injective _ hi, card_range] at this
  omega

end QueuePower
