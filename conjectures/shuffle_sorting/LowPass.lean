import conjectures.shuffle_sorting.Low

/-! The lower bound of Plaxton and Suel, part 2: one pass. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- The item on the side `b` of a box. -/
def sideG {α : Type} [LinearOrder α] (o : Op) (b : Bool) (p q : α) : α := if b then (o.out (p, q)).2 else (o.out (p, q)).1

/-- The boxes of one pass, the lowest bit at the end. -/
def OpsL : ℕ → Type
  | 0 => Unit
  | k + 1 => (Bool → OpsL k) × (V k → Op)

/-- One pass: first the high bits, separately for both values of the lowest bit, and then the lowest bit. -/
def gbL : (k : ℕ) → OpsL k → Nk (V k) (V k)
  | 0, _, _, _, x => x
  | k + 1, o, α, _, x => fun v => sideG (o.2 (Fin.tail v)) (v 0)
      (gbL k (o.1 false) α (fun u => x (Fin.cons false u)) (Fin.tail v)) (gbL k (o.1 true) α (fun u => x (Fin.cons true u)) (Fin.tail v))

lemma sideG_map {α β : Type} [LinearOrder α] [LinearOrder β] (g : α → β) (hg : Monotone g) (o : Op) (b : Bool) (p q : α) :
    sideG o b (g p) (g q) = g (sideG o b p q) := by
  cases o <;> cases b <;> simp [sideG, Op.out, hg.map_min, hg.map_max]

lemma sideG_or {α : Type} [LinearOrder α] (o : Op) (b : Bool) (p q : α) :
    (sideG o b p q = p ∧ sideG o (!b) p q = q) ∨ (sideG o b p q = q ∧ sideG o (!b) p q = p) := by
  rcases le_total p q with h | h <;> cases o <;> cases b <;> simp [sideG, Op.out, h]

lemma gbL_good : ∀ (k : ℕ) (o : OpsL k), Good (gbL k o)
  | 0, _ => ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ h => h⟩
  | k + 1, o => by
    have ih := fun b => gbL_good k (o.1 b)
    refine ⟨fun α β _ _ g hg x => ?_, fun α _ x hx => ?_⟩
    · funext v
      simp only [gbL, Function.comp]
      rw [← sideG_map g hg]
      congr 1
      · exact congrFun ((ih false).nat α β g hg _) _
      · exact congrFun ((ih true).nat α β g hg _) _
    · have h0 := (ih false).inj α (fun u => x (Fin.cons false u)) (fun a b h => by simpa using hx h)
      have h1 := (ih true).inj α (fun u => x (Fin.cons true u)) (fun a b h => by simpa using hx h)
      have h01 : ∀ a b, gbL k (o.1 false) α (fun u => x (Fin.cons false u)) a ≠ gbL k (o.1 true) α (fun u => x (Fin.cons true u)) b := by
        intro a b h
        obtain ⟨w, hw⟩ := (ih false).mem (fun u => x (Fin.cons false u)) a
        obtain ⟨w', hw'⟩ := (ih true).mem (fun u => x (Fin.cons true u)) b
        rw [← hw, ← hw'] at h
        have := congrFun (hx h) 0
        simp at this
      intro v v' h
      simp only [gbL] at h
      have ht : Fin.tail v = Fin.tail v' := by
        rcases sideG_or (o.2 (Fin.tail v)) (v 0) (gbL k (o.1 false) α (fun u => x (Fin.cons false u)) (Fin.tail v))
          (gbL k (o.1 true) α (fun u => x (Fin.cons true u)) (Fin.tail v)) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases sideG_or (o.2 (Fin.tail v')) (v' 0) (gbL k (o.1 false) α (fun u => x (Fin.cons false u)) (Fin.tail v'))
          (gbL k (o.1 true) α (fun u => x (Fin.cons true u)) (Fin.tail v')) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] at h
        · exact h0 h
        · exact absurd h (h01 _ _)
        · exact absurd h.symm (h01 _ _)
        · exact h1 h
      rw [← ht] at h
      have hb : v 0 = v' 0 := by
        by_contra hne
        have hb' : v' 0 = !v 0 := by cases h1 : v 0 <;> cases h2 : v' 0 <;> simp_all
        rw [hb'] at h
        rcases sideG_or (o.2 (Fin.tail v)) (v 0) (gbL k (o.1 false) α (fun u => x (Fin.cons false u)) (Fin.tail v))
          (gbL k (o.1 true) α (fun u => x (Fin.cons true u)) (Fin.tail v)) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at h
        · exact h01 _ _ h
        · exact h01 _ _ h.symm
      rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail v', ht, hb]

/-- Where a box sends the item from the side `c`, if the labels of the two items differ. -/
def goes {Λ : Type} [LinearOrder Λ] (o : Op) (c : Bool) (a b : Λ) : Bool :=
  match o with
  | .keep => c
  | .swap => !c
  | .minmax => if a < b then c else !c
  | .maxmin => if a < b then !c else c

lemma sideG_goes_false {Λ β : Type} [LinearOrder Λ] [LinearOrder β] (o : Op) {a b : Λ} {p q : β} (hne : a ≠ b) (h1 : a < b → p < q) (h2 : b < a → q < p) :
    sideG o (goes o false a b) p q = p := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h3 := (h1 h).le
    cases o <;> simp [sideG, goes, Op.out, h, h3]
  · have h3 := (h2 h).le
    cases o <;> simp [sideG, goes, Op.out, not_lt.2 h.le, h3]

lemma sideG_goes_true {Λ β : Type} [LinearOrder Λ] [LinearOrder β] (o : Op) {a b : Λ} {p q : β} (hne : a ≠ b) (h1 : a < b → p < q) (h2 : b < a → q < p) :
    sideG o (goes o true a b) p q = q := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h3 := (h1 h).le
    cases o <;> simp [sideG, goes, Op.out, h, h3]
  · have h3 := (h2 h).le
    cases o <;> simp [sideG, goes, Op.out, not_lt.2 h.le, h3]

/-- Two halves whose items with the label `μ` never meet. -/
lemma Route.join {k : ℕ} (o : OpsL (k + 1)) {Λ : Type} [LinearOrder Λ] (q : V (k + 1) → Λ) (μ : Λ) (π0 π1 : V k → V k)
    (h0 : Route (gbL k (o.1 false)) (fun u => q (Fin.cons false u)) μ π0) (h1 : Route (gbL k (o.1 true)) (fun u => q (Fin.cons true u)) μ π1)
    (hno : ∀ v, ¬ (gbL k (o.1 false) Λ (fun u => q (Fin.cons false u)) v = μ ∧ gbL k (o.1 true) Λ (fun u => q (Fin.cons true u)) v = μ)) :
    ∃ π, Route (gbL (k + 1) o) q μ π := by
  let A : V k → Λ := gbL k (o.1 false) Λ (fun u => q (Fin.cons false u))
  let B : V k → Λ := gbL k (o.1 true) Λ (fun u => q (Fin.cons true u))
  let π : V (k + 1) → V (k + 1) := fun w =>
    let v := if w 0 then π1 (Fin.tail w) else π0 (Fin.tail w)
    Fin.cons (goes (o.2 v) (w 0) (A v) (B v)) v
  refine ⟨π, fun β _ x hx w hw => ?_⟩
  have g0 := gbL_good k (o.1 false)
  have g1 := gbL_good k (o.1 true)
  have r0 : Ref (fun u => q (Fin.cons false u)) (fun u => x (Fin.cons false u)) := fun u v h => hx _ _ h
  have r1 : Ref (fun u => q (Fin.cons true u)) (fun u => x (Fin.cons true u)) := fun u v h => hx _ _ h
  obtain ⟨b, u, rfl⟩ : ∃ (b : Bool) (u : V k), w = Fin.cons b u := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  cases b
  · have e1 : A (π0 u) = μ := by rw [← hw]; exact h0 Λ _ (Ref.refl _) u hw
    have e2 : gbL k (o.1 false) β (fun u => x (Fin.cons false u)) (π0 u) = x (Fin.cons false u) := h0 β _ r0 u hw
    have e3 : B (π0 u) ≠ μ := fun h => hno _ ⟨e1, h⟩
    simp only [π, gbL, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false]
    rw [sideG_goes_false (o.2 (π0 u)) (by rw [e1]; exact e3.symm)]
    · exact e2
    · intro h
      rw [e2]
      exact g1.above (q := fun u => q (Fin.cons true u)) _ μ _ (fun u' hu' => hx _ _ (by rw [hw]; exact hu')) _ (by rw [← e1]; exact h)
    · intro h
      rw [e2]
      exact g1.below (q := fun u => q (Fin.cons true u)) _ μ _ (fun u' hu' => hx _ _ (by rw [hw]; exact hu')) _ (by rw [← e1]; exact h)
  · have e1 : B (π1 u) = μ := by rw [← hw]; exact h1 Λ _ (Ref.refl _) u hw
    have e2 : gbL k (o.1 true) β (fun u => x (Fin.cons true u)) (π1 u) = x (Fin.cons true u) := h1 β _ r1 u hw
    have e3 : A (π1 u) ≠ μ := fun h => hno _ ⟨h, e1⟩
    simp only [π, gbL, Fin.cons_zero, Fin.tail_cons, ite_true]
    rw [sideG_goes_true (o.2 (π1 u)) (by rw [e1]; exact e3)]
    · exact e2
    · intro h
      rw [e2]
      exact g0.below (q := fun u => q (Fin.cons false u)) _ μ _ (fun u' hu' => hx _ _ (by rw [hw]; exact hu')) _ (by rw [← e1]; exact h)
    · intro h
      rw [e2]
      exact g0.above (q := fun u => q (Fin.cons false u)) _ μ _ (fun u' hu' => hx _ _ (by rw [hw]; exact hu')) _ (by rw [← e1]; exact h)

end ShuffleSort
