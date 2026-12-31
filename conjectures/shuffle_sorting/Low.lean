import conjectures.shuffle_sorting.Bf
import conjectures.shuffle_sorting.Statement

/-! The lower bound of Plaxton and Suel, part 1: items whose way through a network is known in advance. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- Something that moves the items of any linear order. -/
abbrev Nk (W W' : Type) := ∀ (α : Type) [LinearOrder α], (W → α) → W' → α

variable {W W' W'' : Type}

/-- What we use of a comparator network. -/
structure Good (F : Nk W W') : Prop where
  nat : ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (g : α → β), Monotone g → ∀ x : W → α, F β (g ∘ x) = g ∘ F α x
  inj : ∀ (α : Type) [LinearOrder α] (x : W → α), Function.Injective x → Function.Injective (F α x)

lemma Good.comp {F : Nk W W'} {G : Nk W' W''} (hF : Good F) (hG : Good G) : Good (fun α _ x => G α (F α x)) where
  nat α β _ _ g hg x := by rw [hF.nat α β g hg, hG.nat α β g hg]
  inj α _ x hx := hG.inj α _ (hF.inj α x hx)

lemma Good.mem {F : Nk W W'} (hF : Good F) {α : Type} [LinearOrder α] (x : W → α) (v : W') : ∃ w, x w = F α x v := by
  by_contra hcon
  push_neg at hcon
  have h1 := congrFun (hF.nat α Bool (fun a => decide (F α x v ≤ a)) (fun a b hab => by
    by_cases h : F α x v ≤ a
    · simp [h, h.trans hab]
    · simp [h]) x) v
  have h2 := congrFun (hF.nat α Bool (fun a => decide (F α x v < a)) (fun a b hab => by
    by_cases h : F α x v < a
    · simp [h, h.trans_le hab]
    · simp [h]) x) v
  have h3 : (fun a => decide (F α x v ≤ a)) ∘ x = (fun a => decide (F α x v < a)) ∘ x := by
    funext w
    simp only [Function.comp, decide_eq_decide]
    exact ⟨fun h => lt_of_le_of_ne h fun h' => hcon w h'.symm, le_of_lt⟩
  rw [h3, h2] at h1
  simp at h1

lemma Good.mono {F : Nk W W'} (hF : Good F) {x y : W → Bool} (h : ∀ w, x w = true → y w = true) (v : W') (hv : F Bool x v = true) : F Bool y v = true := by
  let z : W → ℕ := fun w => if x w = true then 2 else if y w = true then 1 else 0
  have m : ∀ n : ℕ, Monotone fun a : ℕ => decide (n ≤ a) := fun n a b hab => by
    by_cases h : n ≤ a
    · simp [h, h.trans hab]
    · simp [h]
  have e1 : x = (fun a : ℕ => decide (2 ≤ a)) ∘ z := by
    funext w; have := h w; simp only [z, Function.comp]
    by_cases hx : x w = true <;> by_cases hy : y w = true <;> first | exact absurd (this hx) hy | simp [hx, hy]
  have e2 : y = (fun a : ℕ => decide (1 ≤ a)) ∘ z := by
    funext w; have := h w; simp only [z, Function.comp]
    by_cases hx : x w = true <;> by_cases hy : y w = true <;> first | exact absurd (this hx) hy | simp [hx, hy]
  rw [e1, hF.nat ℕ Bool _ (m 2)] at hv
  rw [e2, hF.nat ℕ Bool _ (m 1)]
  simp only [Function.comp, decide_eq_true_eq] at hv ⊢
  omega

lemma Good.above {F : Nk W W'} (hF : Good F) {Λ β : Type} [LinearOrder Λ] [LinearOrder β] (q : W → Λ) (x : W → β) (μ : Λ) (y : β)
    (h : ∀ u, μ < q u → y < x u) (v : W') (hv : μ < F Λ q v) : y < F β x v := by
  have m : ∀ (γ : Type) [LinearOrder γ] (c : γ), Monotone fun a : γ => decide (c < a) := fun γ _ c a b hab => by
    by_cases h : c < a
    · simp [h, h.trans_le hab]
    · simp [h]
  have h1 := hF.mono (x := (fun a => decide (μ < a)) ∘ q) (y := (fun a => decide (y < a)) ∘ x) (fun w hw => by
    simp only [Function.comp, decide_eq_true_eq] at hw ⊢; exact h w hw) v (by rw [hF.nat _ _ _ (m _ _)]; simpa using hv)
  rw [hF.nat _ _ _ (m _ _)] at h1
  simpa using h1

lemma Good.below {F : Nk W W'} (hF : Good F) {Λ β : Type} [LinearOrder Λ] [LinearOrder β] (q : W → Λ) (x : W → β) (μ : Λ) (y : β)
    (h : ∀ u, q u < μ → x u < y) (v : W') (hv : F Λ q v < μ) : F β x v < y := by
  have m : ∀ (γ : Type) [LinearOrder γ] (c : γ), Monotone fun a : γ => decide (c ≤ a) := fun γ _ c a b hab => by
    by_cases h : c ≤ a
    · simp [h, h.trans hab]
    · simp [h]
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := hF.mono (x := (fun a => decide (y ≤ a)) ∘ x) (y := (fun a => decide (μ ≤ a)) ∘ q) (fun w hw => by
    simp only [Function.comp, decide_eq_true_eq] at hw ⊢
    by_contra h2
    exact absurd hw (not_le.2 (h w (not_le.1 h2)))) v (by rw [hF.nat _ _ _ (m _ _)]; simpa using hcon)
  rw [hF.nat _ _ _ (m _ _)] at h1
  simp only [Function.comp, decide_eq_true_eq] at h1
  exact absurd hv (not_lt.2 h1)

/-- `x` keeps every strict inequality of the pattern `q`. -/
def Ref {Λ β : Type} [LinearOrder Λ] [LinearOrder β] (q : W → Λ) (x : W → β) : Prop := ∀ u v, q u < q v → x u < x v

lemma Ref.refl {Λ : Type} [LinearOrder Λ] (q : W → Λ) : Ref q q := fun _ _ h => h

lemma Ref.trans {Λ β γ : Type} [LinearOrder Λ] [LinearOrder β] [LinearOrder γ] {q : W → Λ} {x : W → β} {y : W → γ} (h : Ref q x) (h' : Ref x y) : Ref q y :=
  fun u v huv => h' u v (h u v huv)

lemma Ref.of_mono {Λ β : Type} [LinearOrder Λ] [LinearOrder β] (g : β → Λ) (hg : Monotone g) (x : W → β) : Ref (g ∘ x) x := fun u v h => by
  by_contra h'
  exact absurd h (not_lt.2 (hg (not_lt.1 h')))

/-- A network keeps the relation. -/
lemma Good.ref {F : Nk W W'} (hF : Good F) {Λ β : Type} [LinearOrder Λ] [LinearOrder β] {q : W → Λ} {x : W → β} (h : Ref q x) : Ref (F Λ q) (F β x) := by
  intro u v huv
  -- all items with a label at least that of `v` are above all the others
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨w, hw⟩ := hF.mem x u
  by_cases h1 : q w < F Λ q v
  · have := hF.above (q := q) (x := x) (q w) (x w) (fun u' hu' => h _ _ hu') v h1
    rw [hw] at this
    exact absurd hcon (not_le.2 this)
  · have := hF.below (q := q) (x := x) (q w) (x w) (fun u' hu' => h _ _ hu') u (huv.trans_le (not_lt.1 h1))
    rw [hw] at this
    exact lt_irrefl _ this

/-- The items with the label `μ` go to places that are known in advance. -/
def Route (F : Nk W W') {Λ : Type} [LinearOrder Λ] (q : W → Λ) (μ : Λ) (π : W → W') : Prop :=
  ∀ (β : Type) [LinearOrder β] (x : W → β), Ref q x → ∀ w, q w = μ → F β x (π w) = x w

lemma Route.refine {F : Nk W W'} {Λ Λ' : Type} [LinearOrder Λ] [LinearOrder Λ'] {q : W → Λ} {q' : W → Λ'} {μ : Λ} {μ' : Λ'} {π : W → W'}
    (h : Route F q μ π) (hr : Ref q q') (hc : ∀ w, q' w = μ' → q w = μ) : Route F q' μ' π :=
  fun β _ x hx w hw => h β x (hr.trans hx) w (hc w hw)

/-- Every place with the label `μ` is one of them. -/
lemma Route.onto {F : Nk W W'} (hF : Good F) {Λ : Type} [LinearOrder Λ] {q : W → Λ} {μ : Λ} {π : W → W'} (h : Route F q μ π)
    (t : W → ℕ) (ht : Function.Injective t) (v : W') (hv : F Λ q v = μ) : ∃ w, q w = μ ∧ π w = v := by
  let x : W → Λ ×ₗ ℕ := fun w => toLex (q w, t w)
  have hx : Function.Injective x := fun a b hab => ht (by simpa [x] using congrArg (fun p => (ofLex p).2) hab)
  have e1 : (fun p : Λ ×ₗ ℕ => (ofLex p).1) ∘ x = q := rfl
  have m1 : Monotone fun p : Λ ×ₗ ℕ => (ofLex p).1 := fun _ _ h => Prod.Lex.monotone_fst _ _ h
  obtain ⟨w, hw⟩ := hF.mem x v
  have h1 := congrFun (hF.nat _ _ _ m1 x) v
  rw [e1, hv] at h1
  have h2 : q w = μ := by rw [h1]; simp only [Function.comp, ← hw, x]; rfl
  refine ⟨w, h2, hF.inj _ x hx ?_⟩
  rw [h _ x (by rw [← e1]; exact Ref.of_mono _ m1 x) w h2, hw]

lemma Route.inj {F : Nk W W'} {Λ : Type} [LinearOrder Λ] {q : W → Λ} {μ : Λ} {π : W → W'} (h : Route F q μ π)
    (t : W → ℕ) (ht : Function.Injective t) {a b : W} (ha : q a = μ) (hb : q b = μ) (hab : π a = π b) : a = b := by
  let x : W → Λ ×ₗ ℕ := fun w => toLex (q w, t w)
  have e1 : (fun p : Λ ×ₗ ℕ => (ofLex p).1) ∘ x = q := rfl
  have m1 : Monotone fun p : Λ ×ₗ ℕ => (ofLex p).1 := fun _ _ h => Prod.Lex.monotone_fst _ _ h
  have hr : Ref q x := by rw [← e1]; exact Ref.of_mono _ m1 x
  have h1 := h _ x hr a ha
  have h2 := h _ x hr b hb
  rw [hab, h2] at h1
  exact ht (by simpa [x] using congrArg (fun p => (ofLex p).2) h1.symm)

/-- Only the comparisons with the label `μ` matter. -/
lemma Route.coarse {F : Nk W W'} (hF : Good F) {Λ : Type} [LinearOrder Λ] {q : W → Λ} {μ : Λ} {π : W → W'} (h : Route F q μ π)
    {β : Type} [LinearOrder β] (x : W → β) (w : W) (hw : q w = μ) (hlo : ∀ u, q u < μ → x u < x w) (hhi : ∀ u, μ < q u → x w < x u) :
    F β x (π w) = x w := by
  let z : W → Λ ×ₗ β := fun w => toLex (q w, x w)
  have e1 : (fun p : Λ ×ₗ β => (ofLex p).1) ∘ z = q := rfl
  have m1 : Monotone fun p : Λ ×ₗ β => (ofLex p).1 := fun _ _ h => Prod.Lex.monotone_fst _ _ h
  have h1 := h _ z (by rw [← e1]; exact Ref.of_mono _ m1 z) w hw
  refine le_antisymm ?_ ?_
  · by_contra hcon
    have := hF.above (q := x) (x := z) (x w) (z w) (fun u hu => ?_) (π w) (not_le.1 hcon)
    · rw [h1] at this; exact lt_irrefl _ this
    · rcases lt_trichotomy (q u) μ with h2 | h2 | h2
      · exact absurd hu (not_lt.2 (hlo u h2).le)
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hw, h2], hu⟩)
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by rw [hw]; exact h2))
  · by_contra hcon
    have := hF.below (q := x) (x := z) (x w) (z w) (fun u hu => ?_) (π w) (not_le.1 hcon)
    · rw [h1] at this; exact lt_irrefl _ this
    · rcases lt_trichotomy (q u) μ with h2 | h2 | h2
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by rw [hw]; exact h2))
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hw, h2], hu⟩)
      · exact absurd hu (not_lt.2 (hhi u h2).le)

end ShuffleSort
