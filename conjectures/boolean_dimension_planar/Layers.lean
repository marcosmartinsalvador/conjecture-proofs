import conjectures.boolean_dimension_planar.Glue
import conjectures.boolean_dimension_planar.Hub
import conjectures.boolean_dimension_planar.Zero

/-!
The layers of a finite order: start with one lowest element of every component, go up, down, up, ...
Turn the covers so that all lead outward. Then everything is reached from one new vertex.
-/

namespace BDP

open Classical

universe u

variable {α : Type u} [Fintype α] [PartialOrder α]

/-- one lowest element in every component -/
theorem exists_rt (α : Type u) [Fintype α] [PartialOrder α] :
    ∃ rt : α → α, (∀ u v, u ≤ v → rt u = rt v) ∧ (∀ v, rt (rt v) = rt v) ∧
      (∀ v w, w ≤ rt v → w = rt v) ∧ ∀ v, Relation.EqvGen (· ≤ ·) (rt v) v := by
  let s : Setoid α := Relation.EqvGen.setoid (· ≤ ·)
  have h : ∀ q : Quotient s, ∃ m : α, Quotient.mk s m = q ∧ ∀ w, w ≤ m → w = m := by
    intro q
    obtain ⟨a, rfl⟩ := q.exists_rep
    obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := α)).has_min {w | w ≤ a} ⟨a, le_rfl⟩
    refine ⟨m, Quotient.sound (Relation.EqvGen.rel _ _ hm), fun w hw => ?_⟩
    by_contra hne
    exact hmin w (hw.trans hm) (lt_of_le_of_ne hw hne)
  choose g g1 g2 using h
  refine ⟨fun v => g (Quotient.mk s v), fun u v huv => ?_, fun v => ?_, fun v => g2 _, fun v => ?_⟩
  · beta_reduce; rw [Quotient.sound (s := s) (Relation.EqvGen.rel _ _ huv)]
  · beta_reduce; rw [g1]
  · exact Quotient.exact (g1 (Quotient.mk s v))

/-- up, down, up, ... from `Z` -/
def Ly (Z : α → Prop) : ℕ → α → Prop
  | 0 => Z
  | i + 1 => fun v => if Even i then ∃ w, Ly Z i w ∧ w ≤ v else ∃ w, Ly Z i w ∧ v ≤ w

/-- the facts about the number of the layer -/
structure LL (rt : α → α) (lam : α → ℕ) : Prop where
  z : ∀ v, lam v = 0 ↔ rt v = v
  dn : ∀ u v, u ≤ v → Even (lam v) → lam u ≤ lam v
  up : ∀ u v, u ≤ v → ¬ Even (lam u) → lam v ≤ lam u
  nx : ∀ u v, u ≤ v → lam v ≤ lam u + 1 ∧ lam u ≤ lam v + 1
  ed : ∀ v, 0 < lam v → ∃ w, lam w < lam v ∧ (Even (lam v) → v ≤ w) ∧ (¬ Even (lam v) → w ≤ v)

theorem exists_lam (α : Type u) [Fintype α] [PartialOrder α] :
    ∃ (rt : α → α) (lam : α → ℕ), (∀ u v, u ≤ v → rt u = rt v) ∧ LL rt lam := by
  obtain ⟨rt, r1, r2, r3, r4⟩ := exists_rt α
  let U := Ly (fun v => rt v = v)
  have dn : ∀ i u v, Even i → u ≤ v → U i v → U i u := by
    intro i u v hi huv h
    cases i with
    | zero =>
      have h : rt v = v := h
      have := r3 v u (by rw [h]; exact huv)
      rw [h] at this; rw [this]; exact h
    | succ k =>
      have hk : ¬ Even k := by rw [Nat.even_add_one] at hi; exact hi
      have h : if Even k then ∃ w, U k w ∧ w ≤ v else ∃ w, U k w ∧ v ≤ w := h
      rw [ite_eq_right hk] at h
      obtain ⟨w, h1, h2⟩ := h
      show if Even k then ∃ w, U k w ∧ w ≤ u else ∃ w, U k w ∧ u ≤ w
      rw [ite_eq_right hk]; exact ⟨w, h1, huv.trans h2⟩
  have up : ∀ i u v, ¬ Even i → u ≤ v → U i u → U i v := by
    intro i u v hi huv h
    cases i with
    | zero => exact absurd (by decide) hi
    | succ k =>
      have hk : Even k := by rw [Nat.even_add_one, not_not] at hi; exact hi
      have h : if Even k then ∃ w, U k w ∧ w ≤ u else ∃ w, U k w ∧ u ≤ w := h
      rw [ite_eq_left hk] at h
      obtain ⟨w, h1, h2⟩ := h
      show if Even k then ∃ w, U k w ∧ w ≤ v else ∃ w, U k w ∧ v ≤ w
      rw [ite_eq_left hk]; exact ⟨w, h1, h2.trans huv⟩
  have s1 : ∀ i u v, u ≤ v → U i u → Even i → U (i + 1) v := by
    intro i u v huv h hi
    show if Even i then ∃ w, U i w ∧ w ≤ v else ∃ w, U i w ∧ v ≤ w
    rw [ite_eq_left hi]; exact ⟨u, h, huv⟩
  have s2 : ∀ i u v, u ≤ v → U i v → ¬ Even i → U (i + 1) u := by
    intro i u v huv h hi
    show if Even i then ∃ w, U i w ∧ w ≤ u else ∃ w, U i w ∧ u ≤ w
    rw [ite_eq_right hi]; exact ⟨v, h, huv⟩
  have ex : ∀ v, ∃ i, U i v := by
    intro v
    have key : ∀ a b, Relation.EqvGen (· ≤ ·) a b → ((∃ i, U i a) ↔ ∃ i, U i b) := by
      intro a b h
      induction h with
      | rel u v h =>
        constructor
        · rintro ⟨i, hi⟩
          by_cases e : Even i
          · exact ⟨_, s1 i u v h hi e⟩
          · exact ⟨i, up i u v e h hi⟩
        · rintro ⟨i, hi⟩
          by_cases e : Even i
          · exact ⟨i, dn i u v e h hi⟩
          · exact ⟨_, s2 i u v h hi e⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key _ _ (r4 v)).1 ⟨0, r2 v⟩
  have sp : ∀ v, U (Nat.find (ex v)) v := fun v => Nat.find_spec (ex v)
  have mi : ∀ v i, U i v → Nat.find (ex v) ≤ i := fun v i h => Nat.find_min' (ex v) h
  refine ⟨rt, fun v => Nat.find (ex v), r1, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro h; have := sp v; beta_reduce at h; rw [h] at this; exact this
    · intro h; have := mi v 0 h; beta_reduce; omega
  · intro u v h e; exact mi _ _ (dn _ _ _ e h (sp v))
  · intro u v h e; exact mi _ _ (up _ _ _ e h (sp u))
  · intro u v h
    constructor
    · by_cases e : Even (Nat.find (ex u))
      · exact mi _ _ (s1 _ _ _ h (sp u) e)
      · exact (mi _ _ (up _ _ _ e h (sp u))).trans (Nat.le_succ _)
    · by_cases e : Even (Nat.find (ex v))
      · exact (mi _ _ (dn _ _ _ e h (sp v))).trans (Nat.le_succ _)
      · exact mi _ _ (s2 _ _ _ h (sp v) e)
  · intro v h
    beta_reduce at *
    obtain ⟨k, hk⟩ : ∃ k, Nat.find (ex v) = k + 1 := ⟨Nat.find (ex v) - 1, by omega⟩
    have h1 := sp v
    rw [hk] at h1 ⊢
    have h1 : if Even k then ∃ w, U k w ∧ w ≤ v else ∃ w, U k w ∧ v ≤ w := h1
    by_cases e : Even k
    · rw [ite_eq_left e] at h1
      obtain ⟨w, h2, h3⟩ := h1
      exact ⟨w, by have := mi w k h2; omega, fun q => absurd e (by rw [Nat.even_add_one] at q; exact q), fun _ => h3⟩
    · rw [ite_eq_right e] at h1
      obtain ⟨w, h2, h3⟩ := h1
      exact ⟨w, by have := mi w k h2; omega, fun _ => h3, fun q => absurd (by rw [Nat.even_add_one]; exact e) q⟩

/-- the covers, turned outward, and the edges from the new vertex -/
def GE (rt : α → α) (lam : α → ℕ) : Option α → Option α → Prop
  | none, some z => rt z = z
  | some u, some v => lam u ≤ lam v ∧ ((Even (lam v) ∧ v ⋖ u) ∨ (¬ Even (lam v) ∧ u ⋖ v))
  | _, none => False

variable {rt : α → α} {lam : α → ℕ}

theorem GE_none {x : Option α} (h : Reach (GE rt lam) x none) : x = none := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨y, -, h⟩
  · exact h.symm
  · cases y <;> exact h.elim

theorem GE_some {x y : Option α} (h : Reach (GE rt lam) x y) : ∀ u v, x = some u → y = some v →
    lam u ≤ lam v ∧ (lam u = lam v → (Even (lam v) → v ≤ u) ∧ (¬ Even (lam v) → u ≤ v)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro u v h1 h2
    have : u = v := by rw [h1] at h2; simpa using h2
    subst this; exact ⟨le_rfl, fun _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩
  | @head x z h _ ih =>
    intro u v h1 h2
    subst h1
    match z, h, ih with
    | some w, h, ih =>
      obtain ⟨i1, i2⟩ := ih w v rfl h2
      obtain ⟨h3, h4⟩ : lam u ≤ lam w ∧ ((Even (lam w) ∧ w ⋖ u) ∨ (¬ Even (lam w) ∧ u ⋖ w)) := h
      refine ⟨h3.trans i1, fun e => ?_⟩
      have e1 : lam w = lam v := by omega
      obtain ⟨j1, j2⟩ := i2 e1
      rw [e1] at h4
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rcases h4 with ⟨-, q⟩ | ⟨q, -⟩
        · exact (j1 k).trans q.le
        · exact absurd k q
      · rcases h4 with ⟨q, -⟩ | ⟨-, q⟩
        · exact absurd q k
        · exact q.le.trans (j2 k)

/-- inside one layer -/
theorem LL.mid (H : LL rt lam) {x w y : α} (h1 : x ≤ w) (h2 : w ≤ y) (e : lam x = lam y) : lam w = lam x := by
  apply le_antisymm
  · by_cases k : Even (lam x)
    · rw [e]; exact H.dn _ _ h2 (by rw [← e]; exact k)
    · exact H.up _ _ h1 k
  · by_cases k : Even (lam w)
    · exact H.dn _ _ h1 k
    · rw [e]; exact H.up _ _ h2 k

theorem LL.same (H : LL rt lam) {x y : α} (e : lam x = lam y) :
    x ≤ y ↔ (Even (lam x) ∧ Reach (GE rt lam) (some y) (some x)) ∨
      (¬ Even (lam x) ∧ Reach (GE rt lam) (some x) (some y)) := by
  constructor
  · intro h
    have h' := (reach_covBy x y).2 h
    induction h' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      by_cases k : Even (lam y)
      · exact Or.inl ⟨k, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨k, Relation.ReflTransGen.refl⟩
    | @head x w h1 h2 ih =>
      have h2' := (reach_covBy w y).1 h2
      have e1 := H.mid h1.le h2' e
      have := ih (e1.trans e) h2'
      rw [e1] at this
      rcases this with ⟨k, r⟩ | ⟨k, r⟩
      · exact Or.inl ⟨k, r.tail (show GE rt lam (some w) (some x) from ⟨e1.le, Or.inl ⟨k, h1⟩⟩)⟩
      · exact Or.inr ⟨k, Relation.ReflTransGen.head
          (show GE rt lam (some x) (some w) from ⟨e1.ge, Or.inr ⟨by rw [e1]; exact k, h1⟩⟩) r⟩
  · rintro (⟨k, r⟩ | ⟨k, r⟩)
    · exact ((GE_some r y x rfl rfl).2 e.symm).1 k
    · exact ((GE_some r x y rfl rfl).2 e).2 (by rw [← e]; exact k)

theorem LL.dig (H : LL rt lam) {P : PMap (Option α)} (hP : ∀ x y, GE rt lam x y → P.adj x y) :
    Dig P (GE rt lam) none := by
  refine ⟨hP, ?_, ?_, ?_⟩
  · rintro (_ | u) h
    · exact h.elim
    · rcases h.2 with ⟨-, q⟩ | ⟨-, q⟩ <;> exact lt_irrefl _ q.lt
  · intro a b h1 h2
    cases b with
    | none => exact GE_none h1
    | some v =>
      cases a with
      | none => exact (GE_none h2).symm
      | some u =>
        obtain ⟨a1, a2⟩ := GE_some h1 u v rfl rfl
        obtain ⟨b1, b2⟩ := GE_some h2 v u rfl rfl
        have e : lam u = lam v := by omega
        by_cases k : Even (lam v)
        · rw [le_antisymm ((b2 e.symm).1 (by rw [e]; exact k)) ((a2 e).1 k)]
        · rw [le_antisymm ((a2 e).2 k) ((b2 e.symm).2 (by rw [e]; exact k))]
  · have main : ∀ n v, lam v = n → Reach (GE rt lam) none (some v) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          exact Relation.ReflTransGen.single (show GE rt lam none (some v) from (H.z v).1 hv)
        obtain ⟨w, w1, w2, w3⟩ := H.ed v (by omega)
        have rw' := ih _ (by omega) w rfl
        by_cases k : Even (lam v)
        · have h := (reach_covBy v w).2 (w2 k)
          have gen : ∀ x, Reach (fun x y : α => x ⋖ y) x w → Reach (GE rt lam) none (some x) := by
            intro x hx
            induction hx using Relation.ReflTransGen.head_induction_on with
            | refl => exact rw'
            | @head x y h1 h2 ihx =>
              have a1 := (H.nx _ _ ((reach_covBy y w).1 h2)).2
              have a2 := (H.nx _ _ (h1.le.trans ((reach_covBy y w).1 h2))).2
              rcases Nat.lt_or_ge (lam x) n with q | q
              · exact ih _ q x rfl
              · have e : lam x = lam v := by omega
                exact ihx.tail (show GE rt lam (some y) (some x) from
                  ⟨by omega, Or.inl ⟨by rw [e]; exact k, h1⟩⟩)
          exact gen v h
        · have h := (reach_covBy w v).2 (w3 k)
          have gen : ∀ x, Reach (fun x y : α => x ⋖ y) w x → Reach (GE rt lam) none (some x) := by
            intro x hx
            induction hx with
            | refl => exact rw'
            | @tail y x h1 h2 ihx =>
              have a1 := (H.nx _ _ ((reach_covBy w y).1 h1)).1
              have a2 := (H.nx _ _ (((reach_covBy w y).1 h1).trans h2.le)).1
              rcases Nat.lt_or_ge (lam x) n with q | q
              · exact ih _ q x rfl
              · have e : lam x = lam v := by omega
                exact ihx.tail (show GE rt lam (some y) (some x) from
                  ⟨by omega, Or.inr ⟨by rw [e]; exact k, h2⟩⟩)
          exact gen v h
    rintro (_ | v)
    · exact Relation.ReflTransGen.refl
    · exact main _ v rfl

/-- everything before layer `k` -/
def Bf (lam : α → ℕ) (k : ℕ) : Option α → Prop
  | none => True
  | some v => lam v < k

theorem Bf_closed (k : ℕ) : ∀ u v, GE rt lam u v → Bf lam k v → Bf lam k u := by
  rintro (_ | u) (_ | v) h h'
  · trivial
  · trivial
  · exact h.elim
  · have h1 : lam u ≤ lam v := h.1
    have h2 : lam v < k := h'
    show lam u < k
    omega

/-- down from an even layer to the one before -/
theorem LL.cross1 (H : LL rt lam) {x y : α} (e : lam x = lam y + 1) (k : Even (lam x)) :
    x ≤ y ↔ ∃ t, Cn (GE rt lam) (Bf lam (lam x)) (some x) t ∧ Reach (GE rt lam) t (some y) := by
  have ky : ¬ Even (lam y) := by rw [e, Nat.even_add_one] at k; exact k
  constructor
  · intro h
    obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := first_edge (P := fun w => lam w < lam x) ((reach_covBy x y).2 h)
      (by omega) (by omega)
    rw [reach_covBy] at h1 h3
    have a1 := (H.nx _ _ (h2.le.trans h3)).2
    have a2 := (H.nx _ _ (h1.trans h2.le)).2
    have eu : lam x = lam u := by omega
    have ev : lam v = lam y := by omega
    refine ⟨some v, ⟨some u, ⟨⟨by omega, Or.inl ⟨by rw [← eu]; exact k, h2⟩⟩, h5, h4⟩, ?_⟩, ?_⟩
    · rcases (H.same eu).1 h1 with q | q
      · exact q.2
      · exact absurd k q.1
    · rcases (H.same ev).1 h3 with q | q
      · exact absurd q.1 (by rw [ev]; exact ky)
      · exact q.2
  · rintro ⟨t, ⟨a', ⟨h1, h2, h3⟩, h4⟩, h5⟩
    cases a' with
    | none => exact absurd trivial h3
    | some u =>
      have h3 : ¬ lam u < lam x := h3
      obtain ⟨b1, b2⟩ := GE_some h4 u x rfl rfl
      have eu : lam u = lam x := by omega
      cases t with
      | none =>
        have h1 : rt u = u := h1
        have := (H.z u).2 h1; omega
      | some v =>
        have h2 : lam v < lam x := h2
        obtain ⟨c1, c2⟩ := GE_some h5 v y rfl rfl
        rcases h1.2 with ⟨-, q⟩ | ⟨q, -⟩
        · have := (H.nx _ _ q.le).2
          exact (((b2 eu).1 k).trans q.le).trans ((c2 (by omega)).2 ky)
        · exact absurd (by rw [eu]; exact k) q

/-- up from an even layer to the next -/
theorem LL.cross2 (H : LL rt lam) {x y : α} (e : lam y = lam x + 1) (k : Even (lam x)) :
    x ≤ y ↔ ∃ t, Cn (GE rt lam) (Bf lam (lam y)) (some y) t ∧ Reach (GE rt lam) t (some x) := by
  have ky : ¬ Even (lam y) := by rw [e, Nat.even_add_one, not_not]; exact k
  constructor
  · intro h
    obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := first_edge (P := fun w => ¬ lam w < lam y) ((reach_covBy x y).2 h)
      (by omega) (by omega)
    rw [reach_covBy] at h1 h3
    have a1 := (H.nx _ _ (h2.le.trans h3)).1
    have a2 := (H.nx _ _ (h1.trans h2.le)).1
    have eu : lam x = lam u := by beta_reduce at h4 h5; omega
    have ev : lam v = lam y := by beta_reduce at h4 h5; omega
    refine ⟨some u, ⟨some v, ⟨⟨by omega, Or.inr ⟨by rw [ev]; exact ky, h2⟩⟩, not_not.1 h4, h5⟩, ?_⟩, ?_⟩
    · rcases (H.same ev).1 h3 with q | q
      · exact absurd q.1 (by rw [ev]; exact ky)
      · exact q.2
    · rcases (H.same eu).1 h1 with q | q
      · exact q.2
      · exact absurd k q.1
  · rintro ⟨t, ⟨a', ⟨h1, h2, h3⟩, h4⟩, h5⟩
    cases a' with
    | none => exact absurd trivial h3
    | some v =>
      have h3 : ¬ lam v < lam y := h3
      obtain ⟨b1, b2⟩ := GE_some h4 v y rfl rfl
      have ev : lam v = lam y := by omega
      cases t with
      | none =>
        have h1 : rt v = v := h1
        have := (H.z v).2 h1; omega
      | some u =>
        have h2 : lam u < lam y := h2
        obtain ⟨c1, c2⟩ := GE_some h5 u x rfl rfl
        rcases h1.2 with ⟨q, -⟩ | ⟨-, q⟩
        · exact absurd (by rw [← ev]; exact q) ky
        · have := (H.nx _ _ q.le).1
          exact (((c2 (by omega)).1 k).trans q.le).trans ((b2 ev).2 ky)

end BDP
