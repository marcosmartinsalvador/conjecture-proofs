import conjectures.boolean_dimension_planar.Glue
import conjectures.boolean_dimension_planar.Hub
import conjectures.boolean_dimension_planar.Layers

/-!
All layers at once: take one copy of the map for every layer, side by side. So the cost for all
layers together is the cost for one.
-/

namespace BDP

open Classical

universe u

variable {V : Type u} [Fintype V]

/-- copies side by side -/
noncomputable def PMap.copies (P : PMap V) (n : ℕ) : PMap (V × Fin n) where
  adj a b := a.2 = b.2 ∧ P.adj a.1 b.1
  symm := fun _ _ h => ⟨h.1.symm, P.symm _ _ h.2⟩
  M := P.M
  pos a b := P.pos a.1 b.1
  pos_lt := fun _ _ h => P.pos_lt _ _ h.2
  pos_inj := fun _ _ _ h h' e => Prod.ext (P.pos_inj _ _ _ h.2 h'.2 e) (h.1.symm.trans h'.1)
  planar := by
    intro F h1 h2 h3
    have s : ∀ (v : V) (i : Fin n) (C : V → Prop) [DecidablePred C],
        ∑ d : V × Fin n, (if C d.1 then F (v, i) d else 0) = ∑ w, (if C w then F (v, i) (w, i) else 0) := by
      intro v i C _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        rw [h2 (v, i) (w, j) (fun q => hj q.1.symm)]; simp
      · intro q; exact absurd (Finset.mem_univ _) q
    have h : ∀ i : Fin n, ∃ base : V → ZMod 2, ∀ v c, P.adj v c →
        base v + ∑ d, (if P.pos v d < P.pos v c then F (v, i) (d, i) else 0) =
          base c + ∑ d, (if P.pos c d ≤ P.pos c v then F (c, i) (d, i) else 0) := by
      intro i
      refine P.planar (fun u v => F (u, i) (v, i)) (fun _ _ => h1 _ _) (fun u v q => h2 _ _ fun k => q k.2)
        fun v => ?_
      have := s v i (fun _ => True)
      simp only [ite_true] at this
      rw [← this]; exact h3 (v, i)
    choose base hb using h
    refine ⟨fun a => base a.2 a.1, ?_⟩
    rintro ⟨v, i⟩ ⟨c, j⟩ ⟨q1, q2⟩
    have q1 : i = j := q1
    subst q1
    have e1 := s v i (fun w => P.pos v w < P.pos v c)
    have e2 := s c i (fun w => P.pos c w ≤ P.pos c v)
    show base i v + ∑ d : V × Fin n, (if P.pos v d.1 < P.pos v c then F (v, i) d else 0) =
      base i c + ∑ d : V × Fin n, (if P.pos c d.1 ≤ P.pos c v then F (c, i) d else 0)
    rw [e1, e2]; exact hb i v c q2

variable {α : Type u} [Fintype α] [PartialOrder α] {rt : α → α} {lam : α → ℕ} {n : ℕ}

/-- the digraph on the copies -/
def G2 (rt : α → α) (lam : α → ℕ) (n : ℕ) : Option (α × Fin n) → Option (α × Fin n) → Prop
  | none, some z => rt z.1 = z.1
  | some u, some v => u.2 = v.2 ∧ GE rt lam (some u.1) (some v.1)
  | _, none => False

theorem G2_up {u v : α} (i : Fin n) (h : Reach (GE rt lam) (some u) (some v)) :
    Reach (G2 rt lam n) (some (u, i)) (some (v, i)) := by
  have : ∀ x y, Reach (GE rt lam) x y → ∀ u v, x = some u → y = some v →
      Reach (G2 rt lam n) (some (u, i)) (some (v, i)) := by
    intro x y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro u v h1 h2
      have : u = v := by rw [h1] at h2; simpa using h2
      subst this; exact Relation.ReflTransGen.refl
    | @head x z h _ ih =>
      intro u v h1 h2
      subst h1
      match z, h, ih with
      | some w, h, ih =>
        exact Relation.ReflTransGen.head (show G2 rt lam n (some (u, i)) (some (w, i)) from ⟨rfl, h⟩)
          (ih w v rfl h2)
  exact this _ _ h u v rfl rfl

theorem G2_down {x y : Option (α × Fin n)} (h : Reach (G2 rt lam n) x y) :
    Reach (GE rt lam) (x.map Prod.fst) (y.map Prod.fst) := by
  refine Relation.ReflTransGen.lift (Option.map Prod.fst) ?_ _ _ h
  rintro (_ | a) (_ | b) q
  · exact q.elim
  · exact q
  · exact q.elim
  · exact q.2

theorem G2_ix {x y : Option (α × Fin n)} (h : Reach (G2 rt lam n) x y) : ∀ a b, x = some a → y = some b →
    a.2 = b.2 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro a b h1 h2
    have : a = b := by rw [h1] at h2; simpa using h2
    rw [this]
  | @head x z h _ ih =>
    intro a b h1 h2
    subst h1
    match z, h, ih with
    | some w, h, ih => exact h.1.trans (ih w b rfl h2)

theorem G2_dig {P : PMap (Option α)} {P' : PMap (Option (α × Fin n))} (D : Dig P (GE rt lam) none)
    (hP : ∀ x y, G2 rt lam n x y → P'.adj x y) : Dig P' (G2 rt lam n) none := by
  refine ⟨hP, ?_, ?_, ?_⟩
  · rintro (_ | u) h
    · exact h.elim
    · exact D.irr _ h.2
  · intro a b h1 h2
    have e := D.ac _ _ (G2_down h1) (G2_down h2)
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact absurd e (by simp)
    | some a =>
      cases b with
      | none => exact absurd e (by simp)
      | some b =>
        have e1 : a.1 = b.1 := by simpa using e
        rw [Prod.ext e1 (G2_ix h1 a b rfl rfl)]
  · rintro (_ | ⟨v, i⟩)
    · exact Relation.ReflTransGen.refl
    · rcases Relation.ReflTransGen.cases_head (D.src (some v)) with h | ⟨z, h, h'⟩
      · exact absurd h (by simp)
      · match z, h, h' with
        | some w, h, h' =>
          exact Relation.ReflTransGen.head (show G2 rt lam n none (some (w, i)) from h) (G2_up i h')

/-- everything before its own layer -/
def B2 (lam : α → ℕ) (n : ℕ) : Option (α × Fin n) → Prop
  | none => True
  | some v => lam v.1 < v.2

theorem B2_closed : ∀ u v, G2 rt lam n u v → B2 lam n v → B2 lam n u := by
  rintro (_ | u) (_ | v) h h'
  · trivial
  · trivial
  · exact h.elim
  · have h1 : lam u.1 ≤ lam v.1 := h.2.1
    have h2 : lam v.1 < v.2 := h'
    show lam u.1 < (u.2 : ℕ)
    rw [h.1]; omega

theorem LL.copies (H : LL rt lam) {x y : α} (i : Fin n) (hi : (i : ℕ) = lam x) (h0 : 0 < lam x) :
    (∃ t, Cn (G2 rt lam n) (B2 lam n) (some (x, i)) t ∧ Reach (G2 rt lam n) t (some (y, i))) ↔
      ∃ t, Cn (GE rt lam) (Bf lam (lam x)) (some x) t ∧ Reach (GE rt lam) t (some y) := by
  constructor
  · rintro ⟨t, ⟨a', ⟨h1, h2, h3⟩, h4⟩, h5⟩
    cases a' with
    | none => exact absurd trivial h3
    | some w =>
      have h3 : ¬ lam w.1 < w.2 := h3
      have ew := G2_ix h4 _ _ rfl rfl
      have ew' : (w.2 : ℕ) = lam x := by rw [ew]; exact hi
      cases t with
      | none =>
        have := (H.z w.1).2 h1
        omega
      | some v =>
        have h2 : lam v.1 < v.2 := h2
        have ev : (v.2 : ℕ) = lam x := by rw [← ew', h1.1]
        exact ⟨some v.1, ⟨some w.1, ⟨h1.2, show lam v.1 < lam x by omega, show ¬ lam w.1 < lam x by omega⟩,
          G2_down h4⟩, G2_down h5⟩
  · rintro ⟨t, ⟨a', ⟨h1, h2, h3⟩, h4⟩, h5⟩
    cases a' with
    | none => exact absurd trivial h3
    | some w =>
      have h3 : ¬ lam w < lam x := h3
      cases t with
      | none =>
        have := (H.z w).2 h1
        omega
      | some v =>
        have h2 : lam v < lam x := h2
        exact ⟨some (v, i), ⟨some (w, i), ⟨⟨rfl, h1⟩, show lam v < (i : ℕ) by omega,
          show ¬ lam w < (i : ℕ) by omega⟩, G2_up i h4⟩, G2_up i h5⟩

/-- one direction between layers, all layers at once -/
theorem LL.cost (H : LL rt lam) {P0 : PMap α} (irr : ∀ v, ¬ P0.adj v v) (hrt : ∀ u v, P0.adj u v → rt u = rt v)
    {P : PMap (Option α)} (D : Dig P (GE rt lam) none) (hP : ∀ u v, GE rt lam (some u) (some v) → P0.adj u v)
    {X Y : Type u} (a : X → α) (b : Y → α) :
    Cost (1 + 1 + 954) (fun (x : X) (y : Y) => lam (a x) = lam (b y) + 1 ∧
      ∃ t, Cn (GE rt lam) (Bf lam (lam (a x))) (some (a x)) t ∧ Reach (GE rt lam) t (some (b y))) := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ v, lam v + 1 < n :=
    ⟨Finset.univ.sup lam + 2, fun v => by have := Finset.le_sup (f := lam) (Finset.mem_univ v); omega⟩
  have D2 : Dig ((P0.copies n).hub (fun v q => irr _ q.2) (fun v => (rt v.1, v.2))
      (fun u v q => Prod.ext (hrt _ _ q.2) q.1)) (G2 rt lam n) none := G2_dig D (by
    rintro (_ | u) (_ | v) q
    · exact q.elim
    · exact Prod.ext (show rt v.1 = v.1 from q) rfl
    · exact q.elim
    · exact ⟨q.1, hP _ _ q.2⟩)
  have c := (D2.cross B2_closed trivial).comp
    (fun x : X => ⟨some (a x, ⟨lam (a x), by have := hn (a x); omega⟩), by
      show ¬ lam (a x) < lam (a x)
      omega⟩)
    (fun y : Y => ⟨some (b y, ⟨lam (b y) + 1, hn (b y)⟩), by
      show lam (b y) < lam (b y) + 1
      omega⟩)
  refine ((((Cost.lt (fun x => (lam (a x) : ℤ)) (fun y => (lam (b y) : ℤ) + 1)).not.and
    (Cost.gt (fun x => (lam (a x) : ℤ)) (fun y => (lam (b y) : ℤ) + 1)).not)).and c).congr fun x y => ?_
  beta_reduce
  by_cases e : lam (a x) = lam (b y) + 1
  swap
  · exact iff_of_false (fun h => e h.1) (fun h => e (by have := h.1; omega))
  have hx : lam (a x) < n := by have := hn (a x); omega
  have hi : (⟨lam (b y) + 1, hn (b y)⟩ : Fin n) = ⟨lam (a x), hx⟩ := Fin.ext e.symm
  have k : (∃ t, Cn (G2 rt lam n) (B2 lam n) (some (a x, ⟨lam (a x), hx⟩)) t ∧
      Reach (G2 rt lam n) t (some (b y, ⟨lam (b y) + 1, hn (b y)⟩))) ↔
      ∃ t, Cn (GE rt lam) (Bf lam (lam (a x))) (some (a x)) t ∧ Reach (GE rt lam) t (some (b y)) := by
    rw [hi]; exact H.copies ⟨lam (a x), hx⟩ rfl (by omega)
  constructor
  · rintro ⟨-, h⟩; exact ⟨by constructor <;> omega, k.2 h⟩
  · rintro ⟨-, h⟩; exact ⟨e, k.1 h⟩

end BDP
