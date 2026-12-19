import conjectures.queue_power.Model
import Mathlib.Tactic.Ring

namespace QueuePower
open Finset

variable {R C : Type} {E : R → C → Prop} {g a b U : ℕ}

private def stem (i : Fin b) : Rows g a b R := .inr (.inl i)

private def inLayer (o : Ranked (extend g a b E) U) (i : Fin b)
    (L : Fin U) (y : Cols g a b C) : Prop :=
  y.1.1 = i ∧ o.rank (stem i) y = L

private theorem separate (o : Ranked (extend g a b E) U)
    {i j : Fin b} {L : Fin U} {v y : Cols g a b C}
    (lt : o.row (stem i) < o.row (stem j))
    (hv : inLayer o i L v) (hy : inLayer o j L y) : o.col v < o.col y := by
  rcases lt_trichotomy (o.col v) (o.col y) with l | e | h
  · exact l
  · have eq := o.ci e
    have ij : i = j := hv.1.symm.trans ((congrArg (fun c : Cols g a b C => c.1.1) eq).trans hy.1)
    exact (lt_irrefl _ (ij ▸ lt : o.row (stem j) < o.row (stem j))).elim
  · have := o.equal (stem j) y (stem i) v hy.1 hv.1 h (hy.2.trans hv.2.symm)
    omega

/-- All columns of a fixed layer in one branch have the same external
label. A rank taken there by an old row cannot belong to another row. -/
private theorem bracket (o : Ranked (extend g a b E) U)
    (l : Cols g a b C → Fin U) (mono : Increases o.col l)
    (many : 2*(2*g+1)*U^2 < b) :
    ∃ i : Fin b, ∀ L v y, inLayer o i L v → inLayer o i L y →
      l v = l y ∧
        ∀ x : Old g, extend g a b E (.inl x) v →
          ∀ u, extend g a b E u y → o.rank (.inl x) v = o.rank u y → .inl x = u := by
  let T := Option (Old g) × Fin U × Fin U
  let has (i : Fin b) (t : T) := ∃ v, inLayer o i t.2.1 v ∧
    match t.1 with
    | none => l v = t.2.2
    | some x => extend g a b E (.inl x) v ∧ o.rank (.inl x) v = t.2.2
  have large : 2*Fintype.card T < b := by
    simp only [T, Old, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    convert many using 1
    ring
  have inj : Function.Injective (fun i => o.row (stem i)) := by
    intro i j eq
    simpa [stem] using o.ri eq
  obtain ⟨i, hi⟩ := middle _ inj has large
  refine ⟨i, ?_⟩
  intro L v y hv hy
  constructor
  · obtain ⟨⟨j,hj,w,hw,hl⟩,⟨k,hk,p,hp,hr⟩⟩ :=
      hi (none,L,l v) ⟨v,hv,rfl⟩
    change l w = l v at hl
    change l p = l v at hr
    exact le_antisymm (hl ▸ mono w y (separate o hj hw hy))
      (hr ▸ mono y p (separate o hk hy hp))
  intro x hx u hu eq
  obtain ⟨⟨j,hj,w,hw,hw'⟩,⟨k,hk,p,hp,hp'⟩⟩ :=
    hi (some x,L,o.rank (.inl x) v) ⟨v,hv,hx,rfl⟩
  change extend g a b E (.inl x) w ∧ o.rank (.inl x) w = o.rank (.inl x) v at hw'
  change extend g a b E (.inl x) p ∧ o.rank (.inl x) p = o.rank (.inl x) v at hp'
  apply o.ri
  exact le_antisymm
    (o.equal _ _ _ _ hw'.1 hu (separate o hj hw hy) (hw'.2.trans eq))
    (o.equal _ _ _ _ hu hp'.1 (separate o hk hy hp) (eq.symm.trans hp'.2.symm))

private def restrictCopy (o : Ranked (extend g a b E) U) (c : Child g a b) :
    Ranked E U where
  row x := o.row (.inr (.inr (c,x)))
  col y := o.col (c,y)
  ri := by intro x y e; simpa using o.ri e
  ci := by intro x y e; simpa using o.ci e
  rank x y := o.rank (.inr (.inr (c,x))) (c,y)
  along := by
    intro x y v hy hv h
    exact o.along (.inr (.inr (c,x))) (c,y) (c,v) ⟨rfl,hy⟩ ⟨rfl,hv⟩ h
  equal := by
    intro x y u v hy hv h eq
    exact o.equal (.inr (.inr (c,x))) (c,y) (.inr (.inr (c,u))) (c,v)
      ⟨rfl,hy⟩ ⟨rfl,hv⟩ h eq

theorem enrich {n : ℕ} (prev : Rich E U n) (pg : 0 < g) (big : U < 2^a)
    (many : 2*(2*g+1)*U^2 < b) : Rich (extend g a b E) U (n+g) := by
  classical
  intro o l mono
  obtain ⟨i, hi⟩ := bracket o l mono many
  let P (L : Fin U) := univ.filter (fun x : Old g =>
    ∃ v, inLayer o i L v ∧ extend g a b E (.inl x) v)
  obtain ⟨A, hA⟩ := sample P pg big
  let c : Child g a b := (i,A)
  let new (v : C) := o.rank (stem i) (c,v)
  have inc : Increases (restrictCopy o c).col new := by
    intro y v lt
    exact o.along (stem i) (c,y) (c,v) rfl rfl lt
  obtain ⟨y,S,cardS,realize⟩ := prev (restrictCopy o c) new inc
  let L := new y
  have hy : inLayer o i L (c,y) := ⟨rfl,rfl⟩
  have size := hA L (fun j => mem_filter.mpr ⟨mem_univ _, (c,y), hy, j, rfl⟩)
  have ex : ∀ x : ↥(P L), ∃ v, inLayer o i L v ∧ extend g a b E (.inl x.val) v :=
    fun x => (mem_filter.mp x.property).2
  choose v hv using ex
  let code (x : ↥(P L)) := o.rank (.inl x.val) (v x)
  let T := univ.image code
  have inj : Function.Injective code := by
    intro x z eq
    apply Subtype.ext
    exact Sum.inl.inj ((hi L _ _ (hv x).1 (hv z).1).2 x.val (hv x).2 _ (hv z).2 eq)
  have cardT : T.card = (P L).card := by
    unfold T
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro t ht hT
    obtain ⟨x, _, rfl⟩ := mem_image.mp hT
    obtain ⟨u,w,he,hl,eq⟩ := realize _ ht
    have hw : inLayer o i L (c,w) := ⟨rfl,hl⟩
    have absurdEq := (hi L _ _ (hv x).1 hw).2 x.val (hv x).2
      (.inr (.inr (c,u))) ⟨rfl,he⟩ eq.symm
    cases absurdEq
  refine ⟨(c,y), S ∪ T, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, cardT]
    omega
  intro t ht
  rcases mem_union.mp ht with hs | hT
  · obtain ⟨u,w,he,hl,eq⟩ := realize _ hs
    exact ⟨.inr (.inr (c,u)), (c,w), ⟨rfl,he⟩, (hi L _ _ ⟨rfl,hl⟩ hy).1, eq⟩
  obtain ⟨x, _, rfl⟩ := mem_image.mp hT
  exact ⟨.inl x.val, v x, (hv x).2, (hi L _ _ (hv x).1 hy).1, rfl⟩

end QueuePower
