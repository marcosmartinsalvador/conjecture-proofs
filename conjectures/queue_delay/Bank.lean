import conjectures.queue_delay.Intervals

namespace Delay
open Finset
open scoped Classical

variable {X : Type} {k M H U : ℕ} {a : Arena X k M H}
abbrev Bank (X : Type) := Finset (Finset X)

namespace Paint
variable (o : Paint a U)

/-- An old row cannot be a newly selected child. -/
def past (a : Arena X k M H) (t : X) (P : Finset X) : Prop :=
  ∀ x ∈ P, x ∈ a.below t → x = t

/-- On a fenced test some history covers every live row seen there.
Its colours are unavailable to rows outside the history on this test. -/
def valid (t : X) (T : Finset X) (F : Bank X) : Prop :=
  F.card ≤ 1 + a.level t * U ∧ past a t T ∧
  (∀ P ∈ F, past a t P) ∧
  ∀ S, S ⊆ T → ∀ A, o.fence (a.below t) S A →
    ∃ P ∈ F, (∀ x ∈ S, ∀ y ∈ A, ∀ c, o.edge x y c → x ∈ P) ∧
      ∃ C : Finset (Fin U), P.card ≤ C.card ∧
        ∀ c ∈ C, ∀ y ∈ A, ∀ u, o.edge u y c → u ∈ P

theorem start : o.valid a.root ∅ {∅} := by
  refine ⟨by simp, by simp [past], by simp [past], fun S hs A _ => ?_⟩
  have : S = ∅ := subset_empty.mp hs
  subst S
  exact ⟨∅, by simp, by simp, ∅, by simp, by simp⟩

theorem thin {t : X} {T S : Finset X} {F : Bank X} (h : o.valid t T F)
    (sub : S ⊆ T) : o.valid t S F := by
  exact ⟨h.1, fun x hx => h.2.1 x (sub hx), h.2.2.1,
    fun R hr => h.2.2.2 R (hr.trans sub)⟩

theorem arrive {t : X} {T : Finset X} {F : Bank X} (h : o.valid t T F)
    (large : 2*k*U^2 < M) (time : a.level t < H)
    (inbag : T ⊆ a.bag t) (space : T.card < k) :
    ∃ (v : X) (G : Bank X), a.level v = a.level t + 1 ∧
      insert v T ⊆ a.bag v ∧ o.valid v (insert v T) G ∧ v ∉ T ∧
      (∀ P ∈ F, v ∉ P) ∧ ∀ Q ∈ G, Q ∈ F ∨ ∃ P ∈ F, Q = insert v P := by
  obtain ⟨v,l,sub,nt,own,live,f⟩ := o.branch large t time T inbag space
  have fresh {P : Finset X} (p : past a t P) : v ∉ P := by
    intro hv
    have eq := p v hv (sub (a.self v))
    exact nt (eq ▸ a.self v)
  have old {P : Finset X} (p : past a t P) : past a v P := by
    intro x hx xv
    exact (nt ((p x hx (sub xv)) ▸ xv)).elim
  have add {P : Finset X} (p : past a t P) : past a v (insert v P) := by
    intro x hx xv
    rcases mem_insert.mp hx with e | e
    · exact e
    · exact old p x e xv
  let I := o.span (a.below v) v
  choose p hp cov C size locked using fun c => h.2.2.2 T (Subset.refl _) (I c) (f c)
  let G := F ∪ univ.image (fun c => insert v (p c))
  have parts : ∀ Q ∈ G, Q ∈ F ∨ ∃ P ∈ F, Q = insert v P := by
    intro Q hQ
    rcases mem_union.mp hQ with e | e
    · exact Or.inl e
    obtain ⟨c,_,rfl⟩ := mem_image.mp e
    exact Or.inr ⟨p c,hp c,rfl⟩
  refine ⟨v,G,l,insert_subset own live,?_,fresh h.2.1,fun P hP =>
    fresh (h.2.2.1 P hP),parts⟩
  refine ⟨?_,add h.2.1,?_,?_⟩
  · have bound := (card_union_le F (univ.image (fun c => insert v (p c)))).trans
      (Nat.add_le_add h.1 card_image_le)
    rw [card_univ, Fintype.card_fin] at bound
    rw [l, Nat.add_mul, one_mul]
    unfold G
    omega
  · intro Q hQ
    rcases parts Q hQ with e | ⟨P,hP,rfl⟩
    · exact old (h.2.2.1 Q e)
    exact add (h.2.2.1 P hP)
  intro S hs A ha
  by_cases used : ∃ y ∈ A, ∃ c, v ∈ S ∧ o.edge v y c
  · obtain ⟨y,hy,c,vs,edge⟩ := used
    have inc : A ⊆ I c := fun z hz => (ha.1 hz).2 v vs y hy c edge
    have free : c ∉ C c := fun hc =>
      fresh (h.2.2.1 _ (hp c)) (locked c c hc y (inc hy) v edge)
    refine ⟨insert v (p c),mem_union_right _ (mem_image_of_mem _ (mem_univ c)),?_,
      insert c (C c),?_,?_⟩
    · intro x hx z hz d e
      rcases mem_insert.mp (hs hx) with rfl | xt
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (cov c x xt z (inc hz) d e)
    · rw [card_insert_of_notMem free]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (size c) 1)
    intro d hd z hz u e
    rcases mem_insert.mp hd with rfl | hc
    · exact mem_insert.mpr (Or.inl (ha.2 _ vs y hy _ edge z hz u e).symm)
    exact mem_insert_of_mem (locked c d hc z (inc hz) u e)
  · let R := S ∩ T
    have fence : o.fence (a.below t) R A :=
      ⟨ha.1.trans (o.weaken sub inter_subset_left (Set.Subset.refl _)),
       fun x hx => ha.2 x (mem_inter.mp hx).1⟩
    obtain ⟨P,hP,cover,rest⟩ := h.2.2.2 R inter_subset_right A fence
    refine ⟨P,mem_union_left _ hP,?_,rest⟩
    intro x hx y hy d e
    rcases mem_insert.mp (hs hx) with eq | xt
    · subst x
      exact (used ⟨y,hy,d,hx,e⟩).elim
    exact cover x (mem_inter.mpr ⟨hx,xt⟩) y hy d e

/-- One spare step supplies a fence around a column seeing the whole packet. -/
theorem finish {t : X} {T : Finset X} {F : Bank X} (h : o.valid t T F)
    (large : 2*k*U^2 < M) (time : a.level t < H)
    (inbag : T ⊆ a.bag t) (space : T.card < k) :
    ∃ P ∈ F, T ⊆ P ∧ P.card ≤ U := by
  obtain ⟨v,_,_,_,own,live,f⟩ := o.branch large t time T inbag space
  obtain ⟨c,e⟩ := o.hit _ _ own
  have hv : v ∈ o.span (a.below v) v c :=
    ⟨a.self _,⟨v,a.self _,e,le_rfl⟩,v,a.self _,e,le_rfl⟩
  obtain ⟨P,hP,cover,C,count,_⟩ := h.2.2.2 T (Subset.refl _) _ (f c)
  refine ⟨P,hP,?_,count.trans (by simpa using card_le_univ C)⟩
  intro x hx
  obtain ⟨d,edge⟩ := o.hit _ _ (live hx)
  exact cover x hx v hv d edge

end Paint
end Delay
