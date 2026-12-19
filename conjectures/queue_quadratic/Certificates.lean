import conjectures.queue_quadratic.Lists

namespace Packets.Paint
open Finset
open scoped Classical

variable {X : Type} {D k M H U h : ℕ} {a : Arena X k M H} (o : Paint a U)

/-- A colour has a witness in the region protected by the earlier rows.
It is reserved to the same row throughout the region protected by the output.
The row itself is consumed between the two stages. -/
def earned (Y Z : Set X) (T : Finset X) (p : Packet D X) (A : Set X) (c : Fin U) : Prop :=
  ∃ x ∈ Y, x ∉ Z ∧ (∃ y ∈ o.inside Y T A, o.edge x y c) ∧
    o.exclusive (o.inside Z (rows p) A) x c

def cert (Y Z : Set X) (T : Finset X) (p : Packet D X) (h : ℕ) : Prop :=
  ∀ A : Set X, A ⊆ o.inside Z (rows p) A →
    ∃ S : Finset (Fin U), count D h (o.miss p A) S.card ∧
      ∀ c ∈ S, o.earned Y Z T p A c

private theorem reserve {A Y Z I : Set X} {T B : Finset X} {p q : Packet D X}
    {V W : Set X} {c : Fin U} (hy : Y ⊆ V) (hz : W ⊆ Z)
    (ht : T ⊆ B) (ha : A ⊆ I) (hw : o.inside W (rows q) A ⊆ o.inside Z (rows p) I)
    (he : o.earned Y Z B p I c) : o.earned V W T q A c := by
  obtain ⟨x,hx,nx,⟨y,hy',e⟩,ex⟩ := he
  exact ⟨x,hy hx,fun H => nx (hz H),⟨y,o.weaken hy ht ha hy',e⟩,
    fun v hv => ex v (hw hv)⟩

private theorem enter (hd : 1 ≤ D) {A : Set X} {z : X} {s : Fin (draws D) → X}
    (ha : A ⊆ o.inside (a.below z) (rows (pack z s)) A)
    (low : o.miss (pack z s) A < copies D) :
    ∃ c, A ⊆ o.span (a.below z) z c ∧
      o.inside (a.below z) (rows (pack z s)) A ⊆ o.span (a.below z) z c := by
  obtain ⟨y,hy,c,e⟩ := o.spare low
  have sub : o.inside (a.below z) (rows (pack z s)) A ⊆ o.span (a.below z) z c :=
    fun _ hw => hw.2 z (mem_pack hd z s) y hy c e
  exact ⟨c,ha.trans sub,sub⟩

theorem leaf (hd : 1 ≤ D) {Y V : Set X} {T B : Finset X} {x z : X}
    (hv : V ⊆ Y) (ht : T ⊆ B) (hx : x ∈ Y) (hb : x ∈ B) (nx : x ∉ a.below z)
    (f : ∀ c, o.fence V B (o.span (a.below z) z c)) :
    o.cert Y (a.below z) T (pack (D := D) z (fun _ => x)) 0 := by
  intro A ha
  by_cases low : o.miss (pack (D := D) z (fun _ => x)) A < copies D
  · obtain ⟨c,sub,big⟩ := o.enter hd ha low
    obtain ⟨y,hy,d,e⟩ := o.spare_leaf hd low
    refine ⟨{d}, by rw [card_singleton]; exact single (o.miss_nn _ _), ?_⟩
    intro t h
    obtain rfl := mem_singleton.mp h
    refine ⟨x,hx,nx,⟨y,o.weaken hv ht sub ((f c).1 (sub hy)),e⟩,?_⟩
    exact fun w hw => (f c).2 x hb y (sub hy) _ e w (big hw)
  exact ⟨∅, stopped hd (le_of_not_gt low), fun _ h => (notMem_empty _ h).elim⟩

/-- At the joint test, every witness from the right certificate lies in
the protected region of the left packet. The two sets of colours are disjoint. -/
theorem join (hd : 1 ≤ D) (small : U ≤ 2^D)
    {Y L R : Set X} {T B : Finset X} {l r : Packet D X} {z : X}
    (hl : L ⊆ Y) (hr : R ⊆ L) (hz : a.below z ⊆ R)
    (bl : rows l ⊆ B) (br : rows r ⊆ B)
    (cl : o.cert Y L T l h) (cr : o.cert L R (T ∪ rows l) r h)
    (f : ∀ c, o.fence R B (o.span (a.below z) z c)) :
    ∃ s : Fin (draws D) → X, (∀ j, s j ∈ rows l ∪ rows r) ∧
      o.cert Y (a.below z) T (pack z s) (h+1) := by
  obtain ⟨s,hs,est⟩ := o.compress hd small l r z
  refine ⟨s,hs,?_⟩
  intro A ha
  by_cases low : o.miss (pack z s) A < copies D
  · obtain ⟨c,sub,big⟩ := o.enter hd ha low
    let I := o.span (a.below z) z c
    have il : I ⊆ o.inside L (rows l) I := (f c).1.trans (o.weaken hr bl (Set.Subset.refl _))
    have ir : I ⊆ o.inside R (rows r) I := (f c).1.trans
      (o.weaken (Set.Subset.refl _) br (Set.Subset.refl _))
    obtain ⟨S,cs,es⟩ := cl I il
    obtain ⟨P,cp,ep⟩ := cr I ir
    have dis : Disjoint S P := by
      apply disjoint_left.mpr
      intro t ts tp
      obtain ⟨x,_,nx,_,ex⟩ := es t ts
      obtain ⟨u,hu,_,⟨w,hw,e⟩,_⟩ := ep t tp
      have insideL := o.weaken (Set.Subset.refl L) (subset_union_right (s₁ := T))
        (Set.Subset.refl I) hw
      exact nx ((ex w insideL u e).symm ▸ hu)
    refine ⟨S ∪ P, ?_, ?_⟩
    · rw [card_union_of_disjoint dis]
      exact combine hd cs cp (est c A sub)
    intro t ht
    rcases mem_union.mp ht with h1|h2
    · exact o.reserve (Set.Subset.refl _) (hz.trans hr) (Subset.refl _) sub
        (big.trans il) (es t h1)
    exact o.reserve hl hz subset_union_left sub (big.trans ir) (ep t h2)
  exact ⟨∅, stopped hd (le_of_not_gt low), fun _ h => (notMem_empty _ h).elim⟩

end Packets.Paint
