import conjectures.erdos_579_density.Template

open SimpleGraph Finset Classical
noncomputable section
namespace Oct

variable {U : Type}

def join (L R : SimpleGraph U) (C : U → U → Prop) : SimpleGraph (Bool × U) where
  Adj x y := match x.1, y.1 with
    | true, true => L.Adj x.2 y.2
    | false, false => R.Adj x.2 y.2
    | true, false => C x.2 y.2
    | false, true => C y.2 x.2
  symm := by
    constructor
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    cases b <;> cases c
    · exact R.symm.symm _ _ h
    · exact h
    · exact h
    · exact L.symm.symm _ _ h
  loopless := by
    constructor
    rintro ⟨b,x⟩ h
    cases b
    · exact R.loopless.irrefl x h
    · exact L.loopless.irrefl x h

/-- A left edge cannot see both ends of a right path if its first
vertex also sees the middle. -/
def Avoid (L R : SimpleGraph U) (C : U → U → Prop) : Prop :=
  ∀ a u z z' w, L.Adj a u → R.Adj z w → R.Adj z' w → z ≠ z' →
    C a z → C a z' → C a w → C u z → C u z' → False

lemma free_join {L R : SimpleGraph U} {C : U → U → Prop}
    (l : ShortFree L) (r : ShortFree R) (avoid : Avoid L R C) :
    octahedron.Free (join L R C) := by
  rintro ⟨f⟩
  let c (i : Fin 3) (a : Fin 2) := (f ⟨i,a⟩).1
  let v (i : Fin 3) (a : Fin 2) := (f ⟨i,a⟩).2
  have edges {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j) :
      (join L R C).Adj (c i a, v i a) (c j b, v j b) :=
    f.toHom.map_rel' (show octahedron.Adj ⟨i,a⟩ ⟨j,b⟩ from ne)
  have diff (i : Fin 3) (e : c i 0 = c i 1) : v i 0 ≠ v i 1 := by
    intro he
    have eq : f ⟨i,0⟩ = f ⟨i,1⟩ := Prod.ext e he
    have hh : (⟨i,0⟩ : Σ _ : Fin 3, Fin 2) = ⟨i,1⟩ := f.injective eq
    simpa using congrArg (fun x : Σ _ : Fin 3, Fin 2 => x.2) hh
  have left {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j)
      (x : c i a = true) (y : c j b = true) : L.Adj (v i a) (v j b) := by
    have hh := edges (a := a) (b := b) ne
    rw [x,y] at hh
    exact hh
  have right {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j)
      (x : c i a = false) (y : c j b = false) : R.Adj (v i a) (v j b) := by
    have hh := edges (a := a) (b := b) ne
    rw [x,y] at hh
    exact hh
  have cross {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j)
      (x : c i a = true) (y : c j b = false) : C (v i a) (v j b) := by
    have hh := edges (a := a) (b := b) ne
    rw [x,y] at hh
    exact hh
  have allL : ∃ i, ∀ a, c i a = true := by
    by_contra! h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    obtain ⟨d,hd⟩ := h 2
    simp only [Bool.not_eq_true] at ha hb hd
    exact r.1 _ _ _ (right (by decide) ha hb) (right (by decide) ha hd) (right (by decide) hb hd)
  have allR : ∃ i, ∀ a, c i a = false := by
    by_contra! h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    obtain ⟨d,hd⟩ := h 2
    simp only [Bool.not_eq_false] at ha hb hd
    exact l.1 _ _ _ (left (by decide) ha hb) (left (by decide) ha hd) (left (by decide) hb hd)
  obtain ⟨i,hi⟩ := allL
  obtain ⟨j,hj⟩ := allR
  have ij : i ≠ j := by
    rintro rfl
    simp [hi] at hj
  obtain ⟨k, ik, jk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    exact (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k) i j
  have kl : ∃ a, c k a = true := by
    by_contra! h
    simp only [Bool.not_eq_true] at h
    exact diff k ((h 0).trans (h 1).symm)
      (r.2 _ _ _ _ (diff j ((hj 0).trans (hj 1).symm))
        (right jk (hj 0) (h 0)) (right jk (hj 1) (h 0))
        (right jk (hj 0) (h 1)) (right jk (hj 1) (h 1)))
  have kr : ∃ a, c k a = false := by
    by_contra! h
    simp only [Bool.not_eq_false] at h
    exact diff k ((h 0).trans (h 1).symm)
      (l.2 _ _ _ _ (diff i ((hi 0).trans (hi 1).symm))
        (left ik (hi 0) (h 0)) (left ik (hi 1) (h 0))
        (left ik (hi 0) (h 1)) (left ik (hi 1) (h 1)))
  obtain ⟨a,ha⟩ := kl
  obtain ⟨b,hb⟩ := kr
  exact avoid _ _ _ _ _ (left ik (hi 0) ha) (right jk (hj 0) hb) (right jk (hj 1) hb)
    (diff j ((hj 0).trans (hj 1).symm)) (cross ij (hi 0) (hj 0)) (cross ij (hi 0) (hj 1))
    (cross ik (hi 0) hb) (cross jk.symm ha (hj 0)) (cross jk.symm ha (hj 1))

variable {V : Type}

def copies (G : SimpleGraph V) (U : Type) : SimpleGraph (U × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.2 h.2⟩

lemma copies_free {G : SimpleGraph V} (hg : ShortFree G) :
    ShortFree (copies G U) := by
  constructor
  · intro x y z xy xz yz
    exact hg.1 _ _ _ xy.2 xz.2 yz.2
  intro x y u v ne a b c d
  have n : x.2 ≠ y.2 := fun e => ne (Prod.ext (a.1.trans b.1.symm) e)
  exact Prod.ext (a.1.symm.trans c.1) (hg.2 _ _ _ _ n a.2 b.2 c.2 d.2)

variable [Fintype U] [Fintype V]

lemma copies_small {G : SimpleGraph V} {h r : ℕ} (hg : Small G h r) :
    Small (copies G U) h r := by
  intro f hf
  rw [count_prod, mul_sum, Fintype.card_prod]
  calc
    _ ≤ ∑ _u : U, r * Fintype.card V := by
      apply sum_le_sum
      intro u _
      exact hg _ (fun x y hx hy e => hf (u,x) (u,y) hx hy ⟨rfl,e⟩)
    _ = _ := by simp [Nat.mul_left_comm]

lemma join_small {L R : SimpleGraph U} {C : U → U → Prop} {h : ℕ}
    (l : Small L h 3) (r : Small R h 2) :
    Small (join L R C) h 3 := by
  intro f hf
  have b1 := l (fun x => f (true,x)) (fun x y hx hy => hf (true,x) (true,y) hx hy)
  have b2 := r (fun x => f (false,x)) (fun x y hx hy => hf (false,x) (false,y) hx hy)
  rw [count_prod, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, Nat.mul_add]
  omega

lemma join_edges (L R : SimpleGraph U) (C : U → U → Prop) :
    countP (fun p : U × U => C p.1 p.2) ≤ (join L R C).edgeFinset.card := by
  apply card_le_card_of_injOn (fun p => s((true,p.1), (false,p.2)))
  · intro p hp
    exact mem_edgeFinset.mpr (mem_filter.mp hp).2
  intro p hp q hq e
  simp only [Sym2.eq_iff, Prod.mk.injEq, Bool.true_eq_false, false_and,
    or_false, true_and] at e
  exact Prod.ext e.1 e.2
end Oct
