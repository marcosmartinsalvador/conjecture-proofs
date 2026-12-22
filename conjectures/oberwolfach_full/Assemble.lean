import conjectures.oberwolfach_full.Differences
import conjectures.oberwolfach_full.Strip

namespace Ober

structure End where
  left : Link
  right : Link
  extra : Night

def End.arcs (e : End) := e.left.arcs ++ e.right.arcs ++ sides e.extra

def End.matches (e : End) (f : Field) (w a b : ℕ) (D : List ℕ) :=
  e.left.At (f.port 0) ∧ e.right.At (f.port w) ∧
  e.left.len = a ∧ e.right.len = b ∧ e.extra.map List.length = D

def Placed (A : Menu) (a b : ℕ) (D sizes : List ℕ) :=
  ∃ L v, Play A a L v ∧ ((v+b)::(L++D)).Perm sizes

theorem attach {f : Field} {a b v w : ℕ} {D L sizes : List ℕ} {E : List Arc}
    (link : ∀ p : Link, p.At (f.port 0) → p.len = a →
       ∃ (q : Link) (S : Night), q.At (f.port w) ∧ q.len = v ∧
         S.map List.length = L ∧ p.arcs ++ E ⊆ sides S ++ q.arcs)
    (len : ((v+b)::(L++D)).Perm sizes) {e : End} (h : e.matches f w a b D) :
    ∃ S : Night, S.map List.length = sizes ∧ e.arcs ++ E ⊆ sides S := by
  obtain ⟨hl,hr,ll,lr,lz⟩ := h
  obtain ⟨q,T,hq,lq,lt,t⟩ := link e.left hl ll
  obtain ⟨S,ls,hs⟩ := reorder (A:=q.loop e.right :: (T++e.extra)) (L:=sizes)
    (by rw [List.map_cons,Link.loop_len,List.map_append,lt,lz,lq,lr]; exact len)
  refine ⟨S,ls,fun x hx => hs ?_⟩
  have m : x ∈ e.left.arcs ∨ x ∈ E → x ∈ sides T ∨ x ∈ q.arcs :=
    fun z => List.mem_append.mp (t (List.mem_append.mpr z))
  simp only [End.arcs,sides,List.mem_append,List.flatMap_cons,List.flatMap_append,
    Link.loop_arcs hq hr] at hx m ⊢
  tauto

theorem incident {S : Night} {x y : ℕ} (e : (x,y) ∈ sides S) : x ∈ S.flatten := by
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp e
  apply List.mem_flatten.mpr
  refine ⟨l,hl,?_⟩
  have aux (a z : ℕ) (xs : List ℕ) (he : (x,y) ∈ path a z xs) :
      x = a ∨ x = z ∨ x ∈ xs := by
    induction xs generalizing a with
    | nil => simp [path] at he; grind
    | cons b bs ih => simp only [path, List.mem_cons, Prod.mk.injEq] at he; grind
  cases l with
  | nil => simp [circle] at e
  | cons a xs => simpa using aux a a xs e

def Hits (n : ℕ) (E : List Arc) := ∀ x < n, ∃ y, (x,y) ∈ E

theorem seats_of_hits {S : Night} {sizes : List ℕ} (hl : S.map List.length = sizes)
    (h : Hits sizes.sum (sides S)) : Seating sizes S := by
  have sub : List.range sizes.sum ⊆ S.flatten := by
    intro x hx
    obtain ⟨y,e⟩ := h x (List.mem_range.mp hx)
    exact incident e
  exact ⟨hl,((List.nodup_range.subperm sub).perm_of_length_le
    (by rw [List.length_flatten,hl,List.length_range]; exact Nat.le_refl _)).symm⟩

/-- All obligations independent of how the prescribed table sizes were packed. -/
def Certified (A : Menu) (a b : ℕ) (D : List ℕ) :=
  ∀ w, ∃ (f : Field) (p q : End), f.valid A ∧ p.matches f w a b D ∧ q.matches f w a b D ∧
    ∀ E S T, f.band 0 w E → p.arcs ++ E ⊆ sides S → q.arcs ++ E ⊆ sides T →
      let n := a+b+D.sum+16*w
      Hits n (sides S) ∧ Hits n (sides T) ∧ Complete n ((n-1)/2) S T

/-- Assemble the same strip twice, once against each end graph, then rotate. -/
theorem finish {A : Menu} {a b : ℕ} {D sizes : List ℕ} (c : Certified A a b D)
    (hn : 3 ≤ sizes.sum) (p : Placed A a b D sizes) : OP sizes := by
  obtain ⟨L,v,h,t⟩ := p
  have s := total t
  rw [List.sum_cons,List.sum_append] at s
  let w := (sizes.sum-(a+b+D.sum))/16
  obtain ⟨f,P,Q,hf,hP,hQ,C⟩ := c w
  obtain ⟨w',eq,build⟩ := f.assemble hf h
  have hw : w' = w := by unfold w; omega
  rw [hw] at eq build
  obtain ⟨E,hE,H⟩ := build 0
  rw [Nat.zero_add] at H
  obtain ⟨S,lS,eS⟩ := attach H t hP
  obtain ⟨T,lT,eT⟩ := attach H t hQ
  have cc := C E S T hE eS eT
  dsimp only at cc
  rw [show a+b+D.sum+16*w = sizes.sum by omega] at cc
  exact develop rfl hn (seats_of_hits lS cc.1) (seats_of_hits lT cc.2.1) cc.2.2

end Ober
