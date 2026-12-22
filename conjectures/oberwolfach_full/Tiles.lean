import conjectures.oberwolfach_full.Grid

namespace Ober

structure Kind where
  x : ℕ
  y : ℕ
  cycles : List ℕ
deriving DecidableEq, Repr

structure Piece where
  w : ℕ
  body : End

def Piece.kind (p : Piece) : Kind :=
  let e := p.body
  if e.left.dst ≥ 16*p.w then
    ⟨0,e.left.len+e.right.len,e.extra.map List.length⟩
  else ⟨e.left.len,e.right.len,e.extra.map List.length⟩

def menu (L : List Kind) : Menu := fun x y zs => ⟨x,y,zs⟩ ∈ L

namespace Grid

def endpoints (a : Arc) (w : ℕ) (p : End) :=
  decide (p.left.src=a.1 ∧
   (if p.left.dst ≥ 16*w then
      p.right.src=a.2 ∧
      ((p.left.dst=a.1+16*w ∧ p.right.dst=a.2+16*w) ∨
       (p.left.dst=a.2+16*w ∧ p.right.dst=a.1+16*w))
    else p.left.dst=a.2 ∧ p.right.src=a.1+16*w ∧ p.right.dst=a.2+16*w))

def validPiece (a : Arc) (R : Sheet) (p : Piece) :=
  endpoints a p.w p.body &&
  decide (16*p.w=p.kind.x+p.kind.y+p.kind.cycles.sum) &&
  covers (mask p.body.arcs) p.w R

theorem piece_sound {g : Grid} {R : Sheet} {k : ℕ} (hm : 0<g.book.M k)
    (hs : g.validSheet 0 R = true) {p : Piece} (h : validPiece g.entry R p = true)
    (j : ℕ) :
    let l := p.body.left.relabel (g.put k j)
    let r := p.body.right.relabel (g.put k j)
    let Z := (p.body.relabel (g.put k j)).extra
    Z.map List.length = p.kind.cycles ∧
    (g.field k).band j p.w (l.arcs ++ r.arcs ++ sides Z) ∧
    (if p.kind.x=0 then l.src = ((g.field k).port j).1 ∧ r.src = ((g.field k).port j).2 ∧
      ((l.dst = ((g.field k).port (j+p.w)).1 ∧ r.dst = ((g.field k).port (j+p.w)).2) ∨
       (l.dst = ((g.field k).port (j+p.w)).2 ∧ r.dst = ((g.field k).port (j+p.w)).1)) ∧
        l.len+r.len=p.kind.y
    else l.At ((g.field k).port j) ∧ r.At ((g.field k).port (j+p.w)) ∧
      l.len=p.kind.x ∧ r.len=p.kind.y) := by
  simp only [validPiece,endpoints,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨pl,t⟩,_⟩,c⟩ := h
  refine ⟨?_,from_sheet (j:=j) hm hs c,?_⟩
  · rw [End.extra_len]; dsimp only [Piece.kind]; split <;> rfl
  simp only [Link.len_relabel]
  dsimp only [Piece.kind]
  split at t
  · rename_i h
    obtain ⟨pr,A⟩ := t
    simp only [ite_eq_left h,ite_true,field,Link.relabel,pl,pr]
    rcases A with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,shift]
  · rename_i h
    obtain ⟨p₁,p₂,p₃⟩ := t
    have ne : p.body.left.len≠0 := by simp [Link.len]
    simp only [h,↓reduceIte,ne]; simp only [Link.At,Link.relabel,pl,p₁,p₂,p₃,field,shift,
      and_self]

theorem valid_menu {g : Grid} {R : Sheet} {k : ℕ} (hm : 0<g.book.M k)
    (hs : g.validSheet 0 R = true) {P : List Piece} (h : P.all (validPiece g.entry R) = true) :
    (g.field k).valid (menu (P.map Piece.kind)) := by
  intro x y zs a
  obtain ⟨p,hp,e⟩ := List.mem_map.mp a
  have v := List.all_eq_true.mp h p hp
  have eq := v
  simp only [validPiece,Bool.and_eq_true,decide_eq_true_eq] at eq
  have ex := congrArg Kind.x e
  have ey := congrArg Kind.y e
  have ez := congrArg Kind.cycles e
  dsimp only at ex ey ez
  subst x y zs
  exact ⟨p.w,eq.1.2,fun j => ⟨_,_,_,piece_sound hm hs v j⟩⟩

end Grid
end Ober

namespace Ober
namespace Piece

def digits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,t => t%128 :: digits k (t/128)

/-- The first nine base-128 digits store the width, the four endpoints,
and the lengths of both path interiors and both optional cycles. -/
def decode (t : ℕ) : Piece :=
  let n := t/128^5%128
  let m := t/128^6%128
  let a := t/128^7%128
  let b := t/128^8%128
  let u := t/128^9
  let v := u/128^n
  let z := v/128^m
  let cs := if a=0 then [] else digits a z :: (if b=0 then [] else [digits b (z/128^a)])
  ⟨t%128,⟨⟨t/128%128,t/128^2%128,digits n u⟩,
    ⟨t/128^3%128,t/128^4%128,digits m v⟩,cs⟩⟩

end Piece
end Ober
