import conjectures.oberwolfach_3_4.Frames

/-! A checker for the starting frames. The points 0, 1, 2, ... are read as
(group, place) by division with remainder by 12. -/

namespace Ober

/-- Turn point `a` by `i` places. The first `2m` points form two circles of
length `m`, laid out so that a turn permutes the groups; the others stay. -/
def turn (u m i a : ℕ) : ℕ :=
  bif Nat.ble (2*m) a then a else
    let s := (a%m+i)%m
    s%u*12 + 2*(s/u) + a/m

/-- `k` triples, nine bits for each point. -/
def triples : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | k+1, w => [w%512, w/512%512, w/262144%512] :: triples k (w/134217728)

def rowOf (u : ℕ) (base extra : List (List ℕ)) (j k : ℕ) : Night :=
  bif Nat.blt j u then base.map (List.map (turn u (6*u) (j+u*k)))
  else extra.flatMap fun c => (List.range (2*u)).map fun l => c.map (turn u (6*u) (k+3*l))

def rowsOf (u s : ℕ) (base extra : List (List ℕ)) : List (ℕ × Night) :=
  ((List.range u).flatMap fun j => (List.range 6).map fun k => (j,rowOf u base extra j k)) ++
    (List.range (3*s)).map fun k => (u,rowOf u base extra u k)

def pairBits (p : ℕ) : Night → ℕ
  | (a::b::c::_)::T =>
    (((2^b ||| 2^c) <<< (p*a)) ||| ((2^a ||| 2^c) <<< (p*b)) ||| ((2^a ||| 2^b) <<< (p*c)))
      ||| pairBits p T
  | _ => 0

def allPairs (p : ℕ) : List (ℕ × Night) → ℕ
  | [] => 0
  | r::R => pairBits p r.2 ||| allPairs p R

def ownPairs (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => (((4095 <<< (a/12*12)) &&& full p) <<< (p*a)) ||| ownPairs p a

def sizeAt (u i : ℕ) : ℕ := bif Nat.beq i u then 6 else 12

def rowOK (p g j : ℕ) (r : Night) : Bool :=
  r.all (fun T => Nat.beq T.length 3) && Nat.beq (3*r.length+g) p &&
    Nat.beq (vertexBits r ||| (full g <<< (12*j))) (full p)

def seedOK (u s : ℕ) (base extra : List (List ℕ)) : Bool :=
  let p := 12*u+6*s
  let R := rowsOf u s base extra
  R.all (fun r => rowOK p (sizeAt u r.1) r.1 r.2) &&
    Nat.beq ((allPairs p R ||| ownPairs p p) &&& full (p*p)) (full (p*p))

end Ober
