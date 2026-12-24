import itertools
PAIRS=[(a,b) for a in range(6) for b in range(a+1,6)]
MK=sum(1<<(10*c+9) for c in range(6))
FULL=sum(1<<(10*c) for c in range(6))
spr=[(1<<(10*a))|(1<<(10*b)) for a,b in PAIRS]
SPR=sum(v<<(60*i) for i,v in enumerate(spr))
idp={p:i for i,p in enumerate(PAIRS)}
SPL=[]
for A in range(15):
    R=[c for c in range(6) if c not in PAIRS[A]]
    SPL.append([(idp[p],idp[tuple(c for c in R if c not in p)]) for p in itertools.combinations(R,2)])
SB=sum((SPL[A][j][0]|SPL[A][j][1]<<4)<<(8*(6*A+j)) for A in range(15) for j in range(6))
def tc(A,B):
    if set(PAIRS[A])&set(PAIRS[B]): return 15
    return idp[tuple(c for c in range(6) if c not in PAIRS[A] and c not in PAIRS[B])]
TC=sum(tc(A,B)<<(4*(15*A+B)) for A in range(15) for B in range(15))
PERMS=list(itertools.permutations(range(6)))   # PERMS[k][c] = place of column c
PW=sum(sum((PERMS[k][c]+5-c)<<(4*c) for c in range(6))<<(24*k) for k in range(720))
if __name__=='__main__':
    print(hex(MK),hex(FULL))
    s='''import Mathlib.Tactic

/-!
The checker for the case lists: the functions. They are run by Lean's kernel, so everything is a small definition with bare recursors on whole numbers;
values are passed on as terms that have not been computed yet, because the kernel remembers the value of a term.

A *type* is one number with six fields of 10 bits, one for each colour: bit `e` of the field `c` says that the colour `c` is on the end `e`; bit 9 is always set.
The colours come in the pairs 0,1 | 2,3 | 4,5. The table lists good types; a type is good if it extends to the patch (`exs`), or if for all possible
pairings of the ends some switch gives a type that is earlier in the table up to a permutation of the colours and a symmetry of the patch (`run`).
-/

namespace BFS

noncomputable section

/-- `f n`, with `n` computed first -/
def fr {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n
/-- `if b then x else y` -/
def br (b x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y x b
/-- `b && x` -/
def an (b x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false x b

/-- A table: blocks of 128 words of 60 bits; the block `h` is found by the binary digits of `h`, lowest first. -/
inductive Tr | lf (n : Nat) | nd (l r : Tr)
def Tr.get (t : Tr) : Nat → Nat :=
  Tr.rec (motive := fun _ => Nat → Nat) (fun n _ => n)
    (fun _ _ fl fr i => Bool.rec (motive := fun _ => Nat) (fl (Nat.div i 2)) (fr (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 1)) t
def tab (t : Tr) (j : Nat) : Nat := fr (Nat.div j 128) fun h => Nat.mod (Nat.shiftRight (t.get h) (Nat.mul 60 (Nat.mod j 128))) 0x1000000000000000

/-- What the checker needs to know about a patch: the table, the symmetries, the number of bits for a symmetry, the places of the switches, and
the list of the sets of edges that meet every vertex of the patch once. -/
structure Prm where
  t : Tr
  am : Nat → Nat → Nat
  wa : Nat
  dm : Nat
  pm : Nat
  tw : Nat

/-- bit 9 of each field -/
def mk6 : Nat := %s

/-- The 720 permutations; four bits for each colour `c`: its new place, plus 5, minus `c`. -/
def pws : Nat := %s
def pw (k : Nat) : Nat := Nat.mod (Nat.shiftRight pws (Nat.mul 24 k)) 0x1000000
def sh (c k : Nat) : Nat := Nat.mul 10 (Nat.mod (Nat.shiftRight (pw k) (Nat.mul 4 c)) 16)
/-- The fields of `x` in a new order, 50 bits further up. -/
def perm (x k : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land x 0x3ff) (sh 0 k)) (Nat.lor (Nat.shiftLeft (Nat.land x 0xffc00) (sh 1 k))
    (Nat.lor (Nat.shiftLeft (Nat.land x 0x3ff00000) (sh 2 k)) (Nat.lor (Nat.shiftLeft (Nat.land x 0xffc0000000) (sh 3 k))
      (Nat.lor (Nat.shiftLeft (Nat.land x 0x3ff0000000000) (sh 4 k)) (Nat.shiftLeft (Nat.land x 0xffc000000000000) (sh 5 k))))))

/-- `x` is a type in the table before the place `B`. The record `r`: 18 bits for the place, 10 for the permutation, then the symmetry. -/
def hit (C : Prm) (B x r : Nat) : Bool :=
  an (Nat.ble (Nat.succ (Nat.mod r 0x40000)) B)
    (fr (Nat.mod (Nat.shiftRight r 18) 1024) fun k =>
      Nat.beq (perm (C.am (Nat.mod (Nat.shiftRight r 28) (Nat.pow 2 C.wa)) x) k) (Nat.shiftLeft (tab C.t (Nat.mod r 0x40000)) 50))

/-- `x` after the switch `m` -/
def sw (x m : Nat) : Nat := Nat.xor (Nat.xor x m) (Nat.shiftLeft m 10)

/-- The sum (without carries) of some of the masks -/
def sel (K : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun m _ ih r => Nat.xor (Nat.mul m (Nat.mod r 2)) (ih (Nat.div r 2))) K

/-- the lowest bit removed, and the lowest bit -/
def cl (C : Nat) : Nat := Nat.land C (Nat.sub C 1)
def lo (C : Nat) : Nat := Nat.xor C (cl C)

/-- All partners in `Q` of the end `b`. -/
def kids (T : Nat → Nat → List Nat → (Nat → Bool) → Bool) (b D : Nat) (K : List Nat) (n : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ _ _ => false)
    (fun _ ih Q s c => br (Nat.beq Q 0) (c s) (T (Nat.xor D (lo Q)) s (List.cons (Nat.xor b (lo Q)) K) fun s' => ih (cl Q) s' c)) n

/-- Read a tree from the tape `s`: a leaf (1, then `ws` bits that choose known pairs, then a record of `w` bits), or a question "which end is the partner of `p`?"
(0, then 6 bits for `p`, then the trees for all possible answers). `D`: the ends whose partner is not known yet, `K`: the known pairs. -/
def tree (lf : Nat → Nat → Bool) (w ws : Nat) (n : Nat) : Nat → Nat → List Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → (Nat → Bool) → Bool) (fun _ _ _ _ => false)
    (fun _ ih D s K c => br (Nat.beq (Nat.mod s 2) 1)
      (an (lf (sel K (Nat.mod (Nat.div s 2) (Nat.pow 2 ws))) (Nat.shiftRight s (Nat.succ ws))) (c (Nat.shiftRight s (Nat.add (Nat.succ ws) w))))
      (fr (Nat.mod (Nat.div s 2) 64) fun p =>
        an (Nat.beq (Nat.land D (Nat.shiftLeft 1 p)) (Nat.shiftLeft 1 p))
          (kids ih (Nat.shiftLeft 1 p) (Nat.xor D (Nat.shiftLeft 1 p)) K 11
            (Nat.land (Nat.xor D (Nat.shiftLeft 1 p)) (Nat.shiftLeft 0x3ff (Nat.mul 20 (Nat.div p 20)))) (Nat.shiftRight s 7) c))) n

/-- The type at the place `i`; its tree uses only places before `B`. -/
def ty (C : Prm) (B ws i s : Nat) (c : Nat → Bool) : Bool :=
  fr (tab C.t i) fun x => an (Nat.beq (Nat.land x mk6) mk6)
    (tree (fun m r => hit C B (sw x m) r) (Nat.add 28 C.wa) ws 12 (Nat.land (Nat.xor x (Nat.shiftRight x 10)) C.dm) s List.nil c)

/-- `n` types, from the place `i` -/
def tys (C : Prm) (B ws n : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ s c => c s) (fun _ ih i s c => ty C B ws i s fun s' => ih (Nat.succ i) s' c) n

/-- Blocks of types from the place `i` to the place `hi`. A block: 5 bits for the number of types, 3 for `ws`, then the trees. -/
def run (C : Prm) (hi : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun i => Nat.beq i hi)
    (fun s _ ih i => tys C i (Nat.mod (Nat.div s 32) 8) (Nat.mod s 32) i (Nat.shiftRight s 8) fun _ => fr (Nat.add i (Nat.mod s 32)) ih) l

/-! ### Types that extend to the patch -/

/-- An entry of the list of sets of edges: bits 0 to 8 for the ends, bit 9 set, then three bits for each inner edge. -/
def pmw (C : Prm) (j : Nat) : Nat := Nat.mod (Nat.shiftRight C.pm (Nat.mul 60 j)) 0x1000000000000000
def pmc (C : Prm) (j : Nat) : Nat := Nat.mod (pmw C j) 0x400
def pmx (C : Prm) (j : Nat) : Nat := Nat.shiftRight (pmw C j) 10
/-- `x` is made of the ends of the six sets whose numbers are on the tape, and these use every inner edge twice. -/
def exw (C : Prm) (n : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun x _ a _ => an (Nat.beq x 0) (Nat.beq a C.tw))
    (fun _ ih x s a _ => fr (Nat.mod s 256) fun j => an (Nat.beq (Nat.mod x 0x400) (pmc C j)) (ih (Nat.div x 0x400) (Nat.div s 256) (Nat.add a (pmx C j)) 0)) n
def exs (C : Prm) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih i s => fr (tab C.t i) fun x => an (Nat.beq (Nat.land x mk6) mk6) (an (exw C 6 x (Nat.mod s 0x1000000000000) 0 0) (ih (Nat.succ i) (Nat.shiftRight s 48)))) n
/-- Blocks of 16 types that extend to the patch, from the place `i` to the place `hi` -/
def exr (C : Prm) (hi : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun i => Nat.ble hi i) (fun s _ ih i => an (exs C 16 i s) (fr (Nat.add i 16) ih)) l

/-! ### The labellings of the patch without the deleted edges

The 15 pairs of colours have numbers 0, ..., 14 for 01, 02, 03, 04, 05, 12, ..., 45. -/

/-- The pair `q` as a number: bit `10 c` is set if the colour `c` is in it. -/
def sprs : Nat := %s
def spr (q : Nat) : Nat := Nat.mod (Nat.shiftRight sprs (Nat.mul 60 q)) 0x1000000000000000
/-- For each pair the six ways to split the other four colours. -/
def spls : Nat := %s
def spl (a j : Nat) : Nat := Nat.shiftRight spls (Nat.mul 8 (Nat.add (Nat.mul 6 a) j))
def sb (a j : Nat) : Nat := Nat.mod (spl a j) 16
def sc (a j : Nat) : Nat := Nat.mod (Nat.shiftRight (spl a j) 4) 16
/-- For two disjoint pairs the third one, 15 if they are not disjoint. -/
def thds : Nat := %s
def thd (a b : Nat) : Nat := Nat.mod (Nat.shiftRight thds (Nat.mul 4 (Nat.add (Nat.mul 15 a) b))) 16

/-- The type with the pairs `l` on the ends -/
def hor (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun q _ ih => Nat.lor (spr q) (Nat.shiftLeft ih 1)) l

abbrev St := List Nat → (List Nat → Bool) → Bool
/-- the next number of the tape -/
def nx (f : St) : St := fun s c => List.rec (motive := fun _ => Bool) false (fun _ s' _ => f s' c) s
/-- A vertex with the pair `a` on one edge: all pairs on the two others -/
def sp (a : Nat) (f : Nat → Nat → St) : St := fun s c => fr a fun a =>
  f (sb a 0) (sc a 0) s fun s => f (sb a 1) (sc a 1) s fun s => f (sb a 2) (sc a 2) s fun s =>
  f (sb a 3) (sc a 3) s fun s => f (sb a 4) (sc a 4) s fun s => f (sb a 5) (sc a 5) s c
/-- A vertex with the pairs `a`, `b` on two edges -/
def la (a b : Nat) (f : Nat → St) : St := fun s c => fr a fun a => fr b fun b => fr (thd a b) fun d => br (Nat.beq d 15) (c s) (f d s c)
/-- All 15 pairs -/
def al (f : Nat → St) : St := fun s c =>
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ s => c s) (fun _ ih q s => f q s (ih (Nat.succ q))) 15 0 s
/-- The ends have the pairs `l`: the type is in the table. -/
def lf (C : Prm) (N : Nat) (l : List Nat) : St := fun s c =>
  List.rec (motive := fun _ => Bool) false (fun r s' _ => an (hit C N (Nat.lor mk6 (hor l)) r) (c (List.cons (Nat.shiftRight r (Nat.add 28 C.wa)) s'))) s

end

end BFS
''' % (hex(MK),hex(PW),hex(SPR),hex(SB),hex(TC))
    open('/home/user/bb25/conjectures/berge_fulkerson_surfaces/Check.lean','w').write(s)
