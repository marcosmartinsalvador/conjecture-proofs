# writes Four8.lean from the output of four_cert.cpp
import sys
L=[l.split() for l in open(sys.argv[1])]
n,mp=map(int,L[0]);pats=[(int(l[0]),int(l[1]),list(map(int,l[2:]))) for l in L[1:1+mp]]
cl=[list(map(int,l)) for l in L[1+mp:1+mp+n]]
PT=0
for i,r in enumerate(cl): PT|=(r[0]|r[1]<<32)<<(40*i)
TT=0
for i,r in enumerate(cl):
    for a in range(16):
        t,s=r[2+2*a],r[3+2*a]
        TT|=((t if t>=0 else 4096+(-1-t))+8192*s)<<(24*(16*i+a))
MT=0;pl=[]
for i,(m,sh,p) in enumerate(pats):
    w=p[-1]+1
    MT|=(m<<(4*sh))<<(36*i);pl.append("(%d, %d, %s)"%(sh,w,str(p[2:-2])))
o='''import conjectures.posa_square_cycle.Win

/-!
**Four joined points see at most `39c/16` places together.** The certificate is an automaton with
%d states. State `i` knows some of the ones in the last eight columns (32 bits) and has a value; for
each next column there is a next state, with the four points renamed by a permutation `s`, whose value
is lower by at least `16 ones - 39`, or a move. Written by `small/four_lean.py`.
-/

namespace Posa.Win4

def NS : ℕ := %d
def NP : ℕ := %d
def PT : ℕ := 0x%x
def TT : ℕ := 0x%x
def MT : ℕ := 0x%x
/-- shift, window and points of the moves -/
def ML : List (ℕ × ℕ × List ℕ) := [%s]

def ent (i : ℕ) : ℕ := (PT >>> (40 * i)) %% 2 ^ 40
def tgt (i a : ℕ) : ℕ := (TT >>> (24 * (16 * i + a))) %% 2 ^ 24
def mv (q : ℕ) : ℕ := (MT >>> (36 * q)) %% 2 ^ 36
def pop (a : ℕ) : ℕ := a %% 2 + a / 2 %% 2 + a / 4 %% 2 + a / 8 %% 2

/-- the points renamed: point `i` becomes point `s / 4 ^ i %% 4` -/
def prm (s P : ℕ) : ℕ :=
  ((P &&& 0x111111111) <<< (s %% 4)) ||| (((P >>> 1) &&& 0x111111111) <<< (s / 4 %% 4)) |||
    (((P >>> 2) &&& 0x111111111) <<< (s / 16 %% 4)) ||| (((P >>> 3) &&& 0x111111111) <<< (s / 64 %% 4))

def isp (s : ℕ) : Bool :=
  let a := s %% 4
  let b := s / 4 %% 4
  let d := s / 16 %% 4
  let e := s / 64 %% 4
  a != b && a != d && a != e && b != d && b != e && d != e

def chk1 (i a : ℕ) : Bool :=
  let e := ent i
  let m := (e %% 2 ^ 32) ||| (a <<< 32)
  let t := tgt i a
  let j := t %% 4096
  let s := t / 8192
  isp s && if t / 4096 %% 2 = 0 then
    let q := prm s (ent j %% 2 ^ 32)
    j < NS && (q &&& (m >>> 4) == q) && Nat.ble (16 * pop a + ent j / 2 ^ 32) (e / 2 ^ 32 + 39)
  else
    let q := prm s (mv j)
    j < NP && (q &&& m == q)

def chkm (q : ℕ) : Bool :=
  let x := ML.getD q (0, 0, [])
  Win.okp 4 (mv q >>> (4 * x.1)) x.2.1 x.2.2 && ((mv q >>> (4 * x.1)) <<< (4 * x.1) == mv q)

theorem chkm_true : ((List.range NP).all chkm) = true := by decide +kernel

theorem chk_all : ((List.range 32).all fun i => (List.range 64).all fun j => (List.range 16).all fun a =>
    Nat.ble NS (64 * i + j) || chk1 (64 * i + j) a) = true := by decide +kernel

end Posa.Win4
'''%(n,n,mp,PT,TT,MT,', '.join(pl))
o=o.replace("open","open")
open('Four8.lean','w').write(o.replace("namespace Posa.Win4\n","namespace Posa.Win4\n",1))
