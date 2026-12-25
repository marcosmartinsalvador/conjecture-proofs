# writes Tri8.lean from the output of tri_cert.cpp
import sys
L=[l.split() for l in open(sys.argv[1])]
n,mp,s0=map(int,L[0]);pats=[(int(l[0]),int(l[1]),list(map(int,l[2:]))) for l in L[1:1+mp]]
cl=[list(map(int,l)) for l in L[1+mp:1+mp+n]]
assert s0==0
used=sorted({-1-t for r in cl for t in r[2:] if t<0});ix={q:i for i,q in enumerate(used)}
PT=0
for i,r in enumerate(cl): PT|=(r[0]|r[1]<<18)<<(24*i)
TT=0
for i,r in enumerate(cl):
    for a in range(8):
        t=r[2+a];TT|=(t if t>=0 else 4096+ix[-1-t])<<(13*(8*i+a))
MT=0;pl=[]
for i,q in enumerate(used):
    m,sh,p=pats[q];w=p[-1]+1
    assert w+sh<=7
    MT|=(m<<(3*sh))<<(21*i);pl.append("(%d, %d, %s)"%(sh,w,str(p[2:-2])))
o='''import conjectures.posa_square_cycle.Win

/-!
**Three joined points see at most `15c/8` places together.** The certificate is an automaton with
%d states. State `i` knows some of the ones in the last six columns (18 bits) and has a value; for
each next column there is a next state whose value is lower by at least `8 ones - 15`, or a move.
Written by `small/tri_lean.py`.
-/

namespace Posa.Win

def NS : ℕ := %d
def NP : ℕ := %d
def PT : ℕ := 0x%x
def TT : ℕ := 0x%x
def MT : ℕ := 0x%x
/-- shift, window and points of the moves -/
def ML : List (ℕ × ℕ × List ℕ) := [%s]

def ent (i : ℕ) : ℕ := (PT >>> (24 * i)) %% 2 ^ 24
def tgt (i a : ℕ) : ℕ := (TT >>> (13 * (8 * i + a))) %% 2 ^ 13
def mv (q : ℕ) : ℕ := (MT >>> (21 * q)) %% 2 ^ 21
def pop (a : ℕ) : ℕ := a %% 2 + a / 2 %% 2 + a / 4 %% 2

def chk1 (i a : ℕ) : Bool :=
  let e := ent i
  let m := (e %% 2 ^ 18) ||| (a <<< 18)
  let j := tgt i a
  if j < 4096 then
    j < NS && ((ent j %% 2 ^ 18) &&& (m >>> 3) == ent j %% 2 ^ 18) && Nat.ble (8 * pop a + ent j / 2 ^ 18) (e / 2 ^ 18 + 15)
  else j - 4096 < NP && (mv (j - 4096) &&& m == mv (j - 4096))

def chkm (q : ℕ) : Bool :=
  let x := ML.getD q (0, 0, [])
  okp 3 (mv q >>> (3 * x.1)) x.2.1 x.2.2 && ((mv q >>> (3 * x.1)) <<< (3 * x.1) == mv q)

theorem chkm_true : ((List.range NP).all chkm) = true := by decide +kernel

theorem chk_all : ((List.range 32).all fun i => (List.range 64).all fun j => (List.range 8).all fun a =>
    Nat.ble NS (64 * i + j) || chk1 (64 * i + j) a) = true := by decide +kernel

end Posa.Win
'''%(n,n,len(used),PT,TT,MT,', '.join(pl))
open('Tri8.lean','w').write(o)
