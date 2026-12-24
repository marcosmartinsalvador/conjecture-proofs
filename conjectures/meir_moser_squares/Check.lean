/-!
The checker for the start: the steps. Whole numbers only, in units of `2^-96`. See `FORMAT.md`.

Everything is a small definition with bare recursors. Values are passed on as terms that have not been computed yet: the kernel remembers the value of
a term, so a term that is used three times is computed once. Continuations come last, or their new arguments do, so that no `fun` is needed.
-/

namespace MeirMoser.Check

noncomputable section

/-! ### Basics -/

/-- `if b then x else y` -/
def br (b x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y x b
/-- `if b then x else y` -/
def bn (b : Bool) (x y : Nat) : Nat := Bool.rec (motive := fun _ => Nat) y x b
/-- `f n`, with `n` computed first. Not used in this file, only for the beginning and the end of a part (`Stop.lean`). -/
def frc {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

/-- Free boxes: width, height, bound for the error of both. -/
inductive Stk | nil | box (w h e : Nat) (s : Stk)
/-- Updates of the load words: index of the word, what to add; the indices go up. Also used for the blocks of a grid. -/
inductive Up | nil | cons (i v : Nat) (r : Up)
/-- The load words. In `nd m l r` the words with index below `m` are in `l`. -/
inductive Tr | lf (n : Nat) | nd (m : Nat) (l r : Tr)
/-- The table of the label intervals. The leaf `lf lo bs pw fw d` has the entries `lo, lo + 1, ...`; entry `lo + i` is read from
`y = d / 2^(i * fw)`: it starts at the label `bs + y % pw`, its place in the order of use is `y / pw % 2^21`, and the next entry follows. -/
inductive Tab | lf (lo bs pw fw d : Nat) | nd (m : Nat) (l r : Tab)

/-- `2^96`, the unit. -/
def U : Nat := 0x1000000000000000000000000
/-- `2^95` -/
def U2 : Nat := 0x800000000000000000000000
/-- `2^108 = 4096 * 2^96`. -/
def B0 : Nat := 0x1000000000000000000000000000
/-- `2^108 + 1` -/
def B1 : Nat := 0x1000000000000000000000000001
/-- `2^63`, the size `2^-33`. -/
def TT : Nat := 0x8000000000000000
/-- `61 * 2^48`. -/
def LO : Nat := 0x3d000000000000
/-- `2^28`, the error of a sum. -/
def E0 : Nat := 0x10000000
/-- `2^21` -/
def P21 : Nat := 0x200000
/-- `2^29` -/
def P29 : Nat := 0x20000000
/-- `2^36` -/
def P36 : Nat := 0x1000000000
/-- `2^44` -/
def P44 : Nat := 0x100000000000
/-- `2^52` -/
def P52 : Nat := 0x10000000000000

/-- `1/n` in units, rounded down -/
def inv (n : Nat) : Nat := Nat.div U n

/-! ### Sums of `1/(n + t r)`, `t < q` -/

/-- `s` and the terms, each rounded down -/
def sumL (r q : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ s => s) (fun _ ih n s => ih (Nat.add n r) (Nat.add s (Nat.div U n))) q
def ap2 (q r m t : Nat) : Nat :=
  Nat.add t (Nat.div (Nat.mul t (Nat.mul (Nat.mul r r) (Nat.sub (Nat.mul q q) 1))) (Nat.mul 3 (Nat.mul m m)))
def ap1 (q r m : Nat) : Nat := ap2 q r m (Nat.div (Nat.mul (Nat.mul 2 q) U) m)
/-- `ap n q r` of `Sum.lean` if `q * r * 8192 ≤ n`, else the sum of the terms. -/
def sum (n q r : Nat) : Nat :=
  bn (Nat.ble (Nat.mul (Nat.mul q r) 8192) n) (ap1 q r (Nat.add (Nat.mul 2 n) (Nat.mul (Nat.sub q 1) r))) (sumL r q n 0)

/-! ### Load words

Word `i` belongs to the bins `32 i, ..., 32 i + 31`. It has fields of 96 bits. The lowest one means nothing: it is `i` and the sum of all that was
added to the next 96 fields, so that numbers differ in their last 64 bits, which is all that the kernel's hash looks at. Then come five groups of 32 fields:
points `p`, starts `s` and ends `x` of window charges (in units of `2^-44`), starts and ends of densities (in units of 16). -/

/-- Add `v` to the word `i`. -/
def Tr.upd (t : Tr) (i v : Nat) : (Tr → Bool) → Bool :=
  Tr.rec (motive := fun _ => (Tr → Bool) → Bool) (fun n c => c (Tr.lf (Nat.add n v)))
    (fun m l r al ar c => br (Nat.ble m i) (ar fun r' => c (Tr.nd m l r')) (al fun l' => c (Tr.nd m l' r))) t

/-- Add the updates to the words with index below `hi`; give the rest on. -/
def Tr.adds (t : Tr) : Nat → Up → (Tr → Up → Bool) → Bool :=
  Tr.rec (motive := fun _ => Nat → Up → (Tr → Up → Bool) → Bool)
    (fun n _ u c => Up.rec (motive := fun _ => Bool) false (fun _ v u' _ => c (Tr.lf (Nat.add n v)) u') u)
    (fun m l r al ar hi u c => Up.rec (motive := fun _ => Bool) false
      (fun i _ _ _ => br (Nat.ble m i) (ar hi u fun r' => c (Tr.nd m l r'))
        (al m u fun l' u' => Up.rec (motive := fun _ => Bool) (c (Tr.nd m l' r) Up.nil)
          (fun j _ _ _ => br (Nat.ble hi j) (c (Tr.nd m l' r) u') (br (Nat.ble m j) (ar hi u' fun r' => c (Tr.nd m l' r')) false)) u')) u) t

/-- The words `lo, ..., lo + 2^d - 1`; the word `i` starts as `i`. -/
def Tr.zero (d : Nat) : Nat → (Tr → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → (Tr → Bool) → Bool) (fun lo c => c (Tr.lf lo))
    (fun d ih lo c => ih lo fun l => ih (Nat.add lo (Nat.pow 2 d)) fun r => c (Tr.nd (Nat.add lo (Nat.pow 2 d)) l r)) d

/-- All updates must be used. The words are `2^10, ..., 2^10 + 2^13 - 1`. -/
def Tr.add (t : Tr) (c : Tr → Bool) (u : Up) : Bool :=
  Up.rec (motive := fun _ => Bool) false (fun i _ _ _ => br (Nat.ble 0x400 i) (br (Nat.ble 0x2400 i) false
    (Tr.adds t 0x2400 u fun t' u' => Up.rec (motive := fun _ => Bool) (c t') (fun _ _ _ _ => false) u')) false) u

/-- A family in the bins `J₁, ..., J - 1`: `v = ch + density * 2^(64*96)`. -/
def ev (J J₁ ch v : Nat) (tr : Tr) (c : Tr → Bool) : Bool :=
  Tr.upd tr (Nat.div J₁ 32) (Nat.add ch (Nat.shiftLeft v (Nat.mul 96 (Nat.add 33 (Nat.mod J₁ 32))))) fun tr =>
  Tr.upd tr (Nat.div J 32) (Nat.add ch (Nat.shiftLeft v (Nat.mul 96 (Nat.add 65 (Nat.mod J 32))))) c

/-! ### Reading the tape and the bins -/

/-- Read a word of 29 bits. A chunk ends with a 1. -/
def rd (cur : Nat) (tp : List Nat) (c : Nat → Nat → List Nat → Bool) : Bool :=
  br (Nat.ble cur 1)
    (List.rec (motive := fun _ => Bool) false (fun a tp' _ => c (Nat.mod a P29) (Nat.div a P29) tp') tp)
    (c (Nat.mod cur P29) (Nat.div cur P29) tp)

/-- Put a family with heights from `lo` to `hi` in the bins `J₁, ..., J - 1`. -/
def fml (lo hi : Nat) (tr : Tr) (J J₁ ch v : Nat) (c : Tr → Bool) : Bool :=
  br (Nat.ble (Nat.mul (Nat.pow J₁ 3) hi) B0) (br (Nat.ble B1 (Nat.mul (Nat.pow J 3) lo)) (ev J J₁ ch v tr c) false) false

def bin1 (z y : Nat) (c : Nat → Nat → Bool) : Bool := c (Nat.add 0x8000 z) (Nat.add 0x8000 (Nat.sub z (Nat.succ (Nat.div (Nat.pow y 3) 0x8000))))
/-- The bins that the word `x` stands for: `J = 2^15 + z` and `J₁ = 2^15 + (z - 1 - y^3 / 2^15)`, with `z = x % 2^18` and `y = x / 2^18`.
Both are from `2^15` to `2^15 + 2^18 - 1`, so their words are in the tree. -/
def bin (x : Nat) (c : Nat → Nat → Bool) : Bool := bin1 (Nat.mod x 0x40000) (Nat.div x 0x40000) c

/-! ### Rows point by point

The heights are `H - f n, H - f (n + s), ...` with `|H - (g + d/2)| ≤ d/2`: the row `n` is between `g - f n` and `g - f n + d`. -/

/-- What is left to do for a list of points: label, bin of the last point, word being filled, its new content, words done. -/
abbrev PL := Nat → Nat → Nat → Nat → Up → Bool

/-- Put `v` in word `i'`. -/
def pt2 (K : PL) (n x i a : Nat) (u : Up) (i' v : Nat) : Bool :=
  br (Nat.beq i i') (K n x i (Nat.add a v) u) (K n x i' v (Up.cons i a u))
/-- Put a point in bin `x`. -/
def pt1 (K : PL) (wt n x i a : Nat) (u : Up) : Bool :=
  pt2 K n x i a u (Nat.div x 32) (Nat.add wt (Nat.shiftLeft wt (Nat.mul 96 (Nat.succ (Nat.mod x 32)))))
/-- The point has its top above the bin `x`: put it in the bins `x` and `y = x - 1`. -/
def pnt3 (K : PL) (wt hi n x i a : Nat) (u : Up) (y : Nat) : Bool :=
  br (Nat.ble (Nat.mul (Nat.pow y 3) hi) B0) (pt1 (fun n _ => pt1 K wt n y) wt n x i a u) false
def pnt2 (K : PL) (wt hi n x i a : Nat) (u : Up) : Bool :=
  br (Nat.ble (Nat.mul (Nat.pow x 3) hi) B0) (pt1 K wt n x i a u) (pnt3 K wt hi n x i a u (Nat.sub x 1))
/-- One Newton step for the cube root of `Q`: never below the whole cube root. -/
def nw (Q x : Nat) : Nat := Nat.div (Nat.add (Nat.mul 2 x) (Nat.div Q (Nat.mul x x))) 3
/-- Two of them -/
def nw2 (Q x : Nat) : Nat := nw Q (nw Q x)
/-- A point with height from `lo` to `lo + d`; its bin comes from `x` by `F`, which is `nw` or `nw2`. -/
def pnt (F : Nat → Nat → Nat) (K : PL) (d wt lo n x i a : Nat) (u : Up) : Bool := pnt2 K wt (Nat.add lo d) n (F (Nat.div B0 lo) x) i a u
/-- `k` points -/
def pts (F : Nat → Nat → Nat) (f : Nat → Nat) (s g d wt k : Nat) (c : Up → Bool) : PL :=
  Nat.rec (motive := fun _ => PL) (fun _ _ i a u => c (Up.cons i a u))
    (fun _ ih n x i a u => pnt F ih d wt (Nat.sub g (f n)) (Nat.add n s) x i a u) k

/-- A point whose bins are given. -/
def ptg (lo hi wt : Nat) (tr : Tr) (c : Tr → Bool) (J J₁ : Nat) : Bool := fml lo hi tr J J₁ wt wt c
/-- `k` points, each with a word of the tape for its bins. -/
def ptw (f : Nat → Nat) (s g d wt k : Nat) (c : Nat → List Nat → Tr → Bool) : Nat → Nat → List Nat → Tr → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Tr → Bool) (fun _ => c)
    (fun _ ih n cur tp tr => rd cur tp fun x cur tp =>
      bin x (ptg (Nat.sub g (f n)) (Nat.add (Nat.sub g (f n)) d) wt tr (ih (Nat.add n s) cur tp))) k

/-! ### The load of a family

`k` rows of width at most `wt / 2^44`, at heights `H - f n, H - f (n + s), ...` between `lo` and `hi`; neighbours are at least `R/N` apart, and the
density is at most `16 D`. Mode 0: evenly spread. 1: not more than `m` in any window. 2 and 3: point by point with one or two
Newton steps; the tape gives a first guess. 4: point by point, bins given. -/

def ld1 (wt k N R D V : Nat) (lo hi : Nat) (c : Nat → Tr → Bool) (md : Nat) (tr : Tr) (J J₁ : Nat) : Bool :=
  br (Nat.beq md 0) (fml lo hi tr J J₁ wt (Nat.add wt (Nat.shiftLeft D 6144)) (c (Nat.add V (Nat.add wt D))))
    ((fun ch => fml lo hi tr J J₁ ch ch (c (Nat.add V ch)))
      (Nat.mul wt ((fun m => bn (Nat.ble k m) k m) (Nat.succ (Nat.div (Nat.mul 196608 N) (Nat.mul R (Nat.pow J₁ 4)))))))

def lds (md : Nat) (f : Nat → Nat) (s g d wt k n N R D lo hi V : Nat) (tr : Tr) (c : Nat → List Nat → Nat → Tr → Bool) (cur : Nat) (tp : List Nat) : Bool :=
  br (Nat.ble LO lo) (br (Nat.ble hi TT)
    (br (Nat.ble md 1) (rd cur tp fun x cur tp => bin x (ld1 wt k N R D V lo hi (c cur tp) md tr))
      (br (Nat.ble md 3)
        (rd cur tp fun x cur tp => br (Nat.beq x 0) false ((fun F =>
          pts F f s g d wt k (Tr.add tr (c cur tp (Nat.add V (Nat.mul k wt)))) n x (Nat.div x 32) 0 Up.nil)
          (Bool.rec (motive := fun _ => Nat → Nat → Nat) nw2 nw (Nat.beq md 2))))
        (ptw f s g d wt k (fun cur tp => c cur tp (Nat.add V (Nat.mul k wt))) n cur tp tr))) false) false

/-! ### The table of labels -/

def look2 (c : Nat → Nat → Nat → Bool) (bs a z : Nat) : Bool := c (Nat.add bs a) (Nat.sub (Nat.div z P21) a) (Nat.mod z P21)
def look1 (c : Nat → Nat → Nat → Bool) (bs pw y : Nat) : Bool := look2 c bs (Nat.mod y pw) (Nat.div y pw)
/-- The entry `i`: first label, number of labels, place in the order of use. -/
def Tab.look (t : Tab) (i : Nat) (c : Nat → Nat → Nat → Bool) : Bool :=
  Tab.rec (motive := fun _ => Bool)
    (fun lo bs pw fw d => look1 c bs pw (Nat.mod (Nat.shiftRight d (Nat.mul fw (Nat.sub i lo))) (Nat.mul (Nat.mul pw pw) P21)))
    (fun m _ _ l r => br (Nat.ble m i) r l) t

/-! ### The machine -/

/-- What is left to do, as a function of the state: the box in hand (width, height, error), the other boxes, the place of the next entry, the sum of the
ends and the row heights, rest of the present chunk of the tape, the other chunks, the sum of all charges and densities, the load words. -/
abbrev Mc := Nat → Nat → Nat → Stk → Nat → Nat → Nat → List Nat → Nat → Tr → Bool

/-- Take the next box in hand. -/
def pop (K : Mc) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) : Bool :=
  Stk.rec (motive := fun _ => Bool) false (fun w h e s' _ => K w h e s' t A cur tp V tr) s

def fin1 (K : Mc) (a b e : Nat) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) : Bool :=
  br (Nat.ble (Nat.add a e) TT) (pop K s t (Nat.add A (Nat.add b e)) cur tp V tr) false
/-- The box in hand becomes an end. -/
def fin (K : Mc) : Mc := fun w h e s t A cur tp V tr => br (Nat.ble w h) (fin1 K w h e s t A cur tp V tr) (fin1 K h w e s t A cur tp V tr)

def dump1 (c : Nat → Tr → Bool) (lo hi ch V : Nat) (tr : Tr) (J J₁ : Nat) : Bool :=
  br (Nat.ble LO lo) (br (Nat.ble hi TT) (fml lo hi tr J J₁ ch ch (c (Nat.add V ch))) false) false
/-- The box in hand is cut into `q` rows of width `h` and height `w / q`. -/
def dump (K : Mc) (q : Nat) : Mc := fun w h e s t A cur tp V tr =>
  rd cur tp fun x cur tp => bin x (dump1 (pop K s t (Nat.add A (Nat.add w e)) cur tp)
    (Nat.div (Nat.sub w e) q) (Nat.succ (Nat.div (Nat.add w e) q)) (Nat.succ (Nat.div (Nat.mul q (Nat.add h e)) P52)) V tr)

/-- What to do with the end of a row: 0 keep it in hand, 1 an end, `q + 1` cut into `q` rows. -/
def tail (K : Mc) (tl : Nat) : Mc := fun w h e s t A cur tp V tr =>
  br (Nat.beq tl 0) (K w h e s t A cur tp V tr) (br (Nat.beq tl 1) (fin K w h e s t A cur tp V tr) (dump K (Nat.sub tl 1) w h e s t A cur tp V tr))

/-- Rows for the squares `n, ..., n + k - 1` (their sum is `S`) under the ceiling `ce` with error `ee`; `c` gets the new `A` first. -/
def run (c : Nat → Nat → List Nat → Nat → Tr → Bool) (md n k S ce ee A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) : Bool :=
  lds md inv 1 (Nat.sub ce (Nat.succ ee)) (Nat.succ (Nat.mul 2 ee)) (Nat.succ (Nat.div P44 n)) k n (Nat.mul (Nat.add n k) (Nat.add n k)) 1
    (Nat.succ (Nat.div (Nat.mul (Nat.add n k) (Nat.add n k)) (Nat.mul 16 n)))
    (Nat.sub ce (Nat.add ee (Nat.succ (inv n)))) (Nat.sub (Nat.add ce ee) (inv (Nat.sub (Nat.add n k) 1))) V tr
    (c (Nat.add A (Nat.sub (Nat.add (Nat.mul k (Nat.add ce ee)) E0) S))) cur tp

/-- The gaps over the squares `n, n + 1, ...` as boxes of their own. -/
def gps (h e k : Nat) : Nat → Stk → Stk :=
  Nat.rec (motive := fun _ => Nat → Stk → Stk) (fun _ s => s) (fun _ ih n s => ih (Nat.succ n) (Stk.box (inv n) (Nat.sub h (inv n)) e s)) k

/-! ### The staggered grid

The box in hand is `X` wide and `Y` high. The grid has `r` rows; its columns come in blocks, each an entry of the table with `q * r` labels:
the columns start at `n, n + r, n + 2 r, ...`. The squares stand at the right end; the first column is the highest. -/

/-- The sum of a column -/
def csum (r n : Nat) : Nat := sum n r 1
/-- The sum of row `i` over the blocks -/
def rsum (r : Nat) (bl : Up) (i : Nat) : Nat := Up.rec (motive := fun _ => Nat) 0 (fun n q _ ih => Nat.add ih (sum (Nat.add n i) q r)) bl

/-- Tops as boxes of their own -/
def tbx (Y e r q : Nat) : Nat → Stk → Stk :=
  Nat.rec (motive := fun _ => Nat → Stk → Stk) (fun _ s => s)
    (fun _ ih n s => ih (Nat.add n r) (Stk.box (inv (Nat.sub (Nat.add n r) 1)) (Nat.sub Y (csum r n)) e s)) q

/-- Final tops of the block `n, q` (`q r` labels, up to `m`) under the ceiling `ce`; `e` is the error of `ce` and of a sum. -/
def top (c : Nat → Nat → List Nat → Nat → Tr → Bool) (md n m r q ce e hi A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) : Bool :=
  lds md (csum r) r (Nat.sub ce e) (Nat.mul 2 e) (Nat.succ (Nat.div P44 n)) q n (Nat.mul m m) (Nat.mul r r)
    (Nat.succ (Nat.div (Nat.mul m m) (Nat.mul 16 (Nat.mul n (Nat.mul r r))))) (Nat.sub ce (Nat.add e (csum r n))) hi V tr
    (c (Nat.add A (Nat.mul q hi))) cur tp
def topH (r m ce e : Nat) : Nat := Nat.sub (Nat.add ce e) (csum r (Nat.sub m r))

/-- The state while the blocks are read: first label, end of the last block, number of columns, the blocks `(first label, columns)`, the last one first;
boxes, place of the next entry, sum of ends and heights, tape, charges, load words. -/
abbrev Gc := Nat → Nat → Nat → Up → Stk → Nat → Nat → Nat → List Nat → Nat → Tr → Bool

/-- One block with the entry `(n, k)`; `md`: 0 the tops as boxes, else final in load mode `md - 1`; `z`: under a ceiling of its own. -/
def blk3 (K : Stk → Nat → Nat → Nat → List Nat → Nat → Tr → Bool) (r Y e md z : Nat) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) (n k q : Nat) : Bool :=
  br (Nat.beq md 0) (K (tbx Y (Nat.add e E0) r q n s) t A cur tp V tr)
    (br (Nat.beq z 0)
      (top (K s t) (Nat.sub md 1) n (Nat.add n k) r q Y (Nat.add e E0) (topH r (Nat.add n k) Y (Nat.add e E0)) A cur tp V tr)
      (rd cur tp fun m cur tp =>
        (fun ce => br (Nat.ble (Nat.add ce e) Y)
          (top (K (Stk.box (sum (Nat.sub (Nat.add n r) 1) q r) (Nat.sub Y ce) (Nat.add e E0) s) t) (Nat.sub md 1) n (Nat.add n k) r q ce E0
            (topH r (Nat.add n k) ce E0) A cur tp V tr) false)
          (Nat.add (csum r n) (Nat.add E0 (Nat.mul m P36)))))
def blk2 (K : Gc) (r Y e md z a₀ pe c : Nat) (bl : Up) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) (n k q : Nat) : Bool :=
  br (Nat.beq (Nat.mul q r) k) (br (Nat.ble (Nat.add (csum r n) (Nat.add E0 e)) Y)
    (blk3 (K (bn (Nat.beq pe 0) n a₀) (Nat.add n k) (Nat.add c q) (Up.cons n q bl)) r Y e md z s (Nat.succ t) A cur tp V tr n k q) false) false
def blk1 (K : Gc) (r Y e md z a₀ pe c : Nat) (bl : Up) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) (n k p : Nat) : Bool :=
  br (Nat.beq p t) (br (Nat.ble pe n) (blk2 K r Y e md z a₀ pe c bl s t A cur tp V tr n k (Nat.div k r)) false) false
/-- Read `B` blocks. -/
def blk (T : Tab) (r Y e B : Nat) (K : Gc) : Gc :=
  Nat.rec (motive := fun _ => Gc) K
    (fun _ ih a₀ pe c bl s t A cur tp V tr => rd cur tp fun x cur tp =>
      T.look (Nat.mod x P21) (blk1 ih r Y e (Nat.mod (Nat.div x P21) 8) (Nat.div x 0x1000000) a₀ pe c bl s t A cur tp V tr)) B

/-- Strips as boxes of their own; the last one is `l` high, the others as the squares of the first column. -/
def sbx (X l e r a₀ : Nat) (bl : Up) (k : Nat) : Nat → Stk → Stk :=
  Nat.rec (motive := fun _ => Nat → Stk → Stk) (fun _ s => s)
    (fun j ih i s => ih (Nat.succ i) (Stk.box (Nat.sub X (rsum r bl i)) (bn (Nat.beq j 0) l (inv (Nat.add a₀ i))) e s)) k

/-- One column of cells. `X` has the sums of the rows over the columns to the right, `G` the partial sums of the next column on the right
(empty for the last column); `n` is the label, `g` the partial sum of this column. -/
def cel (e : Nat) (X : List Nat) : Nat → List Nat → Nat → Stk → (List Nat → List Nat → Stk → Stk) → Stk :=
  List.rec (motive := fun _ => Nat → List Nat → Nat → Stk → (List Nat → List Nat → Stk → Stk) → Stk) (fun _ _ _ s c => c [] [] s)
    (fun x X ih n G g s c =>
      List.rec (motive := fun _ => Stk) (c [Nat.add x (inv n)] [] s)
        (fun x₂ _ _ => List.rec (motive := fun _ => Stk)
          (ih (Nat.succ n) [] (Nat.add g (inv n)) s fun X' G' => c (Nat.add x (inv n) :: X') (Nat.add g (inv n) :: G'))
          (fun g₂ G _ => ih (Nat.succ n) G (Nat.add g (inv n)) (Stk.box (Nat.sub x x₂) (Nat.sub (Nat.add g (inv n)) g₂) e s)
            fun X' G' => c (Nat.add x (inv n) :: X') (Nat.add g (inv n) :: G')) G) X) X

/-- The columns of a block, from the last to the first. -/
def cbk (e r q : Nat) (c : List Nat → List Nat → Stk → Stk) : Nat → List Nat → List Nat → Stk → Stk :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat → Stk → Stk) (fun _ => c)
    (fun _ ih n X G s => cel e X n G 0 s (ih (Nat.sub n r))) q

/-- The cells of all blocks as boxes of their own. -/
def cls (e r : Nat) (bl : Up) : List Nat → List Nat → Stk → Stk :=
  Up.rec (motive := fun _ => List Nat → List Nat → Stk → Stk) (fun _ _ s => s) (fun n q _ ih => cbk e r q ih (Nat.add n (Nat.mul (Nat.sub q 1) r))) bl

/-- The cells: `cm = 0` boxes of their own, else ends; `v = 1/a₀` rounded up. -/
def cells (K : Mc) (r cm a₀ pe c : Nat) (bl : Up) (v : Nat) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) : Bool :=
  br (Nat.beq cm 0) (pop K (cls (Nat.add c r) r bl (List.replicate r 0) [] s) t A cur tp V tr)
    (br (Nat.ble (Nat.succ (Nat.div (Nat.mul c U) (Nat.mul a₀ a₀))) TT)
      (pop K s t (Nat.add A (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.mul r (Nat.sub r 1)) (Nat.sub v (inv (Nat.sub pe r))))
        (Nat.mul (Nat.mul c (Nat.sub c 1)) (Nat.sub v (inv (Nat.sub (Nat.add a₀ r) 1))))) 2))) cur tp V tr) false)

/-- Final strips: `W` is a bound for their heights. -/
def strp (c : Nat → Nat → List Nat → Nat → Tr → Bool) (md r X e pe cc : Nat) (bl : Up) (W hi A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) : Bool :=
  lds md (rsum r bl) 1 (Nat.sub X e) (Nat.mul 2 e) (Nat.succ (Nat.div W P52)) r 0 (Nat.mul pe pe) cc
    (Nat.succ (Nat.div (Nat.div (Nat.mul (Nat.succ (Nat.div W 0x10000000000)) (Nat.mul pe pe)) cc) 0x1000000000000000))
    (Nat.sub X (Nat.add e (rsum r bl 0))) hi V tr (c (Nat.add A (Nat.mul r hi))) cur tp

/-- The strips and the cells, when the blocks have been read. `sm`: 0 strips as boxes, else final in load mode `sm - 1`. `e'` is the error with that of the
sums, `G` the height at which the last strip starts. -/
def rest1 (K : Mc) (r sm cm X Y e' a₀ pe c : Nat) (bl : Up) (G : Nat) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) : Bool :=
  br (Nat.ble (Nat.add (rsum r bl 0) e') X)
    (br (Nat.beq sm 0)
      (cells K r cm a₀ pe c bl (Nat.succ (inv a₀)) (sbx X (Nat.sub Y G) e' r a₀ bl r 0 s) t A cur tp V tr)
      (strp (cells K r cm a₀ pe c bl (Nat.succ (inv a₀)) s t) (Nat.sub sm 1) r X e' pe c bl
        (bn (Nat.ble (Nat.succ (inv a₀)) (Nat.sub (Nat.add Y e') G)) (Nat.sub (Nat.add Y e') G) (Nat.succ (inv a₀)))
        (Nat.sub (Nat.add X e') (rsum r bl (Nat.sub r 1))) A cur tp V tr)) false
def rest (K : Mc) (r B sm cm X Y e : Nat) : Gc := fun a₀ pe c bl =>
  rest1 K r sm cm X Y (Nat.add e (Nat.mul (Nat.succ B) E0)) a₀ pe c bl (sum a₀ (Nat.sub r 1) 1)

def grid (T : Tab) (K : Mc) (r B : Nat) : Mc := fun w h e s t A cur tp V tr =>
  br (Nat.beq (Nat.mul r B) 0) false (rd cur tp fun x cur tp =>
    blk T r h e B (rest K r B (Nat.mod x 8) (Nat.div x 8) w h e) 0 0 0 Up.nil s t A cur tp V tr)

/-! ### One step

A word is `i + 2^21 * (tl + 8 * sw + 16 * op)`; the box in hand is turned first if `sw = 1`.
* `op = 0..4`: rows for the entry `i` in load mode `op`, up to the top of the box; then `tail` for the end of the row.
* `op = 5..9`: the same in load mode `op - 5` under a ceiling `1/n + m 2^36`, `m` the next word; the box over it waits.
* `op = 10`: squares of the entry `i`, the gaps over them wait as boxes.
* `op = 11`: cut into `i` rows. `op = 12`: an end. `op = 13`: cut at `(m₀ + 2^29 m₁) 2^i`. `op = 14`: grid with `r = i % 2^12` rows, `i / 2^12` blocks.
The words for the loads and for the tail follow. -/

/-- Squares under a ceiling `ce` of their own. -/
def wide (K : Mc) (op tl w h e : Nat) (s : Stk) (t A : Nat) (n k S : Nat) (V : Nat) (tr : Tr) (cur : Nat) (tp : List Nat) (ce : Nat) : Bool :=
  br (Nat.ble (Nat.add ce e) h)
    (run (tail K tl (Nat.sub w S) h (Nat.add e E0) (Stk.box S (Nat.sub h ce) (Nat.add e E0) s) (Nat.succ t)) (Nat.sub op 5) n k S ce 0 A cur tp V tr) false

def squ1 (K : Mc) (op tl w h e : Nat) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) (n k S : Nat) : Bool :=
  br (Nat.ble (Nat.add S (Nat.add E0 e)) w)
    (br (Nat.ble op 4) (run (tail K tl (Nat.sub w S) h (Nat.add e E0) s (Nat.succ t)) op n k S h e A cur tp V tr)
      (br (Nat.ble op 9)
        (rd cur tp fun m cur tp => wide K op tl w h e s t A n k S V tr cur tp (Nat.add (Nat.succ (inv n)) (Nat.mul m P36)))
        (br (Nat.ble (Nat.succ (Nat.add (inv n) e)) h)
          (tail K tl (Nat.sub w S) h (Nat.add e E0) (gps h (Nat.succ e) k n s) (Nat.succ t) A cur tp V tr) false))) false
def squ (K : Mc) (op tl w h e : Nat) (s : Stk) (t A cur : Nat) (tp : List Nat) (V : Nat) (tr : Tr) (n k p : Nat) : Bool :=
  br (Nat.beq p t) (squ1 K op tl w h e s t A cur tp V tr n k (sum n k 1)) false

/-- The box in hand is cut at the width `x` into two. -/
def cut (K : Mc) (w h e : Nat) (s : Stk) (t A V : Nat) (tr : Tr) (cur : Nat) (tp : List Nat) (x : Nat) : Bool :=
  br (Nat.ble (Nat.add x e) w) (K x h e (Stk.box (Nat.sub w x) h e s) t A cur tp V tr) false

def oth (T : Tab) (K : Mc) (op i : Nat) : Mc := fun w h e s t A cur tp V tr =>
  br (Nat.beq op 11) (dump K i w h e s t A cur tp V tr) (br (Nat.beq op 12) (fin K w h e s t A cur tp V tr) (br (Nat.beq op 13)
    (rd cur tp fun m₀ cur tp => rd cur tp fun m₁ cur tp =>
      cut K w h e s t A V tr cur tp (Nat.shiftLeft (Nat.add m₀ (Nat.mul P29 m₁)) i))
    (br (Nat.beq op 14) (grid T K (Nat.mod i 0x1000) (Nat.div i 0x1000) w h e s t A cur tp V tr) false)))

def step2 (T : Tab) (K : Mc) (op tl i : Nat) : Mc := fun w h e s t A cur tp V tr =>
  br (Nat.ble op 10) (T.look i (squ K op tl w h e s t A cur tp V tr)) (oth T K op i w h e s t A cur tp V tr)
def step1 (T : Tab) (K : Mc) (w h e : Nat) (s : Stk) (t A V : Nat) (tr : Tr) (x cur : Nat) (tp : List Nat) : Bool :=
  br (Nat.beq (Nat.mod (Nat.div x 0x1000000) 2) 0)
    (step2 T K (Nat.div x 0x2000000) (Nat.mod (Nat.div x P21) 8) (Nat.mod x P21) w h e s t A cur tp V tr)
    (step2 T K (Nat.div x 0x2000000) (Nat.mod (Nat.div x P21) 8) (Nat.mod x P21) h w e s t A cur tp V tr)
def step (T : Tab) (K : Mc) : Mc := fun w h e s t A cur tp V tr =>
  br (Nat.ble (Nat.add A V) U2) (rd cur tp (step1 T K w h e s t A V tr)) false

/-- `N` steps, then `K`. -/
def steps (T : Tab) (K : Mc) (N : Nat) : Mc := Nat.rec (motive := fun _ => Mc) K (fun _ ih => step T ih) N

end

end MeirMoser.Check
