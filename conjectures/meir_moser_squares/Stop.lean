import conjectures.meir_moser_squares.Check

/-!
The checker for the start: beginning and end of a part. See `FORMAT.md`.

At the end of a part the state must be the literal next state, and the load of the rows of this part, added to the old caps, must be below the new caps.
There is one cap for each block of 2 windows (words 1024 to 3047) or of 8 windows (the others), 17 bits, in units of `2^-26`; `unC` unpacks a list of caps.
All 32 windows of a word are checked at once: numbers in base `2^96` are used as vectors of 32 fields.
-/

namespace MeirMoser.Check

noncomputable section

/-! ### Waiting boxes, packed: 8 boxes in a number, each with `w` (96 bits), `h` (96 bits), `e` (64 bits), lowest first -/

/-- `2^64` -/
def P64 : Nat := 0x10000000000000000
/-- `2^96` -/
def Y1 : Nat := 0x1000000000000000000000000

/-- Put `k` boxes, read from `x`, on the stack; the lowest one goes on first. A box with `w = h = e = 0` is left out. -/
def unb (k : Nat) (c : Stk → Bool) : Nat → Stk → Bool :=
  Nat.rec (motive := fun _ => Nat → Stk → Bool) (fun _ s => c s)
    (fun _ ih x s => br (Nat.beq x 0) (c s)
      (frc (Nat.mod x Y1) fun w => frc (Nat.div x Y1) fun x => frc (Nat.mod x Y1) fun h => frc (Nat.div x Y1) fun x =>
        frc (Nat.mod x P64) fun e => frc (Nat.div x P64) fun x => ih x (Stk.box w h e s))) k

/-- The stack that a list of packed boxes stands for: the first box of the first number is at the bottom. -/
def unB (L : List Nat) (c : Stk → Bool) : Stk → Bool :=
  List.rec (motive := fun _ => Stk → Bool) (fun s => c s) (fun x _ ih s => unb 8 (fun s' => ih s') x s) L

/-- The two stacks are the same. -/
def eqS (s : Stk) (c : Bool) : Stk → Bool :=
  Stk.rec (motive := fun _ => Stk → Bool) (fun s' => Stk.rec (motive := fun _ => Bool) c (fun _ _ _ _ _ => false) s')
    (fun w h e _ ih s' => Stk.rec (motive := fun _ => Bool) false
      (fun w' h' e' t' _ => br (Nat.beq w w') (br (Nat.beq h h') (br (Nat.beq e e') (ih t') false) false) false) s') s

/-! ### Vectors -/

/-- `2^3072 = Y^32` -/
def YY : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- `Y^31` -/
def Y31 : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- `Y^15` -/
def Y15 : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- 32 ones -/
def ON : Nat := 0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001
/-- 16 ones -/
def ON16 : Nat := 0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001
/-- 8 ones -/
def ON8 : Nat := 0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001
/-- the highest bit of all 32 fields -/
def HI : Nat := 0x800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000800000000000000000000000
/-- `2^20` -/
def P20 : Nat := 0x100000
/-- `2^24` -/
def P24 : Nat := 0x1000000
/-- `2^42` -/
def P42 : Nat := 0x40000000000
/-- `2^56` -/
def P56 : Nat := 0x100000000000000
/-- `2^80` -/
def P80 : Nat := 0x100000000000000000000
/-- `3 * 2^64` -/
def P364 : Nat := 0x30000000000000000

/-- Group `g` of the word `n`; the lowest field of a word means nothing. -/
def gr (g n : Nat) : Nat := Nat.mod (Nat.shiftRight n (Nat.add 96 (Nat.mul 3072 g))) YY
/-- Sums of the fields from the lowest on, and `b` more. -/
def pre (s b : Nat) : Nat := Nat.add (Nat.mod (Nat.mul s ON) YY) (Nat.mul b ON)
/-- The highest field. -/
def hif (v : Nat) : Nat := Nat.div v Y31

/-- `2^17 - 1` in every second field -/
def MK : Nat := 0x1ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000001ffff
/-- `2^17 - 1` in every eighth field -/
def MK4 : Nat := 0x1ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff
/-- `1 + 2^192 + 2^384 + 2^576` -/
def SP : Nat := 0x1000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001
/-- `1 + 2^96` -/
def TW : Nat := 0x1000000000000000000000001

/-- The caps of a word: 16 caps of 17 bits, each for 2 fields. The number `o` has them in the lowest 17 bits of every second field; the rest of `o` means nothing. -/
def capv (o : Nat) : Nat := Nat.mul (Nat.land o MK) TW

/-- 11 words with caps for 2 windows each, from one number -/
def cpa (x : Nat) : Nat → Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ L => L) (fun _ ih j L => Nat.shiftRight x (Nat.mul 17 j) :: ih (Nat.succ j) L)
/-- 45 words with caps for 8 windows each, from one number -/
def cpb (x : Nat) : Nat → Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ L => L)
    (fun _ ih j L => Nat.mul (Nat.land (Nat.shiftRight x (Nat.mul 17 j)) MK4) SP :: ih (Nat.succ j) L)
/-- The caps, unpacked: one number for each word. The first 184 numbers are for 11 words each, the others for 45. -/
def unC (L : List Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun x _ ih n =>
    Bool.rec (motive := fun _ => List Nat) (cpb x 45 0 (ih (Nat.succ n))) (cpa x 11 0 (ih (Nat.succ n))) (Nat.ble n 183)) L 0

/-- Fields 15 to 46 of the 64 fields of `u` and `v`. -/
def mid (u v : Nat) : Nat := Nat.mod (Nat.div (Nat.add u (Nat.mul YY v)) Y15) YY
/-- The same after adding up 16 fields each. -/
def mid16 (u v : Nat) : Nat := Nat.mod (Nat.div (Nat.mul (Nat.add u (Nat.mul YY v)) ON16) Y15) YY

/-- `3 * 2^64 / k^4`, rounded up. -/
def bet (k : Nat) : Nat := Nat.succ (Nat.div P364 (Nat.mul (Nat.mul k k) (Nat.mul k k)))

/-- All fields of `l` are at most those of `r`. -/
def lef (l r : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add r HI) l) HI) HI

/-- The windows that start in the word `k`, from the sums `S X A Z` and the points `P` of this word and of the next one. -/
def chk (bt S X A Z P S' A' Z' P' o w : Nat) : Bool :=
  lef (Nat.add (Nat.mul P24 (Nat.add (mid S S') (mid16 P P'))) (Nat.add (Nat.mul bt (mid16 A A')) (Nat.mul P42 (capv o))))
    (Nat.add (Nat.mul P24 X) (Nat.add (Nat.mul bt (mid16 Z Z')) (Nat.mul P42 (capv w))))

/-- `chk` for the words `m` and `n`; the sums over all words before `m` are `s x a z`. -/
def chw (k m n s x a z o w : Nat) : Bool :=
  (fun S A Z => chk (bet k) S (pre (gr 2 m) x) A Z (gr 0 m) (pre (gr 1 n) (hif S)) (pre (gr 3 n) (hif A)) (pre (gr 4 n) (hif Z)) (gr 0 n) o w)
    (pre (gr 1 m) s) (pre (gr 3 m) a) (pre (gr 4 m) z)

/-- While the words are read in order: index of the last word, the last word, sums over all words before it (starts and ends of charges, starts and ends of
densities), old and new caps. -/
abbrev Wc := Nat → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → Bool

/-- One more word `n`. -/
def wrd (n : Nat) (K : Wc) : Wc := fun i m s x a z co cn =>
  (fun G : List Nat → List Nat → Bool => br (Nat.ble 1024 i) (br (Nat.ble 8416 i) (G co cn)
    (List.rec (motive := fun _ => Bool) false (fun o co' _ => List.rec (motive := fun _ => Bool) false (fun w cn' _ =>
      br (chw i m n s x a z o w) (G co' cn') false) cn) co)) (G co cn))
   (fun co cn => frc (Nat.succ i) fun i' => frc (hif (pre (gr 1 m) s)) fun s' => frc (hif (pre (gr 2 m) x)) fun x' =>
      frc (hif (pre (gr 3 m) a)) fun a' => frc (hif (pre (gr 4 m) z)) fun z' => K i' n s' x' a' z' co cn)

/-- All words, in order. -/
def walk (t : Tr) : Wc → Wc :=
  Tr.rec (motive := fun _ => Wc → Wc) (fun n => wrd n) (fun _ _ _ al ar K => al (ar K)) t

/-- The end of a part. -/
def stop (w' h' e' : Nat) (B' : List Nat) (t' A' : Nat) (co cn : List Nat) : Mc := fun w h e s t A _ _ V tr =>
  br (Nat.beq w w') (br (Nat.beq h h') (br (Nat.beq e e') (br (Nat.beq t t') (br (Nat.ble A A') (br (Nat.ble V P56)
    (br (unB B' (fun s' => eqS s true s') Stk.nil)
      (walk tr (fun _ _ _ _ _ _ _ _ => true) 1023 0 0 0 0 0 (unC co) (unC cn)) false) false) false) false) false) false) false

/-- A part: `N` steps along the tape `tp`, from the state `w h e B t A` to the state `w' h' e' B' t' A'`; `co` and `cn` are the caps before and after. -/
def part (T : Tab) (N : Nat) (tp : List Nat) (w h e : Nat) (B : List Nat) (t A : Nat) (w' h' e' : Nat) (B' : List Nat) (t' A' : Nat) (co cn : List Nat) : Bool :=
  unB B (fun s => Tr.zero 13 1024 fun tr => steps T (stop w' h' e' B' t' A' co cn) N w h e s t A 1 tp 0 tr) Stk.nil

/-- The last caps are good enough: `(l + 15) / 48 * cap ≤ 0.85` for all windows; `j` is the number of the word. -/
def last (L : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun j => Nat.ble 8416 j) (fun o _ ih j =>
    br (lef (Nat.mul (capv o) (Nat.add (Nat.mul 32 j) 46)) (Nat.mul 0xa3333333 ON)) (frc (Nat.succ j) ih) false) (unC L)

end

end MeirMoser.Check
