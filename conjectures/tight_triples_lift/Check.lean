/- A positive mask records the values seen. Zero signals a collision.
Bit zero is reserved for the empty list. -/
def combine (x y : Nat) : Nat :=
  bif Nat.beq (Nat.land x y) 0 then
    bif Nat.beq x 0 then 0 else bif Nat.beq y 0 then 0 else Nat.lor x y
  else 0

def collectCodes (f : Nat → Nat) (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.shiftLeft 1 (Nat.add (f 0) 1))
    (fun i a => combine (Nat.shiftLeft 1 (Nat.add (f i.succ) 1)) a) k

-- A cyclic row, packed in six-bit fields, least significant first.
def vertex (n r j : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight r (Nat.mul 6 (Nat.mod j n))) 64) n

def smaller (x y : Nat) := bif Nat.ble x y then x else y
def larger (x y : Nat) := bif Nat.ble x y then y else x

-- The colex rank. Only symmetry is required for soundness.
def rankTriple (a b c : Nat) : Nat :=
  let x := smaller a (smaller b c)
  let z := larger a (larger b c)
  let y := Nat.sub (Nat.sub (Nat.add (Nat.add a b) c) x) z
  Nat.add (Nat.add x (Nat.div (Nat.mul y (Nat.sub y 1)) 2))
    (Nat.div (Nat.mul (Nat.mul z (Nat.sub z 1)) (Nat.sub z 2)) 6)

def winCode (n r j : Nat) : Nat :=
  rankTriple (vertex n r j) (vertex n r (Nat.add j 1)) (vertex n r (Nat.add j 2))

def rowCode (n r : Nat) : Nat :=
  bif Nat.beq (collectCodes (vertex n r) (n-1)) 0 then 0
  else collectCodes (winCode n r) (n-1)

noncomputable def batch (n : Nat) (rows : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 1
    (fun r _ h => combine (rowCode n r) h) rows
