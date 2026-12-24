import Mathlib

/-!
# The chord model

`s` common vertices `0, ..., s - 1`. Chord `e < s` (red) joins `e` and `e + 1 (mod s)`; chord
`s + j` (blue) joins `π[j]` and `π[j + 1 (mod s)]`. A dart `δ` is chord `δ / 2` with a direction
(`δ % 2`). A configuration is two closed dart sequences `z1`, `z2` (cycles of the chord graph) that
start at the same vertex and end with the same `a` darts; the first `f` darts of `z1` use no chord of
`z2` and their inner vertices are not on `z2`. Chord lengths are `x : ℕ → ℕ`.
-/

namespace WinterSix

/-- Membership in a list of numbers, as a fast test. -/
def memN (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: l => Nat.beq a b || memN a l

/-- No repetitions, as a fast test. -/
def nodupN : List ℕ → Bool
  | [] => true
  | a :: l => !memN a l && nodupN l

/-- Equality of lists of numbers, as a fast test. -/
def eqN : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && eqN l m
  | _, _ => false

theorem memN_iff (a : ℕ) : ∀ l : List ℕ, memN a l = true ↔ a ∈ l
  | [] => by simp [memN]
  | b :: l => by
      rw [memN, Bool.or_eq_true, memN_iff a l, List.mem_cons, Nat.beq_eq]

theorem nodupN_iff : ∀ l : List ℕ, nodupN l = true ↔ l.Nodup
  | [] => by simp [nodupN]
  | a :: l => by
      rw [nodupN, Bool.and_eq_true, nodupN_iff l, List.nodup_cons, Bool.not_eq_true',
        ← Bool.not_eq_true, memN_iff]

theorem eqN_iff : ∀ l m : List ℕ, eqN l m = true ↔ l = m
  | [], [] => by simp [eqN]
  | a :: l, b :: m => by
      rw [eqN, Bool.and_eq_true, eqN_iff l m, Nat.beq_eq, List.cons.injEq]
  | [], _ :: _ => by simp [eqN]
  | _ :: _, [] => by simp [eqN]

/-- The two ends of chord `e`. -/
def ends (s : ℕ) (π : List ℕ) (e : ℕ) : ℕ × ℕ :=
  if e < s then (e, (e + 1) % s) else (π.getD (e - s) 0, π.getD ((e - s + 1) % s) 0)

/-- Start of dart `δ`. -/
def tl (s : ℕ) (π : List ℕ) (δ : ℕ) : ℕ :=
  if δ % 2 = 0 then (ends s π (δ / 2)).1 else (ends s π (δ / 2)).2

/-- End of dart `δ`. -/
def hd (s : ℕ) (π : List ℕ) (δ : ℕ) : ℕ :=
  if δ % 2 = 0 then (ends s π (δ / 2)).2 else (ends s π (δ / 2)).1

/-- Consecutive darts fit together, and the last one ends at `t0`. -/
def chainOK (s : ℕ) (π : List ℕ) (t0 : ℕ) : List ℕ → Bool
  | [] => true
  | [δ] => Nat.beq (hd s π δ) t0
  | δ :: ε :: l => Nat.beq (hd s π δ) (tl s π ε) && chainOK s π t0 (ε :: l)

/-- A cycle of the chord graph, as a closed sequence of darts. -/
def isCyc (s : ℕ) (π : List ℕ) (Z : List ℕ) : Bool :=
  Nat.ble 2 Z.length && Z.all (fun δ => Nat.blt δ (4 * s)) &&
    chainOK s π (tl s π (Z.headD 0)) Z && nodupN (Z.map (tl s π)) && nodupN (Z.map (· / 2))

/-- A configuration. -/
structure Cfg where
  z1 : List ℕ
  z2 : List ℕ
  a : ℕ
  f : ℕ

instance : Inhabited Cfg := ⟨⟨[], [], 0, 0⟩⟩

/-- The common stretch at the end. -/
def Cfg.S (c : Cfg) : List ℕ := c.z1.drop (c.z1.length - c.a)

/-- The first part of `z1`. -/
def Cfg.F (c : Cfg) : List ℕ := c.z1.take c.f

/-- The conditions on a configuration that do not involve lengths. -/
def valid (s : ℕ) (π : List ℕ) (c : Cfg) : Bool :=
  isCyc s π c.z1 && isCyc s π c.z2 && Nat.ble 1 c.a && Nat.blt c.a c.z1.length &&
    Nat.blt c.a c.z2.length && eqN c.S (c.z2.drop (c.z2.length - c.a)) &&
    Nat.beq (tl s π (c.z1.headD 0)) (tl s π (c.z2.headD 0)) &&
    Nat.ble 1 c.f && Nat.ble (c.f + c.a) c.z1.length &&
    (let ch2 := c.z2.map (· / 2); c.F.all (fun δ => !memN (δ / 2) ch2)) &&
    (let tv2 := c.z2.map (tl s π); (c.F.drop 1).all (fun δ => !memN (tl s π δ) tv2))

/-- Sum of `x` over a list. -/
def sumL (x : ℕ → ℕ) (l : List ℕ) : ℕ := (l.map x).sum

/-- Total length of a dart sequence. -/
def len (x : ℕ → ℕ) (l : List ℕ) : ℕ := sumL x (l.map (· / 2))

/-- The numerical condition of the swap step. -/
def works (s : ℕ) (x : ℕ → ℕ) (c : Cfg) : Prop :=
  let n1 := len x c.z1
  let n2 := len x c.z2
  let L := sumL x (List.range s)
  n2 ≤ n1 ∧ (n1 + n2) % 2 = 0 ∧ 2 * L ≤ n1 + n2 ∧ n1 + n2 + 2 ≤ 2 * L + 2 * len x c.S ∧
    n1 < n2 + 2 * len x c.F

/-- Chords `e`, `g` join the same two vertices. -/
def parallel (s : ℕ) (π : List ℕ) (e g : ℕ) : Prop :=
  ends s π e = ends s π g ∨ ends s π e = (ends s π g).swap

/-- The lengths that two cycles can give: positive, both colours add up to the same total, and a
red and a blue chord with the same ends are not both of length 1. -/
def admissible (s : ℕ) (π : List ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ e < 2 * s, 1 ≤ x e) ∧ sumL x (List.range s) = sumL x ((List.range s).map (s + ·)) ∧
    ∀ e < s, ∀ j < s, parallel s π e (s + j) → 3 ≤ x e + x (s + j)

end WinterSix
