import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

namespace Ober

abbrev Night := List (List ℕ)
abbrev Arc := ℕ × ℕ

/-- Both directions of every step from x through the list and finally to z. -/
def path (x z : ℕ) : List ℕ → List Arc
  | [] => [(x,z), (z,x)]
  | y :: ys => (x,y) :: (y,x) :: path y z ys

def circle : List ℕ → List Arc
  | [] => []
  | x :: xs => path x x xs

def sides (t : Night) : List Arc := t.flatMap circle

/-- The table lengths are read in the given order. Each diner occurs exactly once. -/
def Seating (sizes : List ℕ) (t : Night) : Prop :=
  t.map List.length = sizes ∧ t.flatten.Perm (List.range (sizes.sum))

/-- The omitted pairs form an involution without fixed points at even order.
At odd order only the diagonal is omitted. -/
def Matching (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n % 2 = 1)

/-- Each ordered pair on a table is recorded in both directions. Thus the
absence of duplicates and the membership test specify the exact decomposition. -/
def OP (sizes : List ℕ) : Prop :=
  let n := sizes.sum
  ∃ (days : List Night) (p : ℕ → ℕ),
    days.length = (n-1)/2 ∧ (∀ t ∈ days, Seating sizes t) ∧
    Matching n p ∧ (days.flatMap sides).Nodup ∧
    ∀ x < n, ∀ y < n, (x,y) ∈ days.flatMap sides ↔ y ≠ x ∧ y ≠ p x

/-- Addition in a row, with both summands in [0,m). -/
def addCol (m i x : ℕ) := if x+i < m then x+i else x+i-m

def gap (m x y : ℕ) := if x ≤ y then y-x else y+m-x

def spin (m i x : ℕ) :=
  if x < m then addCol m i x else
  if x < 2*m then m + addCol m i (x-m) else x

def Has (m : ℕ) (S T : Night) (x y : ℕ) : Prop :=
  ((x,y) ∈ sides S ∧ (x,y) ∈ sides T) ∨
  (m % 2 = 0 ∧ ∃ U ∈ [S,T], (x,y) ∈ sides U ∧
    (spin m (m/2) x, spin m (m/2) y) ∈ sides U)

/-- Two ordinary rows and, when needed, either of the fixed diners. -/
def seat (m r x : ℕ) := if r = 0 then x else m + x

def Represents (m : ℕ) (S T : Night) (r s d : ℕ) : Prop :=
  if s < 2 then
    ∃ x < m, ∃ y < m, gap m x y = d ∧ Has m S T (seat m r x) (seat m s y)
  else
    ∃ x < m, Has m S T (seat m r x) (2*m+(s-2))

def Required (n m r s d : ℕ) : Prop :=
  r < 2 ∧ r ≤ s ∧
  if s < 2 then
    if r = s then 0 < d ∧ d ≤ m/2 ∧ (n % 2 = 1 ∨ 2*d ≠ m)
    else d < m ∧ (n % 2 = 1 ∨ m % 2 = 0 ∨ d ≠ 0)
  else 2*m+(s-2) < n ∧ d = 0

def Complete (n m : ℕ) (S T : Night) : Prop :=
  ∀ r s d, Required n m r s d → Represents m S T r s d

/-- The two base nights suffice for any list of cycle lengths. -/
def RotationStep : Prop :=
  ∀ (sizes : List ℕ) (S T : Night), 3 ≤ sizes.sum →
    Seating sizes S → Seating sizes T →
    Complete sizes.sum ((sizes.sum-1)/2) S T → OP sizes

/-- Consume one charge at a time, keeping unused capacity in the same bin. -/
inductive Fits : List ℕ → List ℕ → Prop
  | empty (bins) : Fits bins []
  | take {bins c rest d jobs} : List.Perm bins (c :: rest) → d ≤ c →
      Fits ((c-d) :: rest) jobs → Fits bins (d :: jobs)

/-- Each job records the size of the short cycle and the length of the
two paths in its piece. The first bin hosts the end cycle. -/
def Allocation : Prop :=
  ∀ (largest : ℕ) (others : List ℕ) (jobs : List (ℕ × ℕ)),
    (∀ x ∈ others, 32 ≤ x ∧ x ≤ largest) →
    (∀ j ∈ jobs, j.1 ≤ 31 ∧ j.2 ≤ 29 ∧ j.1 + j.2 ≤ 48) →
    60 * (others.length + 1) + 48 * jobs.length + 9 ≤
      largest + others.sum + (jobs.map Prod.fst).sum →
    57 ≤ largest ∧ Fits ((largest-57) :: others.map (· - 32)) (jobs.map Prod.snd)

/-- A chain starts and ends with a turn. Consecutive turns can have
any number of passes of length 16 in between. -/
inductive Chain (turns : List (ℕ × ℕ)) : ℕ → List ℕ → ℕ → Prop
  | one {x y} : (x,y) ∈ turns → Chain turns x [] y
  | cons {x y a b sizes} (w : ℕ) : (x,y) ∈ turns →
      Chain turns a sizes b → Chain turns x ((y + 16*w + a) :: sizes) b

/-- A local test for fitting every list, including both ends. -/
def Admissible (turns : List (ℕ × ℕ)) (cap high : ℕ) : Prop :=
  (∀ t ∈ turns, 0 < t.1 ∧ 0 < t.2 ∧ (t.1+t.2)%16 = 0) ∧
  (∀ i < 16, ∃ t ∈ turns, t.1%16 = i) ∧
  (∀ p ∈ turns, ∀ q ∈ turns, p.2 + q.1 ≤ 47) ∧
  ∀ d, high ≤ d → d < high+16 →
    ∃ p ∈ turns, ∀ q ∈ turns, (q.1+d)%16 = (p.1+cap)%16 → cap+p.1+q.2 ≤ d

def Placement : Prop :=
  ∀ (turns : List (ℕ × ℕ)) (cap high last : ℕ) (sizes : List ℕ),
    Admissible turns cap high → high ≤ last → (∀ d ∈ sizes, 32 ≤ d) →
    (sizes.sum + last)%16 = cap%16 →
    ∃ x y w, Chain turns x sizes y ∧ last = cap + x + y + 16*w

/-- For a non-end host, its last job only needs a balance of 45 before
placement. For the end host, the residual balance must be at least the reserve. -/
inductive Booked (reserve : ℕ) : ℕ → List ℕ → List ℕ → Prop
  | done {a bins} : reserve ≤ a → Booked reserve a bins []
  | ordinary {a bins x rest c jobs} : List.Perm bins (x :: rest) → 45 ≤ x →
      c ≤ x → Booked reserve a ((x-c) :: rest) jobs → Booked reserve a bins (c :: jobs)
  | anchor {a bins c jobs} : reserve+c ≤ a →
      Booked reserve (a-c) bins jobs → Booked reserve a bins (c :: jobs)

def CarrierAllocation : Prop :=
  ∀ (rate reserve a : ℕ) (bins : List ℕ) (jobs : List (ℕ × ℕ)),
    32 ≤ rate → rate ≤ 48 → reserve ≤ a → (∀ j ∈ jobs, 3 ≤ j.1 ∧ j.1 < 32 ∧ j.1 + j.2 ≤ rate) →
    44*bins.length + rate*jobs.length + reserve ≤ a + bins.sum + (jobs.map Prod.fst).sum →
    Booked reserve a bins (jobs.map Prod.snd)

/-- A gap has a remaining host size and either zero or the cycle carried
at the turn closing the gap. A move records that cycle and both path lengths. -/
abbrev Gap := ℕ × ℕ
abbrev Moves := ℕ → ℕ → ℕ → Prop

def Sized (v d : ℕ) : Prop :=
  (d = 0 ∧ 32 ≤ v) ∨ (3 ≤ d ∧ d < 32 ∧ 45 ≤ v)

def Options (moveOK : Moves) (B cap : ℕ) : Prop :=
  (∀ d x y, moveOK d x y → y ≤ B ∧ (x+d+y)%16 = 0) ∧
  (∀ d, d = 0 ∨ (3 ≤ d ∧ d < 32) → ∀ i < 16,
    ∃ x y, moveOK d x y ∧ x%16 = i ∧ x+B ≤ (if d = 0 then 47 else 60)) ∧
  ∀ L, 49 ≤ L → L < 65 → ∃ x y, moveOK 0 x y ∧
    ∀ z ≤ B, (cap+x+z)%16 = L%16 → cap+x+z ≤ L

inductive Route (moveOK : Moves) : ℕ → List Gap → ℕ → Prop
  | nil (y) : Route moveOK y [] y
  | gap {u x y d rest z} (w : ℕ) : moveOK d x y → Route moveOK y rest z →
      Route moveOK u ((u+16*w+x,d) :: rest) z

def CarrierPlacement : Prop :=
  ∀ (moveOK : Moves) (B cap last : ℕ) (gaps : List Gap),
    Options moveOK B cap → 49 ≤ last → (∀ g ∈ gaps, Sized g.1 g.2) →
    (last + (gaps.map (fun g => g.1+g.2)).sum)%16 = cap%16 →
    ∃ x y z w, moveOK 0 x y ∧ Route moveOK y gaps z ∧ last = cap+x+z+16*w

/-- Each cut at the ends closes locally, so the first and last paths
can be used directly, with no initial turn. -/
def SplitPlacement : Prop :=
  ∀ (moveOK : Moves) (B cap a b last : ℕ) (gaps : List Gap),
    Options moveOK B cap → a ≤ B → b+B ≤ 47 → 32 ≤ last →
    (∀ g ∈ gaps, Sized g.1 g.2) →
    (last + (gaps.map (fun g => g.1+g.2)).sum)%16 = (a+b)%16 →
    ∃ z w, Route moveOK a gaps z ∧ last = b+z+16*w

/-- Constructive average-size theorem. The order can be odd or even. -/
def Average44 : Prop :=
  ∀ sizes : List ℕ, sizes ≠ [] → (∀ d ∈ sizes, 3 ≤ d) →
    44 * sizes.length ≤ sizes.sum → OP sizes

/-- No bound on the number of tables or on repetitions. -/
def Minimum23 : Prop :=
  ∀ sizes : List ℕ, sizes ≠ [] → (∀ d ∈ sizes, 23 ≤ d) → OP sizes

end Ober

def Claim : Prop := Ober.Average44 ∧ Ober.Minimum23

def ComponentClaim : Prop := Ober.RotationStep ∧ Ober.Allocation ∧ Ober.Placement ∧
  Ober.CarrierAllocation ∧ Ober.CarrierPlacement ∧ Ober.SplitPlacement
