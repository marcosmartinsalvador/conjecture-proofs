import conjectures.oberwolfach_many.Links
import conjectures.oberwolfach_many.Differences

namespace Ober

/-- At step r the order grows by 16r, each row by 8r. -/
structure Layout where
  n : ℕ
  m : ℕ
  q : ℕ
  t : ℕ
  k : ℕ

namespace Layout

def OK (g : Layout) := g.m = (g.n-1)/2 ∧ 1 ≤ g.k ∧ 3 ≤ g.t ∧ g.t+4*g.k < g.q ∧ g.q+g.t+4*g.k < g.m
instance (g : Layout) : Decidable g.OK := by unfold OK; infer_instance

def N (g : Layout) (r : ℕ) := g.n+16*r
def M (g : Layout) (r : ℕ) := g.m+8*r
def D (g : Layout) (r : ℕ) := g.t+4*g.k+4*r
def start (g : Layout) (b : Bool) (r : ℕ) := if b then g.q+4*r else 0

/-- Local labels include a one-layer margin. Within each layer the
low bit is the strip and the next two bits encode the row and side. -/
def roll (m y : ℕ) := if y = 0 then m-1 else if y ≤ m then y-1 else y-1-m

def pos (g : Layout) (r z : ℕ) :=
  seat (g.M r) ((z/2)%2) (roll (g.M r) (g.start (z%2 == 1) r +
    if z%8 < 4 then z/8 else g.D r + 2 - z/8))

def speed (g : Layout) (x : ℕ) :=
  if x < 2*g.k then 0 else if x ≤ g.t+2*g.k then 2 else if x < g.q+2*g.k then 4
  else if x ≤ g.q+g.t+2*g.k then 6 else 8

def col (g : Layout) (r x : ℕ) := x + g.speed x * r

def put (g : Layout) (r x : ℕ) :=
  if x < g.m then g.col r x
  else if x < 2*g.m then g.M r + g.col r (x-g.m)
  else x+16*r

def outside (g : Layout) (x : ℕ) :=
  (2*g.k ≤ x ∧ x ≤ g.t+2*g.k) ∨ (g.t+4*g.k < x ∧ x < g.q) ∨
  (g.q+2*g.k ≤ x ∧ x ≤ g.q+g.t+2*g.k) ∨ g.q+g.t+4*g.k < x

instance (g : Layout) (x : ℕ) : Decidable (g.outside x) := by unfold outside; infer_instance

variable {g : Layout} {r x y i j u v d : ℕ} {S T : Night}

theorem OK.bounds (h : g.OK) (b : Bool) (r : ℕ) :
    g.start b r + g.D r < g.M r ∧ 2*g.D r < g.M r ∧ 3 ≤ g.t := by
  unfold OK at h
  unfold start M D
  split <;> omega

theorem col_lt (hx : x < g.m) (r : ℕ) : g.col r x < g.M r := by
  unfold col speed M
  split_ifs <;> (try simp only [Nat.zero_mul]) <;> omega

theorem put_seat (hx : x < g.m) (i r : ℕ) :
    g.put r (seat g.m i x) = seat (g.M r) i (g.col r x) := by
  unfold put seat
  split_ifs <;> first | rfl | omega | simp_all

theorem put_fixed (g : Layout) (r i : ℕ) : g.put r (2*g.m+i) = 2*g.M r+i := by
  unfold put M
  split_ifs <;> omega

theorem pos_left (g : Layout) (r u b : ℕ) (hb : b < 2) (hi : i < 2) :
    g.pos r (8*u+2*i+b) =
      seat (g.M r) i (roll (g.M r) (g.start (b == 1) r + u)) := by
  unfold pos
  rw [show (8*u+2*i+b)/2%2 = i by omega, show (8*u+2*i+b)%2 = b by omega,
    ite_eq_left (show (8*u+2*i+b)%8 < 4 by omega),show (8*u+2*i+b)/8 = u by omega]

theorem pos_right (g : Layout) (r u b : ℕ) (hb : b < 2) (hi : i < 2) :
    g.pos r (8*u+4+2*i+b) =
      seat (g.M r) i (roll (g.M r) (g.start (b == 1) r + (g.D r + 2 - u))) := by
  unfold pos
  rw [show (8*u+4+2*i+b)/2%2 = i by omega, show (8*u+4+2*i+b)%2 = b by omega,
    ite_eq_right (show ¬ (8*u+4+2*i+b)%8 < 4 by omega),
    show (8*u+4+2*i+b)/8 = u by omega]

/-- At the final cut the ports lie in layers 0 and 1. Only the first
strip can have a port one layer before the initial cut. -/
def exterior (inner : Bool) (x : ℕ) :=
  x < 24 ∧ (8 ≤ x ∨ (inner = false ∧ x%2 = 0))

instance (inner : Bool) (x : ℕ) : Decidable (exterior inner x) := by
  unfold exterior; infer_instance

set_option maxHeartbeats 5000000 in
theorem port (h : g.OK) (inner : Bool) (r : ℕ) (hx : exterior inner x) :
    g.put r (g.pos 0 (x + if inner then 16*g.k else 0)) =
    g.pos r (x + if inner then 16*(g.k+r) else 0) := by
  have eq : g.M 0 = g.m := by simp [M]
  unfold OK at h
  unfold exterior at hx
  have lt : ∀ z ≤ g.m+1, roll g.m z < g.m := by
    intro z hz; unfold roll; split_ifs <;> omega
  unfold pos
  rw [eq, put_seat (lt _ (by unfold start D; split_ifs <;> omega))]
  congr 1
  · split <;> omega
  have aux (z : ℕ) : (x+16*z)%2 = x%2 ∧ (x+16*z)%8 = x%8 ∧
      (x+16*z)/8 = x/8+2*z := by omega
  cases inner <;> simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,or_false,↓reduceIte,Nat.add_zero,
    (aux _).1,(aux _).2.1,(aux _).2.2] at *
  all_goals
    unfold start D M col speed roll
    repeat' first | (simp only [Nat.zero_mul]; done) | omega | split

theorem side_vertex (e : (x,y) ∈ sides S) : x ∈ S.flatten := by
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp e
  apply List.mem_flatten.mpr
  refine ⟨l,hl,?_⟩
  have aux (a z : ℕ) (xs : List ℕ) (he : (x,y) ∈ path a z xs) :
      x = a ∨ x = z ∨ x ∈ xs := by
    induction xs generalizing a with
    | nil => simp [path] at he; grind
    | cons b bs ih => simp only [path, List.mem_cons, Prod.mk.injEq] at he; grind
  cases l with
  | nil => exact False.elim (List.not_mem_nil e)
  | cons a xs =>
    have := aux a a xs e
    simp only [List.mem_cons]; tauto

end Layout
end Ober
