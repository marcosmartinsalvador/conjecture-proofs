import conjectures.oberwolfach_three.Strip
import conjectures.oberwolfach_three.Differences

namespace Ober

/-- At step r the order grows by 16r, each row by 8r. -/
structure Layout where
  n : ℕ
  m : ℕ
  q : ℕ
  t : ℕ

namespace Layout

def OK (g : Layout) := g.m = (g.n-1)/2 ∧ 3 ≤ g.t ∧ g.t+8 < g.q ∧ g.q+g.t+8 < g.m
instance (g : Layout) : Decidable g.OK := by unfold OK; infer_instance

def N (g : Layout) (r : ℕ) := g.n+16*r
def M (g : Layout) (r : ℕ) := g.m+8*r
def D (g : Layout) (r : ℕ) := g.t+8+4*r
def start (g : Layout) (b : Bool) (r : ℕ) := if b then g.q+4*r else 0

def pos (g : Layout) (b : Bool) (r z : ℕ) :=
  seat (g.M r) (z%2) (g.start b r + if z%4 < 2 then z/4 else g.D r - z/4)

def speed (g : Layout) (x : ℕ) :=
  if x < 4 then 0 else if x ≤ g.t+4 then 2 else if x < g.q+4 then 4
  else if x ≤ g.q+g.t+4 then 6 else 8

def col (g : Layout) (r x : ℕ) := x + g.speed x * r

def put (g : Layout) (r x : ℕ) :=
  if x < g.m then g.col r x
  else if x < 2*g.m then g.M r + g.col r (x-g.m)
  else x+16*r

def outside (g : Layout) (x : ℕ) :=
  (4 ≤ x ∧ x ≤ g.t+4) ∨ (g.t+8 < x ∧ x < g.q) ∨
  (g.q+4 ≤ x ∧ x ≤ g.q+g.t+4) ∨ g.q+g.t+8 < x

instance (g : Layout) (x : ℕ) : Decidable (g.outside x) := by unfold outside; infer_instance

variable {g : Layout} {r x y i j u v d : ℕ} {S T : Night} {p q : Duo} {t w : Tile}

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

theorem pos_left (g : Layout) (b : Bool) (r u : ℕ) (hi : i < 2) :
    g.pos b r (4*u+i) = seat (g.M r) i (g.start b r + u) := by
  unfold pos
  rw [show (4*u+i)%2 = i by omega, ite_eq_left (show (4*u+i)%4 < 2 by omega),
    show (4*u+i)/4 = u by omega]

theorem pos_right (g : Layout) (b : Bool) (r u : ℕ) (hi : i < 2) :
    g.pos b r (4*u+2+i) = seat (g.M r) i (g.start b r + (g.D r-u)) := by
  unfold pos
  rw [show (4*u+2+i)%2 = i by omega, ite_eq_right (show ¬ (4*u+2+i)%4 < 2 by omega),
    show (4*u+2+i)/4 = u by omega]

set_option maxHeartbeats 1500000 in
theorem port (h : g.OK) (b inner : Bool) (r : ℕ) (hx : x < 8) :
    g.put r (g.pos b 0 (x + if inner then 16 else 0)) =
    g.pos b r (x + if inner then 8*(r+2) else 0) := by
  have eq : g.M 0 = g.m := by simp [M]
  have lt : g.start b 0 + (if (x + if inner then 16 else 0)%4 < 2 then
      (x + if inner then 16 else 0)/4 else g.D 0 - (x + if inner then 16 else 0)/4) < g.m := by
    have := h.bounds b 0
    simp only [D,M] at *
    split_ifs <;> omega
  unfold pos
  rw [eq, put_seat lt]
  congr 1
  · split <;> omega
  unfold OK at h
  cases b <;> cases inner <;> simp only [start,D,col,speed,Bool.false_eq_true,↓reduceIte]
    <;> split_ifs <;> (try simp only [Nat.zero_mul]) <;> omega

/-- A common subgraph of the two nights, before applying the physical labelling. -/
def Contains (g : Layout) (b : Bool) (r : ℕ) (p : Duo) (S : Night) :=
  ∀ x y, (x,y) ∈ p.arcs → (g.pos b r x, g.pos b r y) ∈ sides S

theorem middle (h : g.OK) (hc : Complement t w)
    (fp : Fills t p 0 (r+2)) (fq : Fills w q 0 (r+2))
    (ps : g.Contains false r p S) (qs : g.Contains true r q S)
    (pt : g.Contains false r p T) (qt : g.Contains true r q T)
    (hi : i < 2) (hj : j < 2) (hd : g.t < d) (he : d ≤ g.D r) :
    ∃ x < g.M r, ∃ y < g.M r, y = x+d ∧ Has (g.M r) S T (seat (g.M r) i x) (seat (g.M r) j y) := by
  obtain ⟨u,v,hu,hv,eq,e⟩ := hc.cover fp fq i j (g.D r-d) hi hj (by unfold D at *; omega)
  have both : ∃ b, (g.pos b r (4*u+i), g.pos b r (4*v+2+j)) ∈ sides S ∧
      (g.pos b r (4*u+i), g.pos b r (4*v+2+j)) ∈ sides T := by
    rcases List.mem_append.mp e with e|e
    · exact ⟨false, ps _ _ e, pt _ _ e⟩
    · exact ⟨true, qs _ _ e, qt _ _ e⟩
  obtain ⟨b,hb⟩ := both
  rw [pos_left _ _ _ _ hi,pos_right _ _ _ _ hj] at hb
  have := h.bounds b r
  exact ⟨_,by omega,_,by omega,by omega,.inl hb⟩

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

theorem Contains.band {b : Bool} (k : g.Contains b r p S) (f : Fills t p 0 (r+2))
    (hi : i < 2) (hx : x < 2*r+4) :
    seat (g.M r) i (g.start b r + x) ∈ S.flatten ∧
    seat (g.M r) i (g.start b r + (g.D r-x)) ∈ S.flatten := by
  rw [← pos_left _ _ _ _ hi, ← pos_right _ _ _ _ hi]
  obtain ⟨_,ha⟩ := f.vertices (z:=4*x+i) (by omega)
  obtain ⟨_,hb⟩ := f.vertices (z:=4*x+2+i) (by omega)
  exact ⟨side_vertex (k _ _ ha),side_vertex (k _ _ hb)⟩

end Layout
end Ober
