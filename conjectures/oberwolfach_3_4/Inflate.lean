import conjectures.oberwolfach_3_4.Frames

/-! Four diners for each point of a frame. A row of triples becomes four
nights, and any number of its triples can be seated at tables of four. -/

namespace Ober

/-- Four nights on three parts of four diners, with tables of three. -/
def trios : ℕ → List (List Point)
  | 0 => [[(0,0),(1,0),(2,0)],[(0,1),(1,1),(2,1)],[(0,2),(1,2),(2,2)],[(0,3),(1,3),(2,3)]]
  | 1 => [[(0,0),(1,1),(2,2)],[(0,1),(1,0),(2,3)],[(0,2),(1,3),(2,0)],[(0,3),(1,2),(2,1)]]
  | 2 => [[(0,0),(1,2),(2,3)],[(0,1),(1,3),(2,2)],[(0,2),(1,0),(2,1)],[(0,3),(1,1),(2,0)]]
  | _ => [[(0,0),(1,3),(2,1)],[(0,1),(1,2),(2,0)],[(0,2),(1,1),(2,3)],[(0,3),(1,0),(2,2)]]

/-- The same with tables of four. -/
def quads : ℕ → List (List Point)
  | 0 => [[(0,0),(1,0),(0,1),(1,1)],[(0,2),(2,0),(0,3),(2,1)],[(1,2),(2,2),(1,3),(2,3)]]
  | 1 => [[(0,0),(1,2),(0,1),(1,3)],[(0,2),(2,2),(0,3),(2,3)],[(1,0),(2,0),(1,1),(2,1)]]
  | 2 => [[(0,0),(2,0),(0,1),(2,1)],[(0,2),(1,2),(0,3),(1,3)],[(1,0),(2,2),(1,1),(2,3)]]
  | _ => [[(0,0),(2,2),(0,1),(2,3)],[(0,2),(1,0),(0,3),(1,1)],[(1,2),(2,0),(1,3),(2,1)]]

def cell (four : Bool) : ℕ → List (List Point) := if four then quads else trios

def twelveSpots : List Point := (List.range 3).flatMap fun p => (List.range 4).map (Prod.mk p)

theorem cell_day (four : Bool) (s : ℕ) (hs : s < 4) :
    Day twelveSpots (if four then 3 else 0) (cell four s) := by
  have : ∀ four : Bool, ∀ s < 4, (∀ T ∈ cell four s, T.length = 3 ∨ T.length = 4) ∧
      (cell four s).countP (·.length == 4) = (if four then 3 else 0) ∧
      (cell four s).flatten.Perm twelveSpots := by decide +kernel
  obtain ⟨a,b,c⟩ := this four s hs
  exact ⟨a,b,c⟩

instance {α : Type} [DecidableEq α] (t : List (List α)) (x y : α) : Decidable (Next t x y) := by
  unfold Next; infer_instance

theorem cell_next (four : Bool) : ∀ p < 3, ∀ q < 3, p ≠ q → ∀ z < 4, ∀ w < 4,
    ∃ s < 4, Next (cell four s) (p,z) (q,w) := by
  have : ∀ four : Bool, ∀ p ∈ List.range 3, ∀ q ∈ List.range 3, p ≠ q → ∀ z ∈ List.range 4,
      ∀ w ∈ List.range 4, ∃ s ∈ List.range 4, Next (cell four s) (p,z) (q,w) := by
    decide +kernel
  simpa only [List.mem_range] using this four

/-- Diner `z` of the four at point `a`. -/
def diner (a : Point) (z : ℕ) : Point := (a.1,4*a.2+z)

def four (a : Point) : List Point := (List.range 4).map (diner a)

def seatAt (T : List Point) (p : Point) : Point := diner (T.getD p.1 (0,0)) p.2

def blow (b : Bool) (s : ℕ) (T : List Point) : List (List Point) :=
  (cell b s).map (List.map (seatAt T))

theorem blow_day (b : Bool) {s : ℕ} (hs : s < 4) {T : List Point} (hT : T.length = 3) :
    Day (T.flatMap four) (if b then 3 else 0) (blow b s T) := by
  have := (cell_day b s hs).map (seatAt T)
  match T with
  | [a,c,d] => exact this
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hT

theorem blow_next (b : Bool) {T : List Point} {x y : Point} (hT : T.length = 3)
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) {z w : ℕ} (hz : z < 4) (hw : w < 4) :
    ∃ s < 4, Next (blow b s T) (diner x z) (diner y w) := by
  obtain ⟨p,hp,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨q,hq,rfl⟩ := List.getElem_of_mem hy
  have pq : p ≠ q := by rintro rfl; exact ne rfl
  obtain ⟨s,hs,h⟩ := cell_next b p (hT ▸ hp) q (hT ▸ hq) pq z hz w hw
  refine ⟨s,hs,?_⟩
  have := h.map (seatAt T)
  simpa [seatAt, hp, hq, blow] using this

/-- One of the four nights of a row, the first `w` triples with tables of four. -/
def outer (w s : ℕ) (R : List (List Point)) : List (List Point) :=
  (R.take w).flatMap (blow true s) ++ (R.drop w).flatMap (blow false s)

theorem outer_day {w s : ℕ} (hs : s < 4) {R : List (List Point)}
    (hR : ∀ T ∈ R, T.length = 3) (hw : w ≤ R.length) :
    Day (R.flatten.flatMap four) (3*w) (outer w s R) := by
  have a := Day.bind (R.take w) (·.flatMap four) (fun _ => 3) (blow true s)
    fun T hT => blow_day true hs (hR T (List.mem_of_mem_take hT))
  have b := Day.bind (R.drop w) (·.flatMap four) (fun _ => 0) (blow false s)
    fun T hT => blow_day false hs (hR T (List.mem_of_mem_drop hT))
  have c := a.append b
  rw [← List.flatMap_append, List.take_append_drop] at c
  have e : ((R.take w).map fun _ => 3).sum + ((R.drop w).map fun _ => 0).sum = 3*w := by
    simp [Nat.min_eq_left hw, Nat.mul_comm]
  rw [e] at c
  have f : R.flatMap (·.flatMap four) = R.flatten.flatMap four := by
    rw [← List.flatMap_id (L:=R), List.flatMap_assoc]; rfl
  rwa [f] at c

theorem outer_next (w : ℕ) {R : List (List Point)} {T : List Point} (mem : T ∈ R)
    (hT : T.length = 3) {x y : Point} (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    {z v : ℕ} (hz : z < 4) (hv : v < 4) :
    ∃ s < 4, Next (outer w s R) (diner x z) (diner y v) := by
  rw [← List.take_append_drop w R, List.mem_append] at mem
  rcases mem with m|m
  · obtain ⟨s,hs,U,hU,e⟩ := blow_next true hT hx hy ne hz hv
    exact ⟨s,hs,U,List.mem_append_left _ (List.mem_flatMap.mpr ⟨T,m,hU⟩),e⟩
  · obtain ⟨s,hs,U,hU,e⟩ := blow_next false hT hx hy ne hz hv
    exact ⟨s,hs,U,List.mem_append_right _ (List.mem_flatMap.mpr ⟨T,m,hU⟩),e⟩

/-- All diners of group `i`. -/
def crowd (g : ℕ → ℕ) (i : ℕ) : List Point := (List.range (4*g i)).map (Prod.mk i)

theorem people_four (g : ℕ → ℕ) (i : ℕ) : (people g i).flatMap four = crowd g i := by
  unfold people crowd
  rw [List.flatMap_map]
  generalize g i = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append]
    congr 1

theorem way_symm {α : Type} {u v : α} (x z : α) (l : List α) (h : (u,v) ∈ way x z l) :
    (v,u) ∈ way x z l := by
  induction l generalizing x with
  | nil => simp [way] at *; grind
  | cons y ys ih =>
    simp only [way, List.mem_cons, Prod.mk.injEq] at h ⊢
    grind

theorem Next.symm {α : Type} {t : List (List α)} {x y : α} (h : Next t x y) : Next t y x := by
  obtain ⟨T,hT,e⟩ := h
  refine ⟨T,hT,?_⟩
  cases T with
  | nil => exact (List.not_mem_nil e).elim
  | cons a l => exact way_symm _ _ _ e

theorem flatten_threes' {α : Type} {S : List (List α)} (h : ∀ T ∈ S, T.length = 3) :
    S.flatten.length = 3*S.length := by
  induction S with
  | nil => rfl
  | cons T S ih =>
    rw [List.flatten_cons, List.length_append, h T (by simp), ih fun U hU => h U (by simp [hU]),
      List.length_cons]
    omega

end Ober
