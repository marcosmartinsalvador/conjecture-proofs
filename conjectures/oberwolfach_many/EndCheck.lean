import conjectures.oberwolfach_many.Transport
import conjectures.oberwolfach_many.Small

namespace Ober.Layout

/-- The mask stores both orientations of each permanent edge. -/
def edge (g : Layout) (E x y : ℕ) :=
  decide (y < g.n) && E.testBit (g.n*x+y)

def Supplies (g : Layout) (r E : ℕ) (S : Night) :=
  ∀ x y, g.edge E x y = true → (g.put r x, g.put r y) ∈ sides S

def doubleEdge (g : Layout) (E x y : ℕ) :=
  g.edge E x y && g.edge E (spin g.m (g.m/2) x) (spin g.m (g.m/2) y)

def meets (g : Layout) (E F x y : ℕ) :=
  (g.edge E x y && g.edge F x y) ||
    ((g.m%2 == 0) && g.anti x && g.anti y &&
      (g.doubleEdge E x y || g.doubleEdge F x y))

variable {g : Layout} {r i j d x y E F : ℕ} {S T : Night}

theorem meets_sound (h : g.OK) (hS : g.Supplies r E S) (hT : g.Supplies r F T)
    (w : g.meets E F x y = true) : Has (g.M r) S T (g.put r x) (g.put r y) := by
  simp only [meets,doubleEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at w
  rcases w with ⟨a,b⟩|⟨⟨⟨he,hx⟩,hy⟩,p⟩
  · exact .inl ⟨hS _ _ a,hT _ _ b⟩
  right
  refine ⟨by unfold M; omega,?_⟩
  rw [anti_spin h hx,anti_spin h hy]
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨S,by simp,hS _ _ a,hS _ _ b⟩
  · exact ⟨T,by simp,hT _ _ a,hT _ _ b⟩

abbrev Target := ℕ × ℕ × ℕ

/-- Two seven-bit columns for an ordinary difference, just the first for a fixed diner. -/
def witness (g : Layout) (E F : ℕ) (z : Target) (code : ℕ) :=
  let (i,j,d) := z
  let x := code%128
  let y := code/128
  decide (x < g.m) &&
  if j < 2 then
    decide (y < g.m) && g.stable x y d (g.rate d) &&
      g.meets E F (seat g.m i x) (seat g.m j y)
  else g.meets E F (seat g.m i x) (2*g.m+(j-2))

theorem witness_sound (h : g.OK) (hS : g.Supplies r E S) (hT : g.Supplies r F T)
    (req : Required g.n g.m i j d) {code : ℕ} (w : g.witness E F (i,j,d) code = true) :
    Represents (g.M r) S T i j (d+g.rate d*r) := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at w
  obtain ⟨hx,w⟩ := w
  unfold Represents
  split
  · rename_i hj
    simp only [hj,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at w
    obtain ⟨⟨hy,hs⟩,hm⟩ := w
    have hh := meets_sound h hS hT hm
    rw [put_seat hx,put_seat hy] at hh
    refine ⟨_,col_lt hx r,_,col_lt hy r,stable_gap hs hx hy ?_,hh⟩
    unfold Required at req
    unfold rate M
    split_ifs at * <;> omega
  · rename_i hj
    rw [ite_eq_right hj] at w
    have hh := meets_sound h hS hT w
    rw [put_seat hx,put_fixed] at hh
    exact ⟨_,col_lt hx r,hh⟩

def pureList (g : Layout) :=
  let hi := if g.n%2 = 1 then g.m/2 else (g.m-1)/2
  List.range' 1 g.t ++ List.range' (g.t+4*g.k+1) (hi-(g.t+4*g.k))

def mixedList (g : Layout) :=
  let lo := if g.n%2 = 1 ∨ g.m%2 = 0 then 0 else 1
  List.range' lo (g.t+1-lo) ++ List.range' (g.t+4*g.k+1) (g.m-(2*g.t+8*g.k+1)) ++
    List.range' (g.m-g.t) g.t

def targets (g : Layout) : List Target :=
  let fixed := List.range' 2 (g.n-2*g.m)
  g.pureList.map (fun d => (0,0,d)) ++ g.pureList.map (fun d => (1,1,d)) ++
    g.mixedList.map (fun d => (0,1,d)) ++
    fixed.map (fun j => (0,j,0)) ++ fixed.map (fun j => (1,j,0))

theorem mem_targets (h : g.OK) (req : Required g.n g.m i j d) (ho : g.outer d) :
    (i,j,d) ∈ g.targets := by
  unfold OK at h
  unfold outer at ho
  obtain ⟨hi,hij,req⟩ := req
  simp only [targets,List.mem_append,List.mem_map,Prod.mk.injEq]
  split at req
  · split at req
    · have hp : d ∈ g.pureList := by
        simp only [pureList,List.mem_append,List.mem_range'_1]
        split <;> omega
      rcases show i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 1 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (.inl (.inl (.inl ⟨d,hp,rfl,rfl,rfl⟩)))
      · exact .inl (.inl (.inl (.inr ⟨d,hp,rfl,rfl,rfl⟩)))
    · have hm : d ∈ g.mixedList := by
        simp only [mixedList,List.mem_append,List.mem_range'_1]
        split <;> omega
      exact .inl (.inl (.inr ⟨d,hm,by omega,by omega,rfl⟩))
  · have hf : j ∈ List.range' 2 (g.n-2*g.m) := by rw [List.mem_range'_1]; omega
    by_cases hz : i = 0
    · exact .inl (.inr ⟨j,hf,hz.symm,rfl,req.2.symm⟩)
    exact .inr ⟨j,hf,by omega,rfl,req.2.symm⟩

def test (g : Layout) (E F : ℕ) : List Target → ℕ → Bool
  | [], _ => true
  | z::zs, bag => g.witness E F z (bag%16384) && g.test E F zs (bag/16384)

theorem test_sound (h : g.OK) (hS : g.Supplies r E S) (hT : g.Supplies r F T)
    {bag : ℕ} (k : g.test E F g.targets bag = true) : g.Ends r S T := by
  intro i j d req ho
  have hm := mem_targets h req ho
  generalize g.targets = zs at k hm
  induction zs generalizing bag with
  | nil => simp at hm
  | cons z zs ih =>
    rw [test,Bool.and_eq_true] at k
    rcases List.mem_cons.mp hm with rfl|hm
    · exact witness_sound h hS hT req k.1
    · exact ih k.2 hm

end Ober.Layout
