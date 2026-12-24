import conjectures.oberwolfach_3_4.Reorder
import Mathlib.Tactic

/-! Nights for diners of any type, and the passage back to numbered diners. -/

namespace Ober

variable {α β : Type}

def way (x z : α) : List α → List (α × α)
  | [] => [(x,z), (z,x)]
  | y :: ys => (x,y) :: (y,x) :: way y z ys

def loop : List α → List (α × α)
  | [] => []
  | x :: xs => way x x xs

/-- Neighbours at some table of the night. -/
def Next (t : List (List α)) (x y : α) : Prop := ∃ T ∈ t, (x,y) ∈ loop T

theorem way_path (x z : ℕ) (l : List ℕ) : way x z l = path x z l := by
  induction l generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [way, path, ih]

theorem loop_circle (l : List ℕ) : loop l = circle l := by
  cases l with
  | nil => rfl
  | cons => exact way_path _ _ _

theorem next_sides {t : Night} {x y : ℕ} : Next t x y ↔ (x,y) ∈ sides t := by
  simp only [Next, sides, List.mem_flatMap, loop_circle]

theorem way_map (f : α → β) (x z : α) (l : List α) :
    way (f x) (f z) (l.map f) = (way x z l).map (Prod.map f f) := by
  induction l generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [way, List.map_cons, ih, Prod.map]

theorem loop_map (f : α → β) (l : List α) : loop (l.map f) = (loop l).map (Prod.map f f) := by
  cases l with
  | nil => rfl
  | cons => exact way_map _ _ _ _

theorem Next.map (f : α → β) {t : List (List α)} {x y : α} (h : Next t x y) :
    Next (t.map (List.map f)) (f x) (f y) := by
  obtain ⟨T,hT,e⟩ := h
  exact ⟨_,List.mem_map_of_mem hT,by
    rw [loop_map]; exact List.mem_map.mpr ⟨_,e,rfl⟩⟩

theorem Next.left {s : List (List α)} (t : List (List α)) {x y : α} (h : Next s x y) :
    Next (s ++ t) x y := by
  obtain ⟨T,hT,e⟩ := h; exact ⟨T,List.mem_append_left _ hT,e⟩

theorem Next.right (s : List (List α)) {t : List (List α)} {x y : α} (h : Next t x y) :
    Next (s ++ t) x y := by
  obtain ⟨T,hT,e⟩ := h; exact ⟨T,List.mem_append_right _ hT,e⟩

/-- A night of threes and fours on exactly the diners of `V`, with `b` fours. -/
structure Day (V : List α) (b : ℕ) (t : List (List α)) : Prop where
  size : ∀ T ∈ t, T.length = 3 ∨ T.length = 4
  fours : t.countP (·.length == 4) = b
  all : t.flatten.Perm V

theorem Day.map (f : α → β) {V : List α} {b : ℕ} {t : List (List α)} (h : Day V b t) :
    Day (V.map f) b (t.map (List.map f)) := by
  refine ⟨?_,?_,?_⟩
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hT
    simpa using h.size U hU
  · rw [← h.fours, List.countP_map]
    congr 1; funext T; simp
  · rw [← List.map_flatten]; exact h.all.map f

theorem Day.append {V W : List α} {b c : ℕ} {s t : List (List α)}
    (h : Day V b s) (k : Day W c t) : Day (V++W) (b+c) (s++t) := by
  refine ⟨?_,?_,?_⟩
  · intro T hT
    exact (List.mem_append.mp hT).elim (h.size T) (k.size T)
  · rw [List.countP_append, h.fours, k.fours]
  · rw [List.flatten_append]; exact h.all.append k.all

theorem Day.perm {V W : List α} {b : ℕ} {t : List (List α)} (h : Day V b t) (p : V.Perm W) :
    Day W b t := ⟨h.size,h.fours,h.all.trans p⟩

theorem Day.nil : Day ([] : List α) 0 [] := ⟨by simp,rfl,.refl _⟩

theorem Day.bind {ι : Type} (l : List ι) (V : ι → List α) (b : ι → ℕ) (t : ι → List (List α))
    (h : ∀ i ∈ l, Day (V i) (b i) (t i)) :
    Day (l.flatMap V) ((l.map b).sum) (l.flatMap t) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (h i (by simp)).append (ih fun j hj => h j (by simp [hj]))

theorem count_threes (t : List (List α)) (h : ∀ T ∈ t, T.length = 3 ∨ T.length = 4) :
    3 * t.countP (·.length == 3) + 4 * t.countP (·.length == 4) = t.flatten.length := by
  induction t with
  | nil => rfl
  | cons T t ih =>
    have := ih fun U hU => h U (by simp [hU])
    simp only [List.countP_cons, List.flatten_cons, List.length_append]
    rcases h T (by simp) with e|e <;> simp [e, -List.length_flatten] <;> omega

theorem lens_sorted (t : List (List α)) :
    (t.filter (·.length == 3) ++ t.filter (·.length == 4)).map List.length =
      tables (t.countP (·.length == 3)) (t.countP (·.length == 4)) := by
  have aux (d : ℕ) : (t.filter (·.length == d)).map List.length =
      List.replicate (t.countP (·.length == d)) d := by
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, List.countP_eq_length_filter],?_⟩
    intro x hx
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hx
    simpa using (List.mem_filter.mp hT).2
  rw [List.map_append, aux, aux, tables]

theorem sorted_perm (t : List (List α)) (h : ∀ T ∈ t, T.length = 3 ∨ T.length = 4) :
    (t.filter (·.length == 3) ++ t.filter (·.length == 4)).Perm t := by
  have e : t.filter (·.length == 4) = t.filter (fun T => !(T.length == 3)) := by
    apply List.filter_congr
    intro T hT
    rcases h T hT with e|e <;> simp [e]
  rw [e]
  exact List.filter_append_perm _ _

/-- A plan for any set of diners gives a plan for numbered diners. -/
theorem op_of [DecidableEq α] (V : List α) (nd : V.Nodup) {a b : ℕ}
    (len : V.length = 3*a+4*b) (days : List (List (List α)))
    (nights : days.length = (V.length-1)/2) (good : ∀ t ∈ days, Day V b t)
    (p : α → α) (hp : ∀ x ∈ V, p x ∈ V ∧ p (p x) = x ∧ (p x = x ↔ V.length % 2 = 1))
    (cover : ∀ x ∈ V, ∀ y ∈ V, y ≠ x → y ≠ p x → ∃ t ∈ days, Next t x y) :
    OP (tables a b) := by
  classical
  have sum : (tables a b).sum = V.length := by
    simp [tables, len, Nat.mul_comm]
  let num (x : α) := V.idxOf x
  have num_lt {x : α} (h : x ∈ V) : num x < V.length := List.idxOf_lt_length_iff.mpr h
  have range : V.map num = List.range V.length := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range, num]
    exact nd.idxOf_getElem i _
  let sort (t : List (List α)) := t.filter (·.length == 3) ++ t.filter (·.length == 4)
  let out (t : List (List α)) : Night := (sort t).map (List.map num)
  let q (i : ℕ) := if h : i < V.length then num (p V[i]) else i
  have q_num {x : α} (h : x ∈ V) : q (num x) = num (p x) := by
    simp only [q, num_lt h, dite_eq_left]
    congr 2
    exact List.getElem_idxOf (num_lt h)
  have get {i : ℕ} (h : i < V.length) : ∃ x ∈ V, num x = i :=
    ⟨V[i],List.getElem_mem h,nd.idxOf_getElem i h⟩
  have inj {x y : α} (h : x ∈ V) (e : num x = num y) : x = y := (List.idxOf_inj h).mp e
  refine of_cover (p:=q) (days.map out) (by rw [List.length_map, sum, nights]) ?_ ?_ ?_
  · intro t ht
    obtain ⟨t,hd,rfl⟩ := List.mem_map.mp ht
    have g := good t hd
    have c := count_threes t g.size
    rw [g.fours, g.all.length_eq, len] at c
    refine ⟨?_,?_⟩
    · simp only [out, List.map_map]
      have : (List.length ∘ List.map num) = (List.length : List α → ℕ) := by
        funext; simp
      rw [this, lens_sorted t, g.fours]
      congr 1; omega
    · rw [sum, ← range, ← List.map_flatten]
      exact (((sorted_perm t g.size).flatten).trans g.all).map num
  · rw [sum]
    intro i hi
    obtain ⟨x,hx,rfl⟩ := get hi
    obtain ⟨h₁,h₂,h₃⟩ := hp x hx
    rw [q_num hx, q_num h₁, h₂]
    refine ⟨num_lt h₁,rfl,?_⟩
    rw [← h₃]
    exact ⟨fun e => inj h₁ e, fun e => by rw [e]⟩
  · rw [sum]
    intro i hi j hj ne nm
    obtain ⟨x,hx,rfl⟩ := get hi
    obtain ⟨y,hy,rfl⟩ := get hj
    rw [q_num hx] at nm
    obtain ⟨t,ht,T,hT,e⟩ := cover x hx y hy (by rintro rfl; exact ne rfl)
      (by rintro rfl; exact nm rfl)
    refine List.mem_flatMap.mpr ⟨out t,List.mem_map_of_mem ht,?_⟩
    rw [← next_sides]
    exact Next.map num ⟨T,(sorted_perm t (good t ht).size).mem_iff.mpr hT,e⟩

end Ober
