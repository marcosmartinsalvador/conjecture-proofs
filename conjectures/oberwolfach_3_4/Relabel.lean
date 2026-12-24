import conjectures.oberwolfach_3_4.Exclude
import Mathlib.Data.Nat.Find

namespace Ober.Twelve

def rename (f : ℕ → ℕ) (S : Night) := S.map (List.map f)
def Permutes (f : ℕ → ℕ) := (people.map f).Perm people

variable {S T : Night} {x y i : ℕ} {f : ℕ → ℕ}

theorem Permutes.lt (hf : Permutes f) (hx : x < 12) : f x < 12 :=
  List.mem_range.mp (hf.mem_iff.mp (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩))

theorem Permutes.inj (hf : Permutes f) (hx : x < 12) (hy : y < 12) (he : f x = f y) :
    x = y := by
  have hn : people.Nodup := List.nodup_range
  exact (List.nodup_map_iff_inj_on hn).mp (hf.nodup_iff.mpr hn)
    x (List.mem_range.mpr hx) y (List.mem_range.mpr hy) he

theorem Permutes.good (hf : Permutes f) (h : Good S) : Good (rename f S) := by
  refine ⟨by simpa [rename,List.map_map,Function.comp_def] using h.1,?_⟩
  rw [rename,← List.map_flatten]
  exact (h.2.map f).trans hf

theorem normalize (h : Good S) : ∃ f, Permutes f ∧ rename f S = start := by
  let f := fun x => S.flatten.idxOf x
  have eq : S.flatten.map f = people := by
    unfold people
    have nd := h.2.nodup_iff.mpr List.nodup_range
    refine List.ext_getElem (by rw [List.length_map]; exact h.2.length_eq) ?_
    intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    exact nd.idxOf_getElem _ _
  refine ⟨f, (h.2.symm.map f).trans (by rw [eq]), ?_⟩
  rw [List.map_flatten] at eq
  suffices ∀ A B : Night, A.map List.length = B.map List.length → A.flatten = B.flatten →
      A = B by
    exact this _ _ (by simpa [rename,List.map_map,Function.comp_def,start] using h.1) eq
  intro A
  induction A with
  | nil => intro B len _; simpa using len.symm
  | cons a A ih =>
    rintro (_|⟨b,B⟩) len e
    · simp at len
    simp only [List.map_cons,List.cons.injEq] at len
    have := List.append_inj (show a ++ A.flatten = b ++ B.flatten from e) len.1
    rw [this.1, ih B len.2 this.2]

theorem path_move (f : ℕ → ℕ) (x z : ℕ) (l : List ℕ) :
    path (f x) (f z) (l.map f) = (path x z l).map (fun e => (f e.1,f e.2)) := by
  induction l generalizing x with
  | nil => rfl
  | cons y ys ih => simp [path, ih]

theorem sides_rename (f : ℕ → ℕ) (S : Night) :
    sides (rename f S) = (sides S).map (fun p => (f p.1,f p.2)) := by
  rw [sides,rename,List.flatMap_map,sides,List.map_flatMap]
  apply congrArg (fun g : List ℕ → List Arc => S.flatMap g)
  funext l
  cases l with
  | nil => rfl
  | cons a as => exact path_move _ _ _ _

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

theorem in_bounds (h : Good S) (e : (x,y) ∈ sides S) : x < 12 ∧ y < 12 :=
  ⟨List.mem_range.mp (h.2.mem_iff.mp (side_vertex e)),
   List.mem_range.mp (h.2.mem_iff.mp (side_vertex (side_flip e)))⟩

theorem read_bit (h : (arcs 12 S).testBit i = true) :
    ∃ x y, (x,y) ∈ sides S ∧ x < 12 ∧ y < 12 ∧ 12*x+y = i := by
  unfold arcs at h
  obtain ⟨x,y,e,h⟩ := bit_marks h
  split at h
  · rename_i he
    simp [Nat.testBit_or,Nat.testBit_two_pow] at h
    rcases h with h|h
    · exact ⟨x,y,e,he.1,he.2,h⟩
    exact ⟨y,x,side_flip e,he.2,he.1,h⟩
  · simp at h

theorem write_bit (h : Good S) (e : (x,y) ∈ sides S) :
    (arcs 12 S).testBit (12*x+y) = true := by
  have bound := in_bounds h e
  let m := fun a b : ℕ => if a < 12 ∧ b < 12 then 2^(12*a+b) ||| 2^(12*b+a) else 0
  have aux (a b : ℕ) (l : List ℕ) (k : (x,y) ∈ path a b l) :
      (scan m a b l).testBit (12*x+y) = true := by
    induction l generalizing a with
    | nil =>
      simp [path] at k
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [scan,m,bound,Nat.testBit_two_pow]
    | cons c cs ih =>
      simp only [path,List.mem_cons,Prod.mk.injEq] at k
      rw [scan,Nat.testBit_or,Bool.or_eq_true]
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|k
      · left; simp [m,bound,Nat.testBit_two_pow]
      · left; simp [m,bound,Nat.testBit_two_pow]
      · exact .inr (ih _ k)
  clear h
  change (marks m S).testBit _ = true
  induction S with
  | nil => simp [sides] at e
  | cons a as ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_append.mp e with k|k
    · cases a with
      | nil => simp [circle] at k
      | cons a ls => exact .inl (aux _ _ _ k)
    · exact .inr (ih k)

theorem disjoint (h : ∀ a, a ∈ sides S → a ∉ sides T) : free (arcs 12 S) (arcs 12 T) = true := by
  rw [free,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_contra he
  have k : (arcs 12 S).testBit i = true ∧ (arcs 12 T).testBit i = true := by
    rw [← Bool.and_eq_true]; simpa using he
  obtain ⟨x,y,e,_,hy,rfl⟩ := read_bit k.1
  exact h _ e (in_arcs hy k.2)

theorem disjoint_map (hf : Permutes f) (hs : Good S) (ht : Good T)
    (h : ∀ a, a ∈ sides S → a ∉ sides T) :
    free (arcs 12 (rename f S)) (arcs 12 (rename f T)) = true := by
  apply disjoint
  intro p hp hq
  rw [sides_rename] at hp hq
  obtain ⟨⟨x,y⟩,e,rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨u,v⟩,e',eq⟩ := List.mem_map.mp hq
  obtain ⟨hx,hy⟩ := in_bounds hs e
  obtain ⟨hu,hv⟩ := in_bounds ht e'
  obtain ⟨rfl,rfl⟩ : u = x ∧ v = y :=
    ⟨hf.inj hu hx (congrArg Prod.fst eq),hf.inj hv hy (congrArg Prod.snd eq)⟩
  exact h _ e e'

end Ober.Twelve
