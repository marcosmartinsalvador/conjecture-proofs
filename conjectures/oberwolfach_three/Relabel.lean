import conjectures.oberwolfach_three.Exclude
import conjectures.oberwolfach_three.Geometry
import Mathlib.Data.Nat.Find

namespace Ober.Eleven

def rename (f : ℕ → ℕ) (S : Night) := S.map (List.map f)
def Permutes (f : ℕ → ℕ) := (people.map f).Perm people

variable {S T : Night} {x y i : ℕ} {f : ℕ → ℕ}

theorem Permutes.lt (hf : Permutes f) (hx : x < 11) : f x < 11 :=
  List.mem_range.mp (hf.mem_iff.mp (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩))

theorem Permutes.inj (hf : Permutes f) (hx : x < 11) (hy : y < 11) (he : f x = f y) :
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
  have len : (rename f S).map List.length = [3,3,5] := by
    simpa [rename,List.map_map,Function.comp_def] using h.1
  change (rename f S).flatten = people at eq
  generalize rename f S = N at eq len ⊢
  obtain ⟨a,b,c,rfl,ha,hb,hc,_⟩ := three_tables (S:=N) ⟨len,eq ▸ List.Perm.refl _⟩
  obtain ⟨a₁,a₂,a₃,rfl⟩ : ∃ x y z, a = [x,y,z] := by
    match a with
    | [x,y,z] => exact ⟨_,_,_,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at ha
  obtain ⟨b₁,b₂,b₃,rfl⟩ : ∃ x y z, b = [x,y,z] := by
    match b with
    | [x,y,z] => exact ⟨_,_,_,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hb
  change a₁::a₂::a₃::b₁::b₂::b₃::(c++[]) = [0,1,2,3,4,5,6,7,8,9,10] at eq
  simp at eq
  simp [start,eq]

theorem sides_rename (f : ℕ → ℕ) (S : Night) :
    sides (rename f S) = (sides S).map (fun p => (f p.1,f p.2)) := by
  rw [sides,rename,List.flatMap_map,sides,List.map_flatMap]
  apply congrArg (fun g : List ℕ → List Arc => S.flatMap g)
  funext l
  cases l with
  | nil => rfl
  | cons a as => exact path_move _ _ _ _

theorem in_bounds (h : Good S) (e : (x,y) ∈ sides S) : x < 11 ∧ y < 11 :=
  ⟨List.mem_range.mp (h.2.mem_iff.mp (Layout.side_vertex e)),
   List.mem_range.mp (h.2.mem_iff.mp (Layout.side_vertex (side_flip e)))⟩

theorem read_bit (h : (arcs 11 S).testBit i = true) :
    ∃ x y, (x,y) ∈ sides S ∧ x < 11 ∧ y < 11 ∧ 11*x+y = i := by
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
    (arcs 11 S).testBit (11*x+y) = true := by
  have bound := in_bounds h e
  let m := fun a b : ℕ => if a < 11 ∧ b < 11 then 2^(11*a+b) ||| 2^(11*b+a) else 0
  have aux (a b : ℕ) (l : List ℕ) (k : (x,y) ∈ path a b l) :
      (scan m a b l).testBit (11*x+y) = true := by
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

theorem disjoint (h : ∀ a, a ∈ sides S → a ∉ sides T) : free (arcs 11 S) (arcs 11 T) = true := by
  rw [free,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_contra he
  have k : (arcs 11 S).testBit i = true ∧ (arcs 11 T).testBit i = true := by
    rw [← Bool.and_eq_true]; simpa using he
  obtain ⟨x,y,e,_,hy,rfl⟩ := read_bit k.1
  exact h _ e (in_arcs hy k.2)

theorem disjoint_map (hf : Permutes f) (hs : Good S) (ht : Good T)
    (h : ∀ a, a ∈ sides S → a ∉ sides T) :
    free (arcs 11 (rename f S)) (arcs 11 (rename f T)) = true := by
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

end Ober.Eleven
