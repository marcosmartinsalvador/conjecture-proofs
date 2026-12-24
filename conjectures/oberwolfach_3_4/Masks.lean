import conjectures.oberwolfach_3_4.Counting

namespace Ober

-- Bit masks adapted from oberwolfach_full/Small.lean for complete nights.
def full (n : ℕ) := 2^n - 1

def scan (f : ℕ → ℕ → ℕ) (x z : ℕ) : List ℕ → ℕ
  | [] => f x z
  | y :: ys => f x y ||| scan f y z ys

def tableMask (f : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => scan f x x xs

def marks (f : ℕ → ℕ → ℕ) : Night → ℕ
  | [] => 0
  | t :: ts => tableMask f t ||| marks f ts

variable {n m x y i : ℕ} {S T : Night} {f : ℕ → ℕ → ℕ}

theorem side_flip (h : (x,y) ∈ sides S) : (y,x) ∈ sides S := by
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨l,hl,?_⟩
  have aux (r s : ℕ) (l : List ℕ) (hh : (x,y) ∈ path r s l) :
      (y,x) ∈ path r s l := by
    induction l generalizing r with
    | nil => simp [path] at *; grind
    | cons z zs ih =>
      simp only [path, List.mem_cons, Prod.mk.injEq] at hh ⊢
      grind
  cases l with
  | nil => exact False.elim (List.not_mem_nil e)
  | cons => exact aux _ _ _ e
theorem bit_scan {l : List ℕ} (h : (scan f x y l).testBit i = true) :
    ∃ u v, (u,v) ∈ path x y l ∧ (f u v).testBit i = true := by
  induction l generalizing x with
  | nil => exact ⟨x,y,by simp [path],h⟩
  | cons z zs ih =>
    rw [scan, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x,z,by simp [path],h⟩
    obtain ⟨u,v,e,k⟩ := ih h
    exact ⟨u,v,by simp [path,e], k⟩

theorem bit_marks (h : (marks f S).testBit i = true) :
    ∃ u v, (u,v) ∈ sides S ∧ (f u v).testBit i = true := by
  induction S with
  | nil => simp [marks] at h
  | cons t ts ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · cases t with
      | nil => simp [tableMask] at h
      | cons x l =>
        obtain ⟨u,v,e,k⟩ := bit_scan (x:=x) (y:=x) (l:=l) h
        exact ⟨u,v,List.mem_flatMap.mpr ⟨_,List.mem_cons_self,e⟩,k⟩
    obtain ⟨u,v,e,k⟩ := ih h
    exact ⟨u,v,List.mem_append_right _ e,k⟩

def vertexBits (S : Night) := marks (fun x _ => 2^x) S

theorem covers_vertices (h : vertexBits S = full n) :
    List.range n ⊆ S.flatten := by
  intro i hi
  have b : (vertexBits S).testBit i = true := by
    rw [h,full,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (List.mem_range.mp hi)
  unfold vertexBits at b
  obtain ⟨u,v,e,hv⟩ := bit_marks b
  simp [Nat.testBit_two_pow] at hv
  subst i
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp e
  apply List.mem_flatten.mpr
  refine ⟨l,hl,?_⟩
  have aux (x z : ℕ) (xs : List ℕ) (he : (u,v) ∈ path x z xs) :
      u = x ∨ u = z ∨ u ∈ xs := by
    induction xs generalizing x with
    | nil => simp [path] at he; grind
    | cons a as ih => simp only [path, List.mem_cons, Prod.mk.injEq] at he; grind
  cases l with
  | nil => exact False.elim (List.not_mem_nil e)
  | cons x xs =>
    have := aux x x xs e
    simp only [List.mem_cons]; tauto

theorem valid_seats {sizes : List ℕ} (lengths : S.map List.length = sizes)
    (h : vertexBits S = full sizes.sum) : Seating sizes S := by
  refine ⟨lengths, ((List.nodup_range.subperm (covers_vertices h)).perm_of_length_le ?_).symm⟩
  rw [List.length_flatten, lengths, List.length_range]
  exact Nat.le_refl _

/-- The mask below records both orientations of every side. -/
def arcs (n : ℕ) (S : Night) :=
  marks (fun x y => if x < n ∧ y < n then 2^(n*x+y) ||| 2^(n*y+x) else 0) S

theorem index_inj {u v : ℕ} (hy : y < n) (hv : v < n) (e : n*x+y = n*u+v) :
    x = u ∧ y = v := by
  have eq : x = u := by
    rcases Nat.lt_trichotomy x u with h|h|h
    · have le := Nat.mul_le_mul_left n (show x+1 ≤ u by omega)
      rw [Nat.mul_succ] at le
      omega
    · exact h
    · have le := Nat.mul_le_mul_left n (show u+1 ≤ x by omega)
      rw [Nat.mul_succ] at le
      omega
  subst u
  exact ⟨rfl,by omega⟩

theorem in_arcs (hy : y < n) (h : (arcs n S).testBit (n*x+y) = true) :
    (x,y) ∈ sides S := by
  unfold arcs at h
  obtain ⟨u,v,e,k⟩ := bit_marks h
  split at k
  · rename_i h
    simp [Nat.testBit_or,Nat.testBit_two_pow] at k
    rcases k with k|k
    · obtain ⟨rfl,rfl⟩ := index_inj hy h.2 k.symm
      exact e
    · obtain ⟨rfl,rfl⟩ := index_inj hy h.1 k.symm
      exact side_flip e
  · simp at k

end Ober
