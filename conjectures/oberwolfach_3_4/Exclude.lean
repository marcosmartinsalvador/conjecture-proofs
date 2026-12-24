import conjectures.oberwolfach_3_4.Masks
import Mathlib.Data.List.Permutation

namespace Ober.Twelve

abbrev Good := Seating [3,3,3,3]
def people := List.range 12
def start : Night := [[0,1,2],[3,4,5],[6,7,8],[9,10,11]]
def first := arcs 12 start
def single (a : List ℕ) := arcs 12 [a]

def free (x y : ℕ) := x &&& y == 0

theorem single_comm (x y z : ℕ) : single [x,y,z] = single [y,x,z] := by
  simp only [single,arcs,marks,tableMask,scan]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  have rev (a b : ℕ) : (if a < 12 ∧ b < 12 then 2^(12*a+b) ||| 2^(12*b+a) else 0) =
      (if b < 12 ∧ a < 12 then 2^(12*b+a) ||| 2^(12*a+b) else 0) := by
    simp only [and_comm, Nat.or_comm]
  rw [rev y x, rev x z, rev z y]
  simp only [Bool.or_comm]

theorem single_rotate (x y z : ℕ) : single [x,y,z] = single [y,z,x] := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [single,arcs,marks,tableMask,scan,Nat.testBit_or]
  grind

/-- Take the triangle containing the first remaining diner, in either
orientation, and continue with the other diners. -/
def completions : ℕ → List ℕ → List ℕ
  | 0, _ => [0]
  | _+1, [] => []
  | k+1, x::xs => xs.flatMap fun y => (xs.erase y).flatMap fun z =>
    if y ≤ z ∧ free (single [x,y,z]) first = true then
      (completions k ((xs.erase y).erase z)).map (single [x,y,z] ||| ·)
    else []

def candidates := completions 4 people

theorem arcs_cons (t : List ℕ) (S : Night) :
    arcs 12 (t::S) = single t ||| arcs 12 S := by
  simp [single,arcs,marks]

theorem arcs_perm {S T : Night} (p : S.Perm T) : arcs 12 S = arcs 12 T := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [arcs_cons,arcs_cons,ih]
  | swap x y => simp only [arcs_cons,← Nat.or_assoc]; rw [Nat.or_comm (single y) (single x)]
  | trans _ _ ih jh => exact ih.trans jh

theorem rotate_to {l : List ℕ} {x : ℕ} (h : l.length = 3) (mem : x ∈ l) :
    ∃ a b, [x,a,b].Perm l ∧ single l = single [x,a,b] := by
  match l with
  | [a,b,c] =>
    simp at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,_,.refl _,rfl⟩
    · exact ⟨_,_,List.Perm.swap _ _ _,single_comm _ _ _⟩
    · exact ⟨_,_,List.perm_append_comm (l₁:=[x]) (l₂:=[a,b]),(single_rotate _ _ _).symm⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem choose_triangle {l : List ℕ} {x : ℕ} (h : l.length = 3) (mem : x ∈ l) :
    ∃ y z, y ≤ z ∧ [x,y,z].Perm l ∧ single l = single [x,y,z] := by
  obtain ⟨y,z,p,e⟩ := rotate_to h mem
  by_cases le : y ≤ z
  · exact ⟨y,z,le,p,e⟩
  exact ⟨z,y,by omega, (List.Perm.cons _ (List.Perm.swap _ _ _)).trans p,
    by rw [e,single_comm x z y, single_rotate z x y]⟩

theorem free_parts {u v : ℕ} (h : free (u ||| v) first = true) :
    free u first = true ∧ free v first = true := by
  simp only [free,beq_iff_eq] at h ⊢
  have bit (i : ℕ) := congrArg (fun x : ℕ => x.testBit i) h
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.zero_testBit] at bit
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.zero_testBit] <;> specialize bit i <;> grind

theorem complete {k : ℕ} {S : Night} {L : List ℕ} (len : S.length = k)
    (all : ∀ t ∈ S, t.length = 3) (p : S.flatten.Perm L)
    (hf : free (arcs 12 S) first = true) : arcs 12 S ∈ completions k L := by
  induction k generalizing S L with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    subst S
    exact .head _
  | succ k ih =>
    cases L with
    | nil =>
      cases S with
      | nil => simp at len
      | cons t T =>
        have ht := all t (by simp)
        have := p.length_eq
        simp [ht] at this
    | cons x xs =>
      obtain ⟨t,mt,xt⟩ := List.mem_flatten.mp (p.mem_iff.mpr (.head _))
      obtain ⟨y,z,le,pt,et⟩ := choose_triangle (all t mt) xt
      obtain ⟨A,B,rfl⟩ := List.append_of_mem mt
      let T := A++B
      have q : (A++t::B).Perm (t::T) := List.perm_middle
      have r : (y::z::T.flatten).Perm xs :=
        List.Perm.cons_inv ((pt.append_right T.flatten).trans (q.flatten.symm.trans p))
      have my := r.mem_iff.mp (.head _)
      have ry := r.erase y
      rw [List.erase_cons_head] at ry
      have mz := ry.mem_iff.mp (.head _)
      have rz := ry.erase z
      rw [List.erase_cons_head] at rz
      rw [arcs_perm q,arcs_cons,et] at hf ⊢
      obtain ⟨ft,fr⟩ := free_parts hf
      have hlen : T.length = k := by rw [q.length_eq,List.length_cons] at len; omega
      have hrest := ih hlen (fun a ha => all a (q.mem_iff.mpr (.tail _ ha))) rz fr
      refine List.mem_flatMap.mpr ⟨y,my,List.mem_flatMap.mpr ⟨z,mz,?_⟩⟩
      simp only [le,ft,and_self,↓reduceIte]
      exact List.mem_map.mpr ⟨_,hrest,rfl⟩

theorem mem_candidates {S : Night} (h : Good S) (hf : free (arcs 12 S) first = true) :
    arcs 12 S ∈ candidates := by
  refine complete (by simpa using congrArg List.length h.1) ?_ h.2 hf
  intro t ht
  have hh := List.mem_map_of_mem (f:=List.length) ht
  rw [h.1] at hh
  simpa using hh

end Ober.Twelve
