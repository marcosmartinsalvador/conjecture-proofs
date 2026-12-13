import conjectures.oberwolfach_three.Small
import Mathlib.Data.List.Permutation

namespace Ober.Eleven

abbrev Good := Seating 3 3 5
def people := List.range 11
def start : Night := [[0,1,2],[3,4,5],[6,7,8,9,10]]
def first := arcs 11 start
def single (a : List ℕ) := arcs 11 [a]

def free (x y : ℕ) := x &&& y == 0

def triangles :=
  people.flatMap fun a => people.flatMap fun b => people.filterMap fun c =>
    if a < b ∧ b < c ∧ free (single [a,b,c]) first = true then some [a,b,c] else none

def rest : List ℕ → List ℕ → List ℕ
  | [], l => l
  | x::xs, l => rest xs (l.erase x)

def pentagons (l : List ℕ) :=
  ((l.permutations'.map single).filter (free first)).eraseDups

def group (a b : List ℕ) :=
  let l := rest (a++b) people
  if single a ≤ single b ∧ l.length = 5 then
    (pentagons l).map fun m => single a ||| single b ||| m
  else []

def candidates := triangles.flatMap fun a => triangles.flatMap (group a)

variable {a b c l : List ℕ} {u v w : ℕ} {S : Night}

theorem rest_perm (h : (a ++ b).Perm l) : b.Perm (rest a l) := by
  induction a generalizing l with
  | nil => exact h
  | cons x a ih =>
    have := h.erase x
    rw [List.cons_append,List.erase_cons_head] at this
    exact ih this

theorem single_comm (x y z : ℕ) : single [x,y,z] = single [y,x,z] := by
  simp only [single,arcs,marks,tableMask,scan]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  have rev (a b : ℕ) : (if a < 11 ∧ b < 11 then 2^(11*a+b) ||| 2^(11*b+a) else 0) =
      (if b < 11 ∧ a < 11 then 2^(11*b+a) ||| 2^(11*a+b) else 0) := by
    simp only [and_comm, Nat.or_comm]
  rw [rev y x, rev x z, rev z y]
  simp only [Bool.or_comm]

theorem single_rotate (x y z : ℕ) : single [x,y,z] = single [y,z,x] := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [single,arcs,marks,tableMask,scan,Nat.testBit_or]
  grind

def sorted (a : List ℕ) :=
  ∃ x y z, a = [x,y,z] ∧ x ≤ y ∧ y ≤ z

theorem sort3 (x y z : ℕ) : ∃ t, sorted t ∧ t.Perm [x,y,z] ∧ single t = single [x,y,z] := by
  have rotate (x y z : ℕ) : [y,z,x].Perm [x,y,z] :=
    List.perm_append_comm (l₁:=[y,z]) (l₂:=[x])
  by_cases a : x ≤ y
  · by_cases b : y ≤ z
    · exact ⟨_,⟨x,y,z,rfl,a,b⟩,.refl _,rfl⟩
    by_cases c : x ≤ z
    · exact ⟨_,⟨x,z,y,rfl,c,by omega⟩, List.Perm.cons _ (List.Perm.swap _ _ _),
        by rw [single_comm x z y, single_rotate z x y]⟩
    exact ⟨_,⟨z,x,y,rfl,by omega,a⟩,(rotate z x y).symm,(single_rotate z x y)⟩
  by_cases b : x ≤ z
  · exact ⟨_,⟨y,x,z,rfl,by omega,b⟩,List.Perm.swap _ _ _,single_comm _ _ _⟩
  by_cases c : y ≤ z
  · exact ⟨_,⟨y,z,x,rfl,c,by omega⟩,rotate x y z,(single_rotate _ _ _).symm⟩
  exact ⟨_,⟨z,y,x,rfl,by omega,by omega⟩,(List.Perm.swap _ _ _).trans (rotate x y z),
    (single_comm _ _ _).trans (single_rotate _ _ _).symm⟩

theorem ordered {l : List ℕ} (h : l.length = 3) :
    ∃ t, sorted t ∧ t.Perm l ∧ single t = single l := by
  match l with
  | [x,y,z] => exact sort3 x y z
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem three_tables (h : Good S) :
    ∃ a b c, S = [a,b,c] ∧ a.length = 3 ∧ b.length = 3 ∧ c.length = 5 ∧
      (a ++ b ++ c).Perm people := by
  obtain ⟨len,perm⟩ := h
  match S with
  | [a,b,c] =>
    simp at len
    exact ⟨_,_,_,rfl,len.1,len.2.1,len.2.2,by simpa [List.append_assoc,people] using perm⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem arcs_three (a b c : List ℕ) :
    arcs 11 [a,b,c] = single a ||| single b ||| single c := by
  simp [single,arcs,marks,Nat.or_assoc]

theorem triangle_mem (ha : sorted a) (hn : a.Nodup) (hp : a ⊆ people) (hf : free (single a) first = true) :
    a ∈ triangles := by
  obtain ⟨x,y,z,rfl,hx,hy⟩ := ha
  simp at hn
  have he : x < y ∧ y < z := by omega
  exact List.mem_flatMap.mpr ⟨x,hp (by simp),List.mem_flatMap.mpr ⟨y,hp (by simp),
    List.mem_filterMap.mpr ⟨z,hp (by simp),by simp [he,hf]⟩⟩⟩

theorem free_parts (h : free (u ||| v ||| w) first = true) :
    free u first = true ∧ free v first = true ∧ free first w = true := by
  simp only [free,beq_iff_eq] at h ⊢
  have bit (i : ℕ) := congrArg (fun x : ℕ => x.testBit i) h
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.zero_testBit] at bit
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.zero_testBit] <;> specialize bit i <;> grind

theorem ordered_mem (ha : sorted a) (hb : sorted b) (hc : c.length = 5)
    (hp : (a++b++c).Perm people) (le : single a ≤ single b)
    (hf : free (single a ||| single b ||| single c) first = true) :
    single a ||| single b ||| single c ∈ candidates := by
  obtain ⟨fa,fb,fc⟩ := free_parts hf
  have e := rest_perm hp
  have nd := hp.nodup_iff.mpr (by unfold people; exact List.nodup_range)
  rw [List.nodup_append,List.nodup_append] at nd
  have ta := triangle_mem ha nd.1.1 (fun _ hx => hp.mem_iff.mp (by simp [hx])) fa
  have tb := triangle_mem hb nd.1.2.1 (fun _ hx => hp.mem_iff.mp (by simp [hx])) fb
  refine List.mem_flatMap.mpr ⟨a,ta,List.mem_flatMap.mpr ⟨b,tb,?_⟩⟩
  simp only [group,le,← e.length_eq,hc,and_self,↓reduceIte]
  refine List.mem_map.mpr ⟨single c,List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨?_,fc⟩),rfl⟩
  exact List.mem_map.mpr ⟨c,List.mem_permutations'.mpr e,rfl⟩

theorem mem_candidates (h : Good S) (hf : free (arcs 11 S) first = true) : arcs 11 S ∈ candidates := by
  obtain ⟨a,b,c,rfl,ha,hb,hc,hp⟩ := three_tables h
  obtain ⟨u,hu,pu,eu⟩ := ordered ha
  obtain ⟨v,hv,pv,ev⟩ := ordered hb
  rw [arcs_three,← eu,← ev] at hf ⊢
  have p := ((pu.append pv).append_right c).trans hp
  rcases Nat.le_total (single u) (single v) with le|le
  · exact ordered_mem hu hv hc p le hf
  rw [Nat.or_comm (single u)] at hf ⊢
  exact ordered_mem hv hu hc ((List.perm_append_comm.append_right c).trans p) le hf

end Ober.Eleven
