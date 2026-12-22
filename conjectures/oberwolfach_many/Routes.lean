import conjectures.oberwolfach_many.EndCheck
import conjectures.oberwolfach_many.Caps

namespace Ober

/-- A slot records two exterior endpoints and the affine length
of the path which will connect them. -/
abbrev Ports := List (Arc × Form)
abbrev Pieces := ℕ → Link

def portAt (H : Ports) (i : ℕ) := (H.getD i ((0,0),Form.const 1)).1
def cost (H : Ports) (i : ℕ) :=
  if i < H.length then (H.getD i ((0,0),Form.const 1)).2 else Form.const 1

def Fits (f : ℕ → ℕ) (H : Ports) (v : Form) (P : Pieces) :=
  v.e = 1 ∧ ∀ i < H.length, (P i).src = f (portAt H i).1 ∧
    (P i).dst = f (portAt H i).2 ∧ (P i).len = (cost H i).dot v

/-- A step 8*y+i runs to y through slot i, in either direction.
Tags beyond the last slot denote ordinary edges. -/
def legal (H : Ports) (x y i : ℕ) :=
  if i < H.length then (portAt H i == (x,y) || portAt H i == (y,x)) else true

def segment (f : ℕ → ℕ) (H : Ports) (P : Pieces) (x y i : ℕ) :=
  if i < H.length then if portAt H i == (x,y) then P i else (P i).rev
  else (⟨f x,f y,[]⟩ : Link)

variable {v : Form} {P : Pieces} {H : Ports} {f : ℕ → ℕ} {x y i z k : ℕ}

theorem segment_ok (h : Fits f H v P) (hxy : legal H x y i = true) :
    let l := segment f H P x y i
    l.src = f x ∧ l.dst = f y ∧ l.len = (cost H i).dot v ∧
    (i < H.length → ∀ e, e ∈ (P i).arcs → e ∈ l.arcs) ∧
    (H.length ≤ i → (f x,f y) ∈ l.arcs ∧ (f y,f x) ∈ l.arcs) := by
  unfold segment
  dsimp only
  split
  · rename_i hi
    have hh := h.2 i hi
    simp only [legal,hi,↓reduceIte,Bool.or_eq_true,beq_iff_eq] at hxy
    split
    · rename_i he
      rw [beq_iff_eq.mp he] at hh
      exact ⟨hh.1,hh.2.1,hh.2.2,fun _ _ h => h,by omega⟩
    · rename_i he
      rw [hxy.resolve_left (by simpa using he)] at hh
      exact ⟨hh.2.1,hh.1,by rw [Link.len_rev,hh.2.2],
        fun _ _ h => (Link.rev_arcs _ _).mpr h,by omega⟩
  · refine ⟨rfl,rfl,?_,by omega,by simp [Link.arcs,path]⟩
    rename_i hi
    simp [cost,hi,Link.len,Form.dot_const h.1]

namespace Route

def valid (H : Ports) (z : ℕ) : ℕ → List ℕ → Bool
  | x, [] => x == z
  | x, k::ks => legal H x (k/8) (k%8) && valid H z (k/8) ks

def count (H : Ports) : List ℕ → Form
  | [] => ⟨0,0,0,0,0⟩
  | k::ks => (cost H (k%8)).add (count H ks)

def trace (f : ℕ → ℕ) (H : Ports) (P : Pieces) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, k::ks => f x :: ((segment f H P x (k/8) (k%8)).mid ++ trace f H P (k/8) ks)

def hits (n x y : ℕ) :=
  if x < n ∧ y < n then 2^(n*x+y) ||| 2^(n*y+x) else 0

def mask (H : Ports) (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, k::ks => (if k%8 < H.length then 0 else hits n x (k/8)) ||| mask H n (k/8) ks

def seen : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, k::ks => 2^x ||| seen (k/8) ks

def uses (i : ℕ) (ks : List ℕ) := ks.any (fun k => k%8 == i)

variable {ks : List ℕ} {n a b : ℕ}

theorem trace_length (h : Fits f H v P) (ok : valid H z x ks = true) :
    (trace f H P x ks).length = (count H ks).dot v := by
  induction ks generalizing x with
  | nil => simp [trace,count,Form.dot]
  | cons k ks ih =>
    rw [valid,Bool.and_eq_true] at ok
    rw [trace,List.length_cons,List.length_append,ih ok.2,count,Form.dot_add]
    have eq := (segment_ok h ok.1).2.2.1
    unfold Link.len at eq
    omega

theorem seen_mem (h : (seen x ks).testBit a = true) :
    f a ∈ trace f H P x ks := by
  induction ks generalizing x with
  | nil => simp [seen] at h
  | cons k ks ih =>
    simp only [seen,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

theorem trace_step (h : Fits f H v P) (ok : valid H z x (k::ks) = true) :
    ∃ ys, trace f H P x (k::ks) = f x :: ys ∧
      (segment f H P x (k/8) (k%8)).arcs ⊆ path (f x) (f z) ys ∧
      (∀ zs, trace f H P (k/8) ks = f (k/8) :: zs →
        path (f (k/8)) (f z) zs ⊆ path (f x) (f z) ys) := by
  rw [valid,Bool.and_eq_true] at ok
  have hh := segment_ok h ok.1
  refine ⟨_,rfl,?_,?_⟩
  · rw [Link.arcs,hh.1,hh.2.1]
    cases ks with
    | nil =>
      simp only [valid,beq_iff_eq] at ok
      rw [trace,List.append_nil,ok.2]
    | cons l ls =>
      rw [trace,Link.path_split]
      exact fun _ e => List.mem_append_left _ e
  · intro zs hz
    rw [hz,Link.path_split]
    exact fun _ e => List.mem_append_right _ e

theorem use_arc (h : Fits f H v P) (ok : valid H z x ks = true)
    (hi : i < H.length) (huse : uses i ks = true) :
    ∃ ys, trace f H P x ks = f x :: ys ∧ (P i).arcs ⊆ path (f x) (f z) ys := by
  induction ks generalizing x with
  | nil => simp [uses] at huse
  | cons k ks ih =>
    obtain ⟨ys,hy,sub,tail⟩ := trace_step h ok
    refine ⟨ys,hy,?_⟩
    rw [valid,Bool.and_eq_true] at ok
    simp only [uses,List.any_cons,Bool.or_eq_true,beq_iff_eq] at huse
    rcases huse with rfl|hu
    · exact fun e he => sub ((segment_ok h ok.1).2.2.2.1 hi e he)
    · obtain ⟨zs,hz,s⟩ := ih ok.2 hu
      exact s.trans (tail zs hz)

theorem real_arc (h : Fits f H v P) (ok : valid H z x ks = true) (hb : b < n)
    (bit : (mask H n x ks).testBit (n*a+b) = true) :
    ∃ ys, trace f H P x ks = f x :: ys ∧ (f a,f b) ∈ path (f x) (f z) ys := by
  induction ks generalizing x with
  | nil => simp [mask] at bit
  | cons k ks ih =>
    obtain ⟨ys,hy,sub,tail⟩ := trace_step h ok
    refine ⟨ys,hy,?_⟩
    rw [valid,Bool.and_eq_true] at ok
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with bit|bit
    · split at bit
      · simp at bit
      rename_i hi
      have hh := (segment_ok h ok.1).2.2.2.2 (by omega)
      unfold hits at bit
      split at bit
      · rename_i hxy
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at bit
        rcases bit with eq|eq
        · obtain ⟨rfl,rfl⟩ := index_inj hb hxy.2 eq.symm
          exact sub hh.1
        · obtain ⟨rfl,rfl⟩ := index_inj hb hxy.1 eq.symm
          exact sub hh.2
      · simp at bit
    · obtain ⟨zs,hz,s⟩ := ih ok.2 bit
      exact tail zs hz s

end Route
end Ober
