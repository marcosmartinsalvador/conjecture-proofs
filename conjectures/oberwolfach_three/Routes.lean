import conjectures.oberwolfach_three.EndCheck

namespace Ober

/-- Slot numbers 0,1 are in the first strip, 2,3 in the second.
The value at 4 records the number of permanent edges. -/
structure Counts where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

namespace Counts
def get (q : Counts) (i : ℕ) :=
  if i = 0 then q.a else if i = 1 then q.b else if i = 2 then q.c
  else if i = 3 then q.d else q.e

def add (q v : Counts) : Counts := ⟨q.a+v.a,q.b+v.b,q.c+v.c,q.d+v.d,q.e+v.e⟩
def dot (q v : Counts) := q.a*v.a + q.b*v.b + q.c*v.c + q.d*v.d + q.e*v.e

def single (i : ℕ) : Counts :=
  if i = 0 then ⟨1,0,0,0,0⟩ else if i = 1 then ⟨0,1,0,0,0⟩ else
  if i = 2 then ⟨0,0,1,0,0⟩ else if i = 3 then ⟨0,0,0,1,0⟩ else ⟨0,0,0,0,1⟩

theorem single_dot (q v : Counts) (i : ℕ) :
    ((single i).add q).dot v = v.get i + q.dot v := by
  unfold single get
  split_ifs <;> simp [add,dot,Nat.add_mul] <;> omega
end Counts

abbrev Ports := ℕ → Arc
abbrev Pieces := ℕ → Link

def Fits (f : ℕ → ℕ) (H : Ports) (v : Counts) (P : Pieces) :=
  v.e = 1 ∧ ∀ i < 4, (P i).src = f (H i).1 ∧ (P i).dst = f (H i).2 ∧ (P i).len = v.get i

/-- A step 8*y+i runs to y through slot i (in either direction),
or along an ordinary edge for i = 4. -/
def legal (H : Ports) (x y i : ℕ) :=
  if i < 4 then (H i == (x,y) || H i == (y,x)) else true

def segment (f : ℕ → ℕ) (H : Ports) (P : Pieces) (x y i : ℕ) :=
  if i < 4 then if H i == (x,y) then P i else (P i).rev
  else (⟨f x,f y,[]⟩ : Link)

variable {v : Counts} {P : Pieces} {H : Ports} {f : ℕ → ℕ} {x y i z k : ℕ}

theorem segment_ok (h : Fits f H v P) (hxy : legal H x y i = true) :
    let l := segment f H P x y i
    l.src = f x ∧ l.dst = f y ∧ l.len = v.get i ∧
    (i < 4 → ∀ e, e ∈ (P i).arcs → e ∈ l.arcs) ∧
    (4 ≤ i → (f x,f y) ∈ l.arcs ∧ (f y,f x) ∈ l.arcs) := by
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
    unfold Counts.get
    split_ifs <;> first | omega | exact h.1.symm

namespace Route

def valid (H : Ports) (z : ℕ) : ℕ → List ℕ → Bool
  | x, [] => x == z
  | x, k::ks => legal H x (k/8) (k%8) && valid H z (k/8) ks

def count : List ℕ → Counts
  | [] => ⟨0,0,0,0,0⟩
  | k::ks => (Counts.single (k%8)).add (count ks)

def trace (f : ℕ → ℕ) (H : Ports) (P : Pieces) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, k::ks => f x :: ((segment f H P x (k/8) (k%8)).mid ++ trace f H P (k/8) ks)

def hits (n x y : ℕ) :=
  if x < n ∧ y < n then 2^(n*x+y) ||| 2^(n*y+x) else 0

def mask (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, k::ks => (if k%8 < 4 then 0 else hits n x (k/8)) ||| mask n (k/8) ks

def seen : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, k::ks => 2^x ||| seen (k/8) ks

def uses (i : ℕ) (ks : List ℕ) := ks.any (fun k => k%8 == i)

variable {ks : List ℕ} {n a b : ℕ}

theorem trace_length (h : Fits f H v P) (ok : valid H z x ks = true) :
    (trace f H P x ks).length = (count ks).dot v := by
  induction ks generalizing x with
  | nil => simp [trace,count,Counts.dot]
  | cons k ks ih =>
    rw [valid,Bool.and_eq_true] at ok
    rw [trace,List.length_cons,List.length_append,ih ok.2,count,Counts.single_dot]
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
    (hi : i < 4) (huse : uses i ks = true) :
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
    (bit : (mask n x ks).testBit (n*a+b) = true) :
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
