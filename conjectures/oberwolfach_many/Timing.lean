import conjectures.oberwolfach_many.Records

namespace Ober

/-- An affine expression in the four loop counts. The last coordinate
is the constant coefficient. The argument of dot has last coordinate one. -/
structure Form where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

namespace Form

def get (q : Form) (i : ℕ) :=
  if i = 0 then q.a else if i = 1 then q.b else if i = 2 then q.c
  else if i = 3 then q.d else q.e

def zero : Form := ⟨0,0,0,0,0⟩
def const (k : ℕ) : Form := ⟨0,0,0,0,k⟩
def add (q v : Form) : Form := ⟨q.a+v.a,q.b+v.b,q.c+v.c,q.d+v.d,q.e+v.e⟩
def mul (q : Form) (k : ℕ) : Form := ⟨q.a*k,q.b*k,q.c*k,q.d*k,q.e*k⟩
def dot (q v : Form) := q.a*v.a + q.b*v.b + q.c*v.c + q.d*v.d + q.e*v.e

def unit (i : ℕ) : Form :=
  if i = 0 then ⟨1,0,0,0,0⟩ else if i = 1 then ⟨0,1,0,0,0⟩ else
  if i = 2 then ⟨0,0,1,0,0⟩ else if i = 3 then ⟨0,0,0,1,0⟩ else ⟨0,0,0,0,1⟩

@[simp] theorem dot_zero (v : Form) : zero.dot v = 0 := by simp [zero,dot]
theorem dot_const {v : Form} (h : v.e = 1) (k : ℕ) : (const k).dot v = k := by
  simp [const,dot,h]
theorem dot_add (q p v : Form) : (q.add p).dot v = q.dot v + p.dot v := by
  simp only [add,dot,Nat.add_mul]; omega
theorem dot_mul (q v : Form) (k : ℕ) : (q.mul k).dot v = q.dot v * k := by
  simp only [dot,mul,Nat.add_mul,Nat.mul_right_comm _ k]
theorem dot_unit (v : Form) (i : ℕ) : (unit i).dot v = v.get i := by
  unfold unit get
  split_ifs <;> simp [dot]

end Form

/-- Entries 0 to 3 name loop counts. Entry 4 denotes a mandatory step. -/
abbrev Clock := List ℕ
abbrev Port := ℕ × ℕ

namespace Clock

def tick (c : Clock) (s : ℕ) := c.getD s 4
def sum (c : Clock) : ℕ → Form
  | 0 => Form.zero
  | s+1 => (sum c s).add (Form.unit (tick c s))
def time (c : Clock) (v : Form) (s : ℕ) := (sum c s).dot v
def count (c : Clock) (v : Form) (s : ℕ) := v.get (tick c s)
def addr (c : Clock) (v : Form) (p : Port) := p.2+16*time c v p.1
def cut (s : ℕ) (up : Bool) := if up then s+1 else s

variable {c : Clock} {s n t m : ℕ} {v : Form} {A B : Arc → Prop}

theorem next (c : Clock) (v : Form) (s : ℕ) :
    time c v (s+1) = time c v s + count c v s := by
  simp only [time,sum,Form.dot_add,Form.dot_unit,count]

theorem mandatory (he : v.e = 1) (h : tick c s = 4) : count c v s = 1 := by
  simp [count,h,Form.get,he]

theorem locate (c : Clock) (v : Form) (s x : ℕ) (u : Bool) :
    addr c v (cut s u,x) = x+16*Shell.base u (time c v s) (count c v s) := by
  cases u <;> simp [addr,cut,Shell.base,next]

def Reports (c : Clock) (v : Form) (m : ℕ) (A : Arc → Prop) :=
  ∀ s i, i < 32 → m.testBit (32*s+i) = true →
    ∀ t, time c v s ≤ t → t < time c v s + count c v s → Found A t i

theorem Reports.mono (h : Reports c v m A) (sub : ∀ a, A a → B a) : Reports c v m B :=
  fun s i hi b t l u => (h s i hi b t l u).mono sub

theorem Reports.union (h : Reports c v m A) (k : Reports c v n B) :
    Reports c v (m ||| n) (fun a => A a ∨ B a) := by
  intro s i hi b
  rw [Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with b|b
  · exact h.mono (B:=fun a => A a ∨ B a) (fun _ => Or.inl) s i hi b
  exact k.mono (B:=fun a => A a ∨ B a) (fun _ => Or.inr) s i hi b

theorem Reports.shell (c : Clock) (v : Form) (s : ℕ) (p : Shell) :
    Reports c v (ticket s p.a ||| ticket s p.b)
      (p.layers (time c v s) (count c v s)) := by
  intro j i hi b t l u
  rw [Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with b|b
  · obtain ⟨rfl,h⟩ := ticket_read hi b
    exact (h t).mono (fun _ ha => ⟨t,l,u,.inl ha⟩)
  obtain ⟨rfl,h⟩ := ticket_read hi b
  exact (h t).mono (fun _ ha => ⟨t,l,u,.inr ha⟩)

theorem Reports.full (h : Reports c v (2^(32*n)-1) A) :
    Band A (time c v n) := by
  induction n with
  | zero => simp [Band,time,sum]
  | succ n ih =>
    intro t ht
    rw [next] at ht
    by_cases b : t < time c v n
    · refine ih ?_ _ b
      intro j i hi bit
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at bit
      apply h j i hi
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      omega
    apply block_of_flags
    intro i hi
    apply h n i hi _ t (by omega) ht
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega

end Clock
end Ober
