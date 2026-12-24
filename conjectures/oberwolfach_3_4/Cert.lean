import conjectures.oberwolfach_3_4.Masks

namespace Ober

def tables (a b : ℕ) := List.replicate a 3 ++ List.replicate b 4

def mate (n x : ℕ) : ℕ :=
  if n%2=1 then x else if x%2=0 then x+1 else x-1

theorem mate_ok (n : ℕ) : Matching n (mate n) := by
  intro x hx
  unfold mate
  split_ifs <;> omega

def omissions (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2^(n*i+i) ||| 2^(n*i+mate n i) ||| omissions n i

theorem omitted {n i x y : ℕ} (hi : i ≤ n) (hy : y < n)
    (h : (omissions n i).testBit (n*x+y) = true) : x=y ∨ mate n x=y := by
  induction i with
  | zero => simp [omissions] at h
  | succ i ih =>
    simp only [omissions, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · obtain ⟨rfl,rfl⟩ := index_inj hy (show i<n by omega) h.symm
      exact .inl rfl
    · obtain ⟨rfl,rfl⟩ := index_inj hy (mate_ok n i hi).1 h.symm
      exact .inr rfl
    · exact ih (by omega) h

def used (n : ℕ) : List Night → ℕ
  | [] => omissions n n
  | d :: days => arcs n d ||| used n days

theorem from_used {n x y : ℕ} {days : List Night}
    (hy : y<n) (ne : y≠x) (nm : y≠mate n x)
    (h : (used n days).testBit (n*x+y) = true) : (x,y) ∈ days.flatMap sides := by
  induction days with
  | nil =>
    rcases omitted (Nat.le_refl n) hy h with e|e
    · exact (ne e.symm).elim
    · exact (nm e.symm).elim
  | cons d days ih =>
    rw [used, Nat.testBit_or, Bool.or_eq_true] at h
    rw [List.flatMap_cons, List.mem_append]
    exact h.imp (in_arcs hy) ih

def scheduleOK (n : ℕ) (sizes : List ℕ) (days : List Night) : Bool :=
  n == sizes.sum && days.length == (n-1)/2 &&
  days.all (fun d => d.map List.length == sizes && vertexBits d == full n) &&
  used n days == full (n*n)

theorem schedule_sound {n : ℕ} {sizes : List ℕ} {days : List Night}
    (h : scheduleOK n sizes days = true) : OP sizes := by
  simp only [scheduleOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨rfl, len⟩, seats⟩, seen⟩ := h
  apply of_cover days len (fun d hd => valid_seats (seats d hd).1 (seats d hd).2)
    (mate_ok _)
  intro x hx y hy ne nm
  apply from_used hy ne nm
  rw [seen, full, Nat.testBit_two_pow_sub_one]
  apply decide_eq_true
  have t := Nat.mul_le_mul_left sizes.sum (show x+1 ≤ sizes.sum by omega)
  rw [Nat.mul_succ] at t
  omega

def unpack : List ℕ → ℕ → Night
  | [], _ => []
  | k :: ks, w =>
    ((List.range k).map fun i => (w >>> (7*i)) % 128) :: unpack ks (w >>> (7*k))

def verify (n a b : ℕ) (data : List ℕ) :=
  scheduleOK n (tables a b) (data.map (unpack (tables a b)))

theorem certified (n a b : ℕ) (data : List ℕ) (ok : verify n a b data = true) :
    OP (tables a b) := schedule_sound ok

end Ober
