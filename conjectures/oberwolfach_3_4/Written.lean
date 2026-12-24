import conjectures.oberwolfach_3_4.WheelSound

/-! A check for plans with every night written out. A diner takes eight bits,
the tables of three come first, and everything is one number. Only operations
on numbers are used, because the kernel does those quickly. -/

namespace Ober

/-- Bitwise or of `f 0, ..., f (k-1)`. -/
noncomputable def gather (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun j r => Nat.lor r (f j)) k

noncomputable def every (f : ℕ → Bool) (k : ℕ) : Bool := Nat.rec true (fun j r => and (f j) r) k

/-- The diner who is stored `s` bits from the end. -/
def seat (v s : ℕ) : ℕ := Nat.mod (Nat.shiftRight v s) 256

def trio (v : ℕ) : List ℕ := [seat v 0, seat v 8, seat v 16]
def quartet (v : ℕ) : List ℕ := [seat v 0, seat v 8, seat v 16, seat v 24]

def night (a b w : ℕ) : Night :=
  (List.range a).map (fun j => trio (Nat.shiftRight w (Nat.mul 24 j))) ++
    (List.range b).map (fun j => quartet (Nat.shiftRight w (Nat.add (Nat.mul 24 a) (Nat.mul 32 j))))

noncomputable def whole (g₃ g₄ : ℕ → ℕ) (a b w : ℕ) : ℕ :=
  Nat.lor (gather (fun j => g₃ (Nat.shiftRight w (Nat.mul 24 j))) a)
    (gather (fun j => g₄ (Nat.shiftRight w (Nat.add (Nat.mul 24 a) (Nat.mul 32 j)))) b)

def bit (x : ℕ) : ℕ := Nat.pow 2 x

def here₃ (v : ℕ) : ℕ := Nat.lor (bit (seat v 0)) (Nat.lor (bit (seat v 8)) (bit (seat v 16)))
def here₄ (v : ℕ) : ℕ := Nat.lor (bit (seat v 24)) (here₃ v)

def both (n x y : ℕ) : ℕ := Nat.lor (bit (Nat.add (Nat.mul n x) y)) (bit (Nat.add (Nat.mul n y) x))

def pairs₃ (n v : ℕ) : ℕ := Nat.lor (both n (seat v 0) (seat v 8))
  (Nat.lor (both n (seat v 8) (seat v 16)) (both n (seat v 16) (seat v 0)))
def pairs₄ (n v : ℕ) : ℕ := Nat.lor (Nat.lor (both n (seat v 0) (seat v 8)) (both n (seat v 8) (seat v 16)))
  (Nat.lor (both n (seat v 16) (seat v 24)) (both n (seat v 24) (seat v 0)))

/-- The part of the number that belongs to night `i`. -/
def word (n w i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight w (Nat.mul (Nat.mul 8 n) i)) (Nat.pow 2 (Nat.mul 8 n))

noncomputable def writtenOK (n a b w : ℕ) : Bool :=
  and (Nat.beq n (3*a+4*b))
    (and (every (fun i => Nat.beq (whole here₃ here₄ a b (word n w i)) (full n)) ((n-1)/2))
      (Nat.beq (Nat.lor (gather (fun i => whole (pairs₃ n) (pairs₄ n) a b (word n w i)) ((n-1)/2))
        (omissions n n)) (full (n*n))))

variable {n a b w v x y k i : ℕ}

theorem gather_sound {f : ℕ → ℕ} (h : (gather f k).testBit i = true) :
    ∃ j < k, (f j).testBit i = true := by
  induction k with
  | zero => simp [gather] at h
  | succ k ih =>
    change (gather f k ||| f k).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,hj,e⟩ := ih h; exact ⟨j,by omega,e⟩
    · exact ⟨k,by omega,h⟩

theorem every_sound {f : ℕ → Bool} (h : every f k = true) : ∀ j < k, f j = true := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    change (f k && every f k) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · exact ih h.2 j hj
    · exact h.1

theorem or_bit {x y : ℕ} : (Nat.lor x y).testBit i = true ↔ x.testBit i = true ∨ y.testBit i = true := by
  change (x ||| y).testBit i = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem bit_bit : (bit x).testBit i = true ↔ x = i := by
  change (2^x).testBit i = true ↔ _
  rw [Nat.testBit_two_pow, decide_eq_true_eq]

/-- A bit found in the whole night comes from one of its tables. -/
theorem whole_sound {g₃ g₄ : ℕ → ℕ} (h : (whole g₃ g₄ a b w).testBit i = true) :
    (∃ v, trio v ∈ night a b w ∧ (g₃ v).testBit i = true) ∨
      ∃ v, quartet v ∈ night a b w ∧ (g₄ v).testBit i = true := by
  rcases or_bit.mp h with h|h
  · obtain ⟨j,hj,e⟩ := gather_sound h
    exact .inl ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩),e⟩
  · obtain ⟨j,hj,e⟩ := gather_sound h
    exact .inr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩),e⟩

theorem night_size {T : List ℕ} (h : T ∈ night a b w) : T.length = 3 ∨ T.length = 4 := by
  rcases List.mem_append.mp h with h|h <;> obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  · exact .inl rfl
  · exact .inr rfl

theorem night_lengths : (night a b w).map List.length = tables a b := by
  simp only [night, tables, List.map_append, List.map_map]
  congr 1 <;> rw [List.eq_replicate_iff] <;> refine ⟨by simp,?_⟩ <;> intro x hx <;>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx <;> rfl

theorem written_day (hn : n = 3*a+4*b) (h : whole here₃ here₄ a b w = full n) :
    Day (List.range n) b (night a b w) := by
  refine ⟨fun T hT => night_size hT,?_,?_⟩
  · have : (night a b w).countP (·.length == 4) = ((night a b w).map List.length).countP (· == 4) := by
      rw [List.countP_map]; rfl
    rw [this, night_lengths, tables, List.countP_append, List.countP_replicate, List.countP_replicate]
    simp
  · symm
    refine (List.nodup_range.subperm ?_).perm_of_length_le ?_
    · intro x hx
      have e := congrArg (fun z : ℕ => z.testBit x) h
      simp only [bit_full, List.mem_range.mp hx, decide_true] at e
      rcases whole_sound e with ⟨v,hv,e⟩|⟨v,hv,e⟩
      · refine List.mem_flatten.mpr ⟨_,hv,?_⟩
        simp only [here₃, or_bit, bit_bit] at e
        simp only [trio, List.mem_cons, List.not_mem_nil, or_false]
        grind
      · refine List.mem_flatten.mpr ⟨_,hv,?_⟩
        simp only [here₄, here₃, or_bit, bit_bit] at e
        simp only [quartet, List.mem_cons, List.not_mem_nil, or_false]
        grind
    · rw [List.length_flatten, night_lengths, List.length_range]
      simp [tables, hn, Nat.mul_comm]

theorem both_sound {F : Night} {u v : ℕ} (hF : ∀ x ∈ F.flatten, x < n) (hy : y < n)
    (h : (both n u v).testBit (n*x+y) = true) (e : (u,v) ∈ sides F) : (x,y) ∈ sides F := by
  have ⟨mu,mv⟩ := side_mem e
  have mu := hF u mu
  have mv := hF v mv
  rcases or_bit.mp h with h|h
  · obtain ⟨rfl,rfl⟩ := index_inj mv hy (bit_bit.mp h)
    exact e
  · obtain ⟨rfl,rfl⟩ := index_inj mu hy (bit_bit.mp h)
    exact side_flip e

theorem written_sides (day : Day (List.range n) b (night a b w)) (hy : y < n)
    (h : (whole (pairs₃ n) (pairs₄ n) a b w).testBit (n*x+y) = true) :
    (x,y) ∈ sides (night a b w) := by
  have small : ∀ x ∈ (night a b w).flatten, x < n :=
    fun x hx => List.mem_range.mp (day.all.mem_iff.mp hx)
  rcases whole_sound h with ⟨v,hv,e⟩|⟨v,hv,e⟩
  · have on {p q : ℕ} (h : (p,q) ∈ circle (trio v)) : (p,q) ∈ sides (night a b w) :=
      List.mem_flatMap.mpr ⟨_,hv,h⟩
    simp only [pairs₃, or_bit] at e
    rcases e with e|e|e <;> refine both_sound small hy e (on ?_) <;> simp [trio, circle, path]
  · have on {p q : ℕ} (h : (p,q) ∈ circle (quartet v)) : (p,q) ∈ sides (night a b w) :=
      List.mem_flatMap.mpr ⟨_,hv,h⟩
    simp only [pairs₄, or_bit] at e
    rcases e with (e|e)|e|e <;> refine both_sound small hy e (on ?_) <;> simp [quartet, circle, path]

theorem written_sound (h : writtenOK n a b w = true) : OP (tables a b) := by
  simp only [writtenOK, Bool.and_eq_true, beq_iff] at h
  obtain ⟨hn,h₁,h₂⟩ := h
  have day (i : ℕ) (hi : i < (n-1)/2) : Day (List.range n) b (night a b (word n w i)) :=
    written_day hn (beq_iff.mp (every_sound h₁ i hi))
  refine op_of (List.range n) List.nodup_range (by simp [hn])
    ((List.range ((n-1)/2)).map fun i => night a b (word n w i)) (by simp) ?_ (mate n) ?_ ?_
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact day i (List.mem_range.mp hi)
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := mate_ok n x (List.mem_range.mp hx)
    exact ⟨List.mem_range.mpr h₁,h₂,by rw [List.length_range]; exact h₃⟩
  · intro x hx y hy ne nm
    have hx := List.mem_range.mp hx
    have hy := List.mem_range.mp hy
    have top : n*x+y < n*n := by
      have := Nat.mul_le_mul_left n (show x+1 ≤ n from hx)
      rw [Nat.mul_succ] at this
      omega
    have e := congrArg (fun z : ℕ => z.testBit (n*x+y)) h₂
    simp only [bit_full, top, decide_true, or_bit] at e
    rcases e with e|e
    · obtain ⟨i,hi,e⟩ := gather_sound e
      exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,
        next_sides.mpr (written_sides (day i hi) hy e)⟩
    · rcases omitted (Nat.le_refl n) hy e with e|e
      · exact (ne e.symm).elim
      · exact (nm e.symm).elim

end Ober
