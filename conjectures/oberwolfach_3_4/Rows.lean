import conjectures.oberwolfach_3_4.Written

/-! Compact certificates: eight bits for each diner, and two bits that say
which rotation is meant. -/

namespace Ober

def unpack8 : List ℕ → ℕ → Night
  | [], _ => []
  | k :: ks, w =>
    ((List.range k).map fun i => (w >>> (8*i)) % 256) :: unpack8 ks (w >>> (8*k))

/-- 0: two rows, 1: one row, 2: four rows and two nights, 3: every night given. -/
noncomputable def entryOK (n b e : ℕ) : Bool :=
  let T := tables ((n-4*b)/3) b
  let m := (n-1)/2
  let w := e/4
  match e%4 with
  | 0 => wheelOK n b 2 m m (bif Nat.beq (n%2) 1 then 0 else bif Nat.beq (m%2) 1 then 1 else 2)
      [unpack8 T w]
  | 1 => wheelOK n b 1 (2*m) m (bif Nat.beq (n%2) 1 then 0 else 2) [unpack8 T w]
  | 2 => wheelOK n b 4 (m/2) (m/2) 0 [unpack8 T w, unpack8 T (w >>> (8*n))]
  | _ => writtenOK n ((n-4*b)/3) b w

theorem entry_sound {n a b e : ℕ} (hn : n = 3*a+4*b) (h : entryOK n b e = true) :
    OP (tables a b) := by
  unfold entryOK at h
  simp only at h
  split at h
  · exact wheel_sound hn h
  · exact wheel_sound hn h
  · exact wheel_sound hn h
  · have := written_sound h
    rwa [show (n-4*b)/3 = a by omega] at this

/-- Certificates for the numbers `b, b+3, b+6, ...` of tables of four. -/
noncomputable def rowsOK (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, e::es => entryOK n b e && rowsOK n (b+3) es

theorem rows_sound {n b : ℕ} {es : List ℕ} (h : rowsOK n b es = true) :
    ∀ i < es.length, ∀ a, n = 3*a+4*(b+3*i) → OP (tables a (b+3*i)) := by
  induction es generalizing b with
  | nil => intro i hi; simp at hi
  | cons e es ih =>
    rw [rowsOK, Bool.and_eq_true] at h
    intro i hi a hn
    cases i with
    | zero => exact entry_sound hn h.1
    | succ i =>
      have := ih h.2 i (by simpa using hi) a (by omega)
      rwa [show b+3*(i+1) = b+3+3*i by omega]

/-- All mixes for `n` diners. -/
def Solved (n : ℕ) : Prop := ∀ a b, n = 3*a+4*b → OP (tables a b)

theorem solved_of {n : ℕ} (es : List ℕ)
    (h : (rowsOK n (n%3) es && Nat.blt (n-4*(n%3)) (12*es.length)) = true) : Solved n := by
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  intro a b hn
  have e : b = n%3+3*(b/3) := by omega
  have := rows_sound h.1 (b/3) (by omega) a (by omega)
  rwa [← e] at this

/-- The same, one certificate at a time (for the long ones). -/
theorem rows_cons {n b e : ℕ} {es : List ℕ} (h : entryOK n b e = true)
    (t : rowsOK n (b+3) es = true) : rowsOK n b (e::es) = true := by
  rw [rowsOK, h, t]; rfl

theorem solved_rows {n : ℕ} {es : List ℕ} (h : rowsOK n (n%3) es = true)
    (len : Nat.blt (n-4*(n%3)) (12*es.length) = true) : Solved n :=
  solved_of es (by rw [h, len]; rfl)

end Ober
