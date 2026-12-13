import conjectures.oberwolfach_three.Small

namespace Ober

/-- Little endian base 128. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, t => t%128 :: digits k (t/128)

def decode (a b c t : ℕ) : Night :=
  [digits a t, digits b (t / 128^a), digits c (t / 128^(a+b))]

theorem digits_length (k t : ℕ) : (digits k t).length = k := by
  induction k generalizing t <;> simp [digits, *]

theorem decoded {a b c t : ℕ}
    (h : vertexBits (decode a b c t) = full (a+b+c)) : Seating a b c (decode a b c t) :=
  valid_seats (by simp [decode,digits_length]) h

def certify (a b c t u : ℕ) : Bool :=
  let n := a+b+c
  let m := (n-1)/2
  let S := decode a b c t
  let T := decode a b c u
  vertexBits S == full n &&
    if u == 0 then marks (color n m) S == demand n m
    else vertexBits T == full n && colors n m S T == demand n m

theorem certify_sound {a b c t u : ℕ} (ha : 3 ≤ a)
    (h : certify a b c t u = true) : OP a b c := by
  unfold certify at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hs,h⟩ := h
  split at h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
  · apply develop rfl ha (decoded hs) (decoded hs)
    apply (one_sound rfl).complete (by omega) rfl
    rw [h, Nat.and_self]
  · apply develop rfl ha (decoded hs) (decoded h.1)
    apply (two_sound rfl).complete (by omega) rfl
    rw [h.2, Nat.and_self]

end Ober
