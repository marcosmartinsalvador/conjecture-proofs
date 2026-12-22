import conjectures.oberwolfach_many.Small

namespace Ober

/-- Little endian base 128. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, t => t%128 :: digits k (t/128)

def decode (a b c w t : ℕ) : Night :=
  [digits a t, digits b (t / 128^a), digits c (t / 128^(a+b)), digits w (t / 128^(a+b+c))]

theorem digits_length (k t : ℕ) : (digits k t).length = k := by
  induction k generalizing t <;> simp [digits, *]

theorem decoded {a b c w t : ℕ}
    (h : vertexBits (decode a b c w t) = full (a+b+c+w)) : Seating a b c w (decode a b c w t) :=
  valid_seats (by simp [decode,digits_length]) h

def certify (a b c w t u : ℕ) : Bool :=
  let n := a+b+c+w
  let m := (n-1)/2
  let S := decode a b c w t
  let T := decode a b c w u
  vertexBits S == full n &&
    if u == 0 then marks (color n m) S == demand n m
    else vertexBits T == full n && colors n m S T == demand n m

theorem certify_sound {a b c w t u : ℕ} (ha : 3 ≤ a)
    (h : certify a b c w t u = true) : OP a b c w := by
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
