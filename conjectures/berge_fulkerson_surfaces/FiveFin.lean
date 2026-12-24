import Mathlib

/-!
# The finite part of the cut lemma for two neighbouring 5-faces

`m0 .. m7` say which vertices of the patch lie in `X`, `h2 .. h7` where the third edges of `2 .. 7` lead,
`al` whether an edge outside the patch crosses.
-/

namespace BFS

/-- What is known about the part of `X` (for `val = true`) or of its complement (`val = false`) outside the
patch: it is empty, or at least four edges leave it, or three edges leave it and it is one vertex. -/
def side (val al m0 m1 m2 m3 m4 m5 m6 m7 h2 h3 h4 h5 h6 h7 : Bool) : Bool :=
  (!al && (h2 != val) && (h3 != val) && (h4 != val) && (h5 != val) && (h6 != val) && (h7 != val) &&
    ((m0 == val) || (m1 == val) || (m2 == val) || (m3 == val) || (m4 == val) || (m5 == val) || (m6 == val) ||
      (m7 == val))) ||
  Nat.ble 4 (al.toNat + (h2 == val).toNat + (h3 == val).toNat + (h4 == val).toNat + (h5 == val).toNat +
    (h6 == val).toNat + (h7 == val).toNat) ||
  (Nat.ble 3 (al.toNat + (h2 == val).toNat + (h3 == val).toNat + (h4 == val).toNat + (h5 == val).toNat +
    (h6 == val).toNat + (h7 == val).toNat) &&
    !((h2 == val) && (h3 == val)) && !((h3 == val) && (h4 == val)) && !((h2 == val) && (h4 == val)) &&
    !((h5 == val) && (h6 == val)) && !((h6 == val) && (h7 == val)) && !((h5 == val) && (h7 == val)) &&
    !((h4 == val) && (h5 == val)) && !((h2 == val) && (h7 == val)) && !((h4 == val) && (h7 == val)))

/-- The same when `3` and `6` are joined. -/
def side' (val al m0 m1 m2 m3 m4 m5 m6 m7 h2 h4 h5 h7 : Bool) : Bool :=
  side val al m0 m1 m2 m3 m4 m5 m6 m7 h2 (!val) h4 h5 (!val) h7

def inn (m0 m1 m2 m3 m4 m5 m6 m7 : Bool) : ℕ :=
  (m2 ^^ m3).toNat + (m5 ^^ m6).toNat + (m0 ^^ m1).toNat + (m1 ^^ m7).toNat + (m4 ^^ m0).toNat

theorem fin55 : ∀ m0 m1 m2 m3 m4 m5 m6 m7 : Bool, inn m0 m1 m2 m3 m4 m5 m6 m7 ≤ 1 →
    ∀ al h2 h3 h4 h5 h6 h7 : Bool, al.toNat + inn m0 m1 m2 m3 m4 m5 m6 m7 + (m2 ^^ h2).toNat + (m3 ^^ h3).toNat +
      (m4 ^^ h4).toNat + (m5 ^^ h5).toNat + (m6 ^^ h6).toNat + (m7 ^^ h7).toNat ≤ 1 →
      side true al m0 m1 m2 m3 m4 m5 m6 m7 h2 h3 h4 h5 h6 h7 = true →
      side false al m0 m1 m2 m3 m4 m5 m6 m7 h2 h3 h4 h5 h6 h7 = true → False := by
  decide +kernel

theorem fin55' : ∀ m0 m1 m2 m3 m4 m5 m6 m7 : Bool, inn m0 m1 m2 m3 m4 m5 m6 m7 ≤ 1 →
    ∀ al h2 h4 h5 h7 : Bool, al.toNat + inn m0 m1 m2 m3 m4 m5 m6 m7 + (m2 ^^ h2).toNat + (m3 ^^ m6).toNat +
      (m4 ^^ h4).toNat + (m5 ^^ h5).toNat + (m7 ^^ h7).toNat ≤ 1 →
      side' true al m0 m1 m2 m3 m4 m5 m6 m7 h2 h4 h5 h7 = true →
      side' false al m0 m1 m2 m3 m4 m5 m6 m7 h2 h4 h5 h7 = true → False := by
  decide +kernel

/-- How `side` is used. -/
theorem side_intro (val al m0 m1 m2 m3 m4 m5 m6 m7 h2 h3 h4 h5 h6 h7 : Bool)
    (H : (al = false ∧ h2 ≠ val ∧ h3 ≠ val ∧ h4 ≠ val ∧ h5 ≠ val ∧ h6 ≠ val ∧ h7 ≠ val ∧
        (m0 = val ∨ m1 = val ∨ m2 = val ∨ m3 = val ∨ m4 = val ∨ m5 = val ∨ m6 = val ∨ m7 = val)) ∨
      4 ≤ al.toNat + (h2 == val).toNat + (h3 == val).toNat + (h4 == val).toNat + (h5 == val).toNat +
        (h6 == val).toNat + (h7 == val).toNat ∨
      (3 ≤ al.toNat + (h2 == val).toNat + (h3 == val).toNat + (h4 == val).toNat + (h5 == val).toNat +
        (h6 == val).toNat + (h7 == val).toNat ∧
        ¬ (h2 = val ∧ h3 = val) ∧ ¬ (h3 = val ∧ h4 = val) ∧ ¬ (h2 = val ∧ h4 = val) ∧
        ¬ (h5 = val ∧ h6 = val) ∧ ¬ (h6 = val ∧ h7 = val) ∧ ¬ (h5 = val ∧ h7 = val) ∧
        ¬ (h4 = val ∧ h5 = val) ∧ ¬ (h2 = val ∧ h7 = val) ∧ ¬ (h4 = val ∧ h7 = val))) :
    side val al m0 m1 m2 m3 m4 m5 m6 m7 h2 h3 h4 h5 h6 h7 = true := by
  unfold side
  rw [Bool.or_eq_true, Bool.or_eq_true]
  rcases H with ⟨b0, b2, b3, b4, b5, b6, b7, b8⟩ | H | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  · left; left
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨b0, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, ?_⟩
    rcases b8 with h | h | h | h | h | h | h | h <;> simp [h]
  · left; right
    exact Nat.ble_eq.mpr H
  · right
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, Nat.ble_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨b0, not_and_or.mp b1⟩, not_and_or.mp b2⟩, not_and_or.mp b3⟩, not_and_or.mp b4⟩,
      not_and_or.mp b5⟩, not_and_or.mp b6⟩, not_and_or.mp b7⟩, not_and_or.mp b8⟩, not_and_or.mp b9⟩

end BFS
