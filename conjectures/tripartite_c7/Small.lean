import conjectures.tripartite_c7.Arithmetic

/-! Reduction to the finite scan in §5. The same test as in the
recount uses only natural-number inequalities in the kernel. -/

namespace TripartiteC7

def cond7N (r s t : ℕ) : Bool :=
  let n := (r*s + r*t + s*t) / 7
  let y := (r*t - n)/16
  let z := (r*s - n)/16
  let cost := 5 + 6*(mN r + mN s) + 4*lN s t
  let offset := 2 + 4*lN s t
  Nat.ble offset y && Nat.ble (y + z + 4*cost) (4*(n/16) + offset)

theorem cond7_of_cond7N {r s t : ℕ} (hst : s ≤ t) (h1 : r % 2 = s % 2)
    (h2 : s % 2 = t % 2) (h7 : 7 ∣ r * s + r * t + s * t)
    (hb : t * (r + s) ≤ 6 * r * s) (h : cond7N r s t = true) : Cond7 r s t := by
  obtain ⟨he, _, hy, hz, _⟩ := xyz h1 h2 h7
  obtain ⟨hx', hy', _⟩ := leftover hst h1 h2 h7
  have hn : cycles r s t = (((r*s+r*t+s*t)/7 : ℕ) : ℤ) := by
    unfold cycles; push_cast; rfl
  have ht : (r : ℤ) * s ≤ (r : ℤ) * t := by exact_mod_cast Nat.mul_le_mul_left r hst
  have hD : (t : ℤ) * (r + (s : ℤ)) ≤ 6 * (r : ℤ) * s := by exact_mod_cast hb
  have hlow : cycles r s t ≤ (r : ℤ) * s := by nlinarith
  have hy0 : (r : ℤ) * t = ((r*t : ℕ) : ℤ) := by simp
  have hz0 : (r : ℤ) * s = ((r*s : ℕ) : ℤ) := by simp
  rw [hy0] at hy ht
  rw [hz0] at hz ht hlow
  simp only [cond7N, Bool.and_eq_true, Nat.ble_eq] at h
  unfold Cond7
  rw [hx', hy']
  unfold packets blue green
  omega

/-- Only triples of the correct parity are visited. The lower bound on
the order excludes (1,1,3), which is already in the second formula test. -/
def rowB (hd : ℕ → ℕ → ℕ → Bool) (r : ℕ) : Bool :=
  (List.range (2*r)).all fun a =>
    let s := r + 2*a
    (List.range ((6*r*s/(r+s) - s)/2 + 1)).all fun b =>
      let t := s + 2*b
      !((r*s + r*t + s*t) % 7 == 0) || (a == 0 && b == r) ||
        cond7N r s t || hd r s t

theorem small_direct_of (hd : ℕ → ℕ → ℕ → Bool) (hscan : ∀ r, r < 100 → rowB hd r = true)
    {r s t : ℕ} (hr0 : 0 < r) (hr : r < 100) (hrs : r ≤ s) (hst : s ≤ t)
    (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2) (h7 : 7 ∣ r * s + r * t + s * t)
    (hz : t * (r + s) ≤ 6 * r * s) (h3 : s ≠ 5 * r) (h2 : ¬(r = s ∧ t = 3 * r))
    (hc : ¬Cond7 r s t) : hd r s t = true := by
  have hs3 : s < 5 * r := by
    have h1 : s * (r + s) ≤ t * (r + s) := Nat.mul_le_mul_right _ hst
    have : s ≤ 5 * r := by nlinarith
    omega
  have hrow := hscan r hr
  unfold rowB at hrow
  rw [List.all_eq_true] at hrow
  have ha := hrow ((s - r) / 2) (List.mem_range.2 (by omega))
  have hsr : r + 2 * ((s - r) / 2) = s := by omega
  rw [hsr, List.all_eq_true] at ha
  have hM : t ≤ 6 * r * s / (r + s) := (Nat.le_div_iff_mul_le (by omega)).2 hz
  have hh := ha ((t - s) / 2) (List.mem_range.2 (by omega))
  have hts : s + 2 * ((t - s) / 2) = t := by omega
  rw [hts] at hh
  have h7' : (r * s + r * t + s * t) % 7 = 0 := Nat.mod_eq_zero_of_dvd h7
  simp only [h7', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
  rcases hh with ((hh | hh) | hh) | hh
  · simp at hh
  · omega
  · exact absurd (cond7_of_cond7N hst hp1 hp2 h7 hz hh) hc
  · exact hh

end TripartiteC7
