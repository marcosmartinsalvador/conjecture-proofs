import conjectures.heffter_arrays.Account
import conjectures.heffter_arrays.PatData
import conjectures.heffter_arrays.Base35
import conjectures.heffter_arrays.Base3
import conjectures.heffter_arrays.Base5

/-!
# The case analysis: which base, and how long the lines are

For `m = h + 4p` with `h ∈ {7, 9}` we need `c` blocks of height `h` and `p c` blocks of
height four on the labels `1, …, m k c`. Put `b = ((c - 1) mod 4) + 1` and `c = b + 4q`,
`e = p c mod 2` and `p c = e + 2 f2`. The base with `b` tall blocks and `e` blocks of height
four, and two lines of `2 f2 + h q` steps, do it. For `m = 5` (`k = 3`) put
`b = ((c - 1) mod 8) + 1`, `c = b + 8q`; the base with `b` blocks and two lines of `10 q`
steps do it.
-/

namespace Heffter

private lemma hc_conv {k h a b a' b' N N' : ℕ} (H : Pieces k h a b (iv 1 N))
    (h1 : a = a') (h2 : b = b') (h3 : N = N') : Pieces k h a' b' (iv 1 N') := by
  subst h1 h2 h3; exact H

private lemma hc_even (p c : ℕ) (h : c % 4 = 0) : (p * c) % 2 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [show p * (4 * r) = 2 * (2 * p * r) by ring]
  exact Nat.mul_mod_right 2 _

private lemma hc_four3 (h : ℕ) : ∀ x y v z, Pieces 3 h 0 1 (RegionM 3 2 x y v z) :=
  fun x y v z => pat_3_4_cert.pieces_four h x y v z

private lemma hc_four5 (h : ℕ) : ∀ x y v z, Pieces 5 h 0 1 (RegionM 5 2 x y v z) :=
  fun x y v z => pat_5_4_cert.pieces_four h x y v z

private lemma hc_tall37 : ∀ x y v z, Pieces 3 7 2 0 (RegionM 3 7 x y v z) :=
  fun x y v z => pat_3_7_cert.pieces x y v z

private lemma hc_tall39 : ∀ x y v z, Pieces 3 9 2 0 (RegionM 3 9 x y v z) :=
  fun x y v z => pat_3_9_cert.pieces x y v z

private lemma hc_tall57 : ∀ x y v z, Pieces 5 7 2 0 (RegionM 5 7 x y v z) :=
  fun x y v z => pat_5_7_cert.pieces x y v z

private lemma hc_tall59 : ∀ x y v z, Pieces 5 9 2 0 (RegionM 5 9 x y v z) :=
  fun x y v z => pat_5_9_cert.pieces x y v z

private lemma hc_a37 (f2 q : ℕ) :
    Pieces 3 7 (3 + 4 * q) (0 + 2 * f2) (iv 1 (63 + 12 * (2 * f2 + 7 * q))) := by
  have H := assemble 3 7 (Or.inl rfl) (hc_four3 7) hc_tall37 0 3 26 0 3 17 0 3 10 rfl rfl 3 0
    (fun T => base_3_7_7_7_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_b37 (f2 q : ℕ) :
    Pieces 3 7 (3 + 4 * q) (1 + 2 * f2) (iv 1 (75 + 12 * (2 * f2 + 7 * q))) := by
  have H := assemble 3 7 (Or.inl rfl) (hc_four3 7) hc_tall37 0 4 31 2 2 20 2 2 11 rfl rfl 3 1
    (fun T => base_3_7_7_7_4_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_c37 (f2 q : ℕ) :
    Pieces 3 7 (4 + 4 * q) (0 + 2 * f2) (iv 1 (84 + 12 * (2 * f2 + 7 * q))) := by
  have H := assemble 3 7 (Or.inl rfl) (hc_four3 7) hc_tall37 0 4 35 3 1 22 3 1 14 rfl rfl 4 0
    (fun T => base_3_7_7_7_7_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_a39 (f2 q : ℕ) :
    Pieces 3 9 (1 + 4 * q) (0 + 2 * f2) (iv 1 (27 + 12 * (2 * f2 + 9 * q))) := by
  have H := assemble 3 9 (Or.inl rfl) (hc_four3 9) hc_tall39 0 3 8 3 0 4 3 0 5 rfl rfl 1 0
    (fun T => base_3_9_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_b39 (f2 q : ℕ) :
    Pieces 3 9 (1 + 4 * q) (1 + 2 * f2) (iv 1 (39 + 12 * (2 * f2 + 9 * q))) := by
  have H := assemble 3 9 (Or.inl rfl) (hc_four3 9) hc_tall39 0 3 14 3 0 8 3 0 7 rfl rfl 1 1
    (fun T => base_3_9_4_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_c39 (f2 q : ℕ) :
    Pieces 3 9 (4 + 4 * q) (0 + 2 * f2) (iv 1 (108 + 12 * (2 * f2 + 9 * q))) := by
  have H := assemble 3 9 (Or.inl rfl) (hc_four3 9) hc_tall39 0 5 49 2 3 30 2 3 13 rfl rfl 4 0
    (fun T => base_3_9_9_9_9_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_a57 (f2 q : ℕ) :
    Pieces 5 7 (1 + 4 * q) (0 + 2 * f2) (iv 1 (35 + 20 * (2 * f2 + 7 * q))) := by
  have H := assemble 5 7 (Or.inr rfl) (hc_four5 7) hc_tall57 0 3 11 3 0 6 2 1 8 rfl rfl 1 0
    (fun T => base_5_7_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_b57 (f2 q : ℕ) :
    Pieces 5 7 (1 + 4 * q) (1 + 2 * f2) (iv 1 (55 + 20 * (2 * f2 + 7 * q))) := by
  have H := assemble 5 7 (Or.inr rfl) (hc_four5 7) hc_tall57 0 3 16 1 2 10 1 2 19 rfl rfl 1 1
    (fun T => base_5_7_4_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_c57 (f2 q : ℕ) :
    Pieces 5 7 (4 + 4 * q) (0 + 2 * f2) (iv 1 (140 + 20 * (2 * f2 + 7 * q))) := by
  have H := assemble 5 7 (Or.inr rfl) (hc_four5 7) hc_tall57 0 4 58 2 2 28 1 3 41 rfl rfl 4 0
    (fun T => base_5_7_7_7_7_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_a59 (f2 q : ℕ) :
    Pieces 5 9 (3 + 4 * q) (0 + 2 * f2) (iv 1 (135 + 20 * (2 * f2 + 9 * q))) := by
  have H := assemble 5 9 (Or.inr rfl) (hc_four5 9) hc_tall59 0 4 55 1 3 26 2 2 41 rfl rfl 3 0
    (fun T => base_5_9_9_9_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_b59 (f2 q : ℕ) :
    Pieces 5 9 (3 + 4 * q) (1 + 2 * f2) (iv 1 (155 + 20 * (2 * f2 + 9 * q))) := by
  have H := assemble 5 9 (Or.inr rfl) (hc_four5 9) hc_tall59 0 4 67 1 3 30 2 2 45 rfl rfl 3 1
    (fun T => base_5_9_9_9_4_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_c59 (f2 q : ℕ) :
    Pieces 5 9 (4 + 4 * q) (0 + 2 * f2) (iv 1 (180 + 20 * (2 * f2 + 9 * q))) := by
  have H := assemble 5 9 (Or.inr rfl) (hc_four5 9) hc_tall59 0 4 74 1 3 39 2 2 54 rfl rfl 4 0
    (fun T => base_5_9_9_9_9_cert.pieces T 0 0 0) f2 q
  exact hc_conv H rfl rfl (by norm_num)

private lemma hc_h5 : ∀ x y v, Pieces 3 5 4 0 (Region5M 10 x y v) :=
  fun x y v => pat_3_5_cert.pieces x y v 0

private lemma hc_d1 (q : ℕ) : Pieces 3 5 (1 + 8 * q) 0 (iv 1 (15 + 120 * q)) := by
  have H := assemble5 hc_h5 0 2 3 0 2 1 1 1 1 rfl rfl 1 (fun T => base_3_5_cert.pieces T 0 0 0) q
  exact hc_conv H rfl rfl (by omega)

private lemma hc_d4 (q : ℕ) : Pieces 3 5 (4 + 8 * q) 0 (iv 1 (60 + 120 * q)) := by
  have H := assemble5 hc_h5 0 3 23 3 0 14 3 0 10 rfl rfl 4 (fun T => base_3_5_5_5_5_cert.pieces T 0 0 0) q
  exact hc_conv H rfl rfl (by omega)

private lemma hc_d5 (q : ℕ) : Pieces 3 5 (5 + 8 * q) 0 (iv 1 (75 + 120 * q)) := by
  have H := assemble5 hc_h5 0 3 32 0 3 21 0 3 9 rfl rfl 5 (fun T => base_3_5_5_5_5_5_cert.pieces T 0 0 0) q
  exact hc_conv H rfl rfl (by omega)

private lemma hc_d8 (q : ℕ) : Pieces 3 5 (8 + 8 * q) 0 (iv 1 (120 + 120 * q)) := by
  have H := assemble5 hc_h5 0 4 51 2 2 34 2 2 19 rfl rfl 8 (fun T => base_3_5_5_5_5_5_5_5_5_cert.pieces T 0 0 0) q
  exact hc_conv H rfl rfl (by omega)

theorem pieces_3_7 (p c : ℕ) (hc : 1 ≤ c)
    (hadm : ((7 + 4 * p) * 3 * c) % 4 = 0 ∨ ((7 + 4 * p) * 3 * c) % 4 = 3) :
    Pieces 3 7 c (p * c) (iv 1 ((7 + 4 * p) * 3 * c)) := by
  have key : (7 + 4 * p) * 3 * c = 21 * c + 12 * (p * c) := by ring
  have hev : c % 4 = 0 → (p * c) % 2 = 0 := hc_even p c
  rw [key] at hadm ⊢
  generalize p * c = X at hadm hev ⊢
  have hc4 : c % 4 = 3 ∨ c % 4 = 0 := by omega
  rcases hc4 with h4 | h4
  · rcases Nat.mod_two_eq_zero_or_one X with hx | hx
    · exact hc_conv (hc_a37 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
    · exact hc_conv (hc_b37 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
  · exact hc_conv (hc_c37 (X / 2) (c / 4 - 1)) (by omega) (by omega) (by omega)

theorem pieces_3_9 (p c : ℕ) (hc : 1 ≤ c)
    (hadm : ((9 + 4 * p) * 3 * c) % 4 = 0 ∨ ((9 + 4 * p) * 3 * c) % 4 = 3) :
    Pieces 3 9 c (p * c) (iv 1 ((9 + 4 * p) * 3 * c)) := by
  have key : (9 + 4 * p) * 3 * c = 27 * c + 12 * (p * c) := by ring
  have hev : c % 4 = 0 → (p * c) % 2 = 0 := hc_even p c
  rw [key] at hadm ⊢
  generalize p * c = X at hadm hev ⊢
  have hc4 : c % 4 = 1 ∨ c % 4 = 0 := by omega
  rcases hc4 with h4 | h4
  · rcases Nat.mod_two_eq_zero_or_one X with hx | hx
    · exact hc_conv (hc_a39 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
    · exact hc_conv (hc_b39 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
  · exact hc_conv (hc_c39 (X / 2) (c / 4 - 1)) (by omega) (by omega) (by omega)

theorem pieces_5_7 (p c : ℕ) (hc : 1 ≤ c)
    (hadm : ((7 + 4 * p) * 5 * c) % 4 = 0 ∨ ((7 + 4 * p) * 5 * c) % 4 = 3) :
    Pieces 5 7 c (p * c) (iv 1 ((7 + 4 * p) * 5 * c)) := by
  have key : (7 + 4 * p) * 5 * c = 35 * c + 20 * (p * c) := by ring
  have hev : c % 4 = 0 → (p * c) % 2 = 0 := hc_even p c
  rw [key] at hadm ⊢
  generalize p * c = X at hadm hev ⊢
  have hc4 : c % 4 = 1 ∨ c % 4 = 0 := by omega
  rcases hc4 with h4 | h4
  · rcases Nat.mod_two_eq_zero_or_one X with hx | hx
    · exact hc_conv (hc_a57 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
    · exact hc_conv (hc_b57 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
  · exact hc_conv (hc_c57 (X / 2) (c / 4 - 1)) (by omega) (by omega) (by omega)

theorem pieces_5_9 (p c : ℕ) (hc : 1 ≤ c)
    (hadm : ((9 + 4 * p) * 5 * c) % 4 = 0 ∨ ((9 + 4 * p) * 5 * c) % 4 = 3) :
    Pieces 5 9 c (p * c) (iv 1 ((9 + 4 * p) * 5 * c)) := by
  have key : (9 + 4 * p) * 5 * c = 45 * c + 20 * (p * c) := by ring
  have hev : c % 4 = 0 → (p * c) % 2 = 0 := hc_even p c
  rw [key] at hadm ⊢
  generalize p * c = X at hadm hev ⊢
  have hc4 : c % 4 = 3 ∨ c % 4 = 0 := by omega
  rcases hc4 with h4 | h4
  · rcases Nat.mod_two_eq_zero_or_one X with hx | hx
    · exact hc_conv (hc_a59 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
    · exact hc_conv (hc_b59 (X / 2) (c / 4)) (by omega) (by omega) (by omega)
  · exact hc_conv (hc_c59 (X / 2) (c / 4 - 1)) (by omega) (by omega) (by omega)

theorem pieces_3_5 (c : ℕ) (hc : 1 ≤ c)
    (hadm : (5 * 3 * c) % 4 = 0 ∨ (5 * 3 * c) % 4 = 3) :
    Pieces 3 5 c 0 (iv 1 (5 * 3 * c)) := by
  have hc8 : c % 8 = 1 ∨ c % 8 = 4 ∨ c % 8 = 5 ∨ c % 8 = 0 := by omega
  rcases hc8 with h8 | h8 | h8 | h8
  · exact hc_conv (hc_d1 (c / 8)) (by omega) rfl (by omega)
  · exact hc_conv (hc_d4 (c / 8)) (by omega) rfl (by omega)
  · exact hc_conv (hc_d5 (c / 8)) (by omega) rfl (by omega)
  · exact hc_conv (hc_d8 (c / 8 - 1)) (by omega) rfl (by omega)

end Heffter
