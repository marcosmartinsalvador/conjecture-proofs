import conjectures.heffter_arrays.Sound

/-!
# Lines: cutting the labels of `s` steps into pieces of two, `h` or ten steps
-/

namespace Heffter

theorem iv_zero (a : ℕ) : iv a 0 = 0 := by
  simp [iv]

/-- Two adjacent intervals make one interval. -/
theorem iv_add (a n m : ℕ) : iv a n + iv (a + n) m = iv a (n + m) := by
  simp only [iv, Multiset.coe_add, List.range'_append_1]

private theorem heffter_iv_cut (a L a1 p b q : ℕ) (h1 : a1 = a) (hL : L = p + q) (hb : b = a + p) :
    iv a L = iv a1 p + iv b q := by
  subst h1 hL hb
  exact (iv_add a1 p q).symm

private theorem heffter_pieces_cast {k h a b a' b' : ℕ} {M : Multiset ℕ} (h1 : a = a')
    (h2 : b = b') (hp : Pieces k h a b M) : Pieces k h a' b' M := by
  subst h1 h2
  exact hp

theorem RegionM_zero (k x y v z : ℕ) : RegionM k 0 x y v z = 0 := by
  simp only [RegionM, regionSpec, specM, mul_zero]
  split_ifs <;> simp [iv]

/-- The labels of `n + s` steps are those of `n` steps (with `y`, `v` moved up by `s`) and
those of `s` steps (with `x` moved up by `2n` and `z` by `4n`). -/
theorem RegionM_split (k n s x y v z : ℕ) :
    RegionM k (n + s) x y v z =
      RegionM k n x (y + s) (v + s) z + RegionM k s (x + 2 * n) y v (z + 4 * n) := by
  simp only [RegionM, regionSpec, specM, Seg.start, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, zero_mul, one_mul, add_zero, zero_add]
  rw [heffter_iv_cut x (2 * (n + s)) x (2 * n) (x + 2 * n) (2 * s) rfl (by ring) rfl,
    heffter_iv_cut (1 + y) (n + s) (1 + y) s (1 + (y + s)) n rfl (by ring) (by ring),
    heffter_iv_cut (n + s + x + y) (n + s) (n + x + (y + s)) n (s + (x + 2 * n) + y) s
      (by ring) (by ring) (by ring),
    heffter_iv_cut (1 + v) (n + s) (1 + v) s (1 + (v + s)) n rfl (by ring) (by ring),
    heffter_iv_cut (n + s + 1 + x + v) (n + s) (n + 1 + x + (v + s)) n (s + 1 + (x + 2 * n) + v) s
      (by ring) (by ring) (by ring)]
  split_ifs
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_mul, one_mul,
      add_zero, zero_add]
    rw [heffter_iv_cut z (4 * (n + s)) z (4 * n) (z + 4 * n) (4 * s) rfl (by ring) rfl]
    abel
  · simp only [List.map_nil, List.sum_nil, add_zero]
    abel

theorem Region5M_zero (x y v : ℕ) : Region5M 0 x y v = 0 := by
  simp [Region5M, region5Spec, specM, iv]

theorem Region5M_split (n s x y v : ℕ) :
    Region5M (n + s) x y v = Region5M n x (y + s) (v + s) + Region5M s (x + 2 * n) y v := by
  simp only [Region5M, region5Spec, specM, Seg.start, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, zero_mul, one_mul, add_zero, mul_zero]
  rw [heffter_iv_cut (1 + x) (2 * (n + s)) (1 + x) (2 * n) (1 + (x + 2 * n)) (2 * s) rfl (by ring)
      (by ring),
    heffter_iv_cut (1 + y) (n + s) (1 + y) s (1 + (y + s)) n rfl (by ring) (by ring),
    heffter_iv_cut (n + s + x + y) (n + s) (n + x + (y + s)) n (s + (x + 2 * n) + y) s
      (by ring) (by ring) (by ring),
    heffter_iv_cut (1 + v) (n + s) (1 + v) s (1 + (v + s)) n rfl (by ring) (by ring),
    heffter_iv_cut (n + s + 3 + x + v) (n + s) (n + 3 + x + (v + s)) n (s + 3 + (x + 2 * n) + v) s
      (by ring) (by ring) (by ring)]
  abel

/-- A line of `2 f2 + h q` steps is cut into `f2` blocks of height four and `2q` blocks of
height `h`. -/
theorem line (k h : ℕ)
    (hfour : ∀ x y v z, Pieces k h 0 1 (RegionM k 2 x y v z))
    (htall : ∀ x y v z, Pieces k h 2 0 (RegionM k h x y v z))
    (f2 q x y v z : ℕ) :
    Pieces k h (2 * q) f2 (RegionM k (2 * f2 + h * q) x y v z) := by
  induction f2 generalizing x y v z with
  | zero =>
    induction q generalizing x y v z with
    | zero => simpa [RegionM_zero] using Pieces.zero k h
    | succ q ih =>
      have e : 2 * 0 + h * (q + 1) = h + (2 * 0 + h * q) := by ring
      rw [e, RegionM_split]
      exact heffter_pieces_cast (by ring) (by ring)
        (Pieces.add (htall x (y + (2 * 0 + h * q)) (v + (2 * 0 + h * q)) z)
          (ih (x + 2 * h) y v (z + 4 * h)))
  | succ f2 ih =>
    have e : 2 * (f2 + 1) + h * q = 2 + (2 * f2 + h * q) := by ring
    rw [e, RegionM_split]
    exact heffter_pieces_cast (by ring) (by ring)
      (Pieces.add (hfour x (y + (2 * f2 + h * q)) (v + (2 * f2 + h * q)) z)
        (ih (x + 2 * 2) y v (z + 4 * 2)))

/-- A line of `10 q` steps in the height-five case is cut into `4q` blocks of height five. -/
theorem line5 (h5 : ∀ x y v, Pieces 3 5 4 0 (Region5M 10 x y v)) (q x y v : ℕ) :
    Pieces 3 5 (4 * q) 0 (Region5M (10 * q) x y v) := by
  induction q generalizing x y v with
  | zero => simpa [Region5M_zero] using Pieces.zero 3 5
  | succ q ih =>
    have e : 10 * (q + 1) = 10 + 10 * q := by ring
    rw [e, Region5M_split]
    exact heffter_pieces_cast (by ring) (by ring)
      (Pieces.add (h5 x (y + 10 * q) (v + 10 * q)) (ih (x + 2 * 10) y v))

end Heffter
