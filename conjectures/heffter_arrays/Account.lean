import conjectures.heffter_arrays.Regions

/-!
# Accounting: a base and two lines use the labels `1, …, N` once each

The gap counts of a base are `g_0, …, g_12` with `g_1 = g_3 = 0`, `g_6 = g_0 - a`,
`g_10 = g_0 + 1 + a` and `g_5 + g_7 = g_9 + g_11 = g_2`, where `a = 1` for height five and
`a = 0` otherwise. Class `j` of the base is followed by a gap of `T` labels (for `j < 12`);
the two lines fill these twelve gaps, and for width five also the `8T` labels on top.
-/

namespace Heffter

private def heffterIvL : List (ℕ × ℕ) → Multiset ℕ
  | [] => 0
  | p :: l => iv p.1 p.2 + heffterIvL l

private def heffterChn : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | a, p :: l => p.1 = a ∧ heffterChn (a + p.2) l

private def heffterLen : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: l => p.2 + heffterLen l

/-- Adjacent intervals, listed left to right, make one interval. -/
private theorem heffter_chain :
    ∀ (l : List (ℕ × ℕ)) (a : ℕ), heffterChn a l → heffterIvL l = iv a (heffterLen l)
  | [], a, _ => by simp [heffterIvL, heffterLen, iv_zero]
  | p :: l, a, hc => by
    obtain ⟨h1, h2⟩ := hc
    rw [heffterIvL, heffter_chain l _ h2, heffterLen, h1, iv_add]

private theorem heffter_chain_eq (l : List (ℕ × ℕ)) (a N : ℕ) (hc : heffterChn a l)
    (hN : N = heffterLen l) : iv a N = heffterIvL l := by
  rw [hN, heffter_chain l a hc]

private theorem heffter_pieces_cast' {k h a b a' b' : ℕ} {M : Multiset ℕ} (h1 : a = a')
    (h2 : b = b') (hp : Pieces k h a b M) : Pieces k h a' b' M := by
  subst h1 h2
  exact hp

/-- Heights seven and nine: the base, the two lines of `T` steps (and the top labels when
`k = 5`) are the labels `1, …, D + 12 T` (`k = 3`) or `1, …, D + 20 T` (`k = 5`), where `D`
is the number of labels of the base. -/
theorem account (k : ℕ) (hk : k = 3 ∨ k = 5) (g0 g2 g4 g5 g7 g8 g9 g11 g12 T : ℕ)
    (h57 : g5 + g7 = g2) (h911 : g9 + g11 = g2) :
    BaseM [g0, 0, g2, 0, g4, g5, g0, g7, g8, g9, g0 + 1, g11, g12] T
      + RegionM k T (g0 + 1) (g0 + g2 + g4 + g5 + 5 * T)
          (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 9 * T)
          (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12 + 12 * T + 1)
      + RegionM k T (g0 + g2 + 2 * T + 1) (g0 + g2 + g4 + 4 * T)
          (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 8 * T)
          (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12 + 16 * T + 1)
      = iv 1 (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12
          + (if k = 3 then 12 else 20) * T) := by
  rcases hk with rfl | rfl
  · simp only [BaseM, baseSpec, baseSpecAux, RegionM, regionSpec, specM, Seg.start,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      zero_mul, one_mul, add_zero, zero_add, mul_zero, Nat.reduceAdd, ↓reduceIte,
      Nat.reduceEqDiff, iv_zero]
    refine Eq.trans ?_ (heffter_chain_eq [(1, g0),
        (g0 + 1, 2 * T),
        (g0 + 1 + 2 * T, g2),
        (g0 + g2 + 2 * T + 1, 2 * T),
        (g0 + g2 + 1 + 4 * T, g4),
        (1 + (g0 + g2 + g4 + 4 * T), T),
        (g0 + g2 + g4 + 1 + 5 * T, g5),
        (1 + (g0 + g2 + g4 + g5 + 5 * T), T),
        (g0 + g2 + g4 + g5 + 1 + 6 * T, g0),
        (T + (g0 + 1) + (g0 + g2 + g4 + g5 + 5 * T), T),
        (g0 + g2 + g4 + g5 + g0 + 1 + 7 * T, g7),
        (T + (g0 + g2 + 2 * T + 1) + (g0 + g2 + g4 + 4 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + 1 + 8 * T, g8),
        (1 + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 8 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 1 + 9 * T, g9),
        (1 + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 9 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 1 + 10 * T, g0 + 1),
        (T + 1 + (g0 + 1) + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 9 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + 1 + 11 * T, g11),
        (T + 1 + (g0 + g2 + 2 * T + 1) + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 8 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + 1 + 12 * T, g12)] 1 _ ?_ ?_).symm
    · simp only [heffterIvL, add_zero]
      abel
    · simp only [heffterChn]
      and_intros <;> first | trivial | omega
    · simp only [heffterLen]
      omega
  · simp only [BaseM, baseSpec, baseSpecAux, RegionM, regionSpec, specM, Seg.start,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      zero_mul, one_mul, add_zero, zero_add, mul_zero, Nat.reduceAdd, ↓reduceIte,
      Nat.reduceEqDiff, iv_zero]
    refine Eq.trans ?_ (heffter_chain_eq [(1, g0),
        (g0 + 1, 2 * T),
        (g0 + 1 + 2 * T, g2),
        (g0 + g2 + 2 * T + 1, 2 * T),
        (g0 + g2 + 1 + 4 * T, g4),
        (1 + (g0 + g2 + g4 + 4 * T), T),
        (g0 + g2 + g4 + 1 + 5 * T, g5),
        (1 + (g0 + g2 + g4 + g5 + 5 * T), T),
        (g0 + g2 + g4 + g5 + 1 + 6 * T, g0),
        (T + (g0 + 1) + (g0 + g2 + g4 + g5 + 5 * T), T),
        (g0 + g2 + g4 + g5 + g0 + 1 + 7 * T, g7),
        (T + (g0 + g2 + 2 * T + 1) + (g0 + g2 + g4 + 4 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + 1 + 8 * T, g8),
        (1 + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 8 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 1 + 9 * T, g9),
        (1 + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 9 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 1 + 10 * T, g0 + 1),
        (T + 1 + (g0 + 1) + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 9 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + 1 + 11 * T, g11),
        (T + 1 + (g0 + g2 + 2 * T + 1) + (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 8 * T), T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + 1 + 12 * T, g12),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12 + 12 * T + 1, 4 * T),
        (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12 + 16 * T + 1, 4 * T)] 1 _ ?_ ?_).symm
    · simp only [heffterIvL, add_zero]
      abel
    · simp only [heffterChn]
      and_intros <;> first | trivial | omega
    · simp only [heffterLen]
      omega

/-- Height five: the base and the two lines of `T` steps are the labels `1, …, D + 12 T`. -/
theorem account5 (u g2 g4 g5 g7 g8 g9 g11 g12 T : ℕ)
    (h57 : g5 + g7 = g2) (h911 : g9 + g11 = g2) :
    BaseM [u + 1, 0, g2, 0, g4, g5, u, g7, g8, g9, u + 3, g11, g12] T
      + Region5M T (u + 1) (u + 1 + g2 + g4 + g5 + 5 * T)
          (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + 9 * T)
      + Region5M T (u + 1 + g2 + 2 * T) (u + 1 + g2 + g4 + 4 * T)
          (u + 1 + g2 + g4 + g5 + u + g7 + g8 + 8 * T)
      = iv 1 (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + (u + 3) + g11 + g12 + 12 * T) := by
  simp only [BaseM, baseSpec, baseSpecAux, Region5M, region5Spec, specM, Seg.start,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zero_mul, one_mul, add_zero, zero_add, mul_zero, Nat.reduceAdd, iv_zero]
  refine Eq.trans ?_ (heffter_chain_eq [(1, u + 1),
      (1 + (u + 1), 2 * T),
      (u + 1 + 1 + 2 * T, g2),
      (1 + (u + 1 + g2 + 2 * T), 2 * T),
      (u + 1 + g2 + 1 + 4 * T, g4),
      (1 + (u + 1 + g2 + g4 + 4 * T), T),
      (u + 1 + g2 + g4 + 1 + 5 * T, g5),
      (1 + (u + 1 + g2 + g4 + g5 + 5 * T), T),
      (u + 1 + g2 + g4 + g5 + 1 + 6 * T, u),
      (T + (u + 1) + (u + 1 + g2 + g4 + g5 + 5 * T), T),
      (u + 1 + g2 + g4 + g5 + u + 1 + 7 * T, g7),
      (T + (u + 1 + g2 + 2 * T) + (u + 1 + g2 + g4 + 4 * T), T),
      (u + 1 + g2 + g4 + g5 + u + g7 + 1 + 8 * T, g8),
      (1 + (u + 1 + g2 + g4 + g5 + u + g7 + g8 + 8 * T), T),
      (u + 1 + g2 + g4 + g5 + u + g7 + g8 + 1 + 9 * T, g9),
      (1 + (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + 9 * T), T),
      (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + 1 + 10 * T, u + 3),
      (T + 3 + (u + 1) + (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + 9 * T), T),
      (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + (u + 3) + 1 + 11 * T, g11),
      (T + 3 + (u + 1 + g2 + 2 * T) + (u + 1 + g2 + g4 + g5 + u + g7 + g8 + 8 * T), T),
      (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + (u + 3) + g11 + 1 + 12 * T, g12)] 1 _ ?_ ?_).symm
  · simp only [heffterIvL, add_zero]
    abel
  · simp only [heffterChn]
    and_intros <;> first | trivial | omega
  · simp only [heffterLen]
    omega

/-- Heights seven and nine: a base with `b` tall blocks and `e` blocks of height four, and
two lines of `2 f2 + h q` steps, give `b + 4q` tall blocks and `e + 2 f2` blocks of height
four on the labels `1, …, N`. -/
theorem assemble (k h : ℕ) (hk : k = 3 ∨ k = 5)
    (hfour : ∀ x y v z, Pieces k h 0 1 (RegionM k 2 x y v z))
    (htall : ∀ x y v z, Pieces k h 2 0 (RegionM k h x y v z))
    (g0 g2 g4 g5 g7 g8 g9 g11 g12 : ℕ) (h57 : g5 + g7 = g2) (h911 : g9 + g11 = g2)
    (b e : ℕ)
    (hbase : ∀ T, Pieces k h b e
      (BaseM [g0, 0, g2, 0, g4, g5, g0, g7, g8, g9, g0 + 1, g11, g12] T))
    (f2 q : ℕ) :
    Pieces k h (b + 4 * q) (e + 2 * f2)
      (iv 1 (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12
        + (if k = 3 then 12 else 20) * (2 * f2 + h * q))) := by
  have L1 := line k h hfour htall f2 q (g0 + 1)
    (g0 + g2 + g4 + g5 + 5 * (2 * f2 + h * q))
    (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + 9 * (2 * f2 + h * q))
    (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12 + 12 * (2 * f2 + h * q) + 1)
  have L2 := line k h hfour htall f2 q (g0 + g2 + 2 * (2 * f2 + h * q) + 1)
    (g0 + g2 + g4 + 4 * (2 * f2 + h * q))
    (g0 + g2 + g4 + g5 + g0 + g7 + g8 + 8 * (2 * f2 + h * q))
    (g0 + g2 + g4 + g5 + g0 + g7 + g8 + g9 + (g0 + 1) + g11 + g12 + 16 * (2 * f2 + h * q) + 1)
  have hall := Pieces.add (Pieces.add (hbase (2 * f2 + h * q)) L1) L2
  rw [account k hk g0 g2 g4 g5 g7 g8 g9 g11 g12 (2 * f2 + h * q) h57 h911] at hall
  exact heffter_pieces_cast' (by ring) (by ring) hall

/-- Height five: a base with `b` blocks and two lines of `10 q` steps give `b + 8q` blocks
of height five on the labels `1, …, N`. -/
theorem assemble5 (h5 : ∀ x y v, Pieces 3 5 4 0 (Region5M 10 x y v))
    (u g2 g4 g5 g7 g8 g9 g11 g12 : ℕ) (h57 : g5 + g7 = g2) (h911 : g9 + g11 = g2) (b : ℕ)
    (hbase : ∀ T, Pieces 3 5 b 0
      (BaseM [u + 1, 0, g2, 0, g4, g5, u, g7, g8, g9, u + 3, g11, g12] T))
    (q : ℕ) :
    Pieces 3 5 (b + 8 * q) 0
      (iv 1 (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + (u + 3) + g11 + g12
        + 12 * (10 * q))) := by
  have L1 := line5 h5 q (u + 1) (u + 1 + g2 + g4 + g5 + 5 * (10 * q))
    (u + 1 + g2 + g4 + g5 + u + g7 + g8 + g9 + 9 * (10 * q))
  have L2 := line5 h5 q (u + 1 + g2 + 2 * (10 * q)) (u + 1 + g2 + g4 + 4 * (10 * q))
    (u + 1 + g2 + g4 + g5 + u + g7 + g8 + 8 * (10 * q))
  have hall := Pieces.add (Pieces.add (hbase (10 * q)) L1) L2
  rw [account5 u g2 g4 g5 g7 g8 g9 g11 g12 (10 * q) h57 h911] at hall
  exact heffter_pieces_cast' (by ring) (by ring) hall

end Heffter
