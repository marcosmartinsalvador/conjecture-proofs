import Mathlib

/-!
The finite part of the lemma on two heavy edges: for `10 ≤ k ≤ 21` and `17 ≤ c ≤ 32` one of four links is
always long enough. `m1, .., m4` are the surpluses of `x, y, x', y'`; `xx, xy, yx, yy` say which of
the pairs `xx', xy', yx', yy'` are joined.
-/

namespace Posa.F1

/-- a link with `L` points contradicts the interval lemma -/
def arB (c u X L : ℕ) : Bool :=
  Nat.ble 5 L && Nat.blt L c && Nat.blt (c + 4 * u) (2 * L + 2 * X + 4) &&
    (Nat.blt (c + 2 * u) (X + 4 + 2 * L) || Nat.blt (c + 4 * u) (2 * X + 2 + 2 * L)) &&
    (Nat.blt (c + 2 * u) (X + 3 + 3 * L) || Nat.blt (c + 4 * u + 3) (2 * X + 3 * L))

def mn (a b : ℕ) : ℕ := bif Nat.ble a b then a else b
def mx (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

theorem mn_le {a b n : ℕ} (h : mn a b ≤ n) : a ≤ n ∨ b ≤ n := by
  unfold mn at h; cases hb : Nat.ble a b <;> rw [hb] at h <;> simp at h <;> omega
theorem le_mn {a b n : ℕ} (h : n ≤ a) (h' : n ≤ b) : n ≤ mn a b := by
  unfold mn; cases Nat.ble a b <;> simpa
theorem mn_l (a b : ℕ) : mn a b ≤ a := by
  unfold mn; cases h : Nat.ble a b
  · simp only [Bool.cond_false]
    have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact absurd h (by simp)
    omega
  · simp
theorem mn_r (a b : ℕ) : mn a b ≤ b := by
  unfold mn; cases h : Nat.ble a b
  · simp
  · simpa using Nat.le_of_ble_eq_true h
theorem mx_l (a b : ℕ) : a ≤ mx a b := by
  unfold mx; cases h : Nat.ble a b
  · simp
  · simpa using Nat.le_of_ble_eq_true h
theorem mx_r (a b : ℕ) : b ≤ mx a b := by
  unfold mx; cases h : Nat.ble a b
  · simp only [Bool.cond_false]
    have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact absurd h (by simp)
    omega
  · simp

def cap (b : Bool) (m n : ℕ) : ℕ := bif b then mn m n else m

theorem le_cap {b : Bool} {m n a : ℕ} (h : a ≤ m) (h' : b = true → a ≤ n) : a ≤ cap b m n := by
  cases b
  · exact h
  · exact le_mn h (h' rfl)

/-- the largest surplus of a point that sees `x, y, x', y'` as given -/
def ms (T M m1 m2 m3 m4 : ℕ) (xx xy yx yy sx sy s3 s4 : Bool) : ℕ :=
  cap (sy && s4 && yy) (cap (sy && s3 && yx) (cap (sx && s4 && xy) (cap (sx && s3 && xx)
    (cap (s3 && s4) (cap (sx && sy) M (mn m2 (T - (m1 + m2)))) (mn m4 (T - (m3 + m4))))
    (T - (m1 + m3))) (T - (m1 + m4))) (T - (m2 + m3))) (T - (m2 + m4))

def nb (b : Bool) : ℕ := bif b then 0 else 1

def den1 (d q T M m1 m2 m3 m4 : ℕ) (xx xy yx yy sx sy s3 s4 : Bool) : Bool :=
  Nat.ble (3 * ms T M m1 m2 m3 m4 xx xy yx yy sx sy s3 s4 + d) (q + 3 * (nb sx + nb sy + nb s3 + nb s4))

def den (d q T M m1 m2 m3 m4 : ℕ) (xx xy yx yy : Bool) : Bool :=
  [false, true].all fun sx => [false, true].all fun sy => [false, true].all fun s3 =>
    [false, true].all fun s4 => den1 d q T M m1 m2 m3 m4 xx xy yx yy sx sy s3 s4

theorem den_spec {d q T M m1 m2 m3 m4 : ℕ} {xx xy yx yy : Bool}
    (h : den d q T M m1 m2 m3 m4 xx xy yx yy = true) (sx sy s3 s4 : Bool) :
    3 * ms T M m1 m2 m3 m4 xx xy yx yy sx sy s3 s4 + d ≤ q + 3 * (nb sx + nb sy + nb s3 + nb s4) := by
  simp only [den, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  apply Nat.le_of_ble_eq_true
  change den1 d q T M m1 m2 m3 m4 xx xy yx yy sx sy s3 s4 = true
  cases sx <;> cases sy <;> cases s3 <;> cases s4 <;> tauto

/-- a link through a set of `q` points, with `n` points at the ends, contradicts the interval lemma -/
def va (q n s s' c u X : ℕ) (d2 d3 : Bool) : Bool :=
  (Nat.ble (s + 2) q && Nat.ble (s' + 2) q &&
    arB c u X (mn (c - 1) ((2 * q + 1 - (s + s')) / 2 + n)) && d2) ||
  (Nat.blt s q && Nat.blt s' q && Nat.ble (s + s' + 3) (2 * q) &&
    arB c u X (mn (c - 1) (mn q (2 * q - (s + s' + 1)) + n)) && d3)

/-- the same as `den`, whatever pairs are joined -/
def den0 (d q T M m1 m2 m3 m4 : ℕ) : Bool :=
  Nat.ble (3 * M + d) (q + 6) && Nat.ble (3 * mn M (mn m2 (T - (m1 + m2))) + d) (q + 3) &&
  Nat.ble (3 * mn M (mn m4 (T - (m3 + m4))) + d) (q + 3) &&
  Nat.ble (3 * mn (mn M (mn m2 (T - (m1 + m2)))) (mn m4 (T - (m3 + m4))) + d) q

def two (b b' : Bool) : ℕ := nb b + nb b'

/-- the numbers do not occur -/
def inf (k u c T m1 m2 m3 m4 : ℕ) (xx xy yx yy : Bool) : Bool :=
  Nat.blt m1 (two xx xy) || Nat.blt m2 (two yx yy) || Nat.blt m3 (two xx yx) || Nat.blt m4 (two xy yy) ||
  (xx && yx && Nat.blt T (m1 + m2 + m3)) || (xy && yy && Nat.blt T (m1 + m2 + m4)) ||
  (xx && xy && Nat.blt T (m1 + m3 + m4)) || (yx && yy && Nat.blt T (m2 + m3 + m4)) ||
  (xx && xy && yx && yy && Nat.blt (39 * c + 64 * u) (16 * (4 * (k + 2) + (m1 + m2 + m3 + m4))))

def finA (k u c h T M m1 m2 m3 m4 : ℕ) (xx xy yx yy : Bool) : Bool :=
  inf k u c T m1 m2 m3 m4 xx xy yx yy ||
  (let b1 := m1 - two xx xy
   let b2 := m2 - two yx yy
   let b3 := m3 - two xx yx
   let b4 := m4 - two xy yy
   let X := m1 + m2 + m3 + m4
   let s := b1 + b2 + mx b1 b2
   let s' := b3 + b4 + mx b3 b4
   let t := mx b1 b2 + 2 * mn m2 (T - (m1 + m2))
   let t' := mx b3 b4 + 2 * mn m4 (T - (m3 + m4))
   va (h - 4) 4 s s' c u X (den 2 (h - 4) T M m1 m2 m3 m4 xx xy yx yy) (den 3 (h - 4) T M m1 m2 m3 m4 xx xy yx yy) ||
   va (h - 6) 6 t t' c u X (den 2 (h - 6) T M m1 m2 m3 m4 xx xy yx yy) (den 3 (h - 6) T M m1 m2 m3 m4 xx xy yx yy) ||
   va (h - 5) 5 t s' c u X (den 2 (h - 5) T M m1 m2 m3 m4 xx xy yx yy) (den 3 (h - 5) T M m1 m2 m3 m4 xx xy yx yy))

def fin (k u m1 m2 m3 m4 : ℕ) : Bool :=
  let c := 2 * k + 1 - u
  let h := k + u - 1
  let T := (15 * c + 24 * u) / 8 - 3 * (k + 2)
  let M := (h - 2) / 3
  let X := m1 + m2 + m3 + m4
  Nat.blt (m1 + m2 + 1) u || Nat.blt (m3 + m4 + 1) u || Nat.blt (X + 1) (2 * u) ||
  Nat.blt T (m1 + m2) || Nat.blt T (m3 + m4) ||
  va (h - 6) 6 (m1 + 2 * mn m2 (T - (m1 + m2))) (m3 + 2 * mn m4 (T - (m3 + m4))) c u X
    (den0 2 (h - 6) T M m1 m2 m3 m4) (den0 3 (h - 6) T M m1 m2 m3 m4) ||
  va (h - 4) 4 (2 * m1 + m2) (2 * m3 + m4) c u X (den0 2 (h - 4) T M m1 m2 m3 m4)
    (den0 3 (h - 4) T M m1 m2 m3 m4) ||
  [false, true].all fun xx => [false, true].all fun xy => [false, true].all fun yx =>
    [false, true].all fun yy => finA k u c h T M m1 m2 m3 m4 xx xy yx yy

theorem fin_spec {k u m1 m2 m3 m4 c h T M X : ℕ} (hf : fin k u m1 m2 m3 m4 = true)
    (hc : 2 * k + 1 - u = c) (hh : k + u - 1 = h) (hT : (15 * c + 24 * u) / 8 - 3 * (k + 2) = T)
    (hM : (h - 2) / 3 = M) (hX : m1 + m2 + m3 + m4 = X) :
    m1 + m2 + 1 < u ∨ m3 + m4 + 1 < u ∨ X + 1 < 2 * u ∨ T < m1 + m2 ∨ T < m3 + m4 ∨
    va (h - 6) 6 (m1 + 2 * mn m2 (T - (m1 + m2))) (m3 + 2 * mn m4 (T - (m3 + m4))) c u X
      (den0 2 (h - 6) T M m1 m2 m3 m4) (den0 3 (h - 6) T M m1 m2 m3 m4) = true ∨
    va (h - 4) 4 (2 * m1 + m2) (2 * m3 + m4) c u X (den0 2 (h - 4) T M m1 m2 m3 m4)
      (den0 3 (h - 4) T M m1 m2 m3 m4) = true ∨
    ∀ xx xy yx yy, finA k u c h T M m1 m2 m3 m4 xx xy yx yy = true := by
  subst hc hh
  subst hT hM hX
  simp only [fin, Bool.or_eq_true, Nat.blt_eq, or_assoc] at hf
  rcases hf with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    simp only [List.all_eq_true] at h
    have e : ∀ b : Bool, b ∈ [false, true] := by intro b; cases b <;> simp
    exact fun xx xy yx yy => h xx (e _) xy (e _) yx (e _) yy (e _)

theorem den0_spec {d q T M m1 m2 m3 m4 m a b a' b' n : ℕ} (h : den0 d q T M m1 m2 m3 m4 = true)
    (hm : m ≤ M) (h1 : a = 0 → b = 0 → m ≤ m2 ∧ m1 + m2 + m ≤ T)
    (h2 : a' = 0 → b' = 0 → m ≤ m4 ∧ m3 + m4 + m ≤ T) (hn : n + a + b + a' + b' ≤ m) :
    3 * n + d ≤ q := by
  simp only [den0, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h
  by_cases c1 : a = 0 ∧ b = 0
  · have e1 := h1 c1.1 c1.2
    have f1 : m ≤ mn M (mn m2 (T - (m1 + m2))) := le_mn hm (le_mn e1.1 (by omega))
    by_cases c2 : a' = 0 ∧ b' = 0
    · have e2 := h2 c2.1 c2.2
      have f2 := le_mn f1 (le_mn e2.1 (show m ≤ T - (m3 + m4) by omega))
      omega
    · omega
  · by_cases c2 : a' = 0 ∧ b' = 0
    · have e2 := h2 c2.1 c2.2
      have f2 := le_mn hm (le_mn e2.1 (show m ≤ T - (m3 + m4) by omega))
      omega
    · omega

theorem den_ok {d q T M m1 m2 m3 m4 m n : ℕ} {xx xy yx yy : Bool} (sx sy s3 s4 : Bool)
    (h : den d q T M m1 m2 m3 m4 xx xy yx yy = true) (hm : m ≤ M)
    (h1 : sx = true → sy = true → m ≤ m2 ∧ m1 + m2 + m ≤ T)
    (h2 : s3 = true → s4 = true → m ≤ m4 ∧ m3 + m4 + m ≤ T)
    (h3 : sx = true → s3 = true → xx = true → m1 + m3 + m ≤ T)
    (h4 : sx = true → s4 = true → xy = true → m1 + m4 + m ≤ T)
    (h5 : sy = true → s3 = true → yx = true → m2 + m3 + m ≤ T)
    (h6 : sy = true → s4 = true → yy = true → m2 + m4 + m ≤ T)
    (hn : n + nb sx + nb sy + nb s3 + nb s4 ≤ m) : 3 * n + d ≤ q := by
  have := den_spec h sx sy s3 s4
  have f : m ≤ ms T M m1 m2 m3 m4 xx xy yx yy sx sy s3 s4 := by
    unfold ms
    refine le_cap (le_cap (le_cap (le_cap (le_cap (le_cap hm ?_) ?_) ?_) ?_) ?_) ?_ <;>
      intro h <;> simp only [Bool.and_eq_true] at h
    · have := h1 h.1 h.2; exact le_mn this.1 (by omega)
    · have := h2 h.1 h.2; exact le_mn this.1 (by omega)
    · have := h3 h.1.1 h.1.2 h.2; omega
    · have := h4 h.1.1 h.1.2 h.2; omega
    · have := h5 h.1.1 h.1.2 h.2; omega
    · have := h6 h.1.1 h.1.2 h.2; omega
  omega

end Posa.F1
