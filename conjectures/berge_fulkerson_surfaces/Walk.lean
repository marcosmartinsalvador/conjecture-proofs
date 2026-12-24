import Mathlib

/-!
# Faces as closed walks in a cubic graph without cycles of length 2, 3 or 4
-/

namespace BFS

variable {V : Type}

/-- A cubic simple graph without cycles of length 3 or 4. -/
structure Gir (A : V → V → Prop) : Prop where
  symm : ∀ {x y}, A x y → A y x
  ne : ∀ {x y}, A x y → x ≠ y
  tri : ∀ {x y z}, A x y → A y z → A z x → False
  sq : ∀ {x y z w}, A x y → A y z → A z w → A w x → x ≠ z → y ≠ w → False
  deg : ∀ {z a a' b b'}, A z a → A z a' → A z b → A z b' → a ≠ a' → b ≠ b' →
    a = b ∨ a = b' ∨ a' = b ∨ a' = b'

/-- A walk without end that never turns back. -/
structure Wlk (A : V → V → Prop) (w : ℤ → V) : Prop where
  adj : ∀ t, A (w t) (w (t + 1))
  nb : ∀ t, w (t + 2) ≠ w t

/-- A closed walk of length `n` that never turns back. -/
structure Cyc (A : V → V → Prop) (n : ℤ) (w : ℤ → V) : Prop extends Wlk A w where
  per : ∀ t, w (t + n) = w t

variable {A : V → V → Prop}

theorem Wlk.adj' {w : ℤ → V} (h : Wlk A w) {s t : ℤ} (hst : t = s + 1) : A (w s) (w t) := hst ▸ h.adj s

theorem Wlk.nb' {w : ℤ → V} (h : Wlk A w) {s t : ℤ} (hst : t = s + 2) : w t ≠ w s := hst ▸ h.nb s

theorem Cyc.per' {n : ℤ} {w : ℤ → V} (h : Cyc A n w) {s t : ℤ} (hst : t = s + n) : w t = w s := hst ▸ h.per s

/-- Read the walk from the place `s`. -/
theorem Wlk.shift {w : ℤ → V} (h : Wlk A w) (s : ℤ) : Wlk A (fun t => w (s + t)) :=
  ⟨fun t => h.adj' (by ring), fun t => h.nb' (by ring)⟩

/-- Read the walk backwards from the place `s`. -/
theorem Wlk.back (hA : Gir A) {w : ℤ → V} (h : Wlk A w) (s : ℤ) : Wlk A (fun t => w (s - t)) :=
  ⟨fun t => hA.symm (h.adj' (by ring)), fun t => (h.nb' (by ring)).symm⟩

theorem Cyc.shift {n : ℤ} {w : ℤ → V} (h : Cyc A n w) (s : ℤ) : Cyc A n (fun t => w (s + t)) :=
  ⟨h.toWlk.shift s, fun t => h.per' (by ring)⟩

theorem Cyc.back (hA : Gir A) {n : ℤ} {w : ℤ → V} (h : Cyc A n w) (s : ℤ) : Cyc A n (fun t => w (s - t)) :=
  ⟨h.toWlk.back hA s, fun t => (h.per' (by ring)).symm⟩

/-- Two walks from one vertex with different first steps do not meet within four steps. -/
theorem meet (hA : Gir A) {u v : ℤ → V} (hu : Wlk A u) (hv : Wlk A v) (h0 : u 0 = v 0) (h1 : u 1 ≠ v 1)
    {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q ≤ 4) : u p ≠ v q := by
  intro h
  have u01 := hu.adj' (show (1 : ℤ) = 0 + 1 by norm_num)
  have u12 := hu.adj' (show (2 : ℤ) = 1 + 1 by norm_num)
  have u23 := hu.adj' (show (3 : ℤ) = 2 + 1 by norm_num)
  have v01 := hv.adj' (show (1 : ℤ) = 0 + 1 by norm_num)
  have v12 := hv.adj' (show (2 : ℤ) = 1 + 1 by norm_num)
  have v23 := hv.adj' (show (3 : ℤ) = 2 + 1 by norm_num)
  have u02 := hu.nb' (show (2 : ℤ) = 0 + 2 by norm_num)
  have u13 := hu.nb' (show (3 : ℤ) = 1 + 2 by norm_num)
  have v02 := hv.nb' (show (2 : ℤ) = 0 + 2 by norm_num)
  have v13 := hv.nb' (show (3 : ℤ) = 1 + 2 by norm_num)
  have hc : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
      (p = 2 ∧ q = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1 h
  · rw [← h] at v12
    rw [← h0] at v01
    exact hA.tri v01 v12 (hA.symm u01)
  · rw [h] at u12
    rw [h0] at u01
    exact hA.tri u01 u12 (hA.symm v01)
  · rw [← h] at v23
    rw [← h0] at v01
    exact hA.sq v01 v12 v23 (hA.symm u01) (by rw [h0]; exact v02.symm) h1.symm
  · rw [h] at u23
    rw [h0] at u01
    exact hA.sq u01 u12 u23 (hA.symm v01) (by rw [← h0]; exact u02.symm) h1
  · rw [h] at u12
    rw [h0] at u01
    exact hA.sq u01 u12 (hA.symm v12) (hA.symm v01) v02.symm h1

theorem Wlk.ne3 (hA : Gir A) {w : ℤ → V} (h : Wlk A w) (s : ℤ) : w (s + 3) ≠ w s := by
  intro e
  have a := h.adj' (show s + 1 = s + 1 by ring)
  have b := h.adj' (show s + 2 = (s + 1) + 1 by ring)
  have c := h.adj' (show s + 3 = (s + 2) + 1 by ring)
  rw [e] at c
  exact hA.tri a b c

theorem Wlk.ne4 (hA : Gir A) {w : ℤ → V} (h : Wlk A w) (s : ℤ) : w (s + 4) ≠ w s := by
  intro e
  have a := h.adj' (show s + 1 = s + 1 by ring)
  have b := h.adj' (show s + 2 = (s + 1) + 1 by ring)
  have c := h.adj' (show s + 3 = (s + 2) + 1 by ring)
  have d := h.adj' (show s + 4 = (s + 3) + 1 by ring)
  rw [e] at d
  exact hA.sq a b c d (h.nb' (by ring)).symm (h.nb' (show s + 3 = s + 1 + 2 by ring)).symm

/-- Different places at distance at most 4. -/
theorem Wlk.ne_near (hA : Gir A) {w : ℤ → V} (h : Wlk A w) {s t : ℤ} (h1 : s < t) (h2 : t ≤ s + 4) : w t ≠ w s := by
  have : t = s + 1 ∨ t = s + 2 ∨ t = s + 3 ∨ t = s + 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact (hA.ne (h.adj s)).symm
  · exact h.nb s
  · exact h.ne3 hA s
  · exact h.ne4 hA s

/-- Closed walks have length at least 5. -/
theorem Cyc.five (hA : Gir A) {n : ℤ} {w : ℤ → V} (h : Cyc A n w) (hn : 0 < n) : 5 ≤ n := by
  by_contra hlt
  exact h.toWlk.ne_near hA (s := 0) (t := 0 + n) (by omega) (by omega) (h.per 0)

/-- Closed walks of length at most 8 do not visit a vertex twice. -/
theorem Cyc.inj (hA : Gir A) {n : ℤ} {w : ℤ → V} (h : Cyc A n w) (hn : n ≤ 8) {s t : ℤ} (h1 : s < t)
    (h2 : t < s + n) : w t ≠ w s := by
  by_cases h4 : t ≤ s + 4
  · exact h.toWlk.ne_near hA h1 h4
  · rw [← h.per s]
    exact (h.toWlk.ne_near hA (s := t) (t := s + n) (by omega) (by omega)).symm

/-- Two closed walks along one edge, on its two sides. -/
structure Two2 (A : V → V → Prop) (n m : ℤ) (w v : ℤ → V) : Prop where
  hw : Cyc A n w
  hv : Cyc A m v
  e0 : w 0 = v 0
  e1 : w 1 = v 1
  e2 : w 2 ≠ v 2
  e3 : w (-1) ≠ v (-1)

/-- The same two walks, read from the other end of the edge. -/
theorem Two2.flip (hA : Gir A) {n m : ℤ} {w v : ℤ → V} (h : Two2 A n m w v) :
    Two2 A n m (fun t => w (1 - t)) (fun t => v (1 - t)) :=
  ⟨h.hw.back hA 1, h.hv.back hA 1, by simpa using h.e1, by simpa using h.e0, by simpa using h.e3,
    by simpa using h.e2⟩

/-- The four short cycles that a common vertex would give. -/
theorem Two2.bounds (hA : Gir A) {n m : ℤ} {w v : ℤ → V} (h : Two2 A n m w v) {i j : ℤ} (hi : 2 ≤ i) (hi' : i < n)
    (hj : 2 ≤ j) (hj' : j < m) (e : w i = v j) :
    5 ≤ (n - i) + (m - j) ∧ 7 ≤ i + j ∧ 5 ≤ i + (m - j) ∧ 5 ≤ j + (n - i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hlt
    refine meet hA (h.hw.toWlk.back hA 0) (h.hv.toWlk.back hA 0) (by simpa using h.e0) (by simpa using h.e3)
      (p := n - i) (q := m - j) (by omega) (by omega) (by omega) ?_
    have a : w (0 - (n - i)) = w i := (h.hw.per' (by ring)).symm
    have b : v (0 - (m - j)) = v j := (h.hv.per' (by ring)).symm
    simp only [a, b, e]
  · by_contra hlt
    refine meet hA (h.hw.toWlk.shift 1) (h.hv.toWlk.shift 1) (by simpa using h.e1) (by simpa using h.e2)
      (p := i - 1) (q := j - 1) (by omega) (by omega) (by omega) ?_
    simp only [add_sub_cancel, e]
  · by_contra hlt
    refine meet hA (h.hw.toWlk.shift 1) (h.hv.toWlk.back hA 1) (by simpa using h.e1) ?_
      (p := i - 1) (q := 1 + (m - j)) (by omega) (by omega) (by omega) ?_
    · have := h.hw.nb 0
      simp only [zero_add] at this
      simp only [sub_self, ← h.e0]
      norm_num
      exact this
    · have b : v (1 - (1 + (m - j))) = v j := (h.hv.per' (by ring)).symm
      simp only [add_sub_cancel, b, e]
  · by_contra hlt
    refine meet hA (h.hv.toWlk.shift 1) (h.hw.toWlk.back hA 1) (by simpa using h.e1.symm) ?_
      (p := j - 1) (q := 1 + (n - i)) (by omega) (by omega) (by omega) ?_
    · have := h.hv.nb 0
      simp only [zero_add] at this
      simp only [sub_self, h.e0]
      norm_num
      exact this
    · have b : w (1 - (1 + (n - i))) = w i := (h.hw.per' (by ring)).symm
      simp only [add_sub_cancel, b, e]

/-- A common vertex comes with a common edge. -/
theorem Two2.next (hA : Gir A) {n m : ℤ} {w v : ℤ → V} (h : Two2 A n m w v) (hn : n ≤ 8) (hm : m ≤ 8)
    {i j : ℤ} (hi : 2 ≤ i) (hi' : i < n) (hj : 2 ≤ j) (hj' : j < m) (e : w i = v j) :
    ∃ i' j', w i' = v j' ∧ 2 ≤ i' ∧ i' < n ∧ 2 ≤ j' ∧ j' < m ∧ (i' = i + 1 ∨ i' = i - 1) ∧ (j' = j + 1 ∨ j' = j - 1) := by
  have a1 : A (w i) (w (i + 1)) := h.hw.adj i
  have a2 : A (w i) (w (i - 1)) := hA.symm (h.hw.toWlk.adj' (by ring))
  have b1 : A (w i) (v (j + 1)) := e ▸ h.hv.adj j
  have b2 : A (w i) (v (j - 1)) := e ▸ hA.symm (h.hv.toWlk.adj' (by ring))
  have a3 : w (i + 1) ≠ w (i - 1) := h.hw.toWlk.nb' (by ring)
  have b3 : v (j + 1) ≠ v (j - 1) := h.hv.toWlk.nb' (by ring)
  have key : ∀ i' j', w i' = v j' → (i' = i + 1 ∨ i' = i - 1) → (j' = j + 1 ∨ j' = j - 1) →
      ∃ i' j', w i' = v j' ∧ 2 ≤ i' ∧ i' < n ∧ 2 ≤ j' ∧ j' < m ∧ (i' = i + 1 ∨ i' = i - 1) ∧
        (j' = j + 1 ∨ j' = j - 1) := by
    intro i' j' e' h1 h2
    have wn : w n = w 0 := h.hw.per' (by ring)
    have vm : v m = v 0 := h.hv.per' (by ring)
    have c1 : i' ≠ 1 := by
      rintro rfl
      rw [h.e1] at e'
      by_cases hj1 : j' = 1
      · have : i = 2 := by omega
        have : j = 2 := by omega
        subst i j
        exact h.e2 e
      · exact h.hv.inj hA hm (s := 1) (t := j') (by omega) (by omega) e'.symm
    have c2 : i' ≠ n := by
      rintro rfl
      rw [wn, h.e0] at e'
      by_cases hj1 : j' = m
      · have h3 : i = i' - 1 := by omega
        have h4 : j = m - 1 := by omega
        apply h.e3
        have p1 : w i = w (-1) := h.hw.per' (by omega)
        have p2 : v j = v (-1) := h.hv.per' (by omega)
        rw [← p1, ← p2, e]
      · exact h.hv.inj hA hm (s := 0) (t := j') (by omega) (by omega) e'.symm
    have c3 : j' ≠ 1 := by
      rintro rfl
      rw [← h.e1] at e'
      exact h.hw.inj hA hn (s := 1) (t := i') (by omega) (by omega) e'
    have c4 : j' ≠ m := by
      rintro rfl
      rw [vm, ← h.e0] at e'
      exact h.hw.inj hA hn (s := 0) (t := i') (by omega) (by omega) e'
    exact ⟨i', j', e', by omega, by omega, by omega, by omega, h1, h2⟩
  rcases hA.deg a1 a2 b1 b2 a3 b3 with h' | h' | h' | h'
  · exact key _ _ h' (Or.inl rfl) (Or.inl rfl)
  · exact key _ _ h' (Or.inl rfl) (Or.inr rfl)
  · exact key _ _ h' (Or.inr rfl) (Or.inl rfl)
  · exact key _ _ h' (Or.inr rfl) (Or.inr rfl)

/-- Lengths 5-5, 5-6 and 5-7: nothing in common but the edge. -/
theorem Two2.apart (hA : Gir A) {n m : ℤ} {w v : ℤ → V} (h : Two2 A n m w v)
    (hnm : n + m ≤ 11 ∧ n ≤ 8 ∧ m ≤ 8 ∨ n = 5 ∧ m = 7)
    {i j : ℤ} (hi : 2 ≤ i) (hi' : i < n) (hj : 2 ≤ j) (hj' : j < m) : w i ≠ v j := by
  intro e
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds hA hi hi' hj hj' e
  obtain ⟨i', j', e', c1, c2, c3, c4, c5, c6⟩ := h.next hA (by omega) (by omega) hi hi' hj hj' e
  obtain ⟨d1, d2, d3, d4⟩ := h.bounds hA c1 c2 c3 c4 e'
  omega

/-- Lengths 6-6: at most the common edge in the middle. -/
theorem Two2.apart66 (hA : Gir A) {w v : ℤ → V} (h : Two2 A 6 6 w v) (hZ : ¬ (w 3 = v 4 ∧ w 4 = v 3))
    {i j : ℤ} (hi : 2 ≤ i) (hi' : i < 6) (hj : 2 ≤ j) (hj' : j < 6) : w i ≠ v j := by
  intro e
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds hA hi hi' hj hj' e
  obtain ⟨i', j', e', c1, c2, c3, c4, c5, c6⟩ := h.next hA (by omega) (by omega) hi hi' hj hj' e
  obtain ⟨d1, d2, d3, d4⟩ := h.bounds hA c1 c2 c3 c4 e'
  have : (i = 3 ∧ j = 4 ∧ i' = 4 ∧ j' = 3) ∨ (i = 4 ∧ j = 3 ∧ i' = 3 ∧ j' = 4) := by omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact hZ ⟨e, e'⟩
  · exact hZ ⟨e', e⟩

/-- Lengths 6-7: at most a common edge opposite to the first one. -/
theorem Two2.apart67 (hA : Gir A) {w v : ℤ → V} (h : Two2 A 6 7 w v) (hZ : ¬ (w 3 = v 4 ∧ w 4 = v 3))
    (hZ' : ¬ (w 3 = v 5 ∧ w 4 = v 4))
    {i j : ℤ} (hi : 2 ≤ i) (hi' : i < 6) (hj : 2 ≤ j) (hj' : j < 7) : w i ≠ v j := by
  intro e
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds hA hi hi' hj hj' e
  obtain ⟨i', j', e', c1, c2, c3, c4, c5, c6⟩ := h.next hA (by omega) (by omega) hi hi' hj hj' e
  obtain ⟨d1, d2, d3, d4⟩ := h.bounds hA c1 c2 c3 c4 e'
  have : (i = 3 ∧ j = 4 ∧ i' = 4 ∧ j' = 3) ∨ (i = 4 ∧ j = 3 ∧ i' = 3 ∧ j' = 4) ∨
      (i = 3 ∧ j = 5 ∧ i' = 4 ∧ j' = 4) ∨ (i = 4 ∧ j = 4 ∧ i' = 3 ∧ j' = 5) := by omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact hZ ⟨e, e'⟩
  · exact hZ ⟨e', e⟩
  · exact hZ' ⟨e, e'⟩
  · exact hZ' ⟨e', e⟩

end BFS
