import conjectures.tree_drawing_area.Subdiv

/-! Section 2.3 of PROOF.md: a box is cut into triangles by Euclid's algorithm. -/

namespace TreeDrawingArea

variable {V : Type*}

def CHost (V : Type*) (L : List (ℝ × ℝ)) (P Q : ℕ) (α β : ℝ) : Prop :=
  ∀ (a : V) (F : List (List (Tr V) × (ℝ × ℝ))), Fits a F L →
    (a :: vsF (F.flatMap Prod.fst)).Nodup → ConeOK a (F.flatMap Prod.fst) P Q α β

theorem CHost.shear {L : List (ℝ × ℝ)} {P Q : ℕ} {α β : ℝ} (h : CHost V L P Q (α + β) β) :
    CHost V L P (Q + P) α β := by
  intro a F hF hn
  obtain ⟨f, h1, h2, h3⟩ := h a F hF hn
  refine ⟨fun u => aff 1 0 1 1 0 0 (f u), by simp [aff, h1], ?_, h3.map 1 0 1 1 0 0 (by norm_num)⟩
  intro u hu
  obtain ⟨k1, k2, k3, k4⟩ := h2 u hu
  simp only [aff]
  refine ⟨by omega, by omega, by push_cast; nlinarith, ?_⟩
  push_cast; linarith

theorem CHost.split {L : List (ℝ × ℝ)} {P Q : ℕ} {α β : ℝ} (hP : 0 < P)
    (h : CHost V L P Q α (α + β)) : CHost V (L ++ [(α + β, β)]) (P + Q) Q α β := by
  intro a F hF hn
  obtain ⟨F1, F2, rfl, k1, k2⟩ := hF.append
  rw [List.flatMap_append] at hn ⊢
  obtain ⟨n1, n2, _⟩ := nodup_star_append hn
  obtain ⟨f1, a1, b1, c1⟩ := h a F1 k1 n1
  obtain ⟨f2, a2, b2, c2⟩ := Host.self (α + β) β a F2 k2 n2
  have m1 := c1.map 1 1 0 1 0 0 (by norm_num)
  have m2 := c2.map 1 0 1 1 0 0 (by norm_num)
  obtain ⟨f, ha, e1, e2, hp⟩ := glue_cones hn (f1 := fun u => aff 1 1 0 1 0 0 (f1 u))
    (f2 := fun u => aff 1 0 1 1 0 0 (f2 u)) (by simp [aff, a1]) (by simp [aff, a2]) m1 m2 1 (-1)
    (by
      intro u hu
      have : (1 : ℝ) ≤ (f1 u).1 := by exact_mod_cast (b1 u hu).1
      simp only [aff]; push_cast; linarith)
    (by
      intro u hu
      have : (1 : ℝ) ≤ (f2 u).2 := by exact_mod_cast (b2 u hu).2.1
      simp only [aff]; push_cast; linarith)
  refine ⟨f, ha, ?_, hp⟩
  intro u hu
  rw [vsF_append, List.mem_append] at hu
  rcases hu with hu | hu
  · obtain ⟨k1, k2, k3, k4⟩ := b1 u hu
    rw [e1 u hu]
    simp only [aff]
    refine ⟨by omega, by omega, by push_cast; nlinarith, ?_⟩
    push_cast; linarith
  · obtain ⟨k1, k2, k3⟩ := b2 u hu
    rw [e2 u hu]
    simp only [aff]
    have hP' : (0 : ℤ) < P := by exact_mod_cast hP
    have hQ' : (0 : ℤ) ≤ Q := by positivity
    refine ⟨by omega, by omega, ?_, ?_⟩
    · push_cast
      have h1 : (0:ℤ) < P * (f2 u).1 := by positivity
      have h2 : (0:ℤ) < P * (f2 u).2 := by positivity
      have h3 : (0:ℤ) ≤ Q * (f2 u).2 := by positivity
      nlinarith
    · push_cast; linarith

theorem cone_cut (V : Type*) {φ : ℝ} : ∀ (n P Q : ℕ) (α β : ℝ), P + Q ≤ n → 0 < P + Q →
    0 < β → β ≤ φ → 0 < α * P + β * Q → α * P + β * Q ≤ φ →
    ∃ L : List (ℝ × ℝ), (∀ p ∈ L, 0 < p.1 ∧ p.1 ≤ φ ∧ 0 < p.2 ∧ p.2 ≤ φ) ∧
      arL L = P / (2 * (α * P + β * Q) * β) ∧ CHost V L P Q α β := by
  intro n
  induction n with
  | zero => intro P Q α β h h'; omega
  | succ n ih =>
    intro P Q α β hn h0 hβ hβ' hF hF'
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · refine ⟨[], by simp, by simp, ?_⟩
      intro a F hF _
      have : F = [] := by simpa using hF.1
      subst this
      exact ⟨fun _ => (0, 0), rfl, by simp, Pl.single⟩
    have hPR : (0 : ℝ) < P := by exact_mod_cast hP
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simp only [Nat.cast_zero, mul_zero, add_zero] at hF hF' ⊢
      have hα : 0 < α := pos_of_mul_pos_left hF hPR.le
      refine ⟨[(α, β)], ?_, ?_, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨hα, by nlinarith, hβ, hβ'⟩
      · simp only [arL_cons, arL_nil, ar]; field_simp; ring
      · intro a F hF hn
        obtain ⟨f, h1, h2, h3⟩ := Host.self α β a F hF hn
        refine ⟨f, h1, fun u hu => ?_, h3⟩
        obtain ⟨k1, k2, k3⟩ := h2 u hu
        have : (0 : ℤ) < P := by exact_mod_cast hP
        exact ⟨k1, k2, by simp only [Nat.cast_zero, zero_mul]; positivity, k3⟩
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    by_cases hPQ : P ≤ Q
    · obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le' hPQ
      push_cast at hF hF' ⊢
      have e : (α + β) * P + β * R = α * P + β * (R + P) := by ring
      obtain ⟨L, h1, h2, h3⟩ := ih P R (α + β) β (by omega) (by omega) hβ hβ' (by rw [e]; exact hF)
        (by rw [e]; exact hF')
      exact ⟨L, h1, by rw [h2, e], h3.shear⟩
    · obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_le hPQ)
      have hR : 0 < R := by omega
      have hRR : (0 : ℝ) < R := by exact_mod_cast hR
      push_cast at hF hF' hPR hP1 ⊢
      have hs : 0 < α + β := by
        have : 0 < (R + Q) * (α + β) := by nlinarith [mul_pos hRR hβ]
        exact pos_of_mul_pos_right this hPR.le
      have hφ : 0 < φ := lt_of_lt_of_le hβ hβ'
      have hs' : α + β ≤ φ := by
        have : (R + Q) * (α + β) ≤ (R + Q) * φ := by
          have := mul_le_mul_of_nonneg_left hβ' hRR.le
          nlinarith
        exact le_of_mul_le_mul_left this hPR
      have e : α * R + (α + β) * Q = α * (R + Q) + β * Q := by ring
      obtain ⟨L, h1, h2, h3⟩ := ih R Q α (α + β) (by omega) (by omega) hs hs' (by rw [e]; exact hF)
        (by rw [e]; exact hF')
      refine ⟨L ++ [(α + β, β)], ?_, ?_, h3.split hR⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact h1 p hp
        · rw [List.mem_singleton.1 hp]; exact ⟨hs, hs', hβ, hβ'⟩
      · rw [arL_append, h2, e]
        simp only [arL_cons, arL_nil, ar]
        obtain ⟨T, hT⟩ : ∃ T, T = α * (R + Q) + β * Q := ⟨_, rfl⟩
        rw [← hT] at hF ⊢
        have hsn : α + β ≠ 0 := hs.ne'
        field_simp
        rw [hT]
        ring

/-- `F` in the boxes -/
def BHost (V : Type*) (L : List (ℝ × ℝ)) (l d : ℕ) : Prop :=
  ∀ (a : V) (F : List (List (Tr V) × (ℝ × ℝ))), Fits a F L →
    (a :: vsF (F.flatMap Prod.fst)).Nodup → BoxOK a (F.flatMap Prod.fst) l d

/-- 2.3 -/
theorem box_cut (V : Type*) {g P Q l d : ℕ} (hg : 0 < g) (hP : 0 < P) (hQ : 0 < Q)
    (hl : P * g ≤ l) (hd : Q * g ≤ d) :
    ∃ L : List (ℝ × ℝ), (∀ p ∈ L, 0 < p.1 ∧ p.1 ≤ 1 / g ∧ 0 < p.2 ∧ p.2 ≤ 1 / g) ∧
      arL L = P * Q * g ^ 2 ∧ BHost V L l d := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have key : ∀ P Q : ℕ, 0 < P → 0 < Q → ∃ L : List (ℝ × ℝ),
      (∀ p ∈ L, 0 < p.1 ∧ p.1 ≤ 1 / (g : ℝ) ∧ 0 < p.2 ∧ p.2 ≤ 1 / (g : ℝ)) ∧
      arL L = P * Q * g ^ 2 / 2 ∧ CHost V L P Q 0 (1 / (Q * g)) := by
    intro P Q hP hQ
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have e : 0 * (P : ℝ) + 1 / (Q * g) * Q = 1 / g := by field_simp; ring
    obtain ⟨L, h1, h2, h3⟩ := cone_cut V (φ := 1 / (g : ℝ)) (P + Q) P Q 0 (1 / (Q * g)) le_rfl
      (by omega) (by positivity) (one_div_le_one_div_of_le hgR (by nlinarith))
      (by rw [e]; positivity) (by rw [e])
    refine ⟨L, h1, ?_, h3⟩
    rw [h2, e]; field_simp
  obtain ⟨L1, a1, b1, c1⟩ := key P Q hP hQ
  obtain ⟨L2, a2, b2, c2⟩ := key Q P hQ hP
  -- coordinates of points of the upper cone
  have inbox : ∀ (P Q : ℕ), 0 < Q → ∀ x y : ℤ, (Q : ℤ) * x < P * y →
      (0 : ℝ) * x + 1 / (Q * g) * y ≤ 1 → y ≤ Q * g ∧ x ≤ P * g := by
    intro P Q hQ x y h1 h2
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hy : (y : ℝ) ≤ Q * g := by
      have : 1 / (Q * (g : ℝ)) * y = y / (Q * g) := by ring
      rw [zero_mul, zero_add, this, div_le_one (by positivity)] at h2
      exact h2
    have hy' : y ≤ Q * g := by exact_mod_cast hy
    refine ⟨hy', ?_⟩
    have hQZ : (0 : ℤ) < Q := by exact_mod_cast hQ
    have : (Q : ℤ) * x < Q * (P * g) := by
      have := mul_le_mul_of_nonneg_left hy' (by positivity : (0 : ℤ) ≤ P)
      nlinarith
    exact (lt_of_mul_lt_mul_left this hQZ.le).le
  have hlZ : (P : ℤ) * g ≤ l := by exact_mod_cast hl
  have hdZ : (Q : ℤ) * g ≤ d := by exact_mod_cast hd
  refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact a1 p hp
    · exact a2 p hp
  · rw [arL_append, b1, b2]; ring
  · intro a F hF hn
    obtain ⟨F1, F2, rfl, k1, k2⟩ := hF.append
    rw [List.flatMap_append] at hn ⊢
    obtain ⟨n1, n2, _⟩ := nodup_star_append hn
    obtain ⟨f1, q1, r1, s1⟩ := c1 a F1 k1 n1
    obtain ⟨f2, q2, r2, s2⟩ := c2 a F2 k2 n2
    have m2 := s2.map 0 1 1 0 0 0 (by norm_num)
    obtain ⟨f, ha, e1, e2, hp⟩ := glue_cones hn (f1 := f1)
      (f2 := fun u => aff 0 1 1 0 0 0 (f2 u)) q1 (by simp [aff, q2]) s1 m2 (-(Q : ℝ)) P
      (by
        intro u hu
        have : (Q : ℝ) * (f1 u).1 < P * (f1 u).2 := by exact_mod_cast (r1 u hu).2.2.1
        linarith)
      (by
        intro u hu
        have : (P : ℝ) * (f2 u).1 < Q * (f2 u).2 := by exact_mod_cast (r2 u hu).2.2.1
        simp only [aff]; push_cast; linarith)
    refine ⟨f, ha, ?_, hp⟩
    intro u hu
    rw [vsF_append, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨t1, t2, t3, t4⟩ := r1 u hu
      have := inbox P Q hQ _ _ t3 t4
      rw [e1 u hu]
      refine ⟨t1, by omega, t2, by omega⟩
    · obtain ⟨t1, t2, t3, t4⟩ := r2 u hu
      have := inbox Q P hP _ _ t3 t4
      rw [e2 u hu]
      simp only [aff]
      refine ⟨by omega, by omega, by omega, by omega⟩

end TreeDrawingArea
