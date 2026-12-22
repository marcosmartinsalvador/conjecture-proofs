import conjectures.tree_drawing_area.Tri

/-! Section 2 of PROOF.md: subdivision of a triangle (2.2), and of a box (2.3). A triangle is given by the
pair `(α, β)`, the inverses of its legs; its area is `1 / (2 α β)`. -/

namespace TreeDrawingArea

variable {V : Type*}

noncomputable def ar (p : ℝ × ℝ) : ℝ := 1 / (2 * p.1 * p.2)

noncomputable def arL (L : List (ℝ × ℝ)) : ℝ := (L.map ar).sum

@[simp] theorem arL_nil : arL [] = 0 := by simp [arL]
@[simp] theorem arL_cons (p L) : arL (p :: L) = ar p + arL L := by simp [arL]
@[simp] theorem arL_append (L L') : arL (L ++ L') = arL L + arL L' := by simp [arL]

/-- `F` puts a forest into every triangle of the list `L` -/
def Fits (a : V) (F : List (List (Tr V) × (ℝ × ℝ))) (L : List (ℝ × ℝ)) : Prop :=
  F.map Prod.snd = L ∧ ∀ x ∈ F, TriOK a x.1 x.2.1 x.2.2

/-- the triangles of `L` can be cut out of the triangle `(α, β)` -/
def Host (V : Type*) (L : List (ℝ × ℝ)) (α β : ℝ) : Prop :=
  ∀ (a : V) (F : List (List (Tr V) × (ℝ × ℝ))), Fits a F L →
    (a :: vsF (F.flatMap Prod.fst)).Nodup → TriOK a (F.flatMap Prod.fst) α β

theorem Fits.append {a : V} {F : List (List (Tr V) × (ℝ × ℝ))} {L L' : List (ℝ × ℝ)}
    (h : Fits a F (L ++ L')) : ∃ F1 F2, F = F1 ++ F2 ∧ Fits a F1 L ∧ Fits a F2 L' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨F1, F2, rfl, h3, h4⟩ := List.map_eq_append_iff.1 h1
  exact ⟨F1, F2, rfl, ⟨h3, fun x hx => h2 x (by simp [hx])⟩, ⟨h4, fun x hx => h2 x (by simp [hx])⟩⟩

theorem Host.self (α β : ℝ) : Host V [(α, β)] α β := by
  intro a F hF _
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 h1
  have := h2 x (by simp)
  rw [hx] at this
  simpa using this

theorem Host.nil (α β : ℝ) : Host V [] α β := by
  intro a F hF _
  have : F = [] := by simpa using hF.1
  subst this
  exact TriOK.nil a α β

theorem Host.split {L L' : List (ℝ × ℝ)} {α β : ℝ} (h1 : Host V L α (α + β))
    (h2 : Host V L' (α + β) β) : Host V (L ++ L') α β := by
  intro a F hF hn
  obtain ⟨F1, F2, rfl, k1, k2⟩ := hF.append
  rw [List.flatMap_append] at hn ⊢
  obtain ⟨n1, n2, _⟩ := nodup_star_append hn
  exact TriOK.split hn (h1 a F1 k1 n1) (h2 a F2 k2 n2)

/-- the bound for the lost area -/
noncomputable def Vb (D φ α β : ℝ) : ℝ :=
  if α < φ then (if β < φ then 2 * D * φ / (α * β) else D / α) else (if β < φ then D / β else 0)

theorem Vb_split {D φ α β : ℝ} (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β) :
    Vb D φ α (α + β) + Vb D φ (α + β) β ≤ Vb D φ α β := by
  have hs : 0 < α + β := by linarith
  unfold Vb
  by_cases h1 : α < φ <;> by_cases h2 : β < φ <;> by_cases h3 : α + β < φ <;>
    simp only [h1, h2, h3, ite_true, ite_false]
  · apply le_of_eq; field_simp; ring
  · have : D / α + D / β = D * (α + β) / (α * β) := by field_simp; ring
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  · linarith
  · simp
  · linarith
  · simp
  · linarith
  · simp

theorem subdivide_aux {D K : ℝ} (hD : 0 < D) (hK : 4 ≤ K) {m : ℝ} (hm : 0 < m) :
    ∀ (n : ℕ) (α β : ℝ), m ≤ α → m ≤ β → α ≤ 1 / D → β ≤ 1 / D → 1 / D - (α + β) ≤ n * m →
      ∃ L : List (ℝ × ℝ), (∀ p ∈ L, 1 / (D * K) ≤ p.1 ∧ p.1 ≤ 1 / D ∧ 1 / (D * K) ≤ p.2 ∧ p.2 ≤ 1 / D) ∧
        1 / (2 * α * β) - Vb D (1 / (D * K)) α β ≤ arL L ∧ Host V L α β := by
  have hφ : 1 / (D * K) ≤ 1 / D / 4 := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hDi : 0 < 1 / D := by positivity
  -- the final triangles
  have final : ∀ α β : ℝ, m ≤ α → m ≤ β → α ≤ 1 / D → β ≤ 1 / D → 1 / D ≤ α + β →
      ∃ L : List (ℝ × ℝ), (∀ p ∈ L, 1 / (D * K) ≤ p.1 ∧ p.1 ≤ 1 / D ∧ 1 / (D * K) ≤ p.2 ∧ p.2 ≤ 1 / D) ∧
        1 / (2 * α * β) - Vb D (1 / (D * K)) α β ≤ arL L ∧ Host V L α β := by
    intro α β h1 h2 h3 h4 h5
    have hα : 0 < α := by linarith
    have hβ : 0 < β := by linarith
    have key : ∀ x y : ℝ, 0 < x → 0 < y → 1 / D / 2 ≤ y → 1 / (2 * x * y) ≤ D / x := by
      intro x y hx hy h
      rw [div_le_div_iff₀ (by positivity) hx]
      have : 1 ≤ 2 * D * y := by
        have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2 * D)
        have e : 2 * D * (1 / D / 2) = 1 := by field_simp
        linarith
      nlinarith
    by_cases k1 : α < 1 / (D * K)
    · refine ⟨[], by simp, ?_, Host.nil _ _⟩
      have k2 : ¬ β < 1 / (D * K) := by intro h; linarith
      have := key α β hα hβ (by linarith)
      simp only [Vb, k1, k2, ite_true, ite_false, arL_nil]
      linarith
    · by_cases k2 : β < 1 / (D * K)
      · refine ⟨[], by simp, ?_, Host.nil _ _⟩
        have := key β α hβ hα (by linarith)
        simp only [Vb, k1, k2, ite_true, ite_false, arL_nil]
        have e : 1 / (2 * α * β) = 1 / (2 * β * α) := by ring_nf
        linarith
      · refine ⟨[(α, β)], ?_, ?_, Host.self _ _⟩
        · simp only [List.mem_singleton, forall_eq]
          exact ⟨not_lt.1 k1, h3, not_lt.1 k2, h4⟩
        · simp only [Vb, k1, k2, ite_false, arL_cons, arL_nil, ar]
          linarith
  intro n
  induction n with
  | zero =>
    intro α β h1 h2 h3 h4 h5
    exact final α β h1 h2 h3 h4 (by simpa using h5)
  | succ n ih =>
    intro α β h1 h2 h3 h4 h5
    by_cases h : 1 / D ≤ α + β
    · exact final α β h1 h2 h3 h4 h
    · push Not at h
      push_cast at h5
      have hα : 0 < α := by linarith
      have hβ : 0 < β := by linarith
      obtain ⟨L, a1, a2, a3⟩ := ih α (α + β) h1 (by linarith) h3 h.le (by linarith)
      obtain ⟨L', b1, b2, b3⟩ := ih (α + β) β (by linarith) h2 h.le h4 (by linarith)
      refine ⟨L ++ L', ?_, ?_, a3.split b3⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact a1 p hp
        · exact b1 p hp
      · have := Vb_split (φ := 1 / (D * K)) hD hα hβ
        have e : 1 / (2 * α * β) = 1 / (2 * α * (α + β)) + 1 / (2 * (α + β) * β) := by
          field_simp
          ring
        rw [arL_append, e]
        linarith

/-- 2.2 -/
theorem subdivide (V : Type*) {D K : ℝ} (hD : 0 < D) (hK : 4 ≤ K) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hα' : α ≤ 1 / (D * K)) (hβ' : β ≤ 1 / (D * K)) :
    ∃ L : List (ℝ × ℝ), (∀ p ∈ L, 1 / (D * K) ≤ p.1 ∧ p.1 ≤ 1 / D ∧ 1 / (D * K) ≤ p.2 ∧ p.2 ≤ 1 / D) ∧
      (1 - 4 / K) * ar (α, β) ≤ arL L ∧ Host V L α β := by
  have hφ : 1 / (D * K) ≤ 1 / D := by
    exact one_div_le_one_div_of_le hD (by nlinarith)
  obtain ⟨n, hn⟩ := exists_nat_ge ((1 / D - (α + β)) / min α β)
  have hm : 0 < min α β := lt_min hα hβ
  obtain ⟨L, h1, h2, h3⟩ := subdivide_aux (V := V) hD hK hm n α β (min_le_left _ _)
    (min_le_right _ _) (hα'.trans hφ) (hβ'.trans hφ) (by rwa [div_le_iff₀ hm] at hn)
  refine ⟨L, h1, ?_, h3⟩
  have hV : Vb D (1 / (D * K)) α β ≤ 4 / K * (1 / (2 * α * β)) := by
    have hKp : 0 < K := by linarith
    have e : 4 / K * (1 / (2 * α * β)) = 2 * D * (1 / (D * K)) / (α * β) := by field_simp; ring
    rw [e]
    have hφ0 : 0 < 1 / (D * K) := by positivity
    unfold Vb
    split_ifs with k1 k2 k2
    · exact le_rfl
    · have : β = 1 / (D * K) := le_antisymm hβ' (not_lt.1 k2)
      rw [← this]
      rw [div_le_div_iff₀ hα (by positivity)]
      nlinarith [mul_pos (mul_pos hD hα) hβ]
    · have : α = 1 / (D * K) := le_antisymm hα' (not_lt.1 k1)
      rw [← this]
      rw [div_le_div_iff₀ hβ (by positivity)]
      nlinarith [mul_pos (mul_pos hD hα) hβ]
    · positivity
  simp only [ar]
  have : (1 - 4 / K) * (1 / (2 * α * β)) = 1 / (2 * α * β) - 4 / K * (1 / (2 * α * β)) := by ring
  rw [this]; linarith

end TreeDrawingArea
