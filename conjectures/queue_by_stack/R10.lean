import conjectures.queue_by_stack.R10e

/-!
Estimate (10) of the sublist estimates of the written proof: `Toolkit → Section3 → Section4 → R9 → R10`.

The files `R10a` … `R10e` hold the helpers: `R10c.pointwise` is the computation of section 6
for one scale `a`, frequency `r` and residue `s`; `R10e.averaged` is its average. This file
chooses the clipping level `M`, the AM-GM parameter `δ` and the threshold `m₀`.
-/

namespace QueueByStack.Analysis

open Finset

namespace R10

/-- The bound of `R9`, specialised to `P = labP`, `D = labD`, `F = labF`. -/
theorem r9_inst (C₉ : ℝ) (h9 : ∀ (m : ℕ) (Y : Pt m → ℕ) (α β γ : Type) [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (P : Pt m → α) (D : Pt m → β) (F : Pt m → γ)
    (u v : Pt m → ℂ),
    Function.Injective Y →
    (∀ x y, F x = F y → P x = P y) →
    (∀ x y z, F x = F z → P y = P x → Y x ≤ Y y → Y y ≤ Y z → F y = F x) →
    (∀ x y, F x = F y → u x = u y) → (∀ x y, F x = F y → v x = v y) →
    (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) →
      ‖inner v fun x => J Y (fun y => (P y, D y)) u x - J Y P u x‖ ≤
        C₉ * Real.sqrt (dep P D F))
    {m K : ℕ} (Y : Pt m → ℕ) (hY : Function.Injective Y) (a : ℕ) (s : Pt m)
    (Cs : Pt m → Fin K) (u v : Pt m → ℂ)
    (hu : ∀ x y, labF Y a x = labF Y a y → u x = u y)
    (hv : ∀ x y, labF Y a x = labF Y a y → v x = v y)
    (hub : ∀ x, ‖u x‖ ≤ 1) (hvb : ∀ x, ‖v x‖ ≤ 1) :
    ‖inner v fun x => J Y (labPD Y a s Cs) u x - J Y (labP Y a) u x‖ ≤
      max C₉ 0 * Real.sqrt (dep (labP Y a) (labD a s Cs) (labF Y a)) := by
  have h := h9 m Y (ℕ × ℕ) (Fin K × ℕ) (ℕ × ℕ) (labP Y a) (labD a s Cs) (labF Y a) u v hY
    (R10c.labF_refines_labP Y a) (R10c.labF_interval Y a) hu hv hub hvb
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

end R10

theorem r10_of_rungs : Toolkit → Section3 → Section4 → R9 → R10 := by
  rintro ⟨hJ, C₄, h4⟩ ⟨_, h3b, h3c, _⟩ ⟨h6a, h6b, h6c, h6d⟩ ⟨C₉, h9⟩
  intro c ε hε
  set C₄' := max C₄ 0 with hC₄'
  set C₉' := max C₉ 0 with hC₉'
  have hC₄'0 : 0 ≤ C₄' := le_max_right _ _
  have hC₉'0 : 0 ≤ C₉' := le_max_right _ _
  set M := max 1 (16 * Real.sqrt C₄' / ε) with hMdef
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  set B := 6 + M * C₉' with hB
  have hMC : 0 ≤ M * C₉' := mul_nonneg hM0.le hC₉'0
  have hB0 : 0 < B := by linarith
  set δ := ε / (4 * B) with hδdef
  have hδ : 0 < δ := by positivity
  set η := min (ε / 4) (ε * δ / (4 * B)) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨m1, hm1⟩ := h6c c η hη
  obtain ⟨m2, hm2⟩ := h6a c η hη
  obtain ⟨m3, hm3⟩ := h3b c η hη
  obtain ⟨m4, hm4⟩ := h6d c η hη
  obtain ⟨m5, hm5⟩ := h6b c η hη
  obtain ⟨m6, hm6⟩ := h3c c η hη
  refine ⟨max m1 (max m2 (max m3 (max m4 (max m5 m6)))), ?_⟩
  intro m hm S Y C hC
  simp only [max_le_iff] at hm
  have hY := hC.rank_injective
  have q1 := hm1 m hm.1 S Y C hC
  have q2 := hm2 m hm.2.1 S Y C hC
  have q3 := hm3 m hm.2.2.1 S Y C hC
  have q4 := hm4 m hm.2.2.2.1 S Y C hC
  have q5 := hm5 m hm.2.2.2.2.1 S Y C hC
  have q6 := hm6 m hm.2.2.2.2.2 S Y C hC
  have h4' : ∀ a r, normFour (J Y (labA a) (chi (m := m) r)) ≤ C₄' := by
    intro a r
    have := h4 m Y ℕ (labA a) (chi r) hY
    rw [R10a.normFour_chi, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hav := R10e.averaged hJ S Y C hY C₄' C₉' M δ hM hδ hC₉'0 h4'
    (fun a i u v hu hv hub hvb => R10.r9_inst C₉ h9 Y hY a (S i) (C i) u v hu hv hub hvb)
  -- arithmetic
  have hd : 0 ≤ 1 / δ := by positivity
  have hsum : avgAR m (fun a r =>
          normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x)
        + 2 * avgAR m (fun a r => normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
        + 2 * avgAR m (fun a r => normSq fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x)
        + avgAR m (fun a r => avgS fun i => normSq fun x =>
            J Y (labAD a (S i) (C i)) (chi r) x - J Y (labPD Y a (S i) (C i)) (chi r) x)
        + M * C₉' * avgA m (fun a => avgS fun i =>
            dep (labP Y a) (labD a (S i) (C i)) (labF Y a)) ≤ B * η := by
    have := mul_le_mul_of_nonneg_left q6 hMC
    rw [hB]; linarith
  have hBη : 1 / δ * (B * η) ≤ ε / 4 := by
    have hη2 : η ≤ ε * δ / (4 * B) := min_le_right _ _
    have : B * η ≤ ε * δ / 4 := by
      have := mul_le_mul_of_nonneg_left hη2 hB0.le
      calc B * η ≤ B * (ε * δ / (4 * B)) := this
        _ = ε * δ / 4 := by field_simp
    calc 1 / δ * (B * η) ≤ 1 / δ * (ε * δ / 4) := mul_le_mul_of_nonneg_left this hd
      _ = ε / 4 := by field_simp
  have hK1 : 6 * δ + M * C₉' * δ = ε / 4 := by
    have : 6 * δ + M * C₉' * δ = B * δ := by rw [hB]; ring
    rw [this, hδdef]; field_simp
  have hK2 : 4 * (Real.sqrt C₄' / M) ≤ ε / 4 := by
    have h1 : 16 * Real.sqrt C₄' / ε ≤ M := le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    rw [mul_div_assoc', div_le_iff₀ hM0]
    linarith
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hfin := mul_le_mul_of_nonneg_left hsum hd
  linarith

end QueueByStack.Analysis
