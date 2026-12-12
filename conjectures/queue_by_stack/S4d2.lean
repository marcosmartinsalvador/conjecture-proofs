import conjectures.queue_by_stack.S4d1
import conjectures.queue_by_stack.S4a2
import conjectures.queue_by_stack.Step12

/-!
# Section 4, rung R6d: `J_A f - E_F J_A f = o_{L²}(1)`

Replace `f` by `g = E_V f` (R3b; `I - E_F` and `J_A` are
contractions); apply `fvar_bound` with `W = A`, `F = F`, `V = V`, `η = 2^(m - (a + T))`:
`4 η (#V + #A) / n ≤ 4 (2K + 1) 2^(-L)`.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace S4d2

open Step3 Step10 Step11 S4a2 S4d1

/-- The deterministic error of R6d, with `K = m^c`. -/
def deltaD (m c : ℕ) : ℝ := 4 * (2 * (m : ℝ) ^ c + 1) / 2 ^ Lp m

theorem deltaD_small (c : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → deltaD m c ≤ ε := by
  obtain ⟨m₁, h₁⟩ := Step12.decay c 1 one_pos (ε / 12) (by positivity)
  obtain ⟨m₂, h₂⟩ := Step12.decay 0 1 one_pos (ε / 12) (by positivity)
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  have a1 := h₁ m (le_trans (le_max_left _ _) hm)
  have a2 := h₂ m (le_trans (le_max_right _ _) hm)
  rw [Nat.div_one] at a1 a2
  rw [pow_zero] at a2
  have e : deltaD m c = 8 * ((m : ℝ) ^ c / 2 ^ Lp m) + 4 * (1 / 2 ^ Lp m) := by
    unfold deltaD; ring
  rw [e]
  linarith

/-- The counting step: `4 η (#V + #A) / n ≤ deltaD`. -/
private theorem count_le {m c a : ℕ} {S : Fin (64 * m) → Pt m}
    {Y : Pt m → ℕ} {C : Fin (64 * m) → Pt m → Fin (m ^ c)}
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) (hL : 2 ≤ Lp m) (ha : a ≤ m - Tp m) :
    4 * ((2 ^ (m - (a + Tp m)) : ℕ) : ℝ) * (((univ.image (labV Y a)).card : ℝ) +
        (univ.image (labA (m := m) a)).card) / 2 ^ m ≤ deltaD m c := by
  obtain ⟨hTm, hL4, hTe⟩ := Step12.levels hL
  set L := Lp m with hLdef
  set e := m - (a + Tp m) with hedef
  have hme : m = e + a + L ^ 4 + L := by omega
  have hV : (univ.image (labV Y a)).card ≤ 2 * m ^ c * 2 ^ (a + L ^ 4) := by
    have := card_image_labAY_le hC a (a + L ^ 4) (by omega) (by omega)
    simpa [labV] using this
  have hA : (univ.image (labA (m := m) a)).card ≤ 2 ^ a := card_image_labA_le a (by omega)
  have hV' : ((univ.image (labV Y a)).card : ℝ) ≤ 2 * (m : ℝ) ^ c * (2 ^ a * 2 ^ (L ^ 4)) := by
    rw [← pow_add]; exact_mod_cast hV
  have hA' : ((univ.image (labA (m := m) a)).card : ℝ) ≤ 2 ^ a := by exact_mod_cast hA
  have h4 : (1 : ℝ) ≤ 2 ^ (L ^ 4) := one_le_pow₀ (by norm_num)
  have hpa : (0 : ℝ) < 2 ^ a := by positivity
  have hsum : ((univ.image (labV Y a)).card : ℝ) + (univ.image (labA (m := m) a)).card ≤
      (2 * (m : ℝ) ^ c + 1) * (2 ^ a * 2 ^ (L ^ 4)) := by
    have : (2 : ℝ) ^ a ≤ 2 ^ a * 2 ^ (L ^ 4) := le_mul_of_one_le_right hpa.le h4
    nlinarith
  unfold deltaD
  rw [← hLdef]
  have hpm : (2 : ℝ) ^ m = 2 ^ e * (2 ^ a * 2 ^ (L ^ 4)) * 2 ^ L := by
    rw [hme]; ring
  rw [hpm]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpe : (0 : ℝ) < 2 ^ e := by positivity
  have hpL : (0 : ℝ) < 2 ^ L := by positivity
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * 2 ^ e * 2 ^ L)
  nlinarith

/-- R6d for one instance and one `(a, r)`. -/
theorem r6d_det (hJ2 : JContraction) (h2 : DH2) {m c : ℕ} {S : Fin (64 * m) → Pt m}
    {Y : Pt m → ℕ} {C : Fin (64 * m) → Pt m → Fin (m ^ c)}
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) (hL : 2 ≤ Lp m)
    (a : ℕ) (ha : a ≤ m - Tp m) (r : ℕ) :
    normSq (fun x => J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x) ≤
      2 * deltaD m c + 2 * normSq (fun x => chi r x - condExp (labV Y a) (chi r) x) := by
  have hY := hC.rank_injective
  set f : Pt m → ℂ := chi r with hf
  set g : Pt m → ℂ := condExp (labV Y a) f with hg
  set u : Pt m → ℂ := fun x => f x - g x with hu
  have hJu : J Y (labA a) u = fun x => J Y (labA a) f x - J Y (labA a) g x := by
    funext x; exact J_sub Y (labA a) f g x
  have hsplit : (fun x => J Y (labA a) f x - condExp (labF Y a) (J Y (labA a) f) x) =
      fun x => (J Y (labA a) u x - condExp (labF Y a) (J Y (labA a) u) x) +
        (J Y (labA a) g x - condExp (labF Y a) (J Y (labA a) g) x) := by
    funext x
    rw [hJu, condExp_sub]
    ring
  rw [hsplit]
  refine (normSq_add_le _ _).trans ?_
  have h1 : normSq (fun x => J Y (labA a) u x - condExp (labF Y a) (J Y (labA a) u) x) ≤
      normSq u :=
    (normSq_sub_condExp_le (labF Y a) (J Y (labA a) u)).trans (hJ2 m Y ℕ (labA a) u hY)
  have h2' := fvar_bound h2 Y hY (labA a) (labF Y a) (labV Y a) (nested_A Y a (a + Tp m))
    (nested_A Y a (a + Lp m ^ 4)) (2 ^ (m - (a + Tp m)))
    (fun x => fibreCard_labAY_le Y hY a (a + Tp m) x) g
    (norm_condExp_le (labV Y a) f 1 (fun y => (norm_chi_eq r y).le))
    (fun x y h => condExp_congr (labV Y a) f h)
  have h3 := count_le hC hL ha
  push_cast at h3
  have h2'' : normSq (fun x => J Y (labA a) g x - condExp (labF Y a) (J Y (labA a) g) x) ≤
      deltaD m c := h2'.trans (by exact_mod_cast h3)
  linarith

theorem r6d (hT : Toolkit) (h2 : DH2) (h3b : R3b) : R6d := by
  intro c ε hε
  obtain ⟨m₁, h₁⟩ := h3b c (ε / 4) (by positivity)
  obtain ⟨m₂, h₂⟩ := deltaD_small c (ε / 4) (by positivity)
  obtain ⟨m₃, h₃⟩ := Step12.Lp_ge 2
  refine ⟨max m₁ (max m₂ m₃), fun m hm S Y C hC => ?_⟩
  have hm₁ : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm₂ : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm₃ : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hL := h₃ m hm₃
  have hm1 := Step12.one_le_of_two_le_Lp hL
  have hX := h₁ m hm₁ S Y C hC
  have hD := h₂ m hm₂
  simp only at hX ⊢
  have hmono : avgAR m (fun a r =>
      normSq fun x => J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x) ≤
      avgAR m (fun a r => 2 * deltaD m c +
        2 * normSq (fun x => chi r x - condExp (labV Y a) (chi r) x)) :=
    avgAR_mono_on fun a ha ρ _ => r6d_det hT.1 h2 hC hL a ha _
  rw [avgAR_add, avgAR_const hm1, avgAR_const_mul] at hmono
  linarith

end S4d2

end

end QueueByStack.Analysis
