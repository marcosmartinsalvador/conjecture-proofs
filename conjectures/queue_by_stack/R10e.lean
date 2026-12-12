import conjectures.queue_by_stack.R10d

/-!
Helper for estimate (10) of the sublist estimates of the written proof: the pointwise inequality averaged over the
scales `a`, the frequencies `r` and the residues `S i`.
-/

namespace QueueByStack.Analysis

open Finset

namespace R10e

open R10d

theorem averaged {m : ℕ} (hJ : JContraction) {K : ℕ} (S : Fin (64 * m) → Pt m) (Y : Pt m → ℕ)
    (C : Fin (64 * m) → Pt m → Fin K) (hY : Function.Injective Y)
    (C₄ C₉ M δ : ℝ) (hM : 1 ≤ M) (hδ : 0 < δ) (hC₉ : 0 ≤ C₉)
    (h4 : ∀ a r, normFour (J Y (labA a) (chi r)) ≤ C₄)
    (h9 : ∀ a (i : Fin (64 * m)) (u v : Pt m → ℂ),
      (∀ x y, labF Y a x = labF Y a y → u x = u y) →
      (∀ x y, labF Y a x = labF Y a y → v x = v y) → (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) →
      ‖inner v fun x => J Y (labPD Y a (S i) (C i)) u x - J Y (labP Y a) u x‖ ≤
        C₉ * Real.sqrt (dep (labP Y a) (labD a (S i) (C i)) (labF Y a))) :
    avgAR m (fun a r => avgS fun i =>
      normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x - J Y (labA a) (chi r) x) ≤
    (6 * δ + 4 * (Real.sqrt C₄ / M) + M * C₉ * δ) +
      avgAR m (fun a r => 1 - normSq (J Y (labA a) (chi r))) +
      (1 / δ) * (avgAR m (fun a r =>
          normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x)
        + 2 * avgAR m (fun a r => normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
        + 2 * avgAR m (fun a r => normSq fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x)
        + avgAR m (fun a r => avgS fun i => normSq fun x =>
            J Y (labAD a (S i) (C i)) (chi r) x - J Y (labPD Y a (S i) (C i)) (chi r) x)
        + M * C₉ * avgA m (fun a => avgS fun i =>
            dep (labP Y a) (labD a (S i) (C i)) (labF Y a))) := by
  set K0 := 6 * δ + 4 * (Real.sqrt C₄ / M) + M * C₉ * δ with hK0
  have hK0n : 0 ≤ K0 := by
    have : 0 ≤ Real.sqrt C₄ / M := div_nonneg (Real.sqrt_nonneg _) (by linarith)
    have : 0 ≤ M * C₉ * δ := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ M) hC₉) hδ.le; exact this
    linarith
  set T : ℕ → ℕ → ℝ := fun a r => (1 - normSq (J Y (labA a) (chi r))) + (1 / δ) * (
        (normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x)
        + 2 * (normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
        + 2 * (normSq fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x)) with hT
  have hTn : ∀ a r, 0 ≤ T a r := by
    intro a r
    have h1 : normSq (J Y (labA a) (chi r)) ≤ 1 := R10a.normSq_chi (m := m) r ▸ hJ m Y _ _ _ hY
    have h2 := R10a.normSq_nonneg fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x
    have h3 := R10a.normSq_nonneg fun x => chi r x - condExp (labV Y a) (chi r) x
    have h5 := R10a.normSq_nonneg fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x
    have hd : 0 ≤ 1 / δ := by positivity
    simp only [hT]
    have := mul_nonneg hd (by linarith : 0 ≤ (normSq fun x => J Y (labA a) (chi r) x -
      J Y (labP Y a) (chi r) x) + 2 * (normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
        + 2 * (normSq fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x))
    linarith
  set X1 : ℕ → ℕ → Fin (64 * m) → ℝ := fun a r i => normSq fun x =>
    J Y (labAD a (S i) (C i)) (chi r) x - J Y (labPD Y a (S i) (C i)) (chi r) x with hX1
  set dp : ℕ → Fin (64 * m) → ℝ := fun a i => dep (labP Y a) (labD a (S i) (C i)) (labF Y a)
    with hdp
  -- step 1: pointwise in `(a, r)`, average over `i`
  have step1 : ∀ a r, (avgS fun i =>
      normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x - J Y (labA a) (chi r) x) ≤
      K0 + T a r + (1 / δ) * (avgS (X1 a r) + M * C₉ * avgS (dp a)) := by
    intro a r
    calc (avgS fun i =>
        normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x - J Y (labA a) (chi r) x)
        ≤ avgS (fun i => (K0 + T a r) + (1 / δ) * (X1 a r i + M * C₉ * dp a i)) :=
          avgS_mono fun i => by
            have := linear hJ Y hY a r (S i) (C i) C₄ C₉ M δ hM hδ hC₉ (h4 a r) (h9 a i)
            simp only [hT, hX1, hdp, hK0]
            linarith
      _ = avgS (fun _ => K0 + T a r) + (1 / δ) * (avgS (X1 a r) + M * C₉ * avgS (dp a)) := by
          have e1 := avgS_add (fun _ : Fin (64 * m) => K0 + T a r)
            (fun i => (1 / δ) * (X1 a r i + M * C₉ * dp a i))
          have e2 := avgS_mul (1 / δ) (fun i => X1 a r i + M * C₉ * dp a i)
          have e3 := avgS_add (X1 a r) (fun i => M * C₉ * dp a i)
          have e4 := avgS_mul (M * C₉) (dp a)
          rw [e1, e2, e3, e4]
      _ ≤ K0 + T a r + (1 / δ) * (avgS (X1 a r) + M * C₉ * avgS (dp a)) := by
          have := avgS_const_le (m := m) (K0 + T a r) (by linarith [hTn a r])
          linarith
  -- step 2: average over `(a, r)`
  have hdpn : ∀ a, 0 ≤ avgS (dp a) := fun a => avgS_nonneg fun i => dep_nonneg _ _ _
  have hA := avgAR_le_avgA (m := m) (fun a => avgS (dp a)) hdpn
  have hK := avgAR_const_le (m := m) K0 hK0n
  have e : avgAR m (fun a r => K0 + T a r + (1 / δ) * (avgS (X1 a r) + M * C₉ * avgS (dp a)))
      = avgAR m (fun _ _ => K0) + avgAR m (fun a r => 1 - normSq (J Y (labA a) (chi r))) +
        (1 / δ) * (avgAR m (fun a r =>
          normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x)
        + 2 * avgAR m (fun a r => normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
        + 2 * avgAR m (fun a r => normSq fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x))
        + (1 / δ) * (avgAR m (fun a r => avgS (X1 a r)) +
          M * C₉ * avgAR m (fun a _ => avgS (dp a))) := by
    simp only [hT, avgAR_add, avgAR_mul]; ring
  have hd : 0 ≤ 1 / δ := by positivity
  have hMC : 0 ≤ M * C₉ := mul_nonneg (by linarith) hC₉
  calc _ ≤ avgAR m (fun a r => K0 + T a r + (1 / δ) * (avgS (X1 a r) + M * C₉ * avgS (dp a))) :=
        avgAR_mono step1
    _ = _ := e
    _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hA hMC
        have h2 := mul_le_mul_of_nonneg_left
          (add_le_add_left h1 (avgAR m (fun a r => avgS (X1 a r)))) hd
        simp only [hX1, hdp] at h2 ⊢
        linarith

end R10e

end QueueByStack.Analysis
