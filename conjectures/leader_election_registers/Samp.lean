import conjectures.leader_election_registers.Val

/-!
Tapes. A `Samp` is a countable probability space on which every slot `x : I` has a random name and a
tape of `a` coins. `set x s c` replaces coin number `s` of slot `x`.
-/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory

structure Samp (P C : Type) (μ : PMF C) (a : ℕ) (I : Type) where
  Ω : Type
  [cnt : Countable Ω]
  [ms : MeasurableSpace Ω]
  [dm : DiscreteMeasurableSpace Ω]
  Pr : Measure Ω
  [pm : IsProbabilityMeasure Pr]
  nm : Ω → I → P
  coin : Ω → I → Fin a → C
  set : I → Fin a → C → Ω → Ω
  nm_set : ∀ x s c ω, nm (set x s c ω) = nm ω
  coin_same : ∀ x s c ω, coin (set x s c ω) x s = c
  coin_ne : ∀ x s c ω x' s', (x', s') ≠ (x, s) → coin (set x s c ω) x' s' = coin ω x' s'
  set_back : ∀ x s c ω, set x s (coin ω x s) (set x s c ω) = ω
  rs : ∀ x s (f : Ω → ℝ≥0∞), ∫⁻ ω, f ω ∂Pr = ∑' c, μ c * ∫⁻ ω, f (set x s c ω) ∂Pr

attribute [instance] Samp.cnt Samp.ms Samp.dm Samp.pm

variable {P R V C : Type} {μ : PMF C} {a : ℕ} {I : Type}

/-- The next coin is fresh, so a step chosen without looking at it does not raise the expected value. -/
theorem Samp.fair_step [Countable C] (W : Samp P C μ a I) (A : Algorithm P R V C)
    (cfg : W.Ω → Config P R V C) (len : W.Ω → ℕ) (E : W.Ω → Prop) (x : I)
    (hc : ∀ (s : Fin a) c ω, len ω ≤ s → cfg (W.set x s c ω) = cfg ω)
    (hl : ∀ (s : Fin a) c ω, len ω ≤ s → len (W.set x s c ω) = len ω)
    (hE : ∀ (s : Fin a) c ω, len ω ≤ s → (E (W.set x s c ω) ↔ E ω))
    (cfg' : W.Ω → Config P R V C)
    (h1 : ∀ ω (h : len ω < a), E ω → cfg' ω = A.step (W.nm ω x) (W.coin ω x ⟨len ω, h⟩) (cfg ω))
    (h2 : ∀ ω, ¬ (len ω < a ∧ E ω) → cfg' ω = cfg ω) :
    ∫⁻ ω, Val A μ a (cfg' ω) ∂W.Pr ≤ ∫⁻ ω, Val A μ a (cfg ω) ∂W.Pr := by
  classical
  let B : Fin a → W.Ω → Prop := fun s ω => len ω = s ∧ E ω
  have split : ∀ g : W.Ω → ℝ≥0∞, ∀ ω, g ω =
      (∑ s : Fin a, if B s ω then g ω else 0) + (if len ω < a ∧ E ω then 0 else g ω) := by
    intro g ω
    by_cases h : len ω < a ∧ E ω
    · rw [if_pos h, add_zero, Finset.sum_eq_single (⟨len ω, h.1⟩ : Fin a)]
      · simp [B, h.2]
      · intro s _ hs
        rw [if_neg]
        rintro ⟨h3, -⟩
        exact hs (Fin.ext h3.symm)
      · simp
    · rw [if_neg h, Finset.sum_eq_zero, zero_add]
      intro s _
      rw [if_neg]
      rintro ⟨h3, h4⟩
      exact h ⟨h3 ▸ s.2, h4⟩
  have hB : ∀ s c ω, B s (W.set x s c ω) ↔ B s ω := by
    intro s c ω
    have key : ∀ c ω, B s ω → B s (W.set x s c ω) := by
      rintro c ω ⟨h3, h4⟩
      exact ⟨by rw [hl s c ω h3.le, h3], (hE s c ω h3.le).2 h4⟩
    refine ⟨fun h => ?_, key c ω⟩
    have := key (W.coin ω x s) _ h
    rwa [W.set_back] at this
  have meas : ∀ g : W.Ω → ℝ≥0∞, Measurable g := fun g => Measurable.of_discrete
  have int : ∀ g : W.Ω → ℝ≥0∞, ∫⁻ ω, g ω ∂W.Pr =
      (∑ s : Fin a, ∫⁻ ω, (if B s ω then g ω else 0) ∂W.Pr) +
        ∫⁻ ω, (if len ω < a ∧ E ω then 0 else g ω) ∂W.Pr := by
    intro g
    conv_lhs => rw [lintegral_congr (split g)]
    rw [lintegral_add_left (meas _), lintegral_finsetSum _ (fun s _ => meas _)]
  rw [int (fun ω => Val A μ a (cfg' ω)), int (fun ω => Val A μ a (cfg ω))]
  refine add_le_add (Finset.sum_le_sum fun s _ => ?_) (lintegral_mono fun ω => ?_)
  · rw [W.rs x s]
    have e : ∀ c, ∫⁻ ω, (if B s (W.set x s c ω) then Val A μ a (cfg' (W.set x s c ω)) else 0) ∂W.Pr
        = ∫⁻ ω, (if B s ω then Val A μ a (A.step (W.nm ω x) c (cfg ω)) else 0) ∂W.Pr := by
      intro c
      refine lintegral_congr fun ω => ?_
      by_cases h : B s ω
      · have h' := (hB s c ω).2 h
        rw [if_pos h, if_pos h']
        have hlt : len (W.set x s c ω) < a := by rw [h'.1]; exact s.2
        rw [h1 _ hlt h'.2, W.nm_set, hc s c ω h.1.le]
        congr 2
        have : (⟨len (W.set x s c ω), hlt⟩ : Fin a) = s := Fin.ext h'.1
        rw [this, W.coin_same]
      · rw [if_neg h, if_neg (fun h' => h ((hB s c ω).1 h'))]
    simp_rw [e]
    have e2 : ∀ c, μ c * ∫⁻ ω, (if B s ω then Val A μ a (A.step (W.nm ω x) c (cfg ω)) else 0) ∂W.Pr
        = ∫⁻ ω, μ c * (if B s ω then Val A μ a (A.step (W.nm ω x) c (cfg ω)) else 0) ∂W.Pr :=
      fun c => (lintegral_const_mul _ (meas _)).symm
    simp_rw [e2]
    rw [← lintegral_tsum (fun c => (meas _).aemeasurable)]
    refine lintegral_mono fun ω => ?_
    dsimp only
    split_ifs with h
    · exact tsum_val_le A μ a _ _
    · simp
  · dsimp only
    split_ifs with h
    · exact le_rfl
    · rw [h2 ω h]

end LeaderElection
