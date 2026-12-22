import conjectures.stanley_lmn_scd.CubeGain

/-!
# From the cube to weakly increasing tuples: counting orbits
-/

namespace StanleyLmn

open Finset

/-- the increasing rearrangement -/
def so {q : ℕ} (w : Fin q → ℕ) : Fin q → ℕ := w ∘ Tuple.sort w

theorem so_monotone {q : ℕ} (w : Fin q → ℕ) : Monotone (so w) := Tuple.monotone_sort w

theorem so_comp {q : ℕ} (w : Fin q → ℕ) (σ : Equiv.Perm (Fin q)) : so (w ∘ σ) = so w :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

theorem so_eq {q : ℕ} {w : Fin q → ℕ} (h : Monotone w) : so w = w := by
  unfold so
  rw [Tuple.sort_eq_refl_iff_monotone.2 h]; rfl

theorem so_mono {q : ℕ} {w w' : Fin q → ℕ} (h : w ≤ w') : so w ≤ so w' := by
  intro j
  have key : ∀ (u : Fin q → ℕ) (a : ℕ), #{i | so u i ≤ a} = #{i | u i ≤ a} := by
    intro u a
    refine card_bij (fun i _ => Tuple.sort u i) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ _, by simpa [so] using hi.2⟩
    · intro i _ i' _ e; exact (Tuple.sort u).injective e
    · intro i hi
      rw [mem_filter] at hi
      exact ⟨(Tuple.sort u).symm i, mem_filter.2 ⟨mem_univ _, by simpa [so] using hi.2⟩, by simp⟩
  have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := so w' j)
    (so_monotone w')).2 le_rfl
  refine (Tuple.lt_card_le_iff_apply_le_of_monotone (so_monotone w)).1 (h1.trans_le ?_)
  rw [key, key]
  exact card_le_card fun i hi => by
    rw [mem_filter] at hi ⊢; exact ⟨hi.1, (h i).trans hi.2⟩

open Classical in
/-- weakly increasing tuples with entries at most `v` and sum `k` -/
noncomputable def srt (v q : ℕ) (k : ℤ) : Finset (Fin q → ℕ) := (cube v q k).filter Monotone

theorem mem_srt {v q : ℕ} {k : ℤ} {w : Fin q → ℕ} :
    w ∈ srt v q k ↔ (∀ a, w a ≤ v) ∧ ((∑ a, w a : ℕ) : ℤ) = k ∧ Monotone w := by
  rw [srt, mem_filter, mem_cube, and_assoc]

/-- upper shadow among increasing tuples -/
noncomputable def upS (v q : ℕ) (k : ℤ) (A : Finset (Fin q → ℕ)) : Finset (Fin q → ℕ) :=
  (srt v q (k + 1)).filter fun x => ∃ y ∈ A, y ≤ x

theorem sum_so {q : ℕ} (w : Fin q → ℕ) : ∑ a, so w a = ∑ a, w a :=
  Equiv.sum_comp (Tuple.sort w) w

theorem so_mem_srt {v q : ℕ} {k : ℤ} {w : Fin q → ℕ} (h : w ∈ cube v q k) : so w ∈ srt v q k := by
  rw [mem_cube] at h
  rw [mem_srt, sum_so]
  exact ⟨fun a => h.1 _, h.2, so_monotone w⟩

/-- all rearrangements of the members of `T` -/
def orb (v q : ℕ) (k : ℤ) (T : Finset (Fin q → ℕ)) : Finset (Fin q → ℕ) :=
  (cube v q k).filter fun w => so w ∈ T

/-- members fixed by a permutation of the coordinates -/
def fixS {q : ℕ} (S : Finset (Fin q → ℕ)) (σ : Equiv.Perm (Fin q)) : Finset (Fin q → ℕ) :=
  S.filter fun w => w ∘ σ = w

theorem orb_srt (v q : ℕ) (k : ℤ) : orb v q k (srt v q k) = cube v q k :=
  filter_true_of_mem fun _ h => so_mem_srt h

theorem upC_orb_subset (v q : ℕ) (k : ℤ) (A : Finset (Fin q → ℕ)) :
    upC v q k (orb v q k A) ⊆ orb v q (k + 1) (upS v q k A) := by
  intro x hx
  rw [upC, mem_filter] at hx
  obtain ⟨hx, y, hy, hyx⟩ := hx
  rw [orb, mem_filter] at hy ⊢
  exact ⟨hx, mem_filter.2 ⟨so_mem_srt hx, so y, hy.2, so_mono hyx⟩⟩

/-- Burnside's count. -/
theorem burnside {v q : ℕ} {k : ℤ} {T : Finset (Fin q → ℕ)} (hT : T ⊆ srt v q k) :
    q.factorial * #T = ∑ σ : Equiv.Perm (Fin q), #(fixS (orb v q k T) σ) := by
  classical
  have h1 : ∑ σ : Equiv.Perm (Fin q), #(fixS (orb v q k T) σ)
      = ∑ w ∈ orb v q k T, #{σ : Equiv.Perm (Fin q) | w ∘ σ = w} := by
    simp only [fixS, card_eq_sum_ones, sum_filter]
    exact sum_comm
  have h2 : ∑ w ∈ orb v q k T, #{σ : Equiv.Perm (Fin q) | w ∘ σ = w}
      = ∑ y ∈ T, ∑ w ∈ (orb v q k T).filter (fun w => so w = y),
          #{σ : Equiv.Perm (Fin q) | w ∘ σ = w} :=
    (sum_fiberwise_of_maps_to (fun w hw => (mem_filter.1 hw).2) _).symm
  rw [h1, h2]
  have h3 : ∀ y ∈ T, ∑ w ∈ (orb v q k T).filter (fun w => so w = y),
      #{σ : Equiv.Perm (Fin q) | w ∘ σ = w} = q.factorial := by
    intro y hy
    have hys := mem_srt.1 (hT hy)
    have h4 : Fintype.card (Equiv.Perm (Fin q)) = q.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [← h4, ← card_univ, card_eq_sum_card_fiberwise (s := univ)
      (f := fun σ : Equiv.Perm (Fin q) => y ∘ σ)
      (t := (orb v q k T).filter (fun w => so w = y))]
    · refine sum_congr rfl fun w hw => ?_
      have hw2 := (mem_filter.1 hw).2
      -- `w = y ∘ τ`
      obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin q), y ∘ τ = w := by
        refine ⟨(Tuple.sort w).symm, ?_⟩
        rw [← hw2]; funext a; simp [so]
      refine card_bij (fun σ _ => σ.trans τ) ?_ ?_ ?_
      · intro σ hσ
        rw [mem_filter] at hσ ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [Equiv.coe_trans, ← Function.comp_assoc, hτ]; exact hσ.2
      · intro σ _ σ' _ e
        ext a
        have := congrArg (fun p : Equiv.Perm (Fin q) => p a) e
        simp only [Equiv.trans_apply] at this
        rw [τ.injective this]
      · intro ρ hρ
        rw [mem_filter] at hρ
        refine ⟨ρ.trans τ.symm, ?_, by ext a; simp⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← hτ]
        funext a
        have := congrFun hρ.2 a
        rw [← hτ] at this
        simpa using this
    · intro σ _
      have e : so (y ∘ σ) = y := by rw [so_comp, so_eq hys.2.2]
      simp only [coe_filter, Set.mem_ofPred_eq, orb, mem_filter, e, hy, and_true]
      rw [mem_cube]
      refine ⟨fun a => hys.1 _, ?_⟩
      rw [← hys.2.1]
      congr 1
      exact Equiv.sum_comp σ y
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

theorem fixS_one {q : ℕ} (S : Finset (Fin q → ℕ)) : fixS S 1 = S :=
  filter_true_of_mem fun _ _ => rfl

end StanleyLmn
