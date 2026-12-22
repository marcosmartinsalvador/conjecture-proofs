import conjectures.stanley_lmn_scd.Evol
import conjectures.stanley_lmn_scd.RestTwo
import conjectures.stanley_lmn_scd.Checks

/-!
# The theorem
-/

namespace StanleyLmn

open Finset

/-- alternating flexibility of the tokens is flexibility outside of the rest -/
theorem flx_start {m n i : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Sl n m i}
    (h : Fl m n i x x ((alternatingGroup ι : Subgroup (Equiv.Perm ι)) : Set _)) :
    ∃ (U : Finset (Sl n m i)) (ρ : Equiv.Perm (Sl n m i)), #U + Fintype.card ι = #(srt n m (i : ℤ)) ∧
      FlxS m n i U ρ := by
  classical
  obtain ⟨hx, -, R, H⟩ := h
  obtain ⟨P0, -, a2, a3⟩ := H 1 (Subgroup.one_mem _)
  refine ⟨univ.filter fun z => ∀ o, z ≠ x o, P0, ?_, ?_⟩
  · have h1 := card_Fr hx
    rw [Fintype.card_subtype] at h1
    rw [h1]
    exact Fintype.card_coe _
  intro π hπ hs
  have fixed : ∀ z, (P0⁻¹ * π) z ≠ z → ∃ o, z = x o := by
    intro z hz
    by_contra hc
    push Not at hc
    apply hz
    rw [Equiv.Perm.mul_apply, hπ z (mem_filter.2 ⟨mem_univ _, hc⟩)]
    simp
  have hiff : ∀ z, (∃ o, (P0⁻¹ * π) z = x o) ↔ ∃ o, z = x o := by
    intro z
    by_cases hz : (P0⁻¹ * π) z = z
    · rw [hz]
    · refine ⟨fun _ => fixed z hz, fun _ => fixed _ fun h => hz ((P0⁻¹ * π).injective h)⟩
  let e : ι ≃ {z : Sl n m i // ∃ o, z = x o} := Equiv.ofBijective (fun o => ⟨x o, o, rfl⟩)
    ⟨fun o o' h => hx (congrArg Subtype.val h), fun ⟨z, o, h⟩ => ⟨o, Subtype.ext h.symm⟩⟩
  let τ : Equiv.Perm ι := e.symm.permCongr ((P0⁻¹ * π).subtypePerm hiff)
  have hτ : ∀ o, x (τ o) = (P0⁻¹ * π) (x o) := by
    intro o
    have h1 : e (τ o) = ((P0⁻¹ * π).subtypePerm hiff) (e o) := by
      simp [τ, Equiv.permCongr_apply]
    exact congrArg Subtype.val h1
  have hsg : Equiv.Perm.sign τ = 1 := by
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_subtypePerm _ hiff fixed, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_inv, hs]
    exact Int.units_mul_self _
  obtain ⟨P, b1, b2, b3⟩ := H τ (Equiv.Perm.mem_alternatingGroup.2 hsg)
  have : π = P := by
    ext1 z
    by_cases hz : ∃ o, z = x o
    · obtain ⟨o, rfl⟩ := hz
      have h1 : P0 (x (τ o)) = x (τ o) := a2 (τ o)
      rw [b2, ← h1, hτ, Equiv.Perm.mul_apply]
      simp
    · push Not at hz
      rw [b3 z hz, ← a3 z hz]
      exact hπ z (mem_filter.2 ⟨mem_univ _, hz⟩)
  rw [this]; exact b1

/-- a fixed proportion of the level is flexible -/
theorem prop_start (f : ℕ) (hf : 2 ≤ f) : ∃ τ : ℝ, 0 < τ ∧ ∃ I : ℕ, ∀ i ≥ I, ∃ N : ℕ, ∀ n ≥ N,
    ∃ (U : Finset (Sl n (f + 3) i)) (ρ : Equiv.Perm (Sl n (f + 3) i)), (#U : ℝ) ≤ (1 - τ) * ps f i ∧
      FlxS (f + 3) n i U ρ := by
  obtain ⟨η, hη, i0, H⟩ := corner_rest f hf
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n1, HL⟩ := low_size f hf
  refine ⟨cP * (η / 2) ^ (f + 2) / CP, by positivity, i0 + n1 + 1 + ⌈2 * (n1 + 2) / η⌉₊, fun i hi => ?_⟩
  have hi1 : 2 * (n1 + 2) ≤ η * i := by
    have h1 : 2 * ((n1 : ℝ) + 2) / η ≤ i :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * ((n1 : ℝ) + 2) / η⌉₊ ≤ i))
    rw [div_le_iff₀ hη] at h1; linarith
  set a : ℕ := ⌊η * i⌋₊ with ha
  have ha1 : (a : ℝ) ≤ η * i := Nat.floor_le (by positivity)
  have ha2 : η * i < a + 1 := Nat.lt_floor_add_one _
  have ha3 : η / 2 * i ≤ a := by have : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
                                 linarith
  have ha4 : n1 + 1 ≤ a := by
    have : ((n1 + 1 : ℕ) : ℝ) ≤ a := by push_cast; have : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
                                        linarith
    exact_mod_cast this
  obtain ⟨N, hN⟩ := H a i (by omega) ha1
  refine ⟨N + i, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n (by omega)
  obtain ⟨U, ρ, b1, b2⟩ := flx_start h3
  refine ⟨U, ρ, ?_, b2⟩
  rw [Fintype.card_fin, srt_eq (v := n) (v' := i) (by omega) le_rfl] at b1
  have b3 : (#U : ℝ) + ps f a = ps f i := by
    have : ps f a = (#(Tl f a) : ℝ) := (card_Tl f a).symm
    rw [this]; unfold ps p; exact_mod_cast b1
  have hlo : cP * (a : ℝ) ^ (f + 2) ≤ ps f a := by
    obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [hk]; exact (HL k (by omega)).lo.trans (HL k (by omega)).mono
  have hhi : ps f i ≤ CP * (i : ℝ) ^ (f + 2) := by
    obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [hk]; exact (HL k (by omega)).hi
  have h5 : (η / 2 * i) ^ (f + 2) ≤ (a : ℝ) ^ (f + 2) := pow_le_pow_left₀ (by positivity) ha3 _
  have h6 : cP * (η / 2) ^ (f + 2) / CP * ps f i ≤ ps f a := by
    calc cP * (η / 2) ^ (f + 2) / CP * ps f i ≤ cP * (η / 2) ^ (f + 2) / CP * (CP * (i : ℝ) ^ (f + 2)) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = cP * (η / 2 * i) ^ (f + 2) := by rw [mul_pow]; field_simp
      _ ≤ cP * (a : ℝ) ^ (f + 2) := mul_le_mul_of_nonneg_left h5 hcP.le
      _ ≤ _ := hlo
  linarith

end StanleyLmn

open StanleyLmn in
/-- **For every fixed `m ≥ 5` and all large `n`, `L(m,n)` has a symmetric chain decomposition.** -/
theorem result : Claim := by
  intro m hm
  obtain ⟨f, rfl⟩ : ∃ f, m = f + 3 := ⟨m - 3, by omega⟩
  have hf : 2 ≤ f := by omega
  obtain ⟨τ, hτ, I, H⟩ := prop_start f hf
  obtain ⟨I', H'⟩ := grow_all f hf τ hτ
  obtain ⟨N, hN⟩ := H (I + I') (by omega)
  refine ⟨N + I + I', fun n hn => ?_⟩
  obtain ⟨U, ρ, h1, h2⟩ := hN n (by omega)
  obtain ⟨k, h3, h4⟩ := H' (I + I') (by omega) n (by omega) U ρ h1 h2
  exact scd_of_st h3 h4
