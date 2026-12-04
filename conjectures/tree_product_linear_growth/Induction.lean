import Mathlib
import conjectures.tree_product_linear_growth.Family

/-!
`PROOF.md`, Lemma L (from its core in `Core.lean`), Lemmas 2 and 3 and section 6, for abstract
sequences: no graph and no tree appears here. `Adm p d` says that `(p, d)` are the two sequences
of some tree path; `δ x1 x2` is the tree distance between the nodes of the base vertices `x1`
and `x2`. The hypotheses are what `Partition*.lean` proves for a tree-partition.

Plan (`dev/TASKS.md`): Step A `ind_stepA` (Lemma L for one atom), Step B `ind_clampCov`
(clamping), Step C `ind_allV` (the statement `ind_V m` by downward induction on `m`),
Step D the final count in `induction_main`.
-/

namespace TPLG

/-! ### The local hypotheses in the form used by `Core.lean` -/

theorem ind_H1 (p d : ℕ → ℕ) (L : ℕ)
    (hLoc : ∀ x, x < L →
      (p (x + 1) ≤ p x + 1 ∧ p x ≤ p (x + 1) + 1) ∧
      (p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) ∧
      (d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1)) :
    ∀ x, x < L → |((p (x + 1) : ℕ) : ℤ) - (p x : ℤ)| ≤ 1 := by
  intro x hx
  have := (hLoc x hx).1
  rw [abs_le]; omega

theorem ind_H2 (p d : ℕ → ℕ) (L : ℕ)
    (hLoc : ∀ x, x < L →
      (p (x + 1) ≤ p x + 1 ∧ p x ≤ p (x + 1) + 1) ∧
      (p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) ∧
      (d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1)) :
    ∀ x, x < L → ((p (x + 1) : ℕ) : ℤ) ≠ (p x : ℤ) → d x = 0 ∧ d (x + 1) = 0 := by
  intro x hx hne
  exact (hLoc x hx).2.1 (by exact_mod_cast hne)

theorem ind_H3 (p d : ℕ → ℕ) (L : ℕ)
    (hLoc : ∀ x, x < L →
      (p (x + 1) ≤ p x + 1 ∧ p x ≤ p (x + 1) + 1) ∧
      (p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) ∧
      (d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1)) :
    ∀ x, x < L → d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1 :=
  fun x hx => (hLoc x hx).2.2

theorem ind_H4 (p d : ℕ → ℕ) (L K : ℕ)
    (hCnt : ∀ u v lam R : ℕ, u ≤ v → v ≤ L → 1 ≤ lam →
      (∀ x x', u ≤ x → x ≤ v → u ≤ x' → x' ≤ v → p x' ≤ p x + R) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ K * (R + 2 * lam)) :
    ∀ u v lam R : ℕ, u ≤ v → v ≤ L → 1 ≤ lam →
      (∀ x y, u ≤ x → x ≤ v → u ≤ y → y ≤ v → (p y : ℤ) - (p x : ℤ) ≤ (R : ℤ)) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ K * (R + 2 * lam) := by
  intro u v lam R h1 h2 h3 h4
  apply hCnt u v lam R h1 h2 h3
  intro x x' a b c e
  have := h4 x x' a b c e
  omega

/-! ### Step A: Lemma L for one atom -/

theorem ind_stepA (K k M : ℕ) (hK : 1 ≤ K) (hk : 528 * K ≤ 2 ^ k) (hkK : 24 * k * K ≤ M)
    (hM : 1 ≤ M) (p d : ℕ → ℕ) (L : ℕ)
    (hLoc : ∀ x, x < L →
      (p (x + 1) ≤ p x + 1 ∧ p x ≤ p (x + 1) + 1) ∧
      (p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) ∧
      (d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1))
    (hCnt : ∀ u v lam R : ℕ, u ≤ v → v ≤ L → 1 ≤ lam →
      (∀ x x', u ≤ x → x ≤ v → u ≤ x' → x' ≤ v → p x' ≤ p x + R) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ K * (R + 2 * lam))
    (γ o P : ℕ) (hrange : o + S M (γ + 1) ≤ L) (hP : 32 * K * P ≤ M * E M γ)
    (hsub : ∀ o' ∈ offs M (E M γ) M (o + S M γ),
      |(p (o' + M * E M γ) : ℤ) - (p o' : ℤ)| ≤ (P : ℤ)) :
    |(p (o + S M (γ + 1)) : ℤ) - (p o : ℤ)| ≤
      ((2 * M * E M γ + k * 2 ^ M * E M γ + 2 ^ M * P : ℕ) : ℤ) := by
  set e := E M γ with he_def
  have he : 1 ≤ e := E_pos M γ
  have hS : S M (γ + 1) = 2 * S M γ + clusterLen M e M := S_succ M γ hM
  have hSe : S M γ = M * e := rfl
  set pz : ℕ → ℤ := fun x => (p x : ℤ) with hpz
  have H1 := ind_H1 p d L hLoc
  have H2 := ind_H2 p d L hLoc
  have H3 := ind_H3 p d L hLoc
  have H4 := ind_H4 p d L K hCnt
  set a := o + S M γ with ha
  have AP : AtomProgress M e P pz M a := (atomProgress_iff M e P pz M a).2 hsub
  have r1 := R1 M e P pz M a AP
  have mi := main_ind M e K k P pz d L he hK hk hkK hP H1 H2 H3 H4 M a (by omega) AP
  have pad1 := p_lip pz L H1 o a (by omega) (by omega)
  have pad2 := p_lip pz L H1 (a + clusterLen M e M) (o + S M (γ + 1)) (by omega) (by omega)
  have e1 : a - o = M * e := by omega
  have e2 : o + S M (γ + 1) - (a + clusterLen M e M) = M * e := by omega
  rw [e1] at pad1
  rw [e2] at pad2
  have mi' : (gv M e pz M a : ℤ) ≤ ((k * 2 ^ M * e : ℕ) : ℤ) := by exact_mod_cast mi
  have t1 := abs_sub_le (pz (o + S M (γ + 1))) (pz (a + clusterLen M e M)) (pz o)
  have t2 := abs_sub_le (pz (a + clusterLen M e M)) (pz a) (pz o)
  have : pz (o + S M (γ + 1)) - pz o = (p (o + S M (γ + 1)) : ℤ) - (p o : ℤ) := rfl
  rw [← this]
  push_cast at *
  linarith

/-! ### Step B: clamping -/

theorem ind_clampCov (p : ℕ → ℕ) (lo hi : ℕ) (C : ℕ × ℕ) (q' : ℕ) :
    Cov (fun x => min (max (p x) lo) hi - lo) C q' ↔ q' < hi - lo ∧ Cov p C (lo + q') := by
  unfold Cov
  dsimp only
  constructor
  · intro h; omega
  · intro h; omega

/-- The clamped sequence has the same progress over the atom whose end values were used. -/
theorem ind_clamp_ends (p : ℕ → ℕ) (a b : ℕ) :
    ((min (max (p b) (min (p a) (p b))) (max (p a) (p b)) - min (p a) (p b) : ℕ) : ℤ) -
      ((min (max (p a) (min (p a) (p b))) (max (p a) (p b)) - min (p a) (p b) : ℕ) : ℤ) =
      (p b : ℤ) - (p a : ℤ) := by
  omega

/-! ### Chains -/

theorem ind_strictIn_trans {A B C : ℕ × ℕ} (h1 : StrictIn A B) (h2 : StrictIn B C) :
    StrictIn A C := by
  unfold StrictIn at *; omega

theorem ind_not_strictIn_self (A : ℕ × ℕ) : ¬ StrictIn A A := by
  unfold StrictIn; omega

theorem ind_chain_insert (A : ℕ × ℕ) (𝒞 : Finset (ℕ × ℕ)) (h : NestedChain 𝒞)
    (hA : ∀ C ∈ 𝒞, StrictIn A C) :
    NestedChain (insert A 𝒞) ∧ (insert A 𝒞).card = 𝒞.card + 1 := by
  have hnot : A ∉ 𝒞 := fun hm => ind_not_strictIn_self A (hA A hm)
  refine ⟨?_, Finset.card_insert_of_notMem hnot⟩
  intro X hX Y hY hne
  rw [Finset.mem_insert] at hX hY
  rcases hX with rfl | hX <;> rcases hY with rfl | hY
  · exact absurd rfl hne
  · exact Or.inl (hA Y hY)
  · exact Or.inr (hA X hX)
  · exact h X hX Y hY hne

/-! ### Step C: the statement `V m` -/

/-- `V m` of `dev/TASKS.md`, with the progress written as an absolute value. -/
def ind_V (g k M : ℕ) (Adm : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (m : ℕ) : Prop :=
  ∀ γ o, g ≤ γ + m → atomsAt M γ o ⊆ atomsAt M (g + 1) 0 → ∀ p d, Adm p d →
    (∀ q, Cov p (o, S M γ) q → ∃ 𝒞 ⊆ atomsAt M (g + 1) 0, NestedChain 𝒞 ∧ 𝒞.card = m ∧
      ∀ C ∈ 𝒞, StrictIn (o, S M γ) C ∧ Cov p C q) →
    |(p (o + S M γ) : ℤ) - (p o : ℤ)| ≤ (((g - m) * (k + 1) * E M γ : ℕ) : ℤ)

theorem ind_arith (M k n e T : ℕ) (hT : 2 ^ M = 2 * T) (hMT : M ≤ T) (hn : 1 ≤ n) :
    2 * M * e + k * 2 ^ M * e + 2 ^ M * ((n - 1) * (k + 1) * e) ≤
      n * (k + 1) * (e * (3 * T + 2)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [hT, show n' + 1 - 1 = n' by omega]
  have h1 : 2 * M * e ≤ 2 * T * e := by
    apply Nat.mul_le_mul_right; omega
  calc 2 * M * e + k * (2 * T) * e + 2 * T * (n' * (k + 1) * e)
      ≤ 2 * T * e + k * (2 * T) * e + 2 * T * (n' * (k + 1) * e) := by omega
    _ = 2 * ((k + 1) * e * T) + 2 * (n' * ((k + 1) * e * T)) := by ring
    _ ≤ 2 * ((k + 1) * e * T) + 2 * (n' * ((k + 1) * e * T)) +
          ((k + 1) * e * T + n' * ((k + 1) * e * T) + 2 * ((n' + 1) * (k + 1) * e)) :=
        Nat.le_add_right _ _
    _ = (n' + 1) * (k + 1) * (e * (3 * T + 2)) := by ring

theorem ind_two_pow (M : ℕ) (hM : 1 ≤ M) : 2 ^ M = 2 * 2 ^ (M - 1) ∧ M ≤ 2 ^ (M - 1) := by
  constructor
  · rw [← pow_succ']; congr 1; omega
  · have := Nat.lt_two_pow_self (n := M - 1); omega

theorem ind_step (g h k M : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hk : 528 * (g * h) ≤ 2 ^ k) (hM : 64 * g * k * (g * h) ≤ M)
    (Adm : (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hLoc : ∀ p d, Adm p d → ∀ x, x < S M (g + 1) →
      (p (x + 1) ≤ p x + 1 ∧ p x ≤ p (x + 1) + 1) ∧
      (p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) ∧
      (d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1))
    (hCnt : ∀ p d, Adm p d → ∀ u v lam R : ℕ, u ≤ v → v ≤ S M (g + 1) → 1 ≤ lam →
      (∀ x x', u ≤ x → x ≤ v → u ≤ x' → x' ≤ v → p x' ≤ p x + R) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ g * h * (R + 2 * lam))
    (hClamp : ∀ p d, Adm p d → ∀ x1 x2 : ℕ, p x1 ≤ p x2 →
      ∃ d', Adm (fun x => min (max (p x) (p x1)) (p x2) - p x1) d')
    (hChain : ∀ p d, Adm p d → ∀ (q : ℕ) (𝒞 : Finset (ℕ × ℕ)), 𝒞 ⊆ atomsAt M (g + 1) 0 →
      NestedChain 𝒞 → (∀ A ∈ 𝒞, Cov p A q) → 𝒞.card ≤ g)
    (m : ℕ) (hm : m < g) (hnext : m + 1 < g → ind_V g k M Adm (m + 1)) :
    ind_V g k M Adm m := by
  have hK : 1 ≤ g * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  have hgkK : 1 ≤ g * k * (g * h) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM1 : 1 ≤ M := by nlinarith
  have hkK : 24 * k * (g * h) ≤ M := by nlinarith
  intro γ o hγ hsub p d hAdm hch
  obtain ⟨γ', rfl⟩ : ∃ γ', γ = γ' + 1 := ⟨γ - 1, by omega⟩
  set e := E M γ' with he_def
  have he : 1 ≤ e := E_pos M γ'
  set 𝒜 := atomsAt M (g + 1) 0 with h𝒜
  set A : ℕ × ℕ := (o, S M (γ' + 1)) with hA_def
  have hA𝒜 : A ∈ 𝒜 := hsub (self_mem_atomsAt M (γ' + 1) o)
  have hArange := atomsAt_range M hM1 (g + 1) 0 A hA𝒜
  simp only [hA_def, zero_add] at hArange
  set lo := min (p o) (p (o + S M (γ' + 1))) with hlo
  set hi := max (p o) (p (o + S M (γ' + 1))) with hhi
  set p' : ℕ → ℕ := fun x => min (max (p x) lo) hi - lo with hp'
  obtain ⟨d', hAdm'⟩ : ∃ d', Adm p' d' := by
    rcases le_total (p o) (p (o + S M (γ' + 1))) with hle | hle
    · have := hClamp p d hAdm o (o + S M (γ' + 1)) hle
      rw [hp', hlo, hhi, min_eq_left hle, max_eq_right hle]
      exact this
    · have := hClamp p d hAdm (o + S M (γ' + 1)) o hle
      rw [hp', hlo, hhi, min_eq_right hle, max_eq_left hle]
      exact this
  -- the bound for every sub-atom, in `p'`
  have hsubB : ∀ o' ∈ offs M (E M γ') M (o + S M γ'),
      |(p' (o' + M * E M γ') : ℤ) - (p' o' : ℤ)| ≤ (((g - m - 1) * (k + 1) * e : ℕ) : ℤ) := by
    intro o' ho'
    set B : ℕ × ℕ := (o', S M γ') with hB_def
    have hBA : StrictIn B A := sub_strictIn M γ' o o' hM1 ho'
    have hBsub : atomsAt M γ' o' ⊆ 𝒜 := (atomsAt_sub M γ' o o' ho').trans hsub
    have hB𝒜 : B ∈ 𝒜 := hBsub (self_mem_atomsAt M γ' o')
    have hSe : S M γ' = M * e := rfl
    -- the chain for a step covered by `B` in `p'`
    have hchB : ∀ q', Cov p' B q' → Cov p B (lo + q') ∧
        ∃ 𝒞 ⊆ 𝒜, NestedChain 𝒞 ∧ 𝒞.card = m + 1 ∧
          ∀ C ∈ 𝒞, StrictIn B C ∧ Cov p' C q' ∧ Cov p C (lo + q') := by
      intro q' hq'
      have hB := (ind_clampCov p lo hi B q').1 hq'
      have hcovA : Cov p A (lo + q') := by
        simp only [Cov, hA_def]; omega
      have hcovA' : Cov p' A q' := (ind_clampCov p lo hi A q').2 ⟨hB.1, hcovA⟩
      obtain ⟨𝒞, h𝒞sub, hnest, hcard, hall⟩ := hch (lo + q') hcovA
      have hins := ind_chain_insert A 𝒞 hnest (fun C hC => (hall C hC).1)
      refine ⟨hB.2, insert A 𝒞, ?_, hins.1, by rw [hins.2, hcard], ?_⟩
      · exact Finset.insert_subset hA𝒜 h𝒞sub
      · intro C hC
        rw [Finset.mem_insert] at hC
        rcases hC with rfl | hC
        · exact ⟨hBA, hcovA', hcovA⟩
        · have := hall C hC
          exact ⟨ind_strictIn_trans hBA this.1,
            (ind_clampCov p lo hi C q').2 ⟨hB.1, this.2⟩, this.2⟩
    by_cases hm1 : m + 1 < g
    · have := hnext hm1 γ' o' (by omega) hBsub p' d' hAdm' (fun q hq => by
        obtain ⟨_, 𝒞, h1, h2, h3, h4⟩ := hchB q hq
        exact ⟨𝒞, h1, h2, h3, fun C hC => ⟨(h4 C hC).1, (h4 C hC).2.1⟩⟩)
      rw [hSe, show g - (m + 1) = g - m - 1 by omega] at this
      exact this
    · -- `m + 1 = g`: `B` covers no step of `p'`
      have hm1' : m + 1 = g := by omega
      by_cases heq : p' (o' + M * e) = p' o'
      · rw [heq, sub_self, abs_zero]; positivity
      · exfalso
        have hcov : Cov p' B (min (p' o') (p' (o' + S M γ'))) := by
          simp only [Cov, hB_def]; rw [hSe]; omega
        obtain ⟨hBp, 𝒞, h𝒞sub, hnest, hcard, hall⟩ := hchB _ hcov
        have hins := ind_chain_insert B 𝒞 hnest (fun C hC => (hall C hC).1)
        have := hChain p d hAdm (lo + min (p' o') (p' (o' + S M γ'))) (insert B 𝒞)
          (Finset.insert_subset hB𝒜 h𝒞sub) hins.1 (by
            intro C hC
            rw [Finset.mem_insert] at hC
            rcases hC with rfl | hC
            · exact hBp
            · exact (hall C hC).2.2)
        rw [hins.2, hcard] at this
        omega
  -- Step A for `p'`
  have hP : 32 * (g * h) * ((g - m - 1) * (k + 1) * e) ≤ M * E M γ' := by
    have h1 : (g - m - 1) * (k + 1) ≤ g * (2 * k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 32 * (g * h) * ((g - m - 1) * (k + 1)) ≤ M := by
      calc 32 * (g * h) * ((g - m - 1) * (k + 1)) ≤ 32 * (g * h) * (g * (2 * k)) :=
            Nat.mul_le_mul_left _ h1
        _ = 64 * g * k * (g * h) := by ring
        _ ≤ M := hM
    calc 32 * (g * h) * ((g - m - 1) * (k + 1) * e)
        = 32 * (g * h) * ((g - m - 1) * (k + 1)) * e := by ring
      _ ≤ M * e := Nat.mul_le_mul_right _ h2
  have hA' := ind_stepA (g * h) k M hK hk hkK hM1 p' d' (S M (g + 1)) (hLoc p' d' hAdm')
    (hCnt p' d' hAdm') γ' o ((g - m - 1) * (k + 1) * e) (by omega) hP hsubB
  have hends := ind_clamp_ends p o (o + S M (γ' + 1))
  have hT := ind_two_pow M hM1
  have har := ind_arith M k (g - m) e (2 ^ (M - 1)) hT.1 hT.2 (by omega)
  have hE : E M (γ' + 1) = e * rho M := E_succ M γ'
  rw [hE]
  simp only [hp'] at hA'
  rw [hends] at hA'
  have har' : ((2 * M * e + k * 2 ^ M * e + 2 ^ M * ((g - m - 1) * (k + 1) * e) : ℕ) : ℤ) ≤
      (((g - m) * (k + 1) * (e * rho M) : ℕ) : ℤ) := by
    unfold rho; exact_mod_cast har
  exact hA'.trans har'

theorem ind_allV (g h k M : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hk : 528 * (g * h) ≤ 2 ^ k) (hM : 64 * g * k * (g * h) ≤ M)
    (Adm : (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hLoc : ∀ p d, Adm p d → ∀ x, x < S M (g + 1) →
      (p (x + 1) ≤ p x + 1 ∧ p x ≤ p (x + 1) + 1) ∧
      (p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) ∧
      (d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1))
    (hCnt : ∀ p d, Adm p d → ∀ u v lam R : ℕ, u ≤ v → v ≤ S M (g + 1) → 1 ≤ lam →
      (∀ x x', u ≤ x → x ≤ v → u ≤ x' → x' ≤ v → p x' ≤ p x + R) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ g * h * (R + 2 * lam))
    (hClamp : ∀ p d, Adm p d → ∀ x1 x2 : ℕ, p x1 ≤ p x2 →
      ∃ d', Adm (fun x => min (max (p x) (p x1)) (p x2) - p x1) d')
    (hChain : ∀ p d, Adm p d → ∀ (q : ℕ) (𝒞 : Finset (ℕ × ℕ)), 𝒞 ⊆ atomsAt M (g + 1) 0 →
      NestedChain 𝒞 → (∀ A ∈ 𝒞, Cov p A q) → 𝒞.card ≤ g) :
    ∀ m, m < g → ind_V g k M Adm m := by
  have key : ∀ n m, g - m = n + 1 → ind_V g k M Adm m := by
    intro n
    induction n with
    | zero =>
      intro m hn
      exact ind_step g h k M hg hh hk hM Adm hLoc hCnt hClamp hChain m (by omega)
        (fun h1 => by omega)
    | succ n ih =>
      intro m hn
      exact ind_step g h k M hg hh hk hM Adm hLoc hCnt hClamp hChain m (by omega)
        (fun _ => ih (m + 1) (by omega))
  intro m hm
  exact key (g - m - 1) m (by omega)

/-! ### Step D: the final count -/

theorem induction_main (g h k M : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hk : 528 * (g * h) ≤ 2 ^ k) (hM : 64 * g * k * (g * h) ≤ M)
    (Adm : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (δ : ℕ → ℕ → ℕ)
    (hLoc : ∀ p d, Adm p d → ∀ x, x < S M (g + 1) →
      (p (x + 1) ≤ p x + 1 ∧ p x ≤ p (x + 1) + 1) ∧
      (p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) ∧
      (d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1))
    (hCnt : ∀ p d, Adm p d → ∀ u v lam R : ℕ, u ≤ v → v ≤ S M (g + 1) → 1 ≤ lam →
      (∀ x x', u ≤ x → x ≤ v → u ≤ x' → x' ≤ v → p x' ≤ p x + R) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ g * h * (R + 2 * lam))
    (hClamp : ∀ p d, Adm p d → ∀ x1 x2 : ℕ, p x1 ≤ p x2 →
      ∃ d', Adm (fun x => min (max (p x) (p x1)) (p x2) - p x1) d')
    (hChain : ∀ p d, Adm p d → ∀ (q : ℕ) (𝒞 : Finset (ℕ × ℕ)), 𝒞 ⊆ atomsAt M (g + 1) 0 →
      NestedChain 𝒞 → (∀ A ∈ 𝒞, Cov p A q) → 𝒞.card ≤ g)
    (hδ : ∀ x1 x2 : ℕ, ∃ p d, Adm p d ∧ δ x1 x2 + p x1 ≤ p x2)
    (hBall : ∀ x0 r : ℕ, 1 ≤ r →
      ((Finset.Icc 0 (S M (g + 1))).filter (fun x => δ x0 x ≤ r)).card ≤ g * h * r) :
    False := by
  have hK : 1 ≤ g * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  have hgkK : 1 ≤ g * k * (g * h) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM1 : 1 ≤ M := by nlinarith
  have hkM : k ≤ M := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hg (le_refl k)) hK
    have h2 : 64 * g * k * (g * h) = 64 * (g * k * (g * h)) := by ring
    rw [one_mul, mul_one] at h1
    omega
  have hV0 := ind_allV g h k M hg hh hk hM Adm hLoc hCnt hClamp hChain 0 (by omega)
  set e := E M g with he_def
  have he : 1 ≤ e := E_pos M g
  set P := g * (k + 1) * e with hP_def
  set L := S M (g + 1) with hL
  set o1 := S M g with ho1
  have hSL : L = 2 * o1 + clusterLen M e M := S_succ M g hM1
  have hcl : clusterLen M e k ≤ clusterLen M e M := clusterLen_mono M e hkM
  -- every atom of the top string makes progress at most `P`
  have hAt : ∀ p d, Adm p d → ∀ o' ∈ offs M e M o1,
      |(p (o' + M * e) : ℤ) - (p o' : ℤ)| ≤ (P : ℤ) := by
    intro p d hAdm o' ho'
    have hsub := atomsAt_sub M g 0 o' (by rw [zero_add]; exact ho')
    have := hV0 g o' (by omega) hsub p d hAdm (fun q _ =>
      ⟨∅, Finset.empty_subset _, fun A hA => by simp at hA, Finset.card_empty,
        fun C hC => by simp at hC⟩)
    rw [Nat.sub_zero] at this
    exact this
  set r := k * 2 ^ k * e + 2 ^ k * P + M * e with hr
  have hr1 : 1 ≤ r := by
    have : 1 ≤ M * e := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  -- the points of the cluster of level `k` at `o1` are all within `r` of `o1`
  have hsubset : Finset.Icc o1 (o1 + clusterLen M e k) ⊆
      (Finset.Icc 0 L).filter (fun x => δ o1 x ≤ r) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
    obtain ⟨p, d, hAdm, hδx⟩ := hδ o1 x
    set pz : ℕ → ℤ := fun x => (p x : ℤ) with hpz
    have H1 := ind_H1 p d L (hLoc p d hAdm)
    have AP : AtomProgress M e P pz k o1 := (atomProgress_iff M e P pz k o1).2
      (fun o' ho' => hAt p d hAdm o' (offs_mono M e hkM o1 ho'))
    have h2 := R2 M e P pz L H1 k o1 (by omega) AP x hx.1 hx.2
    have h3 := gv_V1 M e pz L H1 k o1 (by omega)
    have h3' : (gv M e pz k o1 : ℤ) ≤ ((k * 2 ^ k * e : ℕ) : ℤ) := by
      exact_mod_cast (by omega : gv M e pz k o1 ≤ k * 2 ^ k * e)
    have h4 : ((δ o1 x : ℕ) : ℤ) ≤ pz x - pz o1 := by
      simp only [hpz]; omega
    have h5 : pz x - pz o1 ≤ (r : ℤ) := by
      rw [hr]; push_cast at *
      have := (abs_le.1 h2).2
      linarith
    exact_mod_cast h4.trans h5
  have hcard := (Finset.card_le_card hsubset).trans (hBall o1 r hr1)
  rw [Nat.card_Icc] at hcard
  have hge := cl_ge M e k
  -- `g h r ≤ 2^k M e`
  have hA : (g * h) * k + (g * h) * (g * (k + 1)) ≤ 3 * (g * k * (g * h)) := by
    have : g * h ≤ g * (g * h) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  have hB : 2 ^ k * ((g * h) * k + (g * h) * (g * (k + 1))) * 64 ≤ 2 ^ k * M * 3 := by
    have : ((g * h) * k + (g * h) * (g * (k + 1))) * 64 ≤ M * 3 := by nlinarith
    calc 2 ^ k * ((g * h) * k + (g * h) * (g * (k + 1))) * 64
        = 2 ^ k * (((g * h) * k + (g * h) * (g * (k + 1))) * 64) := by ring
      _ ≤ 2 ^ k * (M * 3) := Nat.mul_le_mul_left _ this
      _ = 2 ^ k * M * 3 := by ring
  have hC : 528 * ((g * h) * M) ≤ 2 ^ k * M := by
    calc 528 * ((g * h) * M) = (528 * (g * h)) * M := by ring
      _ ≤ 2 ^ k * M := Nat.mul_le_mul_right _ hk
  have hD : 2 ^ k * ((g * h) * k + (g * h) * (g * (k + 1))) + (g * h) * M ≤ 2 ^ k * M := by
    omega
  have hE : g * h * r ≤ 2 ^ k * (M * e) := by
    have : g * h * r = (2 ^ k * ((g * h) * k + (g * h) * (g * (k + 1))) + (g * h) * M) * e := by
      rw [hr, hP_def]; ring
    rw [this]
    calc (2 ^ k * ((g * h) * k + (g * h) * (g * (k + 1))) + (g * h) * M) * e
        ≤ (2 ^ k * M) * e := Nat.mul_le_mul_right _ hD
      _ = 2 ^ k * (M * e) := by ring
  omega

end TPLG
