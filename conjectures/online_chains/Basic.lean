import Mathlib

/-! Cores, doubly stochastic matrices on them, and the harmonic value of a state. -/

namespace OnlineChains
open Finset
open scoped Classical

variable {n : ℕ}

abbrev Rel (n : ℕ) := Fin n → Fin n → Prop
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

/-- Every pair lies on a perfect matching, and there is one. -/
structure IsCore (G : Rel n) : Prop where
  pm : ∃ σ : Equiv.Perm (Fin n), ∀ i, G i (σ i)
  cov : ∀ a b, G a b → ∃ σ : Equiv.Perm (Fin n), (∀ i, G i (σ i)) ∧ σ a = b

/-- Doubly stochastic matrices that vanish off `G`. -/
structure DS (G : Rel n) (D : Mat n) : Prop where
  nonneg : ∀ a b, 0 ≤ D a b
  supp : ∀ a b, ¬ G a b → D a b = 0
  row : ∀ a, ∑ b, D a b = 1
  col : ∀ b, ∑ a, D a b = 1

/-- `∑ D / c ≤ 1 / M` for every doubly stochastic `D` on `G`. -/
structure Val (G : Rel n) (c : Mat n) (M : ℝ) : Prop where
  pos : ∀ a b, G a b → 0 < c a b
  Mpos : 0 < M
  le : ∀ D, DS G D → ∑ a, ∑ b, D a b / c a b ≤ 1 / M

def flip' (G : Rel n) : Rel n := fun a b => G b a
def tr (c : Mat n) : Mat n := fun a b => c b a

/-- The matrix of a permutation. -/
def pmat (σ : Equiv.Perm (Fin n)) : Mat n := fun a b => if σ a = b then 1 else 0

theorem pmat_DS {G : Rel n} {σ : Equiv.Perm (Fin n)} (h : ∀ i, G i (σ i)) : DS G (pmat σ) where
  nonneg a b := by unfold pmat; split_ifs <;> norm_num
  supp a b hab := by
    unfold pmat
    rw [if_neg]
    rintro rfl
    exact hab (h a)
  row a := by simp [pmat]
  col b := by
    have : ∀ a, (pmat σ a b) = if a = σ.symm b then 1 else 0 := by
      intro a
      unfold pmat
      congr 1
      rw [Equiv.eq_symm_apply]
    simp [this]

theorem DS.flip {G : Rel n} {D : Mat n} (h : DS G D) : DS (flip' G) (tr D) :=
  ⟨fun a b => h.nonneg b a, fun a b hab => h.supp b a hab, h.col, h.row⟩

theorem IsCore.flip {G : Rel n} (h : IsCore G) : IsCore (flip' G) := by
  constructor
  · obtain ⟨σ, hσ⟩ := h.pm
    refine ⟨σ.symm, fun i => ?_⟩
    have := hσ (σ.symm i)
    simpa [flip'] using this
  · intro a b hab
    obtain ⟨σ, hσ, e⟩ := h.cov b a hab
    refine ⟨σ.symm, fun i => ?_, ?_⟩
    · have := hσ (σ.symm i)
      simpa [flip'] using this
    · rw [← e]; simp

theorem Val.flip {G : Rel n} {c : Mat n} {M : ℝ} (h : Val G c M) : Val (flip' G) (tr c) M := by
  refine ⟨fun a b hab => h.pos b a hab, h.Mpos, fun D hD => ?_⟩
  have := h.le (tr D) hD.flip
  rw [Finset.sum_comm] at this
  exact this

theorem DS.mul {G₁ G₂ H : Rel n} {P Q : Mat n} (hP : DS G₁ P) (hQ : DS G₂ Q)
    (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) : DS H (fun l t => ∑ m, P l m * Q m t) where
  nonneg l t := Finset.sum_nonneg fun m _ => mul_nonneg (hP.nonneg _ _) (hQ.nonneg _ _)
  supp l t h := by
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : G₁ l m
    · by_cases h2 : G₂ m t
      · exact absurd (hc l m t h1 h2) h
      · rw [hQ.supp _ _ h2, mul_zero]
    · rw [hP.supp _ _ h1, zero_mul]
  row l := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hQ.row, hP.row]
  col t := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hQ.col, hP.col]

/-- Convex combinations. -/
theorem DS.mix {G : Rel n} {P Q : Mat n} (hP : DS G P) (hQ : DS G Q) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : DS G (fun l t => a * P l t + b * Q l t) where
  nonneg l t := add_nonneg (mul_nonneg ha (hP.nonneg _ _)) (mul_nonneg hb (hQ.nonneg _ _))
  supp l t h := by rw [hP.supp _ _ h, hQ.supp _ _ h]; ring
  row l := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.row, hQ.row]; linarith
  col l := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.col, hQ.col]; linarith

/-- (0.1) -/
theorem Val.le_entry {G : Rel n} {c : Mat n} {M : ℝ} (h : Val G c M) (hG : IsCore G) {a b : Fin n}
    (hab : G a b) : M ≤ c a b := by
  obtain ⟨σ, hσ, e⟩ := hG.cov a b hab
  have h1 := h.le _ (pmat_DS hσ)
  have h2 : ∀ i, ∑ j, pmat σ i j / c i j = 1 / c i (σ i) := by
    intro i
    simp [pmat, ite_div]
  simp only [h2] at h1
  have h3 : 1 / c a (σ a) ≤ ∑ i, 1 / c i (σ i) :=
    Finset.single_le_sum (f := fun i => 1 / c i (σ i))
      (fun i _ => (one_div_pos.2 (h.pos _ _ (hσ i))).le) (Finset.mem_univ a)
  rw [e] at h3
  exact (one_div_le_one_div (h.pos _ _ hab) h.Mpos).1 (h3.trans h1)

/-- (0.2), (0.3) -/
theorem Val.sub {G : Rel n} {c c' : Mat n} {M δ : ℝ} (h : Val G c M) (hG : IsCore G) (hδ : 0 ≤ δ)
    (hM : δ < M) (hc : ∀ a b, G a b → c a b - δ ≤ c' a b) : Val G c' (M - δ) := by
  have hM' : 0 < M - δ := sub_pos.2 hM
  have key : ∀ a b, G a b → c a b * ((M - δ) / M) ≤ c' a b := by
    intro a b hab
    refine le_trans ?_ (hc a b hab)
    have h1 := h.le_entry hG hab
    have h2 := h.Mpos
    rw [mul_div_assoc', div_le_iff₀ h2]
    nlinarith
  have pos : ∀ a b, G a b → 0 < c' a b := fun a b hab =>
    lt_of_lt_of_le (mul_pos (h.pos a b hab) (div_pos hM' h.Mpos)) (key a b hab)
  refine ⟨pos, hM', fun D hD => ?_⟩
  have : ∑ a, ∑ b, D a b / c' a b ≤ ∑ a, ∑ b, (D a b / c a b) * (M / (M - δ)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hab : G a b
    · have h1 : D a b / c' a b ≤ D a b / (c a b * ((M - δ) / M)) :=
        div_le_div_of_nonneg_left (hD.nonneg _ _)
          (mul_pos (h.pos a b hab) (div_pos hM' h.Mpos)) (key a b hab)
      refine h1.trans (le_of_eq ?_)
      have := (h.pos a b hab).ne'
      have := h.Mpos.ne'
      field_simp
    · rw [hD.supp a b hab]; simp
  refine this.trans ?_
  simp only [← Finset.sum_mul]
  have h1 := h.le D hD
  have h2 : 0 < M / (M - δ) := div_pos h.Mpos hM'
  calc _ ≤ 1 / M * (M / (M - δ)) := mul_le_mul_of_nonneg_right h1 h2.le
    _ = 1 / (M - δ) := by have := h.Mpos.ne'; field_simp

theorem Val.mono_c {G : Rel n} {c c' : Mat n} {M : ℝ} (h : Val G c M) (hG : IsCore G)
    (hc : ∀ a b, G a b → c a b ≤ c' a b) : Val G c' M := by
  have := h.sub hG le_rfl h.Mpos (c' := c') (by simpa using hc)
  simpa using this

theorem Val.mono_M {G : Rel n} {c : Mat n} {M M' : ℝ} (h : Val G c M) (h0 : 0 < M') (hM : M' ≤ M) :
    Val G c M' :=
  ⟨h.pos, h0, fun D hD => (h.le D hD).trans (one_div_le_one_div_of_le h0 hM)⟩

/-- A core carries a doubly stochastic matrix that is positive on all of it. -/
theorem IsCore.exists_full {G : Rel n} (h : IsCore G) :
    ∃ U, DS G U ∧ ∀ a b, G a b → 0 < U a b := by
  obtain ⟨σ₀, h₀⟩ := h.pm
  suffices H : ∀ S : Finset (Fin n × Fin n), ∃ U, DS G U ∧ ∀ p ∈ S, G p.1 p.2 → 0 < U p.1 p.2 by
    obtain ⟨U, hU, hp⟩ := H Finset.univ
    exact ⟨U, hU, fun a b => hp (a, b) (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨pmat σ₀, pmat_DS h₀, by simp⟩
  | insert p S _ ih =>
    obtain ⟨U, hU, hS⟩ := ih
    by_cases hp : G p.1 p.2
    · obtain ⟨σ, hσ, e⟩ := h.cov _ _ hp
      refine ⟨_, hU.mix (pmat_DS hσ) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num)
        (by norm_num), ?_⟩
      intro q hq hGq
      have n1 := hU.nonneg q.1 q.2
      have n2 := (pmat_DS hσ).nonneg q.1 q.2
      rcases Finset.mem_insert.1 hq with rfl | hq
      · have : pmat σ q.1 q.2 = 1 := by simp [pmat, e]
        rw [this]; linarith
      · have := hS q hq hGq
        linarith
    · refine ⟨U, hU, fun q hq hGq => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd hGq hp
      · exact hS q hq hGq

end OnlineChains
