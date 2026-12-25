import conjectures.heawood_empire.SmallFast
import conjectures.heawood_empire.Signs

/-! # From a table to maps, in the form in which the classes modulo 12 are put together -/

namespace HeawoodEmpire

/-- `n` empires of `m` countries on a one-sided surface that is as small as the bound allows. -/
def Best (m n : ℕ) : Prop :=
  ∃ χ : ℤ, Possible false χ m n ∧ 6 * ((m * n : ℤ) - χ) < (n * (n - 1) : ℤ) + 6

/-- The numbers `m` that a table with `hc` pieces in the head and `2 t + Na` rungs gives. -/
def Cov (hc : ℕ) (Na : ℤ) (t m : ℕ) : Prop :=
  (hc : ℤ) ≤ m ∧ (m : ℤ) + 1 ≤ hc + 2 * t + Na ∧ ((hc : ℤ) + Na + m) % 2 = 1
instance (hc Na t m) : Decidable (Cov hc Na t m) := by unfold Cov; infer_instance

theorem Cov.get {hc Na t m} (h : Cov hc Na t m) :
    ∃ N J : ℕ, (N : ℤ) = 2 * t + Na ∧ 0 < N ∧ 2 * J < N ∧ m = hc + (N - 1 - 2 * J) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(2 * t + Na).toNat, ((hc + (2 * t + Na) - 1 - m) / 2).toNat, ?_, ?_, ?_, ?_⟩ <;> omega

theorem Num.good {T : Num} (h : T.Ok) {m n : ℕ} (e1 : T.m = m) (e2 : T.n = n) : Best m n := by
  subst e1 e2; exact map h
theorem Num.goodS {T : Num} {F S J K B} (h : T.OkQ F S J K B) {m n : ℕ} (e1 : T.m = m) (e2 : T.n = n) : Best m n := by
  subst e1 e2; exact mapS h.okS

namespace Head

theorem Tab.good {T : Tab} (h : T.Ok) {r hc : ℕ} {Na : ℤ} {t m : ℕ} (c : Cov hc Na t m)
    (e1 : T.H.r = r) (e2 : T.H.hc = hc) (e3 : T.H.Na = Na) : Best m (12 * t + r) := by
  subst e1 e2 e3
  obtain ⟨N, J, h1, h2, h3, h4⟩ := c.get
  exact Tab.maps h h1 h2 h3 rfl h4

theorem Sg.good {H : Head} {sg l} (h : BaseOk H []) (hT : Flips H sg l) {r hc : ℕ} {Na : ℤ} {t m : ℕ}
    (c : Cov hc Na t m) (hb : 6 * H.Na + 3 * H.k ≤ (H.r : ℤ) - 1)
    (e1 : H.r = r) (e2 : H.hc = hc) (e3 : H.Na = Na) : Best m (12 * t + r) := by
  subst e1 e2 e3
  obtain ⟨N, J, h1, h2, h3, h4⟩ := c.get
  exact maps h hT hb h1 h2 h3 rfl h4

theorem StarOk.good {H : Head} {W : Sew H.k} (h : StarOk H W) {r hc : ℕ} {Na : ℤ} {t m : ℕ}
    (c : Cov hc Na t m) (e0 : W.T = 1) (ht : W.t0 + W.τ ≤ t)
    (e1 : H.r = r) (e2 : H.hc = hc) (e3 : H.Na = Na) : Best m (12 * t + r) := by
  subst e1 e2 e3
  obtain ⟨N, J, h1, h2, h3, h4⟩ := c.get
  exact StarOk.maps h (t := t - W.τ) (by rw [e0]; omega) (by omega) h1 h2 h3 rfl h4

end Head
end HeawoodEmpire
