import conjectures.outerthickness_complete_graphs.Statement
import conjectures.outerthickness_complete_graphs.Nine
import conjectures.outerthickness_complete_graphs.TabS03
import conjectures.outerthickness_complete_graphs.TabS06
import conjectures.outerthickness_complete_graphs.TabS12
import conjectures.outerthickness_complete_graphs.TabS15
import conjectures.outerthickness_complete_graphs.TabF21
import conjectures.outerthickness_complete_graphs.TabF24
import conjectures.outerthickness_complete_graphs.PartC

/-!
# Proof of `Claim`

With `m = 3 j` (so `12 j + 3 = 4 m + 3`):
- `m = 9 w`: `OT.nine` (blow-up of the pattern of size 9; Nine.lean);
- `m = 3, 6, 12, 15`: the strict solutions `strict_m03`, `strict_m06`, `strict_m12`,
  `strict_m15` (tables TabS03 ... TabS15, as families with `s = 0`), Theorem A (`OTG.genA`);
- `m = 21 + 9 k`, `m = 24 + 9 k`: the growing families `family_q21_s9`, `family_q24_s9`
  (TabF21, TabF24), Theorem C and Theorem A (`OTG.Fam.famC`).

This is part (A) of `Claim` (`partA` below). Part (B) is `OTG.partB` (PartB.lean: twisted
solutions and twisted families, lifted; GenT.lean and the tables TabW*, TabG*), part (C) is
`OTG.partC` (PartC.lean: the arithmetic of the Corollary of PROOF.md, from (A) and (B)).
-/

theorem cov_of_eq {n t n' t' : ℕ} (h : Outerthickness.CoveredByCircular n t) (h1 : n = n')
    (h2 : t = t') : Outerthickness.CoveredByCircular n' t' := h1 ▸ h2 ▸ h

theorem fam_cov {F : OTG.Fam} (hF : F.Ok) {q s : ℕ} (hq : F.q = q) (hs : F.s = s) (k : ℕ) :
    Outerthickness.CoveredByCircular (4 * (q + k * s) + 3) (q + k * s + 1) := by
  have := OTG.Fam.famC hF k
  rw [hq, hs] at this
  exact this

theorem partA : ∀ j : ℕ, 1 ≤ j → Outerthickness.CoveredByCircular (12 * j + 3) (3 * j + 1) := by
  intro j hj
  have hr : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr'⟩ : ∃ r, r = j % 3 := ⟨_, rfl⟩
  rw [← hr'] at hr
  interval_cases r
  · obtain ⟨w, rfl⟩ : ∃ w, j = 3 * w := ⟨j / 3, by omega⟩
    exact cov_of_eq (OT.nine w (by omega)) (by omega) (by omega)
  · by_cases h1 : j = 1
    · exact cov_of_eq (fam_cov OTG.S03_ok (q := 3) (s := 0) rfl rfl 0) (by omega) (by omega)
    by_cases h4 : j = 4
    · exact cov_of_eq (fam_cov OTG.S12_ok (q := 12) (s := 0) rfl rfl 0) (by omega) (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, j = 7 + 3 * k := ⟨(j - 7) / 3, by omega⟩
    exact cov_of_eq (fam_cov OTG.F21_ok (q := 21) (s := 9) rfl rfl k) (by omega) (by omega)
  · by_cases h2 : j = 2
    · exact cov_of_eq (fam_cov OTG.S06_ok (q := 6) (s := 0) rfl rfl 0) (by omega) (by omega)
    by_cases h5 : j = 5
    · exact cov_of_eq (fam_cov OTG.S15_ok (q := 15) (s := 0) rfl rfl 0) (by omega) (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, j = 8 + 3 * k := ⟨(j - 8) / 3, by omega⟩
    exact cov_of_eq (fam_cov OTG.F24_ok (q := 24) (s := 9) rfl rfl k) (by omega) (by omega)

theorem result : Claim := ⟨partA, OTG.partB, OTG.partC partA⟩
