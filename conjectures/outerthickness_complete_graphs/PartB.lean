import conjectures.outerthickness_complete_graphs.TabW04e1
import conjectures.outerthickness_complete_graphs.TabW04e3
import conjectures.outerthickness_complete_graphs.TabW05e1
import conjectures.outerthickness_complete_graphs.TabW05e3
import conjectures.outerthickness_complete_graphs.TabW07e3
import conjectures.outerthickness_complete_graphs.TabG07e1
import conjectures.outerthickness_complete_graphs.TabG08e1
import conjectures.outerthickness_complete_graphs.TabG08e3
import conjectures.outerthickness_complete_graphs.TabG09e1
import conjectures.outerthickness_complete_graphs.TabG09e3
import conjectures.outerthickness_complete_graphs.TabG10e1
import conjectures.outerthickness_complete_graphs.TabG10e3
import conjectures.outerthickness_complete_graphs.TabG11e3

/-!
# Part (4) of the Theorem of PROOF.md: `K_{4ud+3}` for `u ≥ 4`, `u ≠ 6`, `d ≥ 5` odd

Let `ε = d mod 4` (1 or 3). A twisted solution of size `u` and type `ε` of reach at most `d`
is taken from the tables (as a member of a twisted family, or a single one), lifted by `d`
(`OTG.TF.cover`: Theorems G, E and A). The case split follows the proof of Proposition T of
PROOF.md, with the families of the sizes `8 + 4k` in place of Theorem F (stretching):
- `u = 4`, `u = 5`: the single twisted solutions of sizes 4 and 5 (both types);
- `u ≡ 0 (mod 4)`, `u ≥ 8`: the family of the sizes `8 + 4k` of type `ε`;
- `u ≡ 1`, `u ≥ 9`: the family `9 + 4k`; `u ≡ 2`, `u ≥ 10`: the family `10 + 4k`;
- `u ≡ 3`: type 1: the family `7 + 4k`; type 3: `u = 7` the single solution, `u ≥ 11` the
  family `11 + 4k`.
Reaches: type 1 tables at most 5 ≤ d; type 3 tables at most 7, and `d ≡ 3 (mod 4)`, `d ≥ 5`
gives `d ≥ 7`.
-/

namespace OTG

theorem cov_eq {n t n' t' : ℕ} (h : Outerthickness.CoveredByCircular n t) (h1 : n = n')
    (h2 : t = t') : Outerthickness.CoveredByCircular n' t' := h1 ▸ h2 ▸ h

theorem tw_cov {F : TF} (hF : F.Ok) {q s eps beta : ℕ} (hq : F.q = q) (hs : F.s = s)
    (he : F.eps = eps) (hb : F.beta = beta) (k : ℕ) {d : ℕ} (hd : d % 4 = eps)
    (hbd : beta ≤ d) :
    Outerthickness.CoveredByCircular (4 * (d * (q + k * s)) + 3) (d * (q + k * s) + 1) := by
  have := TF.cover hF k (d := d) (by rw [he]; exact hd) (by rw [hb]; exact hbd)
  rw [hq, hs] at this
  exact this

/-- a member of the family `q + 4 k` of a table, for the size `u` -/
theorem fam_case {F : TF} (hF : F.Ok) {q eps beta : ℕ} (hq : F.q = q) (hs : F.s = 4)
    (he : F.eps = eps) (hb : F.beta = beta) {u d : ℕ} (hu : q ≤ u) (hu4 : u % 4 = q % 4)
    (hd : d % 4 = eps) (hbd : beta ≤ d) :
    Outerthickness.CoveredByCircular (4 * (u * d) + 3) (u * d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, u = q + k * 4 := ⟨(u - q) / 4, by omega⟩
  exact cov_eq (tw_cov hF hq hs he hb k hd hbd) (by ring) (by ring)

/-- a single twisted solution (`s = 0`), for the size `u = q` -/
theorem one_case {F : TF} (hF : F.Ok) {q eps beta : ℕ} (hq : F.q = q) (hs : F.s = 0)
    (he : F.eps = eps) (hb : F.beta = beta) {d : ℕ} (hd : d % 4 = eps) (hbd : beta ≤ d) :
    Outerthickness.CoveredByCircular (4 * (q * d) + 3) (q * d + 1) :=
  cov_eq (tw_cov hF hq hs he hb 0 hd hbd) (by ring) (by ring)

/-- **Part (4)** (upper bound): for `u ≥ 4`, `u ≠ 6` and odd `d ≥ 5`, the complete graph on
`4 u d + 3` vertices is the union of `u d + 1` graphs with circular drawings. -/
theorem partB : ∀ u d : ℕ, 4 ≤ u → u ≠ 6 → 5 ≤ d → d % 2 = 1 →
    Outerthickness.CoveredByCircular (4 * (u * d) + 3) (u * d + 1) := by
  intro u d hu h6 hd5 hdo
  have hr : u % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with h1 | h3
  · -- type 1 (reach at most 5)
    obtain ⟨r, hr'⟩ : ∃ r, r = u % 4 := ⟨_, rfl⟩
    rw [← hr'] at hr
    interval_cases r
    · by_cases h : u = 4
      · subst h; exact one_case W04e1_ok (q := 4) (eps := 1) (beta := 5) rfl rfl rfl rfl h1 hd5
      · exact fam_case G08e1_ok (q := 8) (eps := 1) (beta := 4) rfl rfl rfl rfl (by omega) (by omega) h1 (by omega)
    · by_cases h : u = 5
      · subst h; exact one_case W05e1_ok (q := 5) (eps := 1) (beta := 5) rfl rfl rfl rfl h1 hd5
      · exact fam_case G09e1_ok (q := 9) (eps := 1) (beta := 5) rfl rfl rfl rfl (by omega) (by omega) h1 hd5
    · exact fam_case G10e1_ok (q := 10) (eps := 1) (beta := 5) rfl rfl rfl rfl (by omega) (by omega) h1 hd5
    · exact fam_case G07e1_ok (q := 7) (eps := 1) (beta := 5) rfl rfl rfl rfl (by omega) (by omega) h1 hd5
  · -- type 3 (reach at most 7; here d ≥ 7)
    have hd7 : 7 ≤ d := by omega
    obtain ⟨r, hr'⟩ : ∃ r, r = u % 4 := ⟨_, rfl⟩
    rw [← hr'] at hr
    interval_cases r
    · by_cases h : u = 4
      · subst h; exact one_case W04e3_ok (q := 4) (eps := 3) (beta := 7) rfl rfl rfl rfl h3 hd7
      · exact fam_case G08e3_ok (q := 8) (eps := 3) (beta := 7) rfl rfl rfl rfl (by omega) (by omega) h3 hd7
    · by_cases h : u = 5
      · subst h; exact one_case W05e3_ok (q := 5) (eps := 3) (beta := 3) rfl rfl rfl rfl h3 (by omega)
      · exact fam_case G09e3_ok (q := 9) (eps := 3) (beta := 7) rfl rfl rfl rfl (by omega) (by omega) h3 hd7
    · exact fam_case G10e3_ok (q := 10) (eps := 3) (beta := 7) rfl rfl rfl rfl (by omega) (by omega) h3 hd7
    · by_cases h : u = 7
      · subst h; exact one_case W07e3_ok (q := 7) (eps := 3) (beta := 3) rfl rfl rfl rfl h3 (by omega)
      · exact fam_case G11e3_ok (q := 11) (eps := 3) (beta := 7) rfl rfl rfl rfl (by omega) (by omega) h3 hd7

end OTG
