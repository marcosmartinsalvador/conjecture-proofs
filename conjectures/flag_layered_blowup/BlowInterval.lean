import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.BlowDefs
import conjectures.flag_layered_blowup.SumSplit

namespace FlagBlow

open Finset

/-! Theorem 1 of `PROOF.md`, "Intervals": for every nonempty `S` the layers of the blow-up
that have a member containing `S` form an interval.

Sketch (from `PROOF.md`). `S ⊆ M(E₀, i₀)`: `S` has at most one label, and its copies are
`(v, j_v)` for `v` in a set `σ ⊆ E₀`, `k = |σ|`, `c = ∑_{v ∈ σ} j_v`. For a member `E ⊇ σ`
the members `M(E, i)` containing the copies of `S` are those with `i = j` on `σ`, so their
layers are exactly `J(E) = [s λ(E) + c, s λ(E) + c + (q - k)(s - 1)]` (use `sum_split` on
`E \ σ`). If `S` has a label it is `x_{E₀}` and the layers are `J(E₀)`. Otherwise
`σ ≠ ∅`, `λ[σ]` is an interval by the base's interval property, and consecutive `J`'s touch
when `k < q`; when `k = q`, `σ = E₀` is the only member containing `σ`. -/

lemma inl_mem_M {n s : ℕ} {E : Finset (Fin n)} {i : Fin n → Fin s} {v : Fin n} {x : Fin s} :
    (Sum.inl (v, x) : W n s) ∈ M E i ↔ v ∈ E ∧ i v = x := by
  unfold M
  rw [mem_insert, mem_map]
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact absurd h (by simp)
    · simp only [copyEmb] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hw, rfl⟩
  · rintro ⟨hv, rfl⟩
    exact Or.inr ⟨v, hv, rfl⟩

lemma inr_mem_M {n s : ℕ} {E E' : Finset (Fin n)} {i : Fin n → Fin s} :
    (Sum.inr E' : W n s) ∈ M E i ↔ E' = E := by
  unfold M copyEmb
  simp

lemma subset_M {n s : ℕ} {E : Finset (Fin n)} {i : Fin n → Fin s} {S : Finset (W n s)}
    (h1 : ∀ v x, (Sum.inl (v, x) : W n s) ∈ S → v ∈ E ∧ i v = x)
    (h2 : ∀ E', (Sum.inr E' : W n s) ∈ S → E' = E) : S ⊆ M E i := by
  intro y hy
  rcases y with ⟨v, x⟩ | E'
  · exact inl_mem_M.mpr (h1 v x hy)
  · exact inr_mem_M.mpr (h2 E' hy)

/-- The layer sums of the members `M(E, i)` with `i = j` on `σ ⊆ E`. -/
lemma sum_bounds {n s : ℕ} {E σ : Finset (Fin n)} (hσE : σ ⊆ E) {i j : Fin n → Fin s}
    (hij : ∀ v ∈ σ, i v = j v) :
    ∑ v ∈ σ, (j v : ℕ) ≤ ∑ v ∈ E, (i v : ℕ) ∧
      ∑ v ∈ E, (i v : ℕ) ≤ ∑ v ∈ σ, (j v : ℕ) + (E.card - σ.card) * (s - 1) := by
  have h1 : ∑ v ∈ E, (i v : ℕ) = ∑ v ∈ E \ σ, (i v : ℕ) + ∑ v ∈ σ, (j v : ℕ) := by
    rw [← sum_sdiff hσE]
    congr 1
    exact sum_congr rfl (fun v hv => by rw [hij v hv])
  have h2 : ∑ v ∈ E \ σ, (i v : ℕ) ≤ (E \ σ).card * (s - 1) := by
    have := sum_le_card_nsmul (E \ σ) (fun v => (i v : ℕ)) (s - 1)
      (fun v _ => by have := (i v).isLt; omega)
    simpa using this
  rw [card_sdiff_of_subset hσE] at h2
  omega

/-- Every value of the window is reached by some `i` equal to `j` on `σ`. -/
lemma window {n s : ℕ} (hs : 1 ≤ s) {E σ : Finset (Fin n)} (hσE : σ ⊆ E)
    (j : Fin n → Fin s) {d : ℕ} (hd : d ≤ (E.card - σ.card) * (s - 1)) :
    ∃ i : Fin n → Fin s, (∀ v ∈ σ, i v = j v) ∧
      ∑ v ∈ E, (i v : ℕ) = ∑ v ∈ σ, (j v : ℕ) + d := by
  obtain ⟨i, hi1, hi2⟩ :=
    sum_split (E \ σ) hs (d := d) (by rwa [card_sdiff_of_subset hσE]) j
  have hσ : ∀ v ∈ σ, i v = j v := fun v hv => hi1 v (fun h => (mem_sdiff.mp h).2 hv)
  refine ⟨i, hσ, ?_⟩
  rw [← sum_sdiff hσE, hi2, sum_congr rfl (fun v hv => by rw [hσ v hv])]
  omega

/-- Choice of a base layer whose window contains `b`. -/
lemma choose_layer {s lo hi b c₀ D : ℕ} (hs : 1 ≤ s) (hD : s - 1 ≤ D) (hlh : lo ≤ hi)
    (h1 : s * lo + c₀ ≤ b) (h2 : b ≤ s * hi + c₀ + D) :
    ∃ τ, lo ≤ τ ∧ τ ≤ hi ∧ s * τ + c₀ ≤ b ∧ b ≤ s * τ + c₀ + D := by
  obtain ⟨e, he⟩ : ∃ e, e = b - c₀ := ⟨_, rfl⟩
  have hle : s * lo ≤ e := by omega
  have hq1 : s * (e / s) ≤ e := Nat.mul_div_le e s
  have hq2 : e < s * (e / s) + s := by
    have h3 := Nat.div_add_mod e s
    have h4 := Nat.mod_lt e (show s > 0 by omega)
    omega
  have hlo : lo ≤ e / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
  by_cases hcase : hi ≤ e / s
  · refine ⟨hi, hlh, le_rfl, ?_, h2⟩
    have : s * hi ≤ s * (e / s) := Nat.mul_le_mul_left s hcase
    omega
  · exact ⟨e / s, hlo, by omega, by omega, by omega⟩

/-- The base layers between two layers with a member containing `σ` have one too. -/
lemma base_between {q n t : ℕ} {L : Fin t → Set (Finset (Fin n))} (hL : IsOneLayered q L)
    {σ : Finset (Fin n)} (hσ : σ.Nonempty) {τ₁ τ₂ : Fin t} {E₁ E₂ : Finset (Fin n)}
    (hE₁ : E₁ ∈ L τ₁) (h₁ : σ ⊆ E₁) (hE₂ : E₂ ∈ L τ₂) (h₂ : σ ⊆ E₂) (τ : Fin t)
    (hlo : min (τ₁ : ℕ) τ₂ ≤ τ) (hhi : (τ : ℕ) ≤ max (τ₁ : ℕ) τ₂) :
    ∃ E ∈ L τ, σ ⊆ E := by
  rcases le_total (τ₁ : ℕ) τ₂ with h | h
  · exact hL.2.2.2 σ hσ τ₁ τ τ₂ (Fin.le_iff_val_le_val.mpr (by omega))
      (Fin.le_iff_val_le_val.mpr (by omega)) ⟨E₁, hE₁, h₁⟩ ⟨E₂, hE₂, h₂⟩
  · exact hL.2.2.2 σ hσ τ₂ τ τ₁ (Fin.le_iff_val_le_val.mpr (by omega))
      (Fin.le_iff_val_le_val.mpr (by omega)) ⟨E₂, hE₂, h₂⟩ ⟨E₁, hE₁, h₁⟩

theorem blow_interval {q n t s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {L : Fin t → Set (Finset (Fin n))} (hL : IsOneLayered q L)
    (S : Finset (W n s)) (hS : S.Nonempty) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : ∃ F ∈ BlowLayer s L a, S ⊆ F) (hc : ∃ F ∈ BlowLayer s L c, S ⊆ F) :
    ∃ F ∈ BlowLayer s L b, S ⊆ F := by
  obtain ⟨Fa, ⟨τa, Ea, hEa, ia, rfl, hla⟩, hSa⟩ := ha
  obtain ⟨Fc, ⟨τc, Ec, hEc, ic, rfl, hlc⟩, hSc⟩ := hc
  -- the base vertices of the copies in `S`
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Ea.filter (fun v => (Sum.inl (v, ia v) : W n s) ∈ S) :=
    ⟨_, rfl⟩
  have hcopy : ∀ v x, (Sum.inl (v, x) : W n s) ∈ S → v ∈ σ ∧ ia v = x := by
    intro v x hx
    obtain ⟨hv, rfl⟩ := inl_mem_M.mp (hSa hx)
    exact ⟨by rw [hσdef]; exact mem_filter.mpr ⟨hv, hx⟩, rfl⟩
  have hσa : σ ⊆ Ea := by rw [hσdef]; exact filter_subset _ _
  have hσc : σ ⊆ Ec ∧ ∀ v ∈ σ, ic v = ia v := by
    have h : ∀ v ∈ σ, v ∈ Ec ∧ ic v = ia v := by
      intro v hv
      rw [hσdef] at hv
      exact inl_mem_M.mp (hSc (mem_filter.mp hv).2)
    exact ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩
  have hcardA : Ea.card = q := hL.2.1 τa Ea hEa
  have hcardC : Ec.card = q := hL.2.1 τc Ec hEc
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = ∑ v ∈ σ, (ia v : ℕ) := ⟨_, rfl⟩
  have bA := sum_bounds (s := s) hσa (i := ia) (j := ia) (fun v _ => rfl)
  have bC := sum_bounds hσc.1 hσc.2
  rw [← hc₀, hcardA] at bA
  rw [← hc₀, hcardC] at bC
  have hσq : σ.card ≤ q := hcardA ▸ card_le_card hσa
  -- a member of the base containing `σ` (and the label, if any) in a layer whose window
  -- contains `b` gives the member of the blow-up
  have finish : ∀ (τ : Fin t) (E : Finset (Fin n)), E ∈ L τ → σ ⊆ E →
      (∀ E', (Sum.inr E' : W n s) ∈ S → E' = E) → s * (τ : ℕ) + c₀ ≤ b →
      b ≤ s * (τ : ℕ) + c₀ + (q - σ.card) * (s - 1) → ∃ F ∈ BlowLayer s L b, S ⊆ F := by
    intro τ E hE hσE hlab h1 h2
    have hcard : E.card = q := hL.2.1 τ E hE
    obtain ⟨i, hi1, hi2⟩ := window hs hσE ia (d := b - s * (τ : ℕ) - c₀)
      (by rw [hcard]; omega)
    refine ⟨M E i, ⟨τ, E, hE, i, rfl, ?_⟩, subset_M ?_ hlab⟩
    · rw [hi2, ← hc₀]
      omega
    · intro v x hx
      obtain ⟨hv, rfl⟩ := hcopy v x hx
      exact ⟨hσE hv, hi1 v hv⟩
  -- if both given members come from the same base member, its window is the answer
  have same : Ea = Ec → ∃ F ∈ BlowLayer s L b, S ⊆ F := by
    intro hEq
    have hτ : τa = τc := hL.2.2.1 τa τc Ea hEa (hEq ▸ hEc)
    subst hτ
    exact finish τa Ea hEa hσa (fun E' h => inr_mem_M.mp (hSa h)) (by omega) (by omega)
  by_cases hlab : ∃ E', (Sum.inr E' : W n s) ∈ S
  · obtain ⟨E', hE'⟩ := hlab
    exact same ((inr_mem_M.mp (hSa hE')).symm.trans (inr_mem_M.mp (hSc hE')))
  · have hlab' : ∀ E', (Sum.inr E' : W n s) ∈ S → E' = Ec := fun E' h => absurd ⟨E', h⟩ hlab
    have hσne : σ.Nonempty := by
      obtain ⟨y, hy⟩ := hS
      rcases y with ⟨v, x⟩ | E'
      · exact ⟨v, (hcopy v x hy).1⟩
      · exact absurd ⟨E', hy⟩ hlab
    by_cases hk : σ.card = q
    · apply same
      have h1 : σ = Ea := eq_of_subset_of_card_le hσa (by omega)
      have h2 : σ = Ec := eq_of_subset_of_card_le hσc.1 (by omega)
      rw [← h1, ← h2]
    · have hD : s - 1 ≤ (q - σ.card) * (s - 1) :=
        Nat.le_mul_of_pos_left (s - 1) (by omega)
      obtain ⟨τ, hτ1, hτ2, hτ3, hτ4⟩ := choose_layer (lo := min (τa : ℕ) τc)
        (hi := max (τa : ℕ) τc) (b := b) (c₀ := c₀) hs hD (min_le_max) (by
          have : s * min (τa : ℕ) τc ≤ s * τa := Nat.mul_le_mul_left s (min_le_left _ _)
          omega) (by
          have : s * (τc : ℕ) ≤ s * max (τa : ℕ) τc := Nat.mul_le_mul_left s (le_max_right _ _)
          omega)
      have hτt : τ < t := lt_of_le_of_lt hτ2 (max_lt τa.isLt τc.isLt)
      obtain ⟨E, hE, hσE⟩ := base_between hL hσne hEa hσa hEc hσc.1 ⟨τ, hτt⟩ hτ1 hτ2
      exact finish ⟨τ, hτt⟩ E hE hσE (fun E' h => absurd ⟨E', h⟩ hlab) hτ3 hτ4

end FlagBlow
