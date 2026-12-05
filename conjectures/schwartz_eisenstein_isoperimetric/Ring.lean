import conjectures.schwartz_eisenstein_isoperimetric.Develop
import conjectures.schwartz_eisenstein_isoperimetric.RingDef

/-!
# The ring lemma (PROOF.md Lemma A (b)) in the plane

For a cone lift `p` and any radius `r`, let `J` be the set of window indices
`j ∈ [0, 4r + 1]` whose edge `ringEdge p r j` is a fold. Then `#J` is even and not `0`, and
`#J = 2` only if `J = {0, 2r + 1}` (the two ray edges). No hypothesis on `r` is needed in
the plane; the hypotheses of Lemma A only serve to pass to the quotient (`Embed.lean`).

Proof: walk from `F₀ = ringFace p r 0` through the window to `ρ F₀` (`ρ = rotAt p`),
crossing `ringEdge p r 1, …, ringEdge p r (4r + 1)` and then `ρ (ringEdge p r 0)`
(`ring_adj`, `ring_close`). With a developing map `D` (`develop_exists`):
`D (ρ F₀) = D F₀ * τ₁ * ⋯ * τ_{4r+1} * τ(ρ e₀)` and `D (ρ F₀) = D F₀ * ρ⁻¹`
(`develop_equivariant`), with `τ(ρ e₀) = ρ τ(e₀) ρ⁻¹` (`tauE_gE`). Evenness: colours
(face `ρ F₀` has the colour of `F₀`, and the colour changes exactly at folds), or
orientation (`affSgn`). Not `0`: `gperm_rotAt_ne_one`. `#J = 2`: `reflE_pair_fix`, then
`ring_line_iff` (and for the closing edge: `ρ` fixes `p`, `gperm_conj_reflE`).
-/

namespace Schwartz

/-- The window indices of the folds of the band between radii `r` and `r + 1` about `p`. -/
noncomputable def ringJ (β : Pt) (c : Cell β → Bool) (p : Pt) (r : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun j => foldE β c (ringEdge p r j))
    (fun _ => Classical.propDecidable _) (Finset.range (4 * r + 2))

theorem mem_ringJ (β : Pt) (c : Cell β → Bool) (p : Pt) (r j : ℕ) :
    j ∈ ringJ β c p r ↔ j < 4 * r + 2 ∧ foldE β c (ringEdge p r j) := by
  simp only [ringJ, Finset.mem_filter, Finset.mem_range]

/-! ### Products along the window -/

/-- `ring_aux_P t n = t 0 * t 1 * ⋯ * t (n - 1)`. -/
def ring_aux_P (t : ℕ → Equiv.Perm Pt) : ℕ → Equiv.Perm Pt
  | 0 => 1
  | n + 1 => ring_aux_P t n * t n

theorem ring_aux_P_zero (t : ℕ → Equiv.Perm Pt) : ring_aux_P t 0 = 1 := rfl

theorem ring_aux_P_succ (t : ℕ → Equiv.Perm Pt) (n : ℕ) :
    ring_aux_P t (n + 1) = ring_aux_P t n * t n := rfl

/-- The elements carried by the window edges. -/
noncomputable def ring_aux_t (β : Pt) (c : Cell β → Bool) (p : Pt) (r : ℕ) (i : ℕ) :
    Equiv.Perm Pt :=
  tauE β c (ringEdge p r i)

theorem ring_aux_tauE_fold {β : Pt} {c : Cell β → Bool} {e : EIdx} (h : foldE β c e) :
    tauE β c e = reflE e := by
  unfold tauE
  simp only [h, ite_true]

theorem ring_aux_tauE_nfold {β : Pt} {c : Cell β → Bool} {e : EIdx} (h : ¬ foldE β c e) :
    tauE β c e = 1 := by
  unfold tauE
  simp only [h, ite_false]

theorem ring_aux_gperm_inv (g : GE) : (gperm g)⁻¹ = gperm (ginv g) :=
  Equiv.ext fun _ => rfl

/-- The developing map along the window. -/
theorem ring_aux_window {β : Pt} {c : Cell β → Bool} {D : FIdx → Equiv.Perm Pt}
    (hD : IsDev β c D) (p : Pt) (r : ℕ) (j : ℕ) (hj : j ≤ 4 * r + 1) :
    D (ringFace p r j) = D (ringFace p r 0) * ring_aux_t β c p r 0 *
      ring_aux_P (ring_aux_t β c p r) (j + 1) := by
  induction j with
  | zero =>
    simp only [ring_aux_P_succ, ring_aux_P_zero, one_mul, mul_assoc, ring_aux_t,
      tauE_mul_self, mul_one]
  | succ j ih =>
    have ih' := ih (by omega)
    have hadj := ring_adj p r (j + 1) (by omega) hj
    simp only [Nat.add_sub_cancel] at hadj
    have step : D (ringFace p r (j + 1)) = D (ringFace p r j) * ring_aux_t β c p r (j + 1) := by
      rcases hadj with ⟨hu, hd⟩ | ⟨hu, hd⟩
      · have := hD (ringEdge p r (j + 1))
        rw [hu, hd] at this
        exact this
      · have := isDev_up hD (ringEdge p r (j + 1))
        rw [hu, hd] at this
        exact this
    rw [step, ih', ring_aux_P_succ (n := j + 1), mul_assoc _ (ring_aux_P _ (j + 1))]

/-- The product of the elements carried by all window edges is the rotation by `ω⁻¹`
about `p`. -/
theorem ring_aux_prod {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) {p : Pt}
    (hp : IsCone β p) (r : ℕ) :
    ring_aux_P (ring_aux_t β c p r) (4 * r + 2) = (gperm (rotAt p))⁻¹ := by
  obtain ⟨D, hD, -⟩ := develop_exists hβ hc
  have hg := IsCone_rotAt hp
  have hw := ring_aux_window hD p r (4 * r + 1) le_rfl
  have hcl : D (gF (rotAt p) (ringFace p r 0)) =
      D (ringFace p r (4 * r + 1)) * tauE β c (gE (rotAt p) (ringEdge p r 0)) := by
    rcases ring_close p r with ⟨hu, hd⟩ | ⟨hu, hd⟩
    · have := hD (gE (rotAt p) (ringEdge p r 0))
      rw [hu, hd] at this
      exact this
    · have := isDev_up hD (gE (rotAt p) (ringEdge p r 0))
      rw [hu, hd] at this
      exact this
  rw [develop_equivariant hβ hc hD hg, tauE_gE c hg, hw] at hcl
  set P := ring_aux_P (ring_aux_t β c p r) (4 * r + 1 + 1)
  set t0 := ring_aux_t β c p r 0
  set ρ := gperm (rotAt p)
  set D0 := D (ringFace p r 0)
  have ht : tauE β c (ringEdge p r 0) = t0 := rfl
  rw [ht] at hcl
  have h' : P = t0⁻¹ * D0⁻¹ * (D0 * ρ⁻¹) * (ρ * t0 * ρ⁻¹)⁻¹ := by
    rw [hcl]; group
  show P = ρ⁻¹
  rw [h']
  have h2 : t0 * t0 = 1 := tauE_mul_self β c (ringEdge p r 0)
  calc t0⁻¹ * D0⁻¹ * (D0 * ρ⁻¹) * (ρ * t0 * ρ⁻¹)⁻¹ = (t0 * t0)⁻¹ * ρ⁻¹ := by group
    _ = ρ⁻¹ := by rw [h2, inv_one, one_mul]

/-! ### Counting folds -/

theorem ring_aux_isAff (β : Pt) (c : Cell β → Bool) (p : Pt) (r n : ℕ) :
    IsAff (ring_aux_P (ring_aux_t β c p r) n) := by
  induction n with
  | zero => exact isAff_one
  | succ n ih => exact isAff_mul ih (isAff_tauE β c _)

/-- The folds among the first `n` window edges. -/
noncomputable def ring_aux_K (β : Pt) (c : Cell β → Bool) (p : Pt) (r n : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun j => foldE β c (ringEdge p r j))
    (fun _ => Classical.propDecidable _) (Finset.range n)

theorem ring_aux_K_eq (β : Pt) (c : Cell β → Bool) (p : Pt) (r : ℕ) :
    ring_aux_K β c p r (4 * r + 2) = ringJ β c p r := rfl

theorem ring_aux_mem_K (β : Pt) (c : Cell β → Bool) (p : Pt) (r n j : ℕ) :
    j ∈ ring_aux_K β c p r n ↔ j < n ∧ foldE β c (ringEdge p r j) := by
  simp only [ring_aux_K, Finset.mem_filter, Finset.mem_range]

theorem ring_aux_sgn (β : Pt) (c : Cell β → Bool) (p : Pt) (r n : ℕ) :
    affSgn (ring_aux_P (ring_aux_t β c p r) n) = (-1) ^ (ring_aux_K β c p r n).card := by
  induction n with
  | zero =>
    have h0 : ring_aux_K β c p r 0 = ∅ := by
      ext j; simp [ring_aux_mem_K]
    rw [h0, Finset.card_empty, pow_zero, ring_aux_P_zero]
    have : (1 : Equiv.Perm Pt) = gperm gone := Equiv.ext fun z => (gact_gone z).symm
    rw [this, affSgn_gperm]
  | succ n ih =>
    rw [ring_aux_P_succ]
    by_cases hf : foldE β c (ringEdge p r n)
    · have hK : ring_aux_K β c p r (n + 1) = insert n (ring_aux_K β c p r n) := by
        ext j; simp only [ring_aux_mem_K, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
          · exact Or.inr ⟨h, h2⟩
          · exact Or.inl h
        · rintro (h | ⟨h1, h2⟩)
          · subst h; exact ⟨Nat.lt_succ_self _, hf⟩
          · exact ⟨by omega, h2⟩
      have hn : n ∉ ring_aux_K β c p r n := by simp [ring_aux_mem_K]
      rw [hK, Finset.card_insert_of_notMem hn, pow_succ, ← ih]
      show affSgn (_ * tauE β c _) = _
      rw [ring_aux_tauE_fold hf, affSgn_mul_reflE (ring_aux_isAff β c p r n)]
      ring
    · have hK : ring_aux_K β c p r (n + 1) = ring_aux_K β c p r n := by
        ext j; simp only [ring_aux_mem_K]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
          · exact ⟨h, h2⟩
          · subst h; exact absurd h2 hf
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
      rw [hK, ← ih]
      show affSgn (_ * tauE β c _) = _
      rw [ring_aux_tauE_nfold hf, mul_one]

/-- `ring_aux_P` does not change across non-fold edges. -/
theorem ring_aux_P_const (β : Pt) (c : Cell β → Bool) (p : Pt) (r n : ℕ) :
    ∀ m, (∀ i, n ≤ i → i < n + m → ¬ foldE β c (ringEdge p r i)) →
      ring_aux_P (ring_aux_t β c p r) (n + m) = ring_aux_P (ring_aux_t β c p r) n := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    rw [← Nat.add_assoc, ring_aux_P_succ, ih (fun i h1 h2 => h i h1 (by omega))]
    show _ * tauE β c _ = _
    rw [ring_aux_tauE_nfold (h _ (by omega) (by omega)), mul_one]

theorem ring_aux_P_const' (β : Pt) (c : Cell β → Bool) (p : Pt) (r n m : ℕ) (hnm : n ≤ m)
    (h : ∀ i, n ≤ i → i < m → ¬ foldE β c (ringEdge p r i)) :
    ring_aux_P (ring_aux_t β c p r) m = ring_aux_P (ring_aux_t β c p r) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact ring_aux_P_const β c p r n k h

/-- With exactly the folds `a < b`, the product is `reflE e_a * reflE e_b`. -/
theorem ring_aux_two_prod {β : Pt} {c : Cell β → Bool} {p : Pt} {r a b : ℕ} (hab : a < b)
    (hJ : ringJ β c p r = {a, b}) :
    ring_aux_P (ring_aux_t β c p r) (4 * r + 2) =
      reflE (ringEdge p r a) * reflE (ringEdge p r b) := by
  have ha : a ∈ ringJ β c p r := by rw [hJ]; simp
  have hb : b ∈ ringJ β c p r := by rw [hJ]; simp
  rw [mem_ringJ] at ha hb
  have hno : ∀ i, i < 4 * r + 2 → i ≠ a → i ≠ b → ¬ foldE β c (ringEdge p r i) := by
    intro i hi hia hib hf
    have : i ∈ ringJ β c p r := (mem_ringJ β c p r i).2 ⟨hi, hf⟩
    rw [hJ] at this
    simp at this
    omega
  have e1 : ring_aux_P (ring_aux_t β c p r) (4 * r + 2) =
      ring_aux_P (ring_aux_t β c p r) (b + 1) :=
    ring_aux_P_const' β c p r (b + 1) (4 * r + 2) (by omega)
      (fun i h1 h2 => hno i h2 (by omega) (by omega))
  have e2 : ring_aux_P (ring_aux_t β c p r) b = ring_aux_P (ring_aux_t β c p r) (a + 1) :=
    ring_aux_P_const' β c p r (a + 1) b (by omega)
      (fun i h1 h2 => hno i (by omega) (by omega) (by omega))
  have e3 : ring_aux_P (ring_aux_t β c p r) a = ring_aux_P (ring_aux_t β c p r) 0 :=
    ring_aux_P_const' β c p r 0 a (by omega)
      (fun i h1 h2 => hno i (by omega) (by omega) (by omega))
  rw [e1, ring_aux_P_succ, e2, ring_aux_P_succ, e3, ring_aux_P_zero, one_mul]
  show tauE β c _ * tauE β c _ = _
  rw [ring_aux_tauE_fold ha.2, ring_aux_tauE_fold hb.2]

/-! ### The ring lemma -/

theorem ring_even {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) {p : Pt}
    (hp : IsCone β p) (r : ℕ) : Even (ringJ β c p r).card := by
  have h := ring_aux_sgn β c p r (4 * r + 2)
  rw [ring_aux_prod hβ hc hp, ring_aux_gperm_inv, affSgn_gperm, ring_aux_K_eq] at h
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 h.symm

theorem ring_ne_zero {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) {p : Pt}
    (hp : IsCone β p) (r : ℕ) : (ringJ β c p r).card ≠ 0 := by
  intro h0
  rw [Finset.card_eq_zero] at h0
  have h := ring_aux_prod hβ hc hp r
  have h1 : ring_aux_P (ring_aux_t β c p r) (4 * r + 2) = ring_aux_P (ring_aux_t β c p r) 0 :=
    ring_aux_P_const' β c p r 0 (4 * r + 2) (by omega) (fun i _ h2 hf => by
      have : i ∈ ringJ β c p r := (mem_ringJ β c p r i).2 ⟨h2, hf⟩
      rw [h0] at this
      exact Finset.notMem_empty _ this)
  rw [h1, ring_aux_P_zero] at h
  exact gperm_rotAt_ne_one p h.symm

theorem ring_two {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) {p : Pt}
    (hp : IsCone β p) (r : ℕ) (h2 : (ringJ β c p r).card = 2) :
    ringJ β c p r = {0, 2 * r + 1} := by
  obtain ⟨a, b, hne, hJ⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ ringJ β c p r := by rw [hJ]; simp
  have hb : b ∈ ringJ β c p r := by rw [hJ]; simp
  rw [mem_ringJ] at ha hb
  have key : ∀ a b, a < b → ringJ β c p r = {a, b} →
      reflE (ringEdge p r a) p = p ∧ reflE (ringEdge p r b) p = p := by
    intro a b hab hJ
    apply reflE_pair_fix
    rw [← ring_aux_two_prod hab hJ, ring_aux_prod hβ hc hp]
  have hfix : reflE (ringEdge p r a) p = p ∧ reflE (ringEdge p r b) p = p := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h hJ
    · have := key b a h (by rw [hJ, Finset.pair_comm])
      exact ⟨this.2, this.1⟩
  have ha' := (ring_line_iff p r a (by omega)).1 hfix.1
  have hb' := (ring_line_iff p r b (by omega)).1 hfix.2
  rw [hJ]
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Finset.pair_comm _ _
  · exact absurd rfl hne

end Schwartz
