import conjectures.planar_layout_area.Net
import conjectures.planar_layout_area.Dual

/-! The network of a plane graph: a ribbon for each edge, a ring around each node. The nodes of the network are the darts, each with its two sides. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {D : Type*} [Fintype D]

/-- a pairing has half as many orbits as points -/
theorem orb_two {α : Equiv.Perm D} (h1 : ∀ d, α (α d) = d) (h2 : ∀ d, α d ≠ d) : Fintype.card D = 2 * orb (Subgroup.zpowers α) := by
  letI : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers α) D) := Fintype.ofFinite _
  have h3 : ∀ q : MulAction.orbitRel.Quotient (Subgroup.zpowers α) D, (Finset.univ.filter fun d => om (Subgroup.zpowers α) d = q).card = 2 := by
    intro q
    obtain ⟨d0, rfl⟩ := Quotient.exists_rep q
    have e : (Finset.univ.filter fun d => om (Subgroup.zpowers α) d = om (Subgroup.zpowers α) d0) = {d0, α d0} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨⟨g, k, rfl⟩, hg⟩ := Quotient.exact h
        have hg : (α ^ k) d0 = d := hg
        have s2 : α ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; ext d; exact h1 d
        rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
        · rw [zpow_mul, s2, one_zpow] at hg; exact Or.inl hg.symm
        · rw [zpow_add, zpow_mul, s2, one_zpow, one_mul, zpow_one] at hg; exact Or.inr hg.symm
      · rintro (rfl | rfl)
        · rfl
        · exact om_z α d0
    change (Finset.univ.filter fun d => om (Subgroup.zpowers α) d = om (Subgroup.zpowers α) d0).card = 2
    rw [e, Finset.card_pair (h2 d0).symm]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := om (Subgroup.zpowers α)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [h3]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]; rfl

/-- the network of the rotation `σ` with the pairing `α` -/
def flag (σ α : Equiv.Perm D) (hα : ∀ d, α (α d) = d) : Gem (D × Bool) where
  m k x := if k = 0 then (x.1, !x.2) else if k = 1 then (if x.2 then (σ x.1, false) else (σ⁻¹ x.1, true)) else (α x.1, !x.2)
  sg x := if x.2 then 1 else -1
  mm k x := by
    obtain ⟨d, b⟩ := x
    have e1 : σ (σ⁻¹ d) = d := σ.apply_symm_apply d
    have e2 : σ⁻¹ (σ d) = d := σ.symm_apply_apply d
    fin_cases k <;> cases b <;> simp [hα, e1, e2]
  sm k x := by
    obtain ⟨d, b⟩ := x
    fin_cases k <;> cases b <;> simp
  s1 x := by
    obtain ⟨d, b⟩ := x
    cases b <;> simp

variable {σ α : Equiv.Perm D} (hα : ∀ d, α (α d) = d)

omit [Fintype D] in
theorem flag_m0 (d : D) (b : Bool) : (flag σ α hα).m 0 (d, b) = (d, !b) := rfl
omit [Fintype D] in
theorem flag_m1t (d : D) : (flag σ α hα).m 1 (d, true) = (σ d, false) := rfl
omit [Fintype D] in
theorem flag_m1f (d : D) : (flag σ α hα).m 1 (d, false) = (σ⁻¹ d, true) := rfl
omit [Fintype D] in
theorem flag_m2 (d : D) (b : Bool) : (flag σ α hα).m 2 (d, b) = (α d, !b) := rfl

/-- **A plane graph gives a tiled rectangle.** -/
theorem flag_tlx (euler : orb (Subgroup.zpowers σ) + orb (Subgroup.zpowers α) + orb (Subgroup.zpowers (σ * α)) = Fintype.card D + 2 * orb (Subgroup.closure {σ, α})) :
    ∃ (H : D × Bool → ℤ) (E : Fin 3 → D × Bool → ℤ), (flag σ α hα).Tlx H E (flag σ α hα).bat := by
  obtain ⟨S, hS⟩ : ∃ S, S = flag σ α hα := ⟨_, rfl⟩
  have m0 : ∀ d b, S.m 0 (d, b) = (d, !b) := fun d b => by rw [hS]; rfl
  have m1t : ∀ d, S.m 1 (d, true) = (σ d, false) := fun d => by rw [hS]; rfl
  have m1f : ∀ d, S.m 1 (d, false) = (σ⁻¹ d, true) := fun d => by rw [hS]; rfl
  have m2 : ∀ d b, S.m 2 (d, b) = (α d, !b) := fun d b => by rw [hS]; rfl
  rw [← hS]
  have e1 : ∀ d, σ (σ⁻¹ d) = d := fun d => σ.apply_symm_apply d
  obtain ⟨c, h, hc, h2, h3, h4⟩ := S.net_ex
  have J0 := fun d => Gem.cur_m (h := h) hc 0 (d, true)
  have J1 := fun d => Gem.cur_m (h := h) hc 1 (d, false)
  have J2 := fun d => Gem.cur_m (h := h) hc 2 (d, false)
  simp only [m0, m1f, m2, Bool.not_true, Bool.not_false] at J0 J1 J2
  have s1 := fun d b => Gem.cur_sum (S := S) h3 (d, b)
  obtain ⟨f, g, q, q1, q2, q3, q4, q5⟩ := dual_ex (σ := σ) hα euler (B := fun d => S.cur c h 1 (d, true)) (Γ := fun d => S.cur c h 2 (d, true)) (fun d => by
    have a1 := s1 d true
    have a2 := s1 d false
    have a3 := J0 d
    have a4 := J1 d
    have a5 := J2 d
    linarith)
  let F : Fin 3 → D × Bool → ℚ := fun j x => if j = 0 then (if x.2 then q (α x.1) else q x.1) else if j = 1 then g x.1 else f x.1
  have F0t : ∀ d, F 0 (d, true) = q (α d) := fun d => rfl
  have F0f : ∀ d, F 0 (d, false) = q d := fun d => rfl
  have F1 : ∀ d b, F 1 (d, b) = g d := fun d b => rfl
  have F2 : ∀ d b, F 2 (d, b) = f d := fun d b => rfl
  refine Gem.tlx_ex (F := F) hc h2 h4 ?_ ?_
  · intro j k x hjk
    obtain ⟨d, b⟩ := x
    have f1 : f (σ⁻¹ d) = f d := by have := q1 (σ⁻¹ d); rw [e1] at this; exact this.symm
    have f2 : q (α (σ⁻¹ d)) = q d := by have := q3 (σ⁻¹ d); rw [e1] at this; exact this.symm
    fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hjk ⊢
    · cases b
      · rw [m1f, F0t, F0f, f2]
      · rw [m1t, F0t, F0f, q3]
    · cases b
      · rw [m2]; change F 0 (α d, true) = _; rw [F0t, F0f, hα]
      · rw [m2]; change F 0 (α d, false) = _; rw [F0t, F0f]
    · rw [m0, F1, F1]
    · rw [m2, F1, F1, q2]
    · rw [m0, F2, F2]
    · cases b
      · rw [m1f, F2, F2, f1]
      · rw [m1t, F2, F2, q1]
  · intro k x
    obtain ⟨d, b⟩ := x
    have f1 : f (σ⁻¹ d) = f d := by have := q1 (σ⁻¹ d); rw [e1] at this; exact this.symm
    have f2 : q (α (σ⁻¹ d)) = q d := by have := q3 (σ⁻¹ d); rw [e1] at this; exact this.symm
    have a1 := s1 d true
    have a3 := J0 d
    have a4 := J1 d
    have a5 := J2 d
    have b1 := q4 d
    have b2 := q5 d
    have b3 := q4 (σ⁻¹ d)
    have b4 := q5 (α d)
    rw [f1, f2] at b3
    rw [q2, hα] at b4
    fin_cases k
    · change S.cur c h 0 (d, b) = F 2 (d, b) - F 1 (d, b)
      rw [F1, F2]
      cases b
      · rw [a3]; linarith
      · linarith
    · change S.cur c h 1 (d, b) = F 0 (d, b) - F 2 (d, b)
      rw [F2]
      cases b
      · rw [F0f]; linarith
      · rw [F0t]; linarith
    · change S.cur c h 2 (d, b) = F 1 (d, b) - F 0 (d, b)
      rw [F1]
      cases b
      · rw [F0f]; linarith
      · rw [F0t]; linarith

end PlanarLayout
