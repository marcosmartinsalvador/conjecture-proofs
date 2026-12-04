import conjectures.schwartz_eisenstein_isoperimetric.Graph

/-!
# Distances between vertices of `𝒯(β)` (Lemma 5 of `PROOF.md`, lower bound)

`vdist X Y` is the least `h(b - a)` over lifts `a` of `X` and `b` of `Y`. It is a metric
(`G_β` acts by isometries of `h`), adjacent vertices are at distance at most `1`, and the
three cone points `[0]`, `[β]`, `[-β]` are pairwise at distance at least `h(β)`.
-/

namespace Schwartz

noncomputable def vdist (β : Pt) (X Y : VCell β) : ℕ :=
  sInf {n : ℕ | ∃ a b : Pt, vcls β a = X ∧ vcls β b = Y ∧ hnorm (b - a) = n}

/-- The set defining `vdist` is nonempty. -/
theorem dist_set_nonempty (β : Pt) (X Y : VCell β) :
    {n : ℕ | ∃ a b : Pt, vcls β a = X ∧ vcls β b = Y ∧ hnorm (b - a) = n}.Nonempty := by
  obtain ⟨a, ha⟩ := vcls_surj β X
  obtain ⟨b, hb⟩ := vcls_surj β Y
  exact ⟨_, a, b, ha, hb, rfl⟩

/-- `vdist` is attained by some pair of lifts. -/
theorem dist_attained (β : Pt) (X Y : VCell β) :
    ∃ a b : Pt, vcls β a = X ∧ vcls β b = Y ∧ hnorm (b - a) = vdist β X Y :=
  Nat.sInf_mem (dist_set_nonempty β X Y)

theorem vdist_le {β : Pt} (a b : Pt) : vdist β (vcls β a) (vcls β b) ≤ hnorm (b - a) :=
  Nat.sInf_le ⟨a, b, rfl, rfl, rfl⟩

theorem vdist_self (β : Pt) (X : VCell β) : vdist β X X = 0 := by
  obtain ⟨a, rfl⟩ := vcls_surj β X
  have h := vdist_le (β := β) a a
  rw [sub_self, hnorm_zero] at h
  omega

theorem vdist_symm (β : Pt) (X Y : VCell β) : vdist β X Y = vdist β Y X := by
  unfold vdist
  congr 1
  ext n
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨b, a, hb, ha, by rw [hnorm_sub_comm]; exact h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨b, a, hb, ha, by rw [hnorm_sub_comm]; exact h⟩

/-- `G_β` acts by isometries of `h`. -/
theorem dist_hnorm_gact (g : GE) (z w : Pt) : hnorm (gact g z - gact g w) = hnorm (z - w) := by
  rw [gact_sub, hnorm_rotPow]

theorem vdist_tri (β : Pt) (X Y Z : VCell β) : vdist β X Z ≤ vdist β X Y + vdist β Y Z := by
  obtain ⟨a, b, ha, hb, hab⟩ := dist_attained β X Y
  obtain ⟨b', c, hb', hc, hbc⟩ := dist_attained β Y Z
  obtain ⟨g, hg, hgb⟩ := (vcls_eq_iff β b' b).1 (hb'.trans hb.symm)
  have hc' : vcls β (gact g c) = Z := by rw [vcls_gact hg, hc]
  have h1 : hnorm (gact g c - b) = hnorm (c - b') := by rw [hgb, dist_hnorm_gact]
  have h2 : vdist β X Z ≤ hnorm (gact g c - a) := by
    rw [← ha, ← hc']
    exact vdist_le a (gact g c)
  have h3 : hnorm (gact g c - a) ≤ hnorm (gact g c - b) + hnorm (b - a) := by
    rw [← sub_add_sub_cancel (gact g c) b a]
    exact hnorm_add_le _ _
  omega

theorem vdist_edge (β : Pt) (e : EIdx) : vdist β (vcls β (edgeA e)) (vcls β (edgeB e)) ≤ 1 := by
  have h := vdist_le (β := β) (edgeA e) (edgeB e)
  rwa [hnorm_of_adj (adj_edge e)] at h

/-- Multiplication by `ω ^ k` preserves `x - y (mod 3)`. -/
theorem dist_rotPow_diff (k : Fin 3) (p : Pt) :
    ((rotPow k p).1 - (rotPow k p).2) % 3 = (p.1 - p.2) % 3 := by
  fin_cases k <;> simp [rotPow] <;> omega

/-- A lift of the cone vertex `[β p]` is `β u` with `u ≡ p (mod 1 - ω)`. -/
theorem dist_lift_cone {β : Pt} (p a : Pt) (h : vcls β a = vcls β (emul β p)) :
    ∃ u : Pt, a = emul β u ∧ (u.1 - u.2) % 3 = (p.1 - p.2) % 3 := by
  obtain ⟨g, hg, hga⟩ := (vcls_eq_iff β (emul β p) a).1 h.symm
  obtain ⟨v, hv⟩ := hg
  refine ⟨rotPow g.1 p + emul (2, -1) v, ?_, ?_⟩
  · rw [hga, gact, hv, rotPow_emul, emul_comm (2, -1) β, emul_assoc, ← emul_add]
  · have h1 := (mem_one_sub_omg (emul (2, -1) v)).1 ⟨v, rfl⟩
    have h2 := dist_rotPow_diff g.1 p
    simp only [Prod.fst_add, Prod.snd_add]
    omega

/-- Lemma 5, lower bound, in general form: lifts of `[β p]` and `[β q]` with
`q - p ≡ 1 (mod 1 - ω)` are at `h`-distance at least `h(β)`. -/
theorem dist_cone_gen {β : Pt} (p q : Pt) (hpq : ((q.1 - q.2) - (p.1 - p.2)) % 3 = 1) :
    hnorm β ≤ vdist β (vcls β (emul β p)) (vcls β (emul β q)) := by
  apply le_csInf (dist_set_nonempty _ _ _)
  rintro n ⟨a, b, ha, hb, rfl⟩
  obtain ⟨ua, rfl, hua⟩ := dist_lift_cone p a ha
  obtain ⟨ub, rfl, hub⟩ := dist_lift_cone q b hb
  rw [← emul_sub]
  apply hnorm_le_of_cong
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

theorem vdist_cone {β : Pt} (hβ : β ≠ 0) :
    hnorm β ≤ vdist β (vcls β 0) (vcls β β) ∧ hnorm β ≤ vdist β (vcls β β) (vcls β (-β)) ∧
      hnorm β ≤ vdist β (vcls β (-β)) (vcls β 0) := by
  have h1 := dist_cone_gen (β := β) 0 (1, 0) (by norm_num)
  have h2 := dist_cone_gen (β := β) (1, 0) (-(1, 0)) (by norm_num)
  have h3 := dist_cone_gen (β := β) (-(1, 0)) 0 (by norm_num)
  simp only [emul_zero, emul_one, emul_neg] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Schwartz
