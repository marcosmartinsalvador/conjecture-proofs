import conjectures.schwartz_eisenstein_isoperimetric.RingDef

/-!
# Embedded balls in `𝒯(1 + nα)` and the rings `R(X, r)`

`bN n = (1, n) = 1 + n α`. The cone points are `X = 0, 1, 2` with lifts
`coneLift n X = 0, β, -β`. `dX n X z` is the graph distance in `𝒯(β)` from the cone point
`X` to the vertex `[z]`. `ringCls β p r` is the set of classes of the window edges
`ringEdge p r j`, `j ≤ 4r + 1` (PROOF.md: `Ring_X(r)`).

PROOF.md Lemma B (i): the nonzero translations of `G_β` have hex norm `≥ 2n + 1`, so the hex
ball of radius `n` about a cone lift meets each orbit of `G_β` only in an orbit of the
rotations about that lift (Lemma A (a)); hence for `r ≤ n - 1` the `4r + 2` window edges
have pairwise different classes, and graph distances from `X` are hex distances from its
lift inside that ball. All statements were tested by program for `n ≤ 4` (and Lemma B (i)
for `|v| ≤ 4`).
-/

namespace Schwartz

/-- `β = 1 + n α`. -/
def bN (n : ℕ) : Pt := (1, (n : ℤ))

/-- The chosen lifts `0`, `β`, `-β` of the three cone points of `𝒯(1 + nα)`. -/
def coneLift (n : ℕ) (X : Fin 3) : Pt := ![0, bN n, -bN n] X

/-- Graph distance in `𝒯(1 + nα)` from the cone point `X` to the vertex `[z]`. -/
noncomputable def dX (n : ℕ) (X : Fin 3) (z : Pt) : ℕ :=
  vdist (bN n) (vcls (bN n) (coneLift n X)) (vcls (bN n) z)

/-- The ring of `PROOF.md` Lemma A: the classes of the radial edges of one third of the band
between radii `r` and `r + 1` about `p`. -/
noncomputable def ringCls (β p : Pt) (r : ℕ) : Finset (Cell β) :=
  @Finset.image _ _ (Classical.decEq _) (fun j => cls β (edgeSet (ringEdge p r j)))
    (Finset.range (4 * r + 2))

theorem mem_ringCls (β p : Pt) (r : ℕ) (q : Cell β) :
    q ∈ ringCls β p r ↔ ∃ j, j < 4 * r + 2 ∧ cls β (edgeSet (ringEdge p r j)) = q := by
  simp only [ringCls, Finset.mem_image, Finset.mem_range]

theorem bN_ne_zero (n : ℕ) : bN n ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp [bN] at this

theorem isCone_coneLift (n : ℕ) (X : Fin 3) : IsCone (bN n) (coneLift n X) := by
  fin_cases X
  · exact ⟨0, by simp [coneLift, emul_zero]⟩
  · exact ⟨(1, 0), by simp [coneLift, emul_one]⟩
  · exact ⟨(-1, 0), by ext <;> simp [coneLift, bN, emul]⟩

theorem hnorm_bN (n : ℕ) : hnorm (bN n) = n + 1 := by
  simp only [hnorm, bN]
  omega

/-- Lemma B (i): the nonzero elements of `Λ = (1 - ω) β L` have hex norm `≥ 2n + 1`. -/
theorem embed_lam {n : ℕ} (hn : 1 ≤ n) (v : Pt) (hv : v ≠ 0) :
    2 * n + 1 ≤ hnorm (emul (emul (2, -1) (bN n)) v) := by
  have hN : normSq (emul (emul (2, -1) (bN n)) v) = 3 * (1 + n + n ^ 2) * normSq v := by
    rw [normSq_emul, normSq_emul, orbit_normSq_two_neg_one]
    simp only [normSq, bN]
    ring
  have hv0 : normSq v ≠ 0 := fun h0 => hv ((normSq_eq_zero v).1 h0)
  have hv1 := normSq_nonneg v
  rcases (show normSq v = 1 ∨ 2 ≤ normSq v by omega) with h1 | h2
  · have hadj : Adj 0 v := by rw [adj_iff_normSq, sub_zero]; exact h1
    unfold Adj at hadj
    rw [sub_zero] at hadj
    simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hadj
    rcases hadj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hnorm, emul, bN] <;> omega
  · have hle := normSq_le_hnorm_sq (emul (emul (2, -1) (bN n)) v)
    rw [hN] at hle
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hlt' : (hnorm (emul (emul (2, -1) (bN n)) v) : ℤ) ≤ 2 * n := by omega
    have h0 : (0 : ℤ) ≤ hnorm (emul (emul (2, -1) (bN n)) v) := by positivity
    nlinarith

/-- The move of a cone lift by an element of `G_β` lies in `Λ = (1 - ω) β L`. -/
theorem embed_aux_cone_move {β p : Pt} (hp : IsCone β p) {g : GE} (hg : InG β g) :
    ∃ w : Pt, gact g p - p = emul (emul (2, -1) β) w := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨v, hv⟩ := hg
  rw [orbit_sub_eq β g v hv]
  have ho : orbitW g.1 (emul β u) = emul β (orbitW g.1 u) := by
    rcases group_fin3_cases g.1 with h | h | h <;> rw [h] <;>
      simp [orbitW, emul_zero, emul_neg, rotPow_emul]
  rw [ho, ← emul_add, ← emul_assoc]
  exact ⟨_, rfl⟩

theorem embed_aux_hnorm_sub_le (a b : Pt) : hnorm (a - b) ≤ hnorm a + hnorm b := by
  have h := hnorm_add_le a (-b)
  rwa [hnorm_neg, ← sub_eq_add_neg] at h

/-- Lemma A (a): an element of `G_β` mapping a point of the hex ball of radius `n` about a cone
lift `p` into that ball fixes `p`. -/
theorem embed_ball {n : ℕ} (hn : 1 ≤ n) {p : Pt} (hp : IsCone (bN n) p) {g : GE}
    (hg : InG (bN n) g) {z : Pt} (hz : hnorm (z - p) ≤ n) (hz' : hnorm (gact g z - p) ≤ n) :
    gact g p = p := by
  obtain ⟨w, hw⟩ := embed_aux_cone_move hp hg
  have hle : hnorm (gact g p - p) ≤ 2 * n := by
    have e : gact g p - p = (gact g z - p) - (gact g z - gact g p) := by abel
    rw [e]
    refine (embed_aux_hnorm_sub_le _ _).trans ?_
    rw [gact_sub, hnorm_rotPow]
    omega
  by_cases hw0 : w = 0
  · rw [hw0, emul_zero, sub_eq_zero] at hw
    exact hw
  · have := embed_lam hn w hw0
    rw [← hw] at this
    omega

/-- An element of `G_β` fixing the cone lift `p` is a rotation about `p`. -/
theorem embed_fix_rotK {g : GE} {p : Pt} (h : gact g p = p) : g = rotK p g.1 := by
  obtain ⟨k, t⟩ := g
  simp only [rotK, gact] at h ⊢
  have ht : t = p - rotPow k p := by rw [eq_sub_iff_add_eq, add_comm]; exact h
  rw [ht]

theorem embed_aux_window_le (p : Pt) (r j : ℕ) (hj : j ≤ 4 * r + 1) {w : Pt}
    (hw : w ∈ edgeSet (ringEdge p r j)) : hnorm (w - p) ≤ r + 1 := by
  simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases ring_hnorm p r j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with rfl | rfl <;> omega

theorem embed_aux_rotK_zero (p : Pt) : rotK p 0 = gone := by
  simp [rotK, gone, rotPow_zero]

/-- For `r ≤ n - 1` the window edges have pairwise different classes. -/
theorem embed_ring_inj {n : ℕ} (hn : 1 ≤ n) {p : Pt} (hp : IsCone (bN n) p) {r : ℕ}
    (hr : r < n) {i j : ℕ} (hi : i ≤ 4 * r + 1) (hj : j ≤ 4 * r + 1)
    (h : cls (bN n) (edgeSet (ringEdge p r i)) = cls (bN n) (edgeSet (ringEdge p r j))) :
    i = j := by
  obtain ⟨g, hg, hgi⟩ := (cls_eq_iff _ _ _).1 h
  rw [← edgeSet_gE] at hgi
  have hej := edgeSet_injective hgi
  have hA : edgeA (ringEdge p r i) ∈ edgeSet (ringEdge p r i) := by simp [edgeSet]
  have hz := embed_aux_window_le p r i hi hA
  have hgz : gact g (edgeA (ringEdge p r i)) ∈ edgeSet (ringEdge p r j) := by
    rw [hej, edgeSet_gE]
    exact Finset.mem_image_of_mem _ hA
  have hz' := embed_aux_window_le p r j hj hgz
  have hfix := embed_ball hn hp hg (z := edgeA (ringEdge p r i)) (by omega) (by omega)
  have hrot := embed_fix_rotK hfix
  by_cases hk : g.1 = 0
  · rw [hrot, hk, embed_aux_rotK_zero, gE_gone] at hej
    exact ringEdge_injective p r i j hi hj hej.symm
  · exact absurd hej.symm (by rw [hrot]; exact ring_rot_out p r i j hi hj g.1 hk)

theorem embed_ringCls_card {n : ℕ} (hn : 1 ≤ n) {p : Pt} (hp : IsCone (bN n) p) {r : ℕ}
    (hr : r < n) : (ringCls (bN n) p r).card = 4 * r + 2 := by
  unfold ringCls
  rw [@Finset.card_image_of_injOn _ _ _ _ (Classical.decEq _) ?_, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact embed_ring_inj hn hp hr (by omega) (by omega) hij

/-- Inside the hex ball of radius `n` about the lift of `X`, the graph distance from `X` is
the hex distance from the lift. -/
theorem embed_dX {n : ℕ} (hn : 1 ≤ n) (X : Fin 3) {z : Pt} (hz : hnorm (z - coneLift n X) ≤ n) :
    dX n X z = hnorm (z - coneLift n X) := by
  set p := coneLift n X with hpdef
  have hp : IsCone (bN n) p := isCone_coneLift n X
  apply le_antisymm (vdist_le p z)
  obtain ⟨a, b, ha, hb, hab⟩ := dist_attained (bN n) (vcls (bN n) p) (vcls (bN n) z)
  obtain ⟨g, hg, rfl⟩ := (vcls_eq_iff _ p a).1 ha.symm
  obtain ⟨h, hh, rfl⟩ := (vcls_eq_iff _ z b).1 hb.symm
  have hd : hnorm (gact h z - gact g p) = hnorm (gact (gmul (ginv g) h) z - p) := by
    rw [← dist_hnorm_gact (ginv g), gact_ginv, gact_gmul]
  rw [← hab, hd]
  have hg' : InG (bN n) (gmul (ginv g) h) := InG_gmul (InG_ginv hg) hh
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hfix := embed_ball hn hp hg' hz (by omega)
  have := dist_hnorm_gact (gmul (ginv g) h) z p
  rw [hfix] at this
  omega

theorem dX_gact {n : ℕ} (X : Fin 3) {g : GE} (hg : InG (bN n) g) (z : Pt) :
    dX n X (gact g z) = dX n X z := by
  unfold dX
  rw [vcls_gact hg]

/-- Every representative of a class of `ringCls` (for the lift of `X`, `r ≤ n - 1`) has its
ends at distances `r` and `r + 1` from `X`. -/
theorem embed_ring_levels {n : ℕ} (hn : 1 ≤ n) (X : Fin 3) {r : ℕ} (hr : r < n) (e : EIdx)
    (he : cls (bN n) (edgeSet e) ∈ ringCls (bN n) (coneLift n X) r) :
    (dX n X (edgeA e) = r ∧ dX n X (edgeB e) = r + 1) ∨
      (dX n X (edgeA e) = r + 1 ∧ dX n X (edgeB e) = r) := by
  have hp : IsCone (bN n) (coneLift n X) := isCone_coneLift n X
  obtain ⟨j, hj, hje⟩ := (mem_ringCls _ _ _ _).1 he
  obtain ⟨g, hg, hge⟩ := (cls_eq_iff _ _ _).1 hje
  have hlev : ∀ w ∈ edgeSet (ringEdge (coneLift n X) r j),
      dX n X (gact g w) = hnorm (w - coneLift n X) := by
    intro w hw
    rw [dX_gact X hg]
    exact embed_dX hn X ((embed_aux_window_le _ r j (by omega) hw).trans (by omega))
  have hA : edgeA e ∈ edgeSet e := by simp [edgeSet]
  have hB : edgeB e ∈ edgeSet e := by simp [edgeSet]
  have hne := edgeA_ne_edgeB e
  rw [hge] at hA hB
  have hlA := ring_hnorm (coneLift n X) r j (by omega)
  simp only [edgeSet, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
    Finset.mem_singleton] at hA hB
  have h1 := hlev (edgeA (ringEdge (coneLift n X) r j)) (by simp [edgeSet])
  have h2 := hlev (edgeB (ringEdge (coneLift n X) r j)) (by simp [edgeSet])
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (hA.trans hB.symm) hne
  · rw [hA, hB, h1, h2]; omega
  · rw [hA, hB, h1, h2]; omega
  · exact absurd (hA.trans hB.symm) hne

end Schwartz
