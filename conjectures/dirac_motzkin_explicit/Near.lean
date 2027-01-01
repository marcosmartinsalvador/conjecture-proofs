import conjectures.dirac_motzkin_explicit.Count

/-! Neighbouring lines at a point, and the faces between them. -/

namespace DME

open Classical

variable {P : Finset V}

/-- `v` is the next line after `u` in the pencil of `x` -/
def Nb (P : Finset V) (x : V) (u v : Finset V) : Prop :=
  ∃ y ∈ P, ∃ z ∈ P, y ≠ x ∧ z ≠ x ∧ ln P x y = u ∧ ln P x z = v ∧ sl x z = nx (Sl P x) (sl x y)

lemma Nb.right (h : Cfg P) {x : V} (hx : x ∈ P) {u v v' : Finset V} (a : Nb P x u v) (b : Nb P x u v') : v = v' := by
  obtain ⟨y, hy, z, hz, h1, h2, e1, rfl, s1⟩ := a
  obtain ⟨y', hy', z', hz', h1', h2', e1', rfl, s1'⟩ := b
  rw [ln_eq_iff h hx hz' hz h2' h2, s1, s1']
  rw [(ln_eq_iff h hx hy' hy h1' h1).mp (e1.trans e1'.symm)]

lemma Nb.left (h : Cfg P) {x : V} (hx : x ∈ P) {u u' v : Finset V} (a : Nb P x u v) (b : Nb P x u' v) : u = u' := by
  obtain ⟨y, hy, z, hz, h1, h2, rfl, e1, s1⟩ := a
  obtain ⟨y', hy', z', hz', h1', h2', rfl, e1', s1'⟩ := b
  rw [ln_eq_iff h hx hy' hy h1' h1]
  apply nx_inj (mem_Sl hy h1) (mem_Sl hy' h1')
  rw [← s1, ← s1', (ln_eq_iff h hx hz' hz h2' h2).mp (e1.trans e1'.symm)]

lemma mem_At {x : V} {l : Finset V} : l ∈ At P x ↔ l ∈ Ls P ∧ x ∈ l := by unfold At; rw [Finset.mem_filter]

lemma At_pt (h : Cfg P) {x : V} (hx : x ∈ P) {u : Finset V} (hu : u ∈ At P x) : ∃ y ∈ P, y ≠ x ∧ ln P x y = u := by
  rw [At_eq h hx] at hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hy
  exact ⟨y, h2, h1, rfl⟩

lemma Sl_pt {x : V} {s : ℝ} (hs : s ∈ Sl P x) : ∃ y ∈ P, y ≠ x ∧ sl x y = s := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hy
  exact ⟨y, h2, h1, rfl⟩

lemma Nb.ex (h : Cfg P) {x : V} (hx : x ∈ P) {u : Finset V} (hu : u ∈ At P x) : ∃ v, Nb P x u v := by
  obtain ⟨y, hy, hne, rfl⟩ := At_pt h hx hu
  obtain ⟨z, hz, hz1, hz2⟩ := Sl_pt (nx_mem (mem_Sl hy hne))
  exact ⟨_, y, hy, z, hz, hne, hz1, rfl, rfl, hz2⟩

lemma nx_surj {M : Finset ℝ} {t : ℝ} (ht : t ∈ M) : ∃ s ∈ M, nx M s = t := by
  have h1 : M.image (nx M) = M := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs; exact nx_mem hr
    · rw [Finset.card_image_of_injOn (fun a ha b hb e => nx_inj ha hb e)]
  rw [← h1] at ht
  obtain ⟨s, hs, e⟩ := Finset.mem_image.mp ht
  exact ⟨s, hs, e⟩

lemma Nb.ex' (h : Cfg P) {x : V} (hx : x ∈ P) {u : Finset V} (hu : u ∈ At P x) : ∃ v, Nb P x v u := by
  obtain ⟨y, hy, hne, rfl⟩ := At_pt h hx hu
  obtain ⟨s, hs, e⟩ := nx_surj (mem_Sl hy hne)
  obtain ⟨z, hz, hz1, rfl⟩ := Sl_pt hs
  exact ⟨_, z, hz, y, hy, hz1, hne, rfl, rfl, e.symm⟩

lemma Nb.mem {x : V} (hx : x ∈ P) {u v : Finset V} (a : Nb P x u v) : u ∈ At P x ∧ v ∈ At P x := by
  obtain ⟨y, hy, z, hz, h1, h2, rfl, rfl, -⟩ := a
  exact ⟨mem_At.mpr ⟨ln_Ls hx hy h1.symm, ln_self_left hx⟩, mem_At.mpr ⟨ln_Ls hx hz h2.symm, ln_self_left hx⟩⟩

/-- the neighbour in one of the two directions -/
def Nd (P : Finset V) (b : Bool) (x : V) (u v : Finset V) : Prop := if b then Nb P x u v else Nb P x v u

lemma Nd.uniq (h : Cfg P) {b : Bool} {x : V} (hx : x ∈ P) {u v v' : Finset V} (a : Nd P b x u v) (c : Nd P b x u v') :
    v = v' := by
  cases b
  · exact Nb.left h hx a c
  · exact Nb.right h hx a c

lemma Nd.ex (h : Cfg P) (b : Bool) {x : V} (hx : x ∈ P) {u : Finset V} (hu : u ∈ At P x) : ∃ v, Nd P b x u v := by
  cases b
  · exact Nb.ex' h hx hu
  · exact Nb.ex h hx hu

lemma Nd.symm {b : Bool} {x : V} {u v : Finset V} (a : Nd P b x u v) : Nd P (!b) x v u := by
  cases b <;> exact a

lemma Nd.mem {b : Bool} {x : V} (hx : x ∈ P) {u v : Finset V} (a : Nd P b x u v) : u ∈ At P x ∧ v ∈ At P x := by
  cases b
  · exact (Nb.mem hx a).symm
  · exact Nb.mem hx a

/-! ### Walls on an end line -/

lemma face_cor (h : Cfg P) {A : Finset V} (hA : IsCut P A) {x y : V} (hx : x ∈ hull P A) (hy : y ∈ P) (hyx : y ≠ x)
    (f : FaceAt P A x y) : ∃ y', y' ≠ x ∧ y' ∈ P ∧ ln P x y' = ln P x y ∧ Cor P A x y' := by
  have hxP := hull_sub hx
  by_contra hc
  push Not at hc
  obtain ⟨k, k0, hk⟩ := f
  obtain ⟨w, w0, e⟩ := cone_hull h hA hy
  have key : ∀ p ∈ hull P A, p ≠ x → w p = 0 := by
    intro p hp hpx
    have hpP := hull_sub hp
    have s0 : ∑ q ∈ hull P A, w q * (k * (sg A q * D x y q)) = 0 := by
      have e1 := congrArg (lin (cr x y)) e
      rw [lin_smul, lin_sum, lin_cr, D_right] at e1
      have : ∑ q ∈ hull P A, w q * (k * (sg A q * D x y q)) = k * ∑ q ∈ hull P A, lin (cr x y) (w q • (sg A q • q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [lin_smul, lin_smul, lin_cr]; ring
      rw [this, ← e1]; ring
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun q hq => mul_nonneg (w0 q hq) (hk q (hull_sub hq)))] at s0
    have h1 := s0 p hp
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      have h3 : D x y p = 0 := by
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 k0
        · exact (mul_eq_zero.mp h3).resolve_left (sg_ne A p)
      have h4 : ln P x p = ln P x y := ln_eq h hxP hy hyx.symm (mem_ln.mpr ⟨hpP, h3⟩) hpx
      refine hc p hpx hpP h4 ⟨hA, hx, hp, hpx.symm, ?_⟩
      -- the same form up to a factor
      have dy := h.dx hxP hy hyx
      have dp := h.dx hxP hpP hpx
      have hs := (ln_eq_iff h hxP hy hpP hyx hpx).mp h4
      refine ⟨k * ((y 0 - x 0) * (p 0 - x 0)), mul_ne_zero k0 (mul_ne_zero dy dp), fun q hq => ?_⟩
      by_cases hqx : q = x
      · subst hqx; rw [D_left]; simp
      have e2 := h.D_sl hxP hy hq hyx hqx
      have e3 := h.D_sl hxP hpP hq hpx hqx
      have e4 : k * ((y 0 - x 0) * (p 0 - x 0)) * (sg A q * D x p q) = (k * (sg A q * D x y q)) * (p 0 - x 0) ^ 2 := by
        rw [e2, e3, hs]; ring
      rw [e4]; exact mul_nonneg (hk q hq) (sq_nonneg _)
  rw [Finset.sum_eq_single x (fun q hq hqx => by rw [key q hq hqx, zero_smul]) (fun hx' => absurd hx hx')] at e
  apply h.cr_ne hxP hy hyx.symm
  have : y = (sg A y * w x * sg A x) • x := by
    have e1 := congrArg (fun v => sg A y • v) e
    simp only [smul_smul] at e1
    rw [sg_sq, one_smul] at e1; rw [← mul_assoc] at e1; exact e1
  rw [this, cr_smul_right, cr_self, smul_zero]

/-- the face between two neighbouring lines -/
lemma next_face (h : Cfg P) {b : Bool} {x : V} (hx : x ∈ P) {u v : Finset V} (n : Nd P b x u v) :
    ∃ A y z, Cor P A x y ∧ Cor P A x z ∧ ln P x y = u ∧ ln P x z = v := by
  have key : ∀ {u v}, Nb P x u v → ∃ A y z, Cor P A x y ∧ Cor P A x z ∧ ln P x y = u ∧ ln P x z = v := by
    rintro u v ⟨y, hy, z, hz, h1, h2, rfl, rfl, s⟩
    obtain ⟨A, hA, hxA, -, hf⟩ := gap_cut h hx (mem_Sl hy h1)
    obtain ⟨y', -, -, e1, c1⟩ := face_cor h hA hxA hy h1 (hf y hy h1 (Or.inl rfl))
    obtain ⟨z', -, -, e2, c2⟩ := face_cor h hA hxA hz h2 (hf z hz h2 (Or.inr s))
    exact ⟨A, y', z', c1, c2, e1, e2⟩
  cases b
  · obtain ⟨A, y, z, c1, c2, e1, e2⟩ := key n
    exact ⟨A, z, y, c2, c1, e2, e1⟩
  · exact key n

/-- the other line at a corner -/
lemma other (h : Cfg P) {A : Finset V} {x y : V} (c : Cor P A x y) :
    ∃ b z, Nd P b x (ln P x y) (ln P x z) ∧ Cor P A x z := by
  have hx := hull_sub c.hx
  have hy := hull_sub c.hy
  obtain ⟨m, hm⟩ := exists_gap h c.cut c.hx ⟨y, hy, c.ne.symm⟩
  obtain ⟨B, hB, hxB, hmB, hf⟩ := gap_cut h hx hm.1
  have tr : ∀ z ∈ P, z ≠ x → sl x z = m ∨ sl x z = nx (Sl P x) m → FaceAt P A x z := by
    intro z hz hzx hs
    obtain ⟨k, k0, hk⟩ := hf z hz hzx hs
    rcases gap_same h hx hm hmB with e | e
    · refine ⟨k, k0, fun p hp => ?_⟩
      by_cases hpx : p = x
      · subst hpx; rw [D_left]; simp
      · rw [e p hp hpx]; exact hk p hp
    · refine ⟨-k, neg_ne_zero.mpr k0, fun p hp => ?_⟩
      by_cases hpx : p = x
      · subst hpx; rw [D_left]; simp
      · rw [e p hp hpx]; have := hk p hp; linarith
  rcases gap_ends h hx hy c.ne.symm hm c.side with e | e
  · obtain ⟨z, hz, hzx, hzs⟩ := Sl_pt (nx_mem hm.1)
    obtain ⟨z', hz'x, hz'P, e1, c1⟩ := face_cor h c.cut c.hx hz hzx (tr z hz hzx (Or.inr hzs))
    refine ⟨true, z', ⟨y, hy, z, hz, c.ne.symm, hzx, rfl, e1.symm, ?_⟩, c1⟩
    rw [hzs, e]
  · obtain ⟨z, hz, hzx, hzs⟩ := Sl_pt hm.1
    obtain ⟨z', hz'x, hz'P, e1, c1⟩ := face_cor h c.cut c.hx hz hzx (tr z hz hzx (Or.inl hzs))
    refine ⟨false, z', ⟨z, hz, y, hy, hzx, c.ne.symm, e1.symm, rfl, ?_⟩, c1⟩
    rw [hzs, e]

/-- the two walls of a triangle are neighbours -/
lemma Tri.nd (h : Cfg P) {A : Finset V} {x y z : V} (T : Tri P A x y z) : ∃ b, Nd P b x (ln P x y) (ln P x z) := by
  obtain ⟨m, -, o⟩ := (T.edge h).gap h
  rcases o with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨true, y, T.mem.2.1, z, T.mem.2.2, T.xy.symm, T.xz.symm, rfl, rfl, by rw [e1, e2]⟩
  · exact ⟨false, z, T.mem.2.2, y, T.mem.2.1, T.xz.symm, T.xy.symm, rfl, rfl, by rw [e1, e2]⟩

/-- the triangle between a full line and a neighbour -/
lemma Full.next (h : Cfg P) {b : Bool} {x : V} (hx : x ∈ P) {u v : Finset V} (F : Full P u) (n : Nd P b x u v) :
    ∃ A y z, Tri P A x y z ∧ ln P x y = u ∧ ln P x z = v := by
  obtain ⟨A, y, z, c1, c2, rfl, rfl⟩ := next_face h hx n
  obtain ⟨w, T⟩ := F.tri c1
  by_cases hzy : z = y
  · subst hzy
    -- only one line through `x`
    exfalso
    obtain ⟨b', n'⟩ := T.nd h
    have hw : ln P x w ≠ ln P x z := by
      intro e
      have : w ∈ ln P x z := by rw [← e]; exact ln_self_right T.mem.2.2
      exact T.nc h (mem_ln.mp this).2
    -- the successor of the slope is itself, so there is one slope
    have key : ∀ {u}, Nb P x u u → ∀ v ∈ At P x, v = u := by
      rintro u ⟨p, hp, q, hq, h1, h2, e1, e2, s⟩ v hv
      have e3 := (ln_eq_iff h hx hq hp h2 h1).mp (e1.trans e2.symm)
      rw [← e3] at s
      have : ({sl x p} : Finset ℝ) = Sl P x := nx_closed (by simpa using mem_Sl hp h1) (by simp) (by
        intro r hr; rw [Finset.mem_singleton] at hr; subst hr; rw [← s]; simp)
      obtain ⟨r, hr, hrx, rfl⟩ := At_pt h hx hv
      have h4 := mem_Sl hr hrx
      rw [← this, Finset.mem_singleton] at h4
      rw [← e1]; exact (ln_eq_iff h hx hp hr h1 hrx).mpr h4
    have : Nb P x (ln P x z) (ln P x z) := by cases b <;> exact n
    exact hw (key this _ (mem_At.mpr ⟨ln_Ls hx T.mem.2.2 T.xz, ln_self_left hx⟩))
  · have : z ∈ hull P A := c2.hy
    rw [T.hull] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact absurd e c2.ne.symm
    · exact absurd e hzy
    · subst e; exact ⟨A, y, z, T, rfl, rfl⟩

end DME
