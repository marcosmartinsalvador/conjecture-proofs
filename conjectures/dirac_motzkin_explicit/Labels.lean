import conjectures.dirac_motzkin_explicit.Defect

/-! The cubics of a point: how many different ones, on average. -/

namespace DME

open Classical

variable {P : Finset V}

/-- the points of `P` on the cubic of a line -/
noncomputable def Zs (h : Cfg P) (u : Finset V) : Finset V := P.filter (fun p => cub h u p = 0)

/-- the full twice lines through `x` -/
noncomputable def At2 (P : Finset V) (x : V) : Finset (Finset V) := (At P x).filter (Full2 P)

/-- the cubics at `x`, as sets of points -/
noncomputable def Lab (h : Cfg P) (x : V) : Finset (Finset V) := (At2 P x).image (Zs h)

/-- a neighbour of a line that is full twice is full, and has the same cubic if it is full twice too -/
lemma nd_full2 (h : Cfg P) (hP : 16 ≤ P.card) {b : Bool} {x : V} (hx : x ∈ P) {v u : Finset V} (n : Nd P b x v u)
    (F : Full2 P v) : Full P u ∧ (Full2 P u → Zs h u = Zs h v) := by
  obtain ⟨A, y, z, T, rfl, rfl⟩ := F.1.next h hx n
  refine ⟨(F.2 A x y (T.cor h) rfl z (by rw [T.hull]; simp) T.xz.symm T.yz.symm).1, fun F2 => ?_⟩
  obtain ⟨r, e⟩ := cub_adj h hP T F F2
  have r0 : r ≠ 0 := by
    rintro rfl; exact cub_ne h _ (by rw [e, zero_smul])
  unfold Zs
  rw [e]
  refine Finset.filter_congr (fun p _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero]; tauto

/-- if both neighbours at `x` are full twice, so is the line -/
lemma both_full2 (h : Cfg P) {x : V} (hx : x ∈ P) {u v v' : Finset V} (hu : u ∈ At P x) (F : Full P u)
    (n : Nd P true x u v) (n' : Nd P false x u v') (G : Full2 P v) (G' : Full2 P v') : Full2 P u := by
  refine ⟨F, ?_⟩
  -- corners at `x`
  have c1 : ∀ A y, Cor P A x y → ln P x y = u → ∀ z, Tri P A x y z → Full P (ln P x z) ∧ Full P (ln P y z) := by
    intro A y c e z T
    obtain ⟨b, m⟩ := T.nd h
    rw [e] at m
    have G2 : Full2 P (ln P x z) := by
      cases b
      · rw [Nd.uniq h hx m n']; exact G'
      · rw [Nd.uniq h hx m n]; exact G
    refine ⟨G2.1, ?_⟩
    have := (G2.2 A x z (T.flp.cor h) rfl y c.hy c.ne.symm T.yz).2
    rwa [ln_comm z y] at this
  have hul : u ∈ Ls P := (mem_At.mp hu).1
  have hxu : x ∈ u := (mem_At.mp hu).2
  -- any corner
  have c2 : ∀ A p q, Cor P A p q → ln P p q = u → ∀ z, Tri P A p q z → Full P (ln P p z) := by
    intro A p q c e z T
    by_cases hpx : p = x
    · subst hpx; exact (c1 A q c e z T).1
    by_cases hqx : q = x
    · subst hqx; exact (c1 A p c.symm (by rw [ln_comm]; exact e) z T.swap).2
    obtain ⟨y', z', T', l1, l2⟩ := step h T (by rw [e]; exact F)
    have hz' : z' = x := by
      have : x ∈ ln P p q := by rw [e]; exact hxu
      rw [l1.ln] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact absurd h1.symm hpx
      · exact absurd h1.symm hqx
      · exact h1.symm
    subst hz'
    have e2 : ln P z' p = u := Ls_eq h hul hxu (by rw [← e]; exact ln_self_left T.mem.1) (Ne.symm hpx)
    have := (c1 _ p (T'.rot.rot.cor h) e2 y' T'.rot.rot).2
    rw [ln_mv h l2 (Or.inl rfl) (Or.inr (Or.inr rfl)) l2.xz] at this
    exact this
  intro A p q c e z hz h1 h2
  have T := tri_of_card c (F.2 A p q c e).1 hz h1 h2
  exact ⟨c2 A p q c e z T, c2 A q p c.symm (by rw [ln_comm]; exact e) z T.swap⟩

/-- the boundary of the cubics at `x` -/
lemma lab_dir (h : Cfg P) (hP : 16 ≤ P.card) {x : V} (hx : x ∈ P) (h1 : 1 < (Lab h x).card) (b : Bool) :
    (Lab h x).card ≤ ((At P x).filter (fun u => u ∈ Us P ∧ ∃ v, Nd P b x u v ∧ Full2 P v)).card := by
  apply rel_count (r := fun L u => ∃ v, Nd P b x u v ∧ Full2 P v ∧ Zs h v = L)
  · intro L hL
    set S := (Sl P x).filter (fun s => ∃ y ∈ P, y ≠ x ∧ sl x y = s ∧ Full2 P (ln P x y) ∧ Zs h (ln P x y) = L) with hS
    have Sne : S.Nonempty := by
      obtain ⟨u, hu, e⟩ := Finset.mem_image.mp hL
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      obtain ⟨y, hy, hyx, rfl⟩ := At_pt h hx hu1
      exact ⟨sl x y, Finset.mem_filter.mpr ⟨mem_Sl hy hyx, y, hy, hyx, rfl, hu2, e⟩⟩
    have Sall : S ≠ Sl P x := by
      intro e
      have : Lab h x ⊆ {L} := by
        intro L' hL'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hL'
        obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
        obtain ⟨y, hy, hyx, rfl⟩ := At_pt h hx hu1
        have h3 := mem_Sl hy hyx
        rw [← e] at h3
        obtain ⟨-, y', hy', hyx', e1, -, e3⟩ := Finset.mem_filter.mp h3
        rw [(ln_eq_iff h hx hy' hy hyx' hyx).mpr e1.symm, e3]; simp
      have := Finset.card_le_card this
      simp at this; omega
    -- a step out of the class
    have out : ∀ y ∈ P, y ≠ x → sl x y ∈ S → ∀ z ∈ P, z ≠ x → sl x z ∉ S → Nd P (!b) x (ln P x y) (ln P x z) →
        ∃ u ∈ (At P x).filter (fun u => u ∈ Us P ∧ ∃ v, Nd P b x u v ∧ Full2 P v),
          ∃ v, Nd P b x u v ∧ Full2 P v ∧ Zs h v = L := by
      intro y hy hyx hyS z hz hzx hzS n
      obtain ⟨-, y', hy', hyx', e1, F2, eL⟩ := Finset.mem_filter.mp hyS
      have e2 : ln P x y' = ln P x y := (ln_eq_iff h hx hy hy' hyx hyx').mpr e1
      rw [e2] at F2 eL
      obtain ⟨G1, G2⟩ := nd_full2 h hP hx n F2
      have n' : Nd P b x (ln P x z) (ln P x y) := by have := n.symm; rwa [Bool.not_not] at this
      have hnot : ¬ Full2 P (ln P x z) := by
        intro G3
        exact hzS (Finset.mem_filter.mpr ⟨mem_Sl hz hzx, z, hz, hzx, rfl, G3, by rw [G2 G3, eL]⟩)
      have hAt := (Nd.mem hx n).2
      exact ⟨ln P x z, Finset.mem_filter.mpr ⟨hAt, Finset.mem_filter.mpr ⟨(mem_At.mp hAt).1, G1, hnot⟩,
        _, n', F2⟩, _, n', F2, eL⟩
    have Ssub : S ⊆ Sl P x := Finset.filter_subset _ _
    cases b
    · -- the next one
      have : ∃ s ∈ S, nx (Sl P x) s ∉ S := by
        by_contra hc; push Not at hc; exact Sall (nx_closed Ssub Sne hc)
      obtain ⟨s, hs, hns⟩ := this
      obtain ⟨y, hy, hyx, rfl⟩ := Sl_pt (Ssub hs)
      obtain ⟨z, hz, hzx, e⟩ := Sl_pt (nx_mem (Ssub hs))
      rw [← e] at hns
      exact out y hy hyx hs z hz hzx hns ⟨y, hy, z, hz, hyx, hzx, rfl, rfl, e⟩
    · have : ∃ s ∈ Sl P x \ S, nx (Sl P x) s ∉ Sl P x \ S := by
        by_contra hc; push Not at hc
        have hne : (Sl P x \ S).Nonempty := by
          rw [Finset.sdiff_nonempty]; intro h3; exact Sall (Finset.Subset.antisymm Ssub h3)
        have h3 := nx_closed Finset.sdiff_subset hne hc
        obtain ⟨s, hs⟩ := Sne
        have h4 := Ssub hs
        rw [← h3] at h4
        exact (Finset.mem_sdiff.mp h4).2 hs
      obtain ⟨s, hs, hns⟩ := this
      obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.mp hs
      have hns' : nx (Sl P x) s ∈ S := by
        by_contra h3; exact hns (Finset.mem_sdiff.mpr ⟨nx_mem hs1, h3⟩)
      obtain ⟨z, hz, hzx, rfl⟩ := Sl_pt hs1
      obtain ⟨y, hy, hyx, e⟩ := Sl_pt (nx_mem hs1)
      rw [← e] at hns'
      exact out y hy hyx hns' z hz hzx hs2 ⟨z, hz, y, hy, hzx, hyx, rfl, rfl, e⟩
  · rintro u - L - L' - ⟨v, n, -, e⟩ ⟨v', n', -, e'⟩
    rw [← e, ← e', Nd.uniq h hx n n']

lemma lab_le (h : Cfg P) (hP : 16 ≤ P.card) {x : V} (hx : x ∈ P) :
    2 * (Lab h x).card ≤ 2 + ((At P x).filter (fun u => u ∈ Us P)).card := by
  by_cases h1 : (Lab h x).card ≤ 1
  · omega
  push Not at h1
  have a := lab_dir h hP hx h1 true
  have b := lab_dir h hP hx h1 false
  have hd : Disjoint ((At P x).filter (fun u => u ∈ Us P ∧ ∃ v, Nd P true x u v ∧ Full2 P v))
      ((At P x).filter (fun u => u ∈ Us P ∧ ∃ v, Nd P false x u v ∧ Full2 P v)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨h2, h3, v, n, G⟩ := Finset.mem_filter.mp hu
    obtain ⟨-, -, v', n', G'⟩ := Finset.mem_filter.mp hu'
    obtain ⟨-, F, hF⟩ := Finset.mem_filter.mp h3
    exact hF (both_full2 h hx h2 F n n' G G')
  have hsub : ∀ b, (At P x).filter (fun u => u ∈ Us P ∧ ∃ v, Nd P b x u v ∧ Full2 P v) ⊆
      (At P x).filter (fun u => u ∈ Us P) := by
    intro b u hu
    obtain ⟨h2, h3, -⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨h2, h3⟩
  have := Finset.card_le_card (Finset.union_subset (hsub true) (hsub false))
  rw [Finset.card_union_of_disjoint hd] at this
  omega

lemma sum_lab (h : Cfg P) (hP : 16 ≤ P.card) : 2 * ∑ x ∈ P, (Lab h x).card ≤ 2 * P.card + 3 * (Us P).card := by
  have e : ∑ x ∈ P, ((At P x).filter (fun u => u ∈ Us P)).card = 3 * (Us P).card := by
    have h1 : ∀ x ∈ P, ((At P x).filter (fun u => u ∈ Us P)).card = ∑ l ∈ At P x, if l ∈ Us P then 1 else 0 := by
      intro x _; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, swap_sum]
    simp only [mul_ite, mul_one, mul_zero]
    have hU : Us P ⊆ Ls P := Finset.filter_subset _ _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU]
    rw [Finset.sum_congr rfl (fun u hu => ((Finset.mem_filter.mp hu).2.1.1 : u.card = 3))]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← e, Finset.mul_sum]
  calc ∑ x ∈ P, 2 * (Lab h x).card ≤ ∑ x ∈ P, (2 + ((At P x).filter (fun u => u ∈ Us P)).card) :=
        Finset.sum_le_sum (fun x hx => lab_le h hP hx)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]

end DME
