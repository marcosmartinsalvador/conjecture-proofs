import conjectures.dirac_motzkin_explicit.Arc

/-! One curve holds nearly all points. -/

namespace DME

open Classical

variable {P : Finset V}

lemma Cfg.indep (h : Cfg P) {T : Finset V} (hT : T ⊆ P) : Indep T := fun _ hx _ hy hne => h.cr_ne (hT hx) (hT hy) hne

lemma Zs_sub (h : Cfg P) (u : Finset V) : Zs h u ⊆ P := Finset.filter_subset _ _

lemma At2_Ls {y : V} {u : Finset V} (hu : u ∈ At2 P y) : u ∈ Ls P ∧ y ∈ u ∧ Full2 P u := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
  exact ⟨(mem_At.mp h1).1, (mem_At.mp h1).2, h2⟩

/-- the seen points are on the cubic of the seeing line -/
lemma seen (h : Cfg P) (hP : 16 ≤ P.card) {y p : V} (hy : y ∈ P) (hp : p ∈ P) (hne : p ≠ y) (F : Full2 P (ln P y p)) :
    p ∈ Zs h (ln P y p) := sub_Zs h hP (ln_Ls hy hp hne.symm) F (ln_self_right hp)

/-- sums over a part of `P` -/
lemma sum_part {D S : Finset V} (hD : D ⊆ P) {f : V → ℕ} (hf : ∀ y ∈ D, S.card ≤ f y) :
    S.card * D.card ≤ ∑ y ∈ P, f y := by
  calc S.card * D.card = ∑ _y ∈ D, S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ D, f y := Finset.sum_le_sum hf
    _ ≤ ∑ y ∈ P, f y := Finset.sum_le_sum_of_subset hD

/-- **A cubic without lines** is seen by the points outside in few points. -/
lemma cubic_seen (h : Cfg P) (hP : 16 ≤ P.card) {u : Finset V} (hu : NoLine (cub h u)) :
    (Zs h u).card * (P \ Zs h u).card ≤ ∑ y ∈ P, (9 * (Lab h y).card + 3 * ri P y + sm P y) := by
  apply sum_part Finset.sdiff_subset
  intro y hy
  obtain ⟨hyP, hyZ⟩ := Finset.mem_sdiff.mp hy
  have key := cover h hyP (Zs_sub h u) (c1 := 9) (c2 := 3) ?_ ?_
  · rwa [Finset.erase_eq_of_notMem hyZ] at key
  · intro v hv
    obtain ⟨hvL, hyv, F⟩ := At2_Ls hv
    refine cub_cub_le (cub_mem h u) (cub_mem h v) hu ?_ (h.indep ?_) ?_ ?_
    · intro c e
      have h1 : cub h v y = 0 := (Finset.mem_filter.mp (sub_Zs h hP hvL F hyv)).2
      rw [e, Pi.smul_apply, smul_eq_mul] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact cub_ne h v (by rw [e, h2, zero_smul])
      · exact hyZ (Finset.mem_filter.mpr ⟨hyP, h2⟩)
    · exact fun t ht => Zs_sub h u (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
    · intro t ht
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)).2
    · intro t ht
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
      obtain ⟨h4, h5⟩ := Finset.mem_erase.mp h1
      have := seen h hP hyP (Zs_sub h u h5) h4 h2
      rw [h3] at this
      exact (Finset.mem_filter.mp this).2
  · intro l hl _
    obtain ⟨hlL, -⟩ := mem_At.mp hl
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_Ls.mp hlL
    refine line_cub_le (cub_mem h u) hu (h.cr_ne ha hb hab) (h.indep ?_) ?_ ?_
    · exact fun t ht => Zs_sub h u (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
    · intro t ht
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)).2
    · intro t ht
      rw [lin_cr]; exact (mem_ln.mp (Finset.mem_filter.mp ht).2).2

/-- a cubic and a conic without lines: at most six points or the conic is a part -/
lemma conic_or {G Q : V → ℝ} (hG : G ∈ M 3) (hQ : Q ∈ M 2) (hn : NoLine Q) {T : Finset V} (hT : Indep T)
    (hG0 : ∀ t ∈ T, G t = 0) (hQ0 : ∀ t ∈ T, Q t = 0) : T.card ≤ 6 ∨ ∃ m : V, ∀ v, G v = lin m v * Q v := by
  by_cases h7 : T.card ≤ 6
  · exact Or.inl h7
  right
  push Not at h7
  obtain ⟨g1, g2, g3, pa, f, hf, inj⟩ := params hQ hn hT (by omega) hQ0
  have h1 : ∀ s, G (gam g1 g2 g3 s) = 0 := by
    apply conic_zeros hG g1 g2 g3 (T.image f)
    · rw [Finset.card_image_of_injOn inj]; omega
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨c, c0, e⟩ := hf t ht
      have h2 := hG0 t ht
      rw [e, homog hG] at h2
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ c0)
  obtain ⟨m, hm⟩ := conic_dvd3 hQ hn pa hG h1
  exact ⟨m, fun v => by rw [hm, mul_comm]⟩

/-- the points of the conic on the full twice lines with the cubic of `u` -/
noncomputable def Kl (h : Cfg P) (u : Finset V) (Q : V → ℝ) : Finset V :=
  P.filter (fun q => Q q = 0 ∧ ∃ v ∈ Ls P, Full2 P v ∧ q ∈ v ∧ Zs h v = Zs h u)

lemma Kind2.mv {F G : V → ℝ} {l : V} {Q : V → ℝ} (k : Kind2 F l Q) {r : ℝ} (r0 : r ≠ 0) (e : G = r • F) :
    Kind2 G (r • l) Q :=
  ⟨smul_ne_zero r0 k.l0, k.Q2, k.nl, fun v => by rw [e, Pi.smul_apply, smul_eq_mul, k.e, lin_smul_left]; ring⟩

lemma conic_seen (h : Cfg P) (hP : 16 ≤ P.card) {u : Finset V} {l : V} {Q : V → ℝ} (k : Kind2 (cub h u) l Q) :
    (Kl h u Q).card * (P \ (Kl h u Q ∪ P.filter (fun q => lin l q = 0))).card ≤
      ∑ y ∈ P, (6 * (Lab h y).card + 2 * ri P y + sm P y) := by
  have KP : Kl h u Q ⊆ P := Finset.filter_subset _ _
  apply sum_part Finset.sdiff_subset
  intro y hy
  obtain ⟨hyP, hy2⟩ := Finset.mem_sdiff.mp hy
  rw [Finset.mem_union, not_or] at hy2
  obtain ⟨hyK, hyl⟩ := hy2
  have hyl' : lin l y ≠ 0 := fun h0 => hyl (Finset.mem_filter.mpr ⟨hyP, h0⟩)
  have key := cover h hyP KP (c1 := 6) (c2 := 2) ?_ ?_
  · rwa [Finset.erase_eq_of_notMem hyK] at key
  · intro v hv
    obtain ⟨hvL, hyv, F⟩ := At2_Ls hv
    set T := ((Kl h u Q).erase y).filter (fun p => Full2 P (ln P y p) ∧ Zs h (ln P y p) = Zs h v) with hT
    have TP : T ⊆ P := fun t ht => KP (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
    have TQ : ∀ t ∈ T, Q t = 0 := fun t ht =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)).2.1
    have TG : ∀ t ∈ T, cub h v t = 0 := by
      intro t ht
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
      obtain ⟨h4, h5⟩ := Finset.mem_erase.mp h1
      have := seen h hP hyP (KP h5) h4 h2
      rw [h3] at this
      exact (Finset.mem_filter.mp this).2
    rcases conic_or (cub_mem h v) k.Q2 k.nl (h.indep TP) TG TQ with h6 | ⟨m, hm⟩
    · exact h6
    · have hm0 : m ≠ 0 := by
        rintro rfl; apply cub_ne h v; funext w; rw [hm]; simp [lin]
      have kv : Kind2 (cub h v) m Q := ⟨hm0, k.Q2, k.nl, hm⟩
      have : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
        obtain ⟨h4, h5⟩ := Finset.mem_erase.mp h1
        obtain ⟨htP, hQt, w, hw, Fw, htw, ew⟩ := Finset.mem_filter.mp h5
        obtain ⟨r, r0, er⟩ := cub_of_Zs h hP hw Fw ew.symm
        have hl1 := ln_Ls hyP htP h4.symm
        obtain ⟨s, s0, es⟩ := cub_of_Zs h hP hl1 h2 h3.symm
        obtain ⟨z, hz⟩ := one_line h hP hw hl1 Fw h2 (k.mv r0 er) (kv.mv s0 es) htw (ln_self_right htP) hQt
        -- so `m` is a multiple of `l`, and `y` is on the cubic of `u`
        have h7 : cub h v y = 0 := (Finset.mem_filter.mp (sub_Zs h hP hvL F hyv)).2
        have h8 : s * lin m y = z * (r * lin l y) := by
          rw [← lin_smul_left, hz, lin_smul_left, lin_smul_left]
        have hz0 : z ≠ 0 := by rintro rfl; rw [zero_smul] at hz; exact smul_ne_zero s0 hm0 hz
        have h9 : lin m y ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h8
          exact mul_ne_zero hz0 (mul_ne_zero r0 hyl') h8.symm
        rw [hm] at h7
        have h10 := (mul_eq_zero.mp h7).resolve_left h9
        -- the cubics agree
        have e1 : m = (s⁻¹ * (z * r)) • l := by
          have : s • m = (z * r) • l := by rw [hz, smul_smul]
          rw [← smul_smul, ← this, smul_smul, inv_mul_cancel₀ s0, one_smul]
        have c0 : s⁻¹ * (z * r) ≠ 0 := mul_ne_zero (inv_ne_zero s0) (mul_ne_zero hz0 r0)
        have e2 : Zs h v = Zs h u := by
          unfold Zs
          refine Finset.filter_congr (fun q _ => ?_)
          rw [hm, k.e, e1, lin_smul_left, mul_assoc, mul_eq_zero]; tauto
        exact hyK (Finset.mem_filter.mpr ⟨hyP, h10, v, hvL, F, hyv, e2⟩)
      rw [this]; simp
  · intro l1 hl _
    by_contra hc
    push Not at hc
    obtain ⟨p, q, r, hp, hq, hr, n1, n2, n3⟩ := Finset.two_lt_card_iff.mp hc
    have mem : ∀ t ∈ ((Kl h u Q).erase y).filter (fun p => p ∈ l1), t ∈ P ∧ Q t = 0 ∧ t ∈ l1 := by
      intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
      have := Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)
      exact ⟨this.1, this.2.1, h2⟩
    obtain ⟨a1, a2, a3⟩ := mem p hp
    obtain ⟨b1, b2, b3⟩ := mem q hq
    obtain ⟨c1, c2, c3⟩ := mem r hr
    have e := Ls_eq h (mem_At.mp hl).1 a3 b3 n1
    rw [← e] at c3
    exact conic_D k.Q2 k.nl (h.cr_ne a1 b1 n1) (h.cr_ne a1 c1 n2) (h.cr_ne b1 c1 n3) a2 b2 c2 (mem_ln.mp c3).2

/-- **If all curves are small** then the lines hold too much. -/
lemma small_curves (h : Cfg P) (hP : 16 ≤ P.card) {Φ : ℕ}
    (H : ∀ u ∈ Ls P, Full2 P u → ∃ B ⊆ Rich P, B.card ≤ 3 ∧
      (P.filter (fun p => (∀ l ∈ B, p ∉ l) ∧ ∃ v ∈ Ls P, Full2 P v ∧ p ∈ v ∧ Zs h v = Zs h u)).card ≤ Φ) :
    ∀ y ∈ P, P.card ≤ Φ * (Lab h y).card + sm P y + 1 + Ex P + 4 * ri P y + 12 * (Lab h y).card := by
  intro y hy
  have hB : ∀ L ∈ Lab h y, ∃ B ⊆ Rich P, B.card ≤ 3 ∧
      (P.filter (fun p => (∀ l ∈ B, p ∉ l) ∧ ∃ v ∈ Ls P, Full2 P v ∧ p ∈ v ∧ Zs h v = L)).card ≤ Φ := by
    intro L hL
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨h1, -, h3⟩ := At2_Ls hu
    exact H u h1 h3
  choose! B hB1 hB2 hB3 using hB
  set A := (At P y).filter (fun l => 4 ≤ l.card) with hA
  set 𝓢 := A ∪ (Lab h y).biUnion B with h𝓢
  have h𝓢R : 𝓢 ⊆ Rich P := by
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨(mem_At.mp h1).1, h2⟩
    · obtain ⟨L, hL, hl⟩ := Finset.mem_biUnion.mp hl
      exact hB1 L hL hl
  have c𝓢 : 𝓢.card ≤ ri P y + 3 * (Lab h y).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl ?_)
    rw [mul_comm]; exact Finset.card_biUnion_le_card_mul _ _ _ hB2
  set S := P \ 𝓢.biUnion id with hS
  have key := cover h hy (S := S) Finset.sdiff_subset (c1 := Φ) (c2 := 0) ?_ ?_
  · have h1 : (𝓢.biUnion id).card ≤ Ex P + 4 * 𝓢.card := by
      refine Finset.card_biUnion_le.trans ?_
      have h2 : ∑ l ∈ 𝓢, (id l).card = ∑ l ∈ 𝓢, (l.card - 4) + 4 * 𝓢.card := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have := (Finset.mem_filter.mp (h𝓢R hl)).2
        simp only [id]; omega
      rw [h2]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset h𝓢R) _
    have h3 : P.card ≤ S.card + (𝓢.biUnion id).card := by
      have : P.card - (𝓢.biUnion id).card ≤ S.card := Finset.le_card_sdiff (𝓢.biUnion id) P
      omega
    have h4 : S.card ≤ (S.erase y).card + 1 := by
      have := Finset.pred_card_le_card_erase (s := S) (a := y); omega
    omega
  · intro v hv
    have hL : Zs h v ∈ Lab h y := Finset.mem_image_of_mem _ hv
    refine le_trans (Finset.card_le_card ?_) (hB3 _ hL)
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hp
    obtain ⟨h4, h5⟩ := Finset.mem_erase.mp h1
    obtain ⟨hpP, hp𝓢⟩ := Finset.mem_sdiff.mp h5
    refine Finset.mem_filter.mpr ⟨hpP, fun l hl hpl => ?_, _, ln_Ls hy hpP h4.symm, h2, ln_self_right hpP, h3⟩
    exact hp𝓢 (Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hL, hl⟩), hpl⟩)
  · intro l hl h4
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    have hpS := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h1)).2
    exact hpS (Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, h4⟩), h2⟩)

/-- the five `a` on a line make it rich -/
lemma rich_fam (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) {l : V} (l0 : l ≠ 0) (hl : ∀ i, R i → lin l (a i) = 0) :
    ln P (a 0) (a 1) ∈ Rich P ∧ ∀ q ∈ P, lin l q = 0 → q ∈ ln P (a 0) (a 1) := by
  have hx := p.hex h
  have ne : ∀ {x y : V}, cr x y ≠ 0 → x ≠ y := by rintro x y h0 rfl; exact h0 (cr_self x)
  have r1 : R 1 := by unfold R; omega
  have r2 : R 2 := by unfold R; omega
  have m1 : R (-1) := by unfold R; omega
  have on : ∀ q ∈ P, lin l q = 0 → q ∈ ln P (a 0) (a 1) := fun q hq h0 =>
    mem_ln.mpr ⟨hq, D_of_lin l0 (hl 0 R0) (hl 1 r1) h0⟩
  refine ⟨Finset.mem_filter.mpr ⟨ln_Ls (p.memP 0 R0).1 (p.memP 1 r1).1 (ne (hx.aa _ _ R0 r1 (by omega))), ?_⟩, on⟩
  have h4 : ({a 0, a 1, a 2, a (-1)} : Finset V).card = 4 := by
    have n := fun i j hi hj hne => ne (hx.aa i j hi hj hne)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using n _ _ r2 m1 (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n _ _ r1 r2 (by omega), n _ _ r1 m1 (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n _ _ R0 r1 (by omega), n _ _ R0 r2 (by omega), n _ _ R0 m1 (by omega)⟩
  rw [← h4]
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact on _ (p.memP 0 R0).1 (hl _ R0)
  · exact on _ (p.memP 1 r1).1 (hl _ r1)
  · exact on _ (p.memP 2 r2).1 (hl _ r2)
  · exact on _ (p.memP (-1) m1).1 (hl _ m1)

/-- the three kinds, for the count -/
lemma kinds_count (h : Cfg P) (hP : 16 ≤ P.card) {u : Finset V} (hu : u ∈ Ls P) (F : Full2 P u) (Φ : ℕ) :
    (∃ B ⊆ Rich P, B.card ≤ 3 ∧
      (P.filter (fun p => (∀ l ∈ B, p ∉ l) ∧ ∃ v ∈ Ls P, Full2 P v ∧ p ∈ v ∧ Zs h v = Zs h u)).card ≤ Φ) ∨
    (NoLine (cub h u) ∧ Φ < (Zs h u).card) ∨
    (∃ l Q, Kind2 (cub h u) l Q ∧ Φ < (Kl h u Q).card) := by
  obtain ⟨a, b, c, p, e⟩ := F.pat_of h hP hu
  have v := cub_van h p
  rw [e] at v
  have onZ : ∀ q, (∃ v ∈ Ls P, Full2 P v ∧ q ∈ v ∧ Zs h v = Zs h u) → q ∈ Zs h u := by
    rintro q ⟨w, hw, Fw, hq, ew⟩
    rw [← ew]; exact sub_Zs h hP hw Fw hq
  rcases (p.hex h).kinds (cub_mem h u) (cub_ne h u) v with k | ⟨l, Q, k, f⟩ | ⟨l, m, n, k⟩
  · by_cases hc : (Zs h u).card ≤ Φ
    · refine Or.inl ⟨∅, by simp, by simp, le_trans (Finset.card_le_card ?_) hc⟩
      intro q hq
      exact onZ q (Finset.mem_filter.mp hq).2.2
    · exact Or.inr (Or.inl ⟨k, by omega⟩)
  · by_cases hc : (Kl h u Q).card ≤ Φ
    · left
      have key : ∀ {a b c : ℤ → V}, Pat P a b c → Fam l Q a b c → ∃ B ⊆ Rich P, B.card ≤ 3 ∧
          (P.filter (fun p => (∀ l ∈ B, p ∉ l) ∧ ∃ v ∈ Ls P, Full2 P v ∧ p ∈ v ∧ Zs h v = Zs h u)).card ≤ Φ := by
        intro a b c p f
        obtain ⟨r1, r2⟩ := rich_fam h p k.l0 (fun i hi => (f i hi).1.1)
        refine ⟨{ln P (a 0) (a 1)}, by simpa using r1, by simp, le_trans (Finset.card_le_card ?_) hc⟩
        intro q hq
        obtain ⟨hqP, h1, h2⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hqP, ?_, h2⟩
        have h3 := (Finset.mem_filter.mp (onZ q h2)).2
        rw [k.e] at h3
        refine (mul_eq_zero.mp h3).resolve_left (fun h4 => ?_)
        exact h1 _ (by simp) (r2 q hqP h4)
      rcases f with f | f | f
      · exact key p f
      · exact key (p.rot h) f
      · exact key ((p.rot h).rot h) f
    · exact Or.inr (Or.inr ⟨l, Q, k, by omega⟩)
  · left
    obtain ⟨a1, a2⟩ := rich_fam h p k.l0 (fun i hi => (k.fa i hi).1)
    obtain ⟨b1, b2⟩ := rich_fam h (p.rot h) k.m0 (fun i hi => (k.fb i hi).2.1)
    obtain ⟨c1, c2⟩ := rich_fam h ((p.rot h).rot h) k.n0 (fun i hi => (k.fc i hi).2.2)
    refine ⟨{ln P (a 0) (a 1), ln P (b 0) (b 1), ln P (c 0) (c 1)}, ?_, Finset.card_le_three, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hqP, h1, h2⟩ := Finset.mem_filter.mp hq
      have h3 := (Finset.mem_filter.mp (onZ q h2)).2
      rw [k.e] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h1 _ (by simp) (a2 q hqP h4)
      rcases mul_eq_zero.mp h4 with h4 | h4
      · exact h1 _ (by simp) (b2 q hqP h4)
      · exact h1 _ (by simp) (c2 q hqP h4)

/-- **One curve holds nearly all points.** -/
theorem one_curve (h : Cfg P) (hn : 5000 ≤ P.card) (hT : 2 * (Two P).card < P.card) :
    (∃ F ∈ M 3, NoLine F ∧ (P.filter (fun q => F q ≠ 0)).card ≤ 275) ∨
    (∃ l Q, l ≠ 0 ∧ Q ∈ M 2 ∧ NoLine Q ∧ (P.filter (fun q => Q q ≠ 0 ∧ lin l q ≠ 0)).card ≤ 236) := by
  have hP : 16 ≤ P.card := by omega
  obtain ⟨w, u, r, g, e⟩ := nums h hP hT
  have hg := sum_ri (P := P)
  have hs := sum_sm (P := P)
  rw [← hg] at g
  set n := P.card with hnn
  set T := (Two P).card
  set W := (Ws P).card
  set U := (Us P).card
  set Y := Ex P
  by_cases H : ∀ u ∈ Ls P, Full2 P u → ∃ B ⊆ Rich P, B.card ≤ 3 ∧
      (P.filter (fun p => (∀ l ∈ B, p ∉ l) ∧ ∃ v ∈ Ls P, Full2 P v ∧ p ∈ v ∧ Zs h v = Zs h u)).card ≤ 275
  · exfalso
    have key := Finset.sum_le_sum (small_curves h hP H)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at key
    rw [← hnn] at key
    set r' := ∑ x ∈ P, (Lab h x).card
    set g' := ∑ y ∈ P, ri P y
    set s' := ∑ y ∈ P, sm P y
    have h1 : n * n ≤ 287 * r' + s' + n + n * Y + 4 * g' := by nlinarith
    have h2 : 287 * r' + s' + n + 4 * g' + 4425 * Y ≤ 4710 * n := by omega
    zify at h1 h2 hn hT e
    nlinarith
  · push Not at H
    obtain ⟨v, hv, F, hB⟩ := H
    rcases kinds_count h hP hv F 275 with ⟨B, b1, b2, b3⟩ | ⟨k, k1⟩ | ⟨l, Q, k, k1⟩
    · exact absurd b3 (not_le.mpr (hB B b1 b2))
    · left
      refine ⟨cub h v, cub_mem h v, k, ?_⟩
      have h1 := cubic_seen h hP k
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have h2 : (P \ Zs h v) = P.filter (fun q => cub h v q ≠ 0) := by
        unfold Zs; rw [Finset.filter_not]
      have h3 := Finset.card_sdiff_add_card_eq_card (Zs_sub h v)
      rw [h2] at h1 h3
      set x := (P.filter (fun q => cub h v q ≠ 0)).card
      set z := (Zs h v).card
      by_contra hc
      push Not at hc
      have h4 : z * x ≤ 259 * n := by omega
      rw [← hnn] at h3
      obtain ⟨x', hx'⟩ := Nat.exists_eq_add_of_lt hc
      obtain ⟨z', hz'⟩ := Nat.exists_eq_add_of_lt k1
      rw [hx', hz'] at h4 h3
      nlinarith [Nat.zero_le (x' * z')]
    · right
      refine ⟨l, Q, k.l0, k.Q2, k.nl, ?_⟩
      have h1 := conic_seen h hP k
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      set D := P \ (Kl h v Q ∪ P.filter (fun q => lin l q = 0)) with hD
      have h2 : (P.filter (fun q => Q q ≠ 0 ∧ lin l q ≠ 0)).card ≤ D.card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_sdiff.mpr ⟨h3, fun h6 => ?_⟩
        rcases Finset.mem_union.mp h6 with h6 | h6
        · exact h4 (Finset.mem_filter.mp h6).2.1
        · exact h5 (Finset.mem_filter.mp h6).2
      refine h2.trans ?_
      have h3 : n ≤ D.card + ((Kl h v Q).card + (P.filter (fun q => lin l q = 0)).card) := by
        have a1 : P.card - (Kl h v Q ∪ P.filter (fun q => lin l q = 0)).card ≤ D.card := Finset.le_card_sdiff _ P
        have a2 := Finset.card_union_le (Kl h v Q) (P.filter (fun q => lin l q = 0))
        omega
      -- the line is rich or small
      have h4 : (P.filter (fun q => lin l q = 0)).card ≤ Y + 4 := by
        by_contra hc
        push Not at hc
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter (fun q => lin l q = 0)).card)
        obtain ⟨hxP, hx0⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyP, hy0⟩ := Finset.mem_filter.mp hy
        have hsub : P.filter (fun q => lin l q = 0) ⊆ ln P x y := by
          intro q hq
          obtain ⟨hqP, hq0⟩ := Finset.mem_filter.mp hq
          exact mem_ln.mpr ⟨hqP, D_of_lin k.l0 hx0 hy0 hq0⟩
        have a1 := Finset.card_le_card hsub
        have a2 : ln P x y ∈ Rich P := Finset.mem_filter.mpr ⟨ln_Ls hxP hyP hxy, by omega⟩
        have a3 := Finset.single_le_sum (f := fun l : Finset V => l.card - 4) (fun _ _ => Nat.zero_le _) a2
        have a4 : (ln P x y).card - 4 ≤ Y := a3
        omega
      set q := (P.filter (fun q => lin l q = 0)).card
      set z := (Kl h v Q).card
      set x := D.card
      by_contra hc
      push Not at hc
      have h5 : z * x + 204 * Y ≤ 209 * n := by omega
      obtain ⟨x', hx'⟩ := Nat.exists_eq_add_of_lt hc
      obtain ⟨z', hz'⟩ := Nat.exists_eq_add_of_lt k1
      rw [hx', hz'] at h5 h3
      nlinarith [Nat.zero_le (x' * z')]

end DME
