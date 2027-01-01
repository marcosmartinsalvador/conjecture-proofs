import conjectures.dirac_motzkin_explicit.Five

/-! The patch around a line that is full twice is a `Hex`. -/

namespace DME

open Classical

variable {P : Finset V}

lemma Tri.flp {A : Finset V} {x y z : V} (t : Tri P A x y z) : Tri P A x z y := t.rot.rot.swap

/-- the third point of a neighbour of a full line -/
lemma Full.nb (h : Cfg P) {A : Finset V} {x y z : V} (T : Tri P A x y z) (F : Full P (ln P x y)) :
    (∃ m, L3 P x z m) ∧ ∃ m, L3 P y z m := by
  obtain ⟨c1, c2⟩ := (F.2 A x y (T.cor h) rfl).2 z (by rw [T.hull]; simp) T.xz.symm T.yz.symm
  exact ⟨exists_third T.mem.1 T.mem.2.2 T.xz c1, exists_third T.mem.2.1 T.mem.2.2 T.yz c2⟩

/-- the same line, by other points -/
lemma ln_mv (h : Cfg P) {x y z p q : V} (l : L3 P x y z) (hp : p = x ∨ p = y ∨ p = z)
    (hq : q = x ∨ q = y ∨ q = z) (hne : p ≠ q) : ln P p q = ln P x y := by
  have e1 : ln P x z = ln P x y := by rw [(l.flip h).ln, l.ln]; ext; simp; tauto
  have e2 : ln P y z = ln P x y := by rw [(l.rot h).ln, l.ln]; ext; simp; tauto
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | rfl
      | exact e1
      | exact e2
      | exact ln_comm _ _
      | (rw [ln_comm]; exact e1)
      | (rw [ln_comm]; exact e2)

lemma Full.mv (h : Cfg P) {x y z p q : V} (F : Full P (ln P x y)) (l : L3 P x y z)
    (hp : p = x ∨ p = y ∨ p = z) (hq : q = x ∨ q = y ∨ q = z) (hne : p ≠ q) : Full P (ln P p q) := by
  rw [ln_mv h l hp hq hne]; exact F

lemma Full2.nb (h : Cfg P) {A : Finset V} {x y z a b c : V} (F : Full2 P (ln P a b)) (l : L3 P a b c)
    (T : Tri P A x y z) (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) :
    Full P (ln P x z) ∧ Full P (ln P y z) :=
  F.2 A x y (T.cor h) (ln_mv h l hx hy T.xy) z (by rw [T.hull]; simp) T.xz.symm T.yz.symm

lemma pw5 {f : ℤ → ℝ} (H : (f (-2) ≠ f (-1) ∧ f (-2) ≠ f 0 ∧ f (-2) ≠ f 1 ∧ f (-2) ≠ f 2) ∧
    (f (-1) ≠ f 0 ∧ f (-1) ≠ f 1 ∧ f (-1) ≠ f 2) ∧ (f 0 ≠ f 1 ∧ f 0 ≠ f 2) ∧ f 1 ≠ f 2) :
    ∀ i j, R i → R j → i ≠ j → f i ≠ f j := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := H
  have key : ∀ i j, R i → R j → i < j → f i ≠ f j := by
    intro i j hi hj hij
    unfold R at hi hj
    have hi' : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
      first
        | assumption
        | (exfalso; omega)
  intro i j hi hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j hi hj h
  · exact (key j i hj hi h).symm

/-- **The patch.** -/
theorem Full2.pat (h : Cfg P) (hP : 16 ≤ P.card) {A : Finset V} {a0 b0 : V} (C : Cor P A a0 b0)
    (F : Full2 P (ln P a0 b0)) : ∃ a b c : ℤ → V, Pat P a b c ∧ a 0 = a0 ∧ b 0 = b0 ∧
      Tri P A a0 b0 (c 1) := by
  have hP4 : 4 ≤ P.card := by omega
  obtain ⟨c1, T0⟩ := F.1.tri C
  -- the inner ring
  obtain ⟨bm, c0, T1, l000, l0m⟩ := step h T0 F.1
  obtain ⟨am, c0', T2, q1, lm0⟩ := step h T0.swap (by rw [ln_comm]; exact F.1)
  obtain rfl := (q1.uniq l000.swap).symm
  clear q1
  have F0 := F.1
  obtain ⟨a1, b0', T3, q1, l1m⟩ := step h T1.rot.rot (F0.mv h l000 (by simp) (by simp) T1.xz.symm)
  obtain rfl := (q1.uniq (l000.flip h).swap).symm
  clear q1
  obtain ⟨b1, a0', T4, q1, lm1⟩ := step h T2.rot.rot (F0.mv h l000 (by simp) (by simp) T2.xz.symm)
  obtain rfl := (q1.uniq (l000.rot h).swap).symm
  clear q1
  obtain ⟨cm, a0', T5, q1, l10⟩ := step h T3.rot.rot (F0.mv h l000 (by simp) (by simp) T3.xz.symm)
  obtain rfl := (q1.uniq (l000.rot h)).symm
  clear q1
  obtain ⟨cm', b0', T5', q1, l01⟩ := step h T4.rot.rot (F0.mv h l000 (by simp) (by simp) T4.xz.symm)
  obtain rfl := (q1.uniq (l000.flip h)).symm
  clear q1
  have es : flip (flip (flip A b0) c0) a0 = flip (flip (flip A a0) c0) b0 := by
    rw [flip_comm _ c0 a0, flip_comm _ b0 a0, flip_comm _ b0 c0]
  rw [es] at T5'
  have e5 : cm' = cm := by
    have h1 := T5.hull
    rw [T5'.hull] at h1
    have : cm' ∈ ({b0, cm, a0} : Finset V) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h2 | h2 | h2
    · exact absurd h2 T5'.yz
    · exact h2
    · exact absurd h2 T5'.xy.symm
  subst e5
  clear T5'
  -- the neighbours are full
  obtain ⟨G1, G2⟩ := F.nb h l000 T0 (by simp) (by simp)
  obtain ⟨-, G3⟩ := F.nb h l000 T1.flp (by simp) (by simp)
  obtain ⟨-, G4⟩ := F.nb h l000 T2.flp (by simp) (by simp)
  obtain ⟨-, G5⟩ := F.nb h l000 T3.flp (by simp) (by simp)
  obtain ⟨-, G6⟩ := F.nb h l000 T4.flp (by simp) (by simp)
  -- G1 : a0 c1, G2 : b0 c1, G3 : c0 bm, G4 : c0 am, G5 : b0 a1, G6 : a0 b1
  obtain ⟨q2, q3, T6, q4, q5⟩ := step h T0.rot.rot (by rw [ln_comm]; exact G1)
  obtain rfl := (q4.uniq l0m.swap).symm
  obtain rfl := (q5.uniq lm0.swap).symm
  clear q4 q5
  obtain ⟨q2, q3, T7, q4, q5⟩ := step h T1.rot (by rw [ln_comm]; exact G3)
  obtain rfl := (q4.uniq l1m.swap).symm
  obtain rfl := (q5.uniq (l0m.flip h).swap).symm
  clear q4 q5
  obtain ⟨q2, q3, T8, q4, q5⟩ := step h T2.rot (by rw [ln_comm]; exact G4)
  obtain rfl := (q4.uniq lm1.swap).symm
  obtain rfl := (q5.uniq (lm0.flip h).swap).symm
  clear q4 q5
  obtain ⟨q2, q3, T9, q4, q5⟩ := step h T3.rot (by rw [ln_comm]; exact G5)
  obtain rfl := (q4.uniq l10.swap).symm
  obtain rfl := (q5.uniq (l1m.flip h).swap).symm
  clear q4 q5
  obtain ⟨q2, q3, T10, q4, q5⟩ := step h T4.rot (by rw [ln_comm]; exact G6)
  obtain rfl := (q4.uniq l01.swap).symm
  obtain rfl := (q5.uniq (lm1.flip h).swap).symm
  clear q4 q5
  obtain ⟨q2, q3, T11, q4, q5⟩ := step h T5.rot (G6.mv h l01 (by simp) (by simp) T5.yz)
  obtain rfl := (q4.uniq (l01.flip h).swap).symm
  obtain rfl := (q5.uniq (l10.flip h).swap).symm
  clear q4 q5
  -- the second ring
  obtain ⟨-, c2, m1⟩ := Full.nb h T6 (G2.mv h lm0 (by simp) (by simp) T6.xy)
  obtain ⟨-, bm2, m2⟩ := Full.nb h T7 (G1.mv h l0m (by simp) (by simp) T7.xy)
  obtain ⟨-, am2, m3⟩ := Full.nb h T8 (G2.mv h lm0 (by simp) (by simp) T8.xy)
  obtain ⟨-, a2, m4⟩ := Full.nb h T9 (G3.mv h l1m (by simp) (by simp) T9.xy)
  obtain ⟨-, b2, m5⟩ := Full.nb h T10 (G4.mv h lm1 (by simp) (by simp) T10.xy)
  obtain ⟨-, cm2, m6⟩ := Full.nb h T11 (G5.mv h l10 (by simp) (by simp) T11.xy)
  obtain ⟨K1, E1, E1'⟩ := corner6 h T9.flp T7.flp (G3.mv h l1m (by simp) (by simp) T7.xz)
    ((l1m.rot h)) m4 (m2.swap)
  obtain ⟨K2, E2, E2'⟩ := corner6 h T10.flp T8.flp (G4.mv h lm1 (by simp) (by simp) T8.xz)
    ((lm1.rot h)) m5 (m3.swap)
  obtain ⟨K3, E3, E3'⟩ := corner6 h T7.flp T6.flp (G1.mv h l0m (by simp) (by simp) T6.xz)
    ((l0m.rot h)) m2 (m1.swap)
  obtain ⟨K4, E4, E4'⟩ := corner6 h T8.flp T6 (G2.mv h lm0 (by simp) (by simp) T6.xy)
    ((lm0.rot h)) m3 m1
  obtain ⟨K5, E5, E5'⟩ := corner6 h T11.flp T9.flp (G5.mv h l10 (by simp) (by simp) T9.xz)
    ((l10.rot h)) m6 (m4.swap)
  obtain ⟨K6, E6, E6'⟩ := corner6 (X := flip (flip A b0) c0) (s := a0) h (by rw [es]; exact T11) T10.flp
    (G6.mv h l01 (by simp) (by simp) T10.xz) ((l01.rot h)) m6.swap (m5.swap)
  -- five lines through b0
  have f1 := five h hP T0.mem.2.1 (E4.rot.rot.flp.edge h) (T0.rot.edge h) (T5.flp.edge h) (E5'.rot.rot.edge h)
    (nsame2 hP4 T0.mem.2.2 T0.yz.symm T6.xy A).symm
    (by
      have := nsame2 (x := b0) hP4 l000.mem.2.2.1 l000.yz.symm l000.xz.symm A
      rwa [flip_comm _ b0 a0, flip_comm _ b0 c0] at this)
    (by
      have := nsame2 (x := b0) hP4 (p := cm') (q := a1) T5.mem.2.1 T5.xy.symm T9.xz.symm
        (flip (flip (flip A a0) c0) b0)
      rwa [flip_flip] at this)
    K4 lm0 l000.swap (l10.flip h) (K5.flip h)
  have f2 := five h hP T0.mem.1 (E3.rot.rot.flp.edge h) (T0.flp.edge h) (T5.rot.rot.edge h) (E6'.rot.rot.edge h)
    (nsame2 hP4 T0.mem.2.2 T0.xz.symm T6.xz A).symm
    (nsame2 hP4 T0.mem.2.1 T0.xy.symm l000.yz A)
    (by
      have := nsame2 (x := a0) hP4 (p := cm') (q := b1) T5.mem.2.1 T5.yz T10.xz.symm
        (flip (flip (flip A a0) c0) b0)
      rwa [← es, flip_flip, es] at this)
    K3 l0m l000 (l01.flip h) (K6.flip h)
  have f3 := five h hP l000.mem.2.2.1 (E1'.rot.rot.flp.edge h) (T3.edge h) (T2.rot.rot.edge h) (E2.rot.rot.edge h)
    (by
      have := nsame2 (x := c0) hP4 (p := a1) (q := bm) T3.mem.2.1 T3.xy.symm T9.xy (flip (flip A a0) c0)
      rw [flip_flip] at this
      exact this.symm)
    (by
      have := nsame2 (x := c0) hP4 (p := b0) (q := a0) T0.mem.2.1 l000.yz T0.xy.symm (flip (flip A a0) c0)
      rwa [flip_flip, flip_flip] at this)
    (nsame2 hP4 T2.mem.2.1 T2.yz T10.xy.symm (flip A b0))
    (K1.flip h) (l1m.flip h) ((l000.rot h).swap) lm1 K2
  rw [lm0.sl_eq h, ← l10.sl_eq h] at f1
  rw [K3.sl_eq h, l000.sl_eq h, ← K6.sl_eq h] at f2
  rw [(l1m.flip h).sl_eq h, lm1.sl_eq h] at f3
  obtain ⟨⟨g1, g2, g3, g4⟩, ⟨g5, g6, g7⟩, ⟨g8, g9⟩, g10⟩ := f2
  refine ⟨v5 am2 am a0 a1 a2, v5 bm2 bm b0 b1 b2, v5 cm2 cm' c0 c1 c2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, T0⟩
  · have r1 := (l0m.flip h)
    have r2 := (lm0.rot h).rot h
    have r3 := (l1m.swap.rot h).rot h
    have r4 := lm1.rot h
    have r5 := l10.swap
    have r6 := m2.rot h
    have r7 := (m3.swap.rot h).rot h
    have r8 := (m4.rot h).rot h
    have r9 := m5.flip h
    have r10 := K1.rot h
    have r11 := (K2.swap.rot h).rot h
    have r12 := K4.swap
    have r13 := (K5.rot h).rot h
    have r14 := K6.flip h
    clear * - l000 r1 r2 r3 r4 r5 l01 m1 r6 r7 r8 r9 m6 r10 r11 K3 r12 r13 r14
    intro i j k hi hj hk e
    unfold R at hi hj hk
    have hi' : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have hk' : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
      first
        | (exfalso; revert e; decide)
        | (simp only [v5]; norm_num; assumption)
  · exact pw5 (f := fun i => sl b0 (v5 am2 am a0 a1 a2 i)) f1
  · exact pw5 (f := fun i => sl c0 (v5 bm2 bm b0 b1 b2 i)) f3
  · exact pw5 (f := fun i => sl a0 (v5 cm2 cm' c0 c1 c2 i))
      ⟨⟨g10.symm, g9.symm, g7.symm, g4.symm⟩, ⟨g8.symm, g6.symm, g3.symm⟩, ⟨g5.symm, g2.symm⟩, g1.symm⟩
  · rintro s (rfl | rfl)
    · exact ⟨_, T0⟩
    · exact ⟨_, T5.rot.rot⟩
  · rintro s (rfl | rfl)
    · exact ⟨_, T3.rot.rot⟩
    · exact ⟨_, T2.flp⟩
  · rintro s (rfl | rfl)
    · exact ⟨_, T4.flp⟩
    · exact ⟨_, T1.rot.rot⟩
  · have t0 : ∃ A, Tri P A a0 b0 c1 := ⟨_, T0⟩
    have t1 : ∃ A, Tri P A a0 bm c0 := ⟨_, T1⟩
    have t2 : ∃ A, Tri P A am b0 c0 := ⟨_, T2.swap⟩
    have t3 : ∃ A, Tri P A a1 b0 c0 := ⟨_, T3.rot⟩
    have t4 : ∃ A, Tri P A a0 b1 c0 := ⟨_, T4.rot.swap⟩
    have t5 : ∃ A, Tri P A a0 b0 cm' := ⟨_, T5.rot.rot⟩
    have t6 : ∃ A, Tri P A am bm c1 := ⟨_, T6.rot⟩
    have t7 : ∃ A, Tri P A a1 bm c1 := ⟨_, T7.rot.rot⟩
    have t8 : ∃ A, Tri P A am b1 c1 := ⟨_, T8.flp⟩
    have t9 : ∃ A, Tri P A a1 bm cm' := ⟨_, T9⟩
    have t10 : ∃ A, Tri P A am b1 cm' := ⟨_, T10.swap⟩
    have t11 : ∃ A, Tri P A a1 b1 cm' := ⟨_, T11.rot⟩
    have s1 : ∃ A, Tri P A a2 bm c0 := ⟨_, E1.swap⟩
    have s2 : ∃ A, Tri P A a1 bm2 c0 := ⟨_, E1'⟩
    have s3 : ∃ A, Tri P A am b2 c0 := ⟨_, E2⟩
    have s4 : ∃ A, Tri P A am2 b1 c0 := ⟨_, E2'.swap⟩
    have s5 : ∃ A, Tri P A a0 bm2 c1 := ⟨_, E3.rot.swap⟩
    have s6 : ∃ A, Tri P A a0 bm c2 := ⟨_, E3'.rot.rot⟩
    have s7 : ∃ A, Tri P A am2 b0 c1 := ⟨_, E4.rot⟩
    have s8 : ∃ A, Tri P A am b0 c2 := ⟨_, E4'.flp⟩
    have s9 : ∃ A, Tri P A a1 b0 cm2 := ⟨_, E5.flp⟩
    have s10 : ∃ A, Tri P A a2 b0 cm' := ⟨_, E5'.rot⟩
    have s11 : ∃ A, Tri P A a0 b1 cm2 := ⟨_, E6.rot.rot⟩
    have s12 : ∃ A, Tri P A a0 b2 cm' := ⟨_, E6'.rot.swap⟩
    clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
    intro i j k hi hj hk e
    unfold R at hi hj hk
    have hi' : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have hk' : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
      first
        | (exfalso; revert e; decide)
        | (simp only [v5]; norm_num; assumption)

end DME
