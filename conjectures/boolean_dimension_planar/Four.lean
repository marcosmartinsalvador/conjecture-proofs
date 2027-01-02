import conjectures.boolean_dimension_planar.Cover
import conjectures.boolean_dimension_planar.Contour
import conjectures.boolean_dimension_planar.Map

/-!
PROOF.md, C6: a few extreme contacts decide what the trees do not see.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P P' : PMap V} {E : V → V → Prop} {root : V} {T T' : SData V}
  {ent ent' : V → ℕ} {K : V → V → Prop} {B : V → Prop}

/-- the first curve -/
theorem TE.curve1 (D : Dig P E root) (S : TE P E root T ent) (hB : ∀ u v, E u v → B v → B u)
    {s o b a' a u a2 : V} (so : E s o) (ob : Reach E o b) (hb : B b) (nsb : ¬ AE T s b)
    (ca1 : E s a') (na' : ¬ B a') (ha : Reach E a' a) (cu : E u a2) (na2 : ¬ B a2) (hu : Reach E a2 a)
    (us : ¬ Reach E u s) (su : ¬ Reach E s u) (ub : ¬ AE T u b) (l : T.pre s < T.pre u) :
    rkk P ent s o < rkk P ent s a' := by
  have sb : Reach E s b := Relation.ReflTransGen.head so ob
  have hs : B s := closed_up hB sb hb
  obtain ⟨Q, q1, q2⟩ := D.pth ob
  have hP := (((Pc.way D S.s s).add (Pc.edge (D.adj _ _ so))).add q1).add (Pc.way D S.s b).rev
  obtain ⟨fs, hf⟩ := hP.col D S
  set F : V → V → ZMod 2 := fun v d => Wf T root s v d + Ed s o v d + Q v d + Wf T root b v d with hF
  replace hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v := hf
  replace hP : Pc P F root root := hP
  have hno := D.noback so
  have sne : s ≠ o := by rintro rfl; exact D.irr _ so
  have eoff : ∀ v, v ≠ s → v ≠ o → ∀ c, Ed s o v c = 0 := by
    intro v h1 h2 c
    unfold Ed; rw [ind0 (fun q => h1 q.1), ind0 (fun q => h2 q.1), add_zero]
  have qoff : ∀ v, ¬ Reach E o v → ∀ c, Q v c = 0 := by
    intro v h c; by_contra q; exact h (q2 v c q).1
  -- off the curve
  have off : ∀ v, ¬ AE T v s → ¬ AE T v b → ¬ Reach E s v → ∀ c, F v c = 0 := by
    intro v h1 h2 h3 c
    have h4 : ¬ Reach E o v := fun q => h3 (Relation.ReflTransGen.head so q)
    rw [hF]; beta_reduce
    rw [Wf_off S.s h1, Wf_off S.s h2, qoff v h4, eoff v (fun e => h3 (by rw [e])) (fun e => h4 (by rw [e]))]
    simp
  have outB : ∀ v, ¬ B v → ∀ c, F v c = 0 := by
    intro v hv c
    have nb : ¬ Reach E v b := fun q => hv (closed_up hB q hb)
    by_contra q
    refine q ?_
    rw [hF]; beta_reduce
    have h4 : Q v c = 0 := by by_contra q; exact nb (q2 v c q).2
    rw [Wf_off S.s (fun q => hv (closed_up hB (S.s.reach _ _ q.1 q.2) hs)),
      Wf_off S.s (fun q => nb (S.s.reach _ _ q.1 q.2)), h4,
      eoff v (fun e => hv (by rw [e]; exact hs)) (fun e => nb (by rw [e]; exact ob))]
    simp
  have col : ∀ x, ¬ B x → Reach E x a → fs x = fs a := fun x hx r =>
    col_path D hf r fun v h _ => outB v fun q => hx (closed_up hB h q)
  -- walks in the tree
  have walk : ∀ z, (∀ v, v ≠ root → AE T v z → ¬ Reach E s (T.par v)) →
      fs z = fs root + (ind (T.lst b < T.pre z) + ind (T.lst s < T.pre z)) := by
    intro z hz
    have := S.col_walk D hP.supp hf (fun v => ind (T.lst b < T.pre v) + ind (T.lst s < T.pre v)) z ?_
    · rw [this]; beta_reduce
      have t1 := S.s.top b
      have t2 := S.s.top s
      have t3 := S.s.le b
      have t4 := S.s.le s
      rw [ind0 (p := T.lst b < T.pre root) (by omega), ind0 (p := T.lst s < T.pre root) (by omega)]
      simp
    · intro v hv h1 h2
      have h3 := hz v hv ⟨h1, h2⟩
      have h4 : ¬ Reach E o (T.par v) := fun q => h3 (Relation.ReflTransGen.head so q)
      have hh : ∀ c, F (T.par v) c = Wf T root b (T.par v) c + Wf T root s (T.par v) c := by
        intro c; rw [hF]; beta_reduce
        rw [qoff _ h4, eoff _ (fun e => h3 (by rw [e])) (fun e => h4 (by rw [e]))]
        ring
      beta_reduce
      rw [la_step S D hv b, la_step S D hv s]
      simp only [hh]
      rw [sum_if_add (fun d => 0 < rkk P ent (T.par v) d ∧ rkk P ent (T.par v) d < rkk P ent (T.par v) v)]
      ring
  have d1 := S.s.dfs _ _ sb
  have ls := S.s.le s
  have lu := S.s.le u
  have bs : T.lst b < T.pre s := by
    by_contra q
    have h1 : T.pre b < T.pre s := by by_contra h; exact nsb ⟨by omega, d1⟩
    exact hno (ob.trans (S.s.reach _ _ h1.le (by omega)))
  have su' : T.lst s < T.pre u := by
    by_contra q; exact su (S.s.reach _ _ l.le (by omega))
  have es : fs s = fs root + 1 := by
    rw [walk s, ind1 bs, ind0 (by omega), add_zero]
    intro v hv h1 h2
    have p := (S.s.par v hv).1
    exact D.noback p ((S.s.reach _ _ h1.1 h1.2).trans h2)
  have eu : fs u = fs root := by
    rw [walk u, ind1 (by omega), ind1 su', two0, add_zero]
    intro v hv h1 h2
    exact su ((h2.tail (S.s.par v hv).1).trans (S.s.reach _ _ h1.1 h1.2))
  have fu := off u (fun q => us (S.s.reach _ _ q.1 q.2)) ub su
  have e1 : fs u = fs a := by
    have := hf u a2 (D.adj _ _ cu)
    rw [ca_free fu, ca_free (outB a2 na2), fu, add_zero] at this
    rw [this, col a2 na2 hu]
  have e2 : ca P ent F fs s a' = fs a := by
    have := hf s a' (D.adj _ _ ca1)
    rw [hP.symm s a', outB a' na', ca_free (outB a' na'), add_zero] at this
    rw [this, col a' na' ha]
  by_contra hcon
  have hoa : o ≠ a' := by rintro rfl; exact na' (closed_up hB ob hb)
  have hlt : rkk P ent s a' < rkk P ent s o :=
    lt_of_le_of_ne (by omega) fun e => hoa (S.s.rkinj _ _ _ so ca1 e.symm)
  have : ca P ent F fs s a' = fs s := by
    unfold ca
    rw [Finset.sum_eq_zero, add_zero]
    intro d _
    split_ifs with h
    swap
    · rfl
    rw [hF]; beta_reduce
    have h1 : Wf T root s s d = 0 := by
      unfold Wf
      rw [ind0, ind0, add_zero]
      · rintro ⟨k1, k2, -, -⟩
        rw [← k2, S.rk_par k1] at h; omega
      · intro k
        have := (onw_mem S.s k)
        exact D.noback this.1 (S.s.reach _ _ this.2.2.1 this.2.2.2)
    have h2 : Ed s o s d = 0 := by
      unfold Ed
      rw [ind0, ind0, add_zero]
      · rintro ⟨k1, -⟩; exact sne k1
      · rintro ⟨-, k2⟩; rw [k2] at h; omega
    rw [h1, h2, qoff s hno, Wf_off S.s nsb]; simp
  rw [this, es, ← e1, eu] at e2
  have e3 : fs root + 1 = fs root + 0 := by rw [e2, add_zero]
  exact absurd (add_left_cancel e3) (by decide)

/-- the second curve: all other contacts lie under the edge by which the other tree enters `s` -/
theorem TE.curve2 (D : Dig P E root) (S : TE P E root T ent) (hB : ∀ u v, E u v → B v → B u)
    {s a' a u a2 x : V} (hs : B s) (xs : E x s) (hp : T.par s ≠ x)
    (ca1 : E s a') (na' : ¬ B a') (ha : Reach E a' a) (cu : E u a2) (na2 : ¬ B a2) (hu : Reach E a2 a)
    (us : ¬ Reach E u s) (h : rkk P ent s x < rkk P ent s a') : Under T (rkk P ent) x s u := by
  obtain ⟨fs, g1, g2, g3⟩ := S.loop D xs
  have o : ∀ v, ¬ Reach E v s → ∀ c, clw T root x s v c = 0 := by
    intro v hv c; by_contra q; exact hv (clw_edge S.s xs q).2
  have outB : ∀ v, ¬ B v → ∀ c, clw T root x s v c = 0 := fun v hv =>
    o v fun q => hv (closed_up hB q hs)
  have col : ∀ y, ¬ B y → Reach E y a → fs y = fs a := fun y hy r =>
    col_path D g2 r fun v h _ => outB v fun q => hy (closed_up hB h q)
  have e1 : fs u = fs a := by
    have := g2 u a2 (D.adj _ _ cu)
    rw [ca_free (o u us), ca_free (outB a2 na2), o u us, add_zero] at this
    rw [this, col a2 na2 hu]
  have e2 := g2 s a' (D.adj _ _ ca1)
  rw [g1 s a', outB a' na', ca_free (outB a' na'), add_zero, S.loop_at D xs hp h g3, col a' na' ha, ← e1,
    g3 u, S.gg_under D xs hp us] at e2
  have e3 := add_left_cancel e2
  by_contra q
  rw [ind0 q] at e3; exact absurd e3 (by decide)

/-- `s` is a contact vertex of `a` -/
def Cn (E : V → V → Prop) (B : V → Prop) (a s : V) : Prop := ∃ a', Con E B s a' ∧ Reach E a' a

/-- a lowest contact vertex -/
def Lw (E : V → V → Prop) (B : V → Prop) (a s : V) : Prop :=
  Cn E B a s ∧ ∀ s', Cn E B a s' → Reach E s' s → s' = s

theorem lowest (D : Dig P E root) {a t : V} (h : Cn E B a t) :
    ∃ s, Lw E B a s ∧ Reach E s t := by
  obtain ⟨s, h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun s => Cn E B a s ∧ Reach E s t)
    (hgt E) ⟨t, by simp [h]; exact Relation.ReflTransGen.refl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  refine ⟨s, ⟨h1.1, fun s' h3 h4 => ?_⟩, h1.2⟩
  have h5 := h2 s' ⟨h3, h4.trans h1.2⟩
  rcases Relation.ReflTransGen.cases_tail h4 with e | ⟨c, h6, h7⟩
  · exact e.symm
  · have h8 := D.hgt_lt h7
    have h9 : hgt E s' ≤ hgt E c := Finset.card_le_card fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.trans h6
    omega

/-- **Lemma 2** -/
theorem extreme (D : Dig P E root) (S : TE P E root T ent) (D' : Dig P' E root)
    (S' : TE P' E root T' ent') (H : Two E (rkk P ent) (rkk P' ent') root T T' K) (hB : ∀ u v, E u v → B v → B u) {a b s1 s2 s3 : V}
    (hb : B b) (h1 : Lw E B a s1) (h1' : ∀ s, Lw E B a s → T.pre s1 ≤ T.pre s)
    (h2 : Lw E B a s2) (h2' : ∀ s, Lw E B a s → T.pre s ≤ T.pre s2)
    (h3 : Lw E B a s3) (h3' : ∀ s, Lw E B a s → T'.pre s ≤ T'.pre s3) :
    (∃ t, Cn E B a t ∧ Reach E t b) ↔ (∃ t, Cn E B a t ∧ AE T t b) ∨ (∃ t, Cn E B a t ∧ AE T' t b) ∨
      Reach E s1 b ∨ Reach E s2 b ∨ Reach E s3 b := by
  constructor
  swap
  · rintro (⟨t, h, k⟩ | ⟨t, h, k⟩ | h | h | h)
    · exact ⟨t, h, S.s.reach _ _ k.1 k.2⟩
    · exact ⟨t, h, S'.s.reach _ _ k.1 k.2⟩
    · exact ⟨_, h1.1, h⟩
    · exact ⟨_, h2.1, h⟩
    · exact ⟨_, h3.1, h⟩
  rintro ⟨t, t1, t2⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4, n5⟩ := hcon
  obtain ⟨s, hs, hst⟩ := lowest D t1
  have sb : Reach E s b := hst.trans t2
  have e1 : s1 ≠ s := by rintro rfl; exact n3 sb
  have e2 : s2 ≠ s := by rintro rfl; exact n4 sb
  have e3 : s3 ≠ s := by rintro rfl; exact n5 sb
  obtain ⟨o, so, ob⟩ : ∃ o, E s o ∧ Reach E o b := by
    rcases Relation.ReflTransGen.cases_head sb with e | h
    · exfalso; subst e; exact n1 _ hs.1 ⟨le_rfl, S.s.le _⟩
    · exact h
  have ap : ∀ {u}, Lw E B a u → u ≠ s → ¬ Reach E u s ∧ ¬ Reach E s u := fun {u} hu hne =>
    ⟨fun q => hne (hs.2 u hu.1 q), fun q => hne (hu.2 s hs.1 q).symm⟩
  obtain ⟨a', a1, a2⟩ := hs.1
  obtain ⟨b1, c1, c2⟩ := h1.1
  obtain ⟨b2, d1, d2⟩ := h2.1
  obtain ⟨b3, f1, f2⟩ := h3.1
  have l2 : T.pre s < T.pre s2 := lt_of_le_of_ne (h2' s hs) fun e => e2 (S.s.inj _ _ e).symm
  have l3 : T'.pre s < T'.pre s3 := lt_of_le_of_ne (h3' s hs) fun e => e3 (S'.s.inj _ _ e).symm
  have l1 : T.pre s1 < T.pre s := lt_of_le_of_ne (h1' s hs) fun e => e1 (S.s.inj _ _ e)
  have r1 := S.curve1 D hB so ob hb (n1 s hs.1) a1.1 a1.2.2 a2 d1.1 d1.2.2 d2 (ap h2 e2).1 (ap h2 e2).2
    (n1 _ h2.1) l2
  have r2 := S'.curve1 D' hB so ob hb (n2 s hs.1) a1.1 a1.2.2 a2 f1.1 f1.2.2 f2 (ap h3 e3).1 (ap h3 e3).2
    (n2 _ h3.1) l3
  have hK : K s a' := by
    by_contra nK
    by_cases k : K s o
    · have := (H.r.r2 _ _ _ a1.1 so nK k).1; omega
    · have := (H.r.r3 _ _ _ so a1.1 (by tauto)).1 r1; omega
  obtain ⟨k1, k2, k3⟩ := (H.r.kT _ _ a1.1).1 hK
  have := S.curve2 D hB a1.2.1 (S'.s.par s k1).1 k2 a1.1 a1.2.2 a2 c1.1 c1.2.2 c2 (ap h1 e1).1 k3
  have ls := S.s.le s
  rcases this.1 with q | q <;> omega

end BDP
