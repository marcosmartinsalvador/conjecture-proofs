import conjectures.boolean_dimension_planar.Contour

/-!
PROOF.md, C7: the star map. The set `B` shrinks to one point; the contacts become its
edges, in the order of the walk round the tree.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {T : SData V}
  {ent : V → ℕ} {B : V → Prop}

/-- the contacts -/
abbrev Ct (E : V → V → Prop) (B : V → Prop) := {c : V × V // Con E B c.1 c.2}

/-- the point, the contacts, and the vertices outside -/
abbrev St (E : V → V → Prop) (B : V → Prop) := Option (Ct E B ⊕ {v : V // ¬ B v})

abbrev sc (c : Ct E B) : St E B := some (Sum.inl c)
abbrev so (a : {v : V // ¬ B v}) : St E B := some (Sum.inr a)

def sadj (P : PMap V) : St E B → St E B → Prop
  | none, some (Sum.inl _) => True
  | some (Sum.inl _), none => True
  | some (Sum.inl c), some (Sum.inr a) => c.1.2 = a.1
  | some (Sum.inr a), some (Sum.inl c) => c.1.2 = a.1
  | some (Sum.inr a), some (Sum.inr b) => P.adj a.1 b.1
  | _, _ => False

def spos (P : PMap V) (rnk : Ct E B → ℕ) : St E B → St E B → ℕ
  | none, some (Sum.inl c) => rnk c
  | some (Sum.inl _), none => 1
  | some (Sum.inl _), some (Sum.inr _) => 2
  | some (Sum.inr a), some (Sum.inl c) => P.pos a.1 c.1.1
  | some (Sum.inr a), some (Sum.inr b) => P.pos a.1 b.1
  | _, _ => 0

theorem sum_St (f : St E B → ZMod 2) : ∑ w, f w = f none + (∑ c, f (sc c) + ∑ a, f (so a)) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]

/-- sums over the vertices outside -/
theorem sum_out (g : {v : V // ¬ B v} → ZMod 2) :
    ∑ v, (if h : ¬ B v then g ⟨v, h⟩ else 0) = ∑ a, g a := by
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij' (fun x _ => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩)
    (fun a _ => ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- the order of the corners as a sum of crossings -/
theorem cle_ind {rk : V → V → ℕ} (S : STree0 E rk root T) {y1 p1 y p : V} (rp1 : 0 < rk y1 p1)
    (h1 : An T y y1 → 0 < rk y (T.ch y y1) ∧ rk y (T.ch y y1) ≠ rk y p) :
    (ind (T.lst y1 < T.pre y) + ind (An T y1 y ∧ 0 < rk y1 p1 ∧ rk y1 p1 < rk y1 (T.ch y1 y))) +
      (ind (An T y y1 ∧ 0 < rk y (T.ch y y1) ∧ rk y (T.ch y y1) ≤ rk y p) +
      ind (y = y1 ∧ 0 < rk y p1 ∧ rk y p1 ≤ rk y p)) = ind (Cle T rk y1 p1 y p) := by
  have l1 := S.le y
  have l2 := S.le y1
  unfold Cle
  by_cases c1' : T.lst y1 < T.pre y
  · rw [ind1 c1', ind0 (by rintro ⟨⟨-, q⟩, -⟩; omega), ind0 (p := y = y1 ∧ _) (by rintro ⟨rfl, -⟩; omega),
      ind0 (by rintro ⟨⟨q, -⟩, -⟩; omega), ind1 (Or.inl c1')]
    decide
  rw [ind0 c1']
  by_cases c2' : An T y1 y
  · obtain ⟨q1, q2⟩ := c2'
    rw [ind0 (p := y = y1 ∧ _) (by rintro ⟨rfl, -⟩; omega), ind0 (p := An T y y1 ∧ _) (by rintro ⟨⟨q, -⟩, -⟩; omega),
      zero_add, add_zero, add_zero]
    refine ind_congr ⟨fun q => Or.inr (Or.inl ⟨q.1, q.2.2⟩), ?_⟩
    rintro (q | q | ⟨⟨q, -⟩, -⟩ | ⟨rfl, -⟩)
    · omega
    · exact ⟨q.1, rp1, q.2⟩
    · omega
    · omega
  rw [ind0 (p := An T y1 y ∧ _) (fun q => c2' q.1)]
  by_cases c3 : y = y1
  · subst c3
    rw [ind0 (p := An T y y ∧ _) (by rintro ⟨⟨q, -⟩, -⟩; omega), zero_add, zero_add, zero_add]
    refine ind_congr ⟨fun q => Or.inr (Or.inr (Or.inr ⟨rfl, q.2.2⟩)), ?_⟩
    rintro (q | q | ⟨⟨q, -⟩, -⟩ | ⟨-, q⟩)
    · omega
    · exact absurd q.1 c2'
    · omega
    · exact ⟨rfl, rp1, q⟩
  rw [ind0 (p := y = y1 ∧ _) (fun q => c3 q.1), zero_add, zero_add, add_zero]
  refine ind_congr ⟨fun q => Or.inr (Or.inr (Or.inl ⟨q.1, lt_of_le_of_ne q.2.2 (h1 q.1).2⟩)), ?_⟩
  rintro (q | q | q | q)
  · exact absurd q c1'
  · exact absurd q.1 c2'
  · exact ⟨q.1, (h1 q.1).1, q.2.le⟩
  · exact absurd q.1 c3

/-- the rank of a contact -/
noncomputable def rnk (kk : Ct E B → ℤ) (c : Ct E B) : ℕ := (Finset.univ.filter fun d => kk d ≤ kk c).card

theorem rnk_le (kk : Ct E B → ℤ) (c d : Ct E B) : rnk kk c ≤ rnk kk d ↔ kk c ≤ kk d := by
  constructor
  · intro h
    by_contra q
    push Not at q
    have : rnk kk d < rnk kk c := by
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
      · have := hs (show c ∈ _ by simp)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
    omega
  · intro h
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega

/-- the curve on the whole map: from every contact down the tree to the root -/
noncomputable def FF (T : SData V) (root : V) (f : Ct E B → ZMod 2) (G0 : V → V → ZMod 2) (u v : V) : ZMod 2 :=
  ∑ c : Ct E B, f c * (Wf T root c.1.1 u v + Ed c.1.1 c.1.2 u v) + G0 u v

section
variable {f : Ct E B → ZMod 2} {G0 : V → V → ZMod 2}

theorem acl {rk : V → V → ℕ} (S : STree0 E rk root T) (hB : ∀ u v, E u v → B v → B u) {u b : V}
    (hb : B b) (h : AE T u b) : B u := closed_up hB (S.reach _ _ h.1 h.2) hb

theorem FF_out {rk : V → V → ℕ} (S : STree0 E rk root T) (hB : ∀ u v, E u v → B v → B u) {u : V}
    (hu : ¬ B u) (v : V) :
    FF T root f G0 u v = ∑ c : Ct E B, f c * ind (u = c.1.2 ∧ v = c.1.1) + G0 u v := by
  unfold FF
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [Wf_off S (fun q => hu (acl S hB c.2.2.1 q)), zero_add]
  unfold Ed
  rw [ind0 (p := u = c.1.1 ∧ _) (fun q => hu (by rw [q.1]; exact c.2.2.1)), zero_add]

theorem FF_in (hg : ∀ u v, B u → G0 u v = 0) {u : V} (hu : B u) (v : V) :
    FF T root f G0 u v = ∑ c : Ct E B, f c * (Wf T root c.1.1 u v + ind (u = c.1.1 ∧ v = c.1.2)) := by
  unfold FF
  rw [hg u v hu, add_zero]
  apply Finset.sum_congr rfl
  intro c _
  unfold Ed
  rw [ind0 (p := u = c.1.2 ∧ _) (fun q => c.2.2.2 (by rw [← q.1]; exact hu)), add_zero]

theorem sum_if_mul {ι : Type*} [Fintype ι] (C : V → Prop) [DecidablePred C] (f : ι → ZMod 2)
    (g : ι → V → ZMod 2) : ∑ d, (if C d then ∑ c, f c * g c d else 0) =
      ∑ c, f c * ∑ d, (if C d then g c d else 0) := by
  have : ∀ d, (if C d then ∑ c, f c * g c d else 0) = ∑ c, f c * (if C d then g c d else 0) := by
    intro d
    by_cases hd : C d
    · simp only [ite_eq_left hd]
    · simp only [ite_eq_right hd, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun d _ => this d), Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm

theorem FF_sum_out {rk : V → V → ℕ} (S : STree0 E rk root T) (hB : ∀ u v, E u v → B v → B u) {u : V}
    (hu : ¬ B u) (C : V → Prop) [DecidablePred C] :
    ∑ v, (if C v then FF T root f G0 u v else 0) =
      ∑ c : Ct E B, f c * ind (u = c.1.2 ∧ C c.1.1) + ∑ v, (if C v then G0 u v else 0) := by
  simp only [FF_out S hB hu]
  rw [sum_if_add, sum_if_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [sum_if_one C]

theorem FF_sum_in (hg : ∀ u v, B u → G0 u v = 0) {u : V} (hu : B u) (C : V → Prop) [DecidablePred C] :
    ∑ v, (if C v then FF T root f G0 u v else 0) =
      ∑ c : Ct E B, f c * (∑ v, (if C v then Wf T root c.1.1 u v else 0) + ind (u = c.1.1 ∧ C c.1.2)) := by
  simp only [FF_in hg hu]
  rw [sum_if_mul]
  exact Finset.sum_congr rfl fun c _ => by rw [sum_if_add, sum_if_one C]

theorem FF_even_in {rk : V → V → ℕ} (S : STree0 E rk root T) (hg : ∀ u v, B u → G0 u v = 0) {u : V}
    (hu : B u) (e0 : ∑ c, f c = 0) : ∑ v, FF T root f G0 u v = 0 := by
  have := FF_sum_in (T := T) (root := root) (f := f) hg hu (fun _ => True)
  simp only [ite_true, and_true] at this
  rw [this]
  have : ∀ c : Ct E B, f c * (∑ d, Wf T root c.1.1 u d + ind (u = c.1.1)) = f c * ind (u = root) := by
    intro c
    rw [Wf_sum S, add_assoc, two0, add_zero]
  rw [Finset.sum_congr rfl (fun c _ => this c), ← Finset.sum_mul, e0, zero_mul]

theorem FF_symm (D : Dig P E root) (hg : ∀ u v, G0 u v = G0 v u) (u v : V) :
    FF T root f G0 u v = FF T root f G0 v u := by
  unfold FF
  rw [hg u v]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [(Pc.edge (D.adj _ _ c.2.1)).symm u v]
  unfold Wf; rw [add_comm (ind (onw T root c.1.1 u v))]

theorem FF_supp (D : Dig P E root) {rk : V → V → ℕ} (S : STree0 E rk root T)
    (hg : ∀ u v, ¬ P.adj u v → G0 u v = 0) (u v : V) (h : ¬ P.adj u v) : FF T root f G0 u v = 0 := by
  unfold FF
  rw [hg u v h, add_zero]
  apply Finset.sum_eq_zero
  intro c _
  rw [(Pc.way D S c.1.1).supp _ _ h, (Pc.edge (D.adj _ _ c.2.1)).supp _ _ h, add_zero, mul_zero]

/-- the colours of the corners at the contacts -/
theorem FF_corner (D : Dig P E root) (S : TE P E root T ent) (hB : ∀ u v, E u v → B v → B u)
    (hg : ∀ u v, B u → G0 u v = 0) (hs : ∀ u v, ¬ P.adj u v → FF T root f G0 u v = 0)
    {fs : V → ZMod 2} (hf : ∀ v c, P.adj v c → ca P ent (FF T root f G0) fs v c + FF T root f G0 v c =
      ca P ent (FF T root f G0) fs c v) (c0 : Ct E B) :
    ca P ent (FF T root f G0) fs c0.1.1 c0.1.2 = fs root +
      ∑ c : Ct E B, f c * ind (Cle T (rkk P ent) c.1.1 c.1.2 c0.1.1 c0.1.2) := by
  have hz := c0.2.2.1
  have w := S.col_walk D hs hf (fun z => ∑ c : Ct E B, f c * (ind (T.lst c.1.1 < T.pre z) +
    ind (An T c.1.1 z ∧ 0 < rkk P ent c.1.1 c.1.2 ∧
      rkk P ent c.1.1 c.1.2 < rkk P ent c.1.1 (T.ch c.1.1 z)))) c0.1.1 (by
    intro v hv b1 b2
    obtain ⟨b0, b3, b4⟩ := S.s.par v hv
    have hp : B (T.par v) := hB _ _ b0 (acl S.s hB hz ⟨b1, b2⟩)
    beta_reduce
    rw [FF_sum_in hg hp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [la_step S D hv c.1.1, hb_step S hv c.1.1 c.1.2, sum_if_one]
    ring)
  have z0 : ∑ c : Ct E B, f c * (ind (T.lst c.1.1 < T.pre root) +
    ind (An T c.1.1 root ∧ 0 < rkk P ent c.1.1 c.1.2 ∧
      rkk P ent c.1.1 c.1.2 < rkk P ent c.1.1 (T.ch c.1.1 root))) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have := (S.s.top c.1.1).1
    have := S.s.le c.1.1
    rw [ind0 (by omega), ind0 (by rintro ⟨⟨q, -⟩, -⟩; omega), add_zero, mul_zero]
  unfold ca
  rw [w]
  beta_reduce
  rw [z0, add_zero, FF_sum_in hg hz (fun d => 0 < rkk P ent c0.1.1 d ∧ rkk P ent c0.1.1 d ≤ rkk P ent c0.1.1 c0.1.2),
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [← mul_add, ← cle_ind S.s (S.rk_pos D c.2.1) (fun a => ⟨S.rk_pos D (S.s.child _ _ a.1 a.2).1,
    (rk_con S.s hB c0.2 c.2.2.1 a).symm⟩), sum_Wf S.s]
  rw [ind0 (p := c0.1.1 ≠ root ∧ _) (by rintro ⟨g1, ⟨g2, -⟩, -⟩; rw [S.rk_par g1] at g2; omega), add_zero]

theorem FF_at {rk : V → V → ℕ} (S : STree0 E rk root T) (hB : ∀ u v, E u v → B v → B u)
    (hg : ∀ u v, B u → G0 u v = 0) (c0 : Ct E B) : FF T root f G0 c0.1.1 c0.1.2 = f c0 := by
  have w : ∀ c : Ct E B, Wf T root c.1.1 c0.1.1 c0.1.2 = 0 := by
    intro c
    unfold Wf
    rw [ind0 (fun q => c0.2.2.2 (acl S hB c.2.2.1 (onw_mem S q).2.2)),
      ind0 (fun q => c0.2.2.2 (acl S hB c.2.2.1 (onw_mem S q).2.1)), add_zero]
  rw [FF_in hg c0.2.2.1, Finset.sum_eq_single c0]
  · rw [ind1 ⟨rfl, rfl⟩, w, zero_add, mul_one]
  · intro c _ hne
    rw [w, ind0 (fun q => hne (Subtype.ext (Prod.ext q.1.symm q.2.symm))), add_zero, mul_zero]
  · intro q; exact absurd (Finset.mem_univ _) q

end

theorem star_planar (D : Dig P E root) (S : TE P E root T ent) (hB : ∀ u v, E u v → B v → B u)
    {kk : Ct E B → ℤ} (hk : ∀ c d : Ct E B, Cle T (rkk P ent) c.1.1 c.1.2 d.1.1 d.1.2 ↔ kk c ≤ kk d)
    (ki : ∀ c d, kk c = kk d → c = d)
    (F : St E B → St E B → ZMod 2) (h1 : ∀ v c, F v c = F c v) (h2 : ∀ v c, ¬ sadj P v c → F v c = 0)
    (h3 : ∀ v, ∑ c, F v c = 0) : ∃ base : St E B → ZMod 2, ∀ v c, sadj P v c →
      base v + ∑ d, (if spos P (rnk kk) v d < spos P (rnk kk) v c then F v d else 0) =
        base c + ∑ d, (if spos P (rnk kk) c d ≤ spos P (rnk kk) c v then F c d else 0) := by
  obtain ⟨f, hf0⟩ : ∃ f : Ct E B → ZMod 2, ∀ c, f c = F none (sc c) := ⟨_, fun _ => rfl⟩
  obtain ⟨G0, hG0⟩ : ∃ G0 : V → V → ZMod 2, ∀ u v, G0 u v = if h : ¬ B v then
      (if h' : ¬ B u then F (so ⟨u, h'⟩) (so ⟨v, h⟩) else 0) else 0 := ⟨_, fun _ _ => rfl⟩
  -- values of F
  have v1 : F none none = 0 := h2 _ _ (by simp [sadj])
  have v2 : ∀ a, F none (so a) = 0 := fun a => h2 _ _ (by simp [sadj])
  have v2' : ∀ a, F (so a) none = 0 := fun a => h2 _ _ (by simp [sadj])
  have v3 : ∀ c d, F (sc c) (sc d) = 0 := fun c d => h2 _ _ (by simp [sadj])
  have v4 : ∀ c (a : {v : V // ¬ B v}), c.1.2 ≠ a.1 → F (sc c) (so a) = 0 := fun c a h =>
    h2 _ _ (by simpa [sadj] using h)
  have e0 : ∑ c, f c = 0 := by
    have := h3 none
    rw [sum_St, v1, zero_add, Finset.sum_eq_zero (fun a _ => v2 a), add_zero] at this
    rw [← this]; exact Finset.sum_congr rfl fun c _ => hf0 c
  have v5' : ∀ c, F (sc c) none = f c := fun c => by rw [h1, hf0]
  have v5 : ∀ c (a : {v : V // ¬ B v}), c.1.2 = a.1 → F (sc c) (so a) = f c := by
    intro c a h
    have := h3 (sc c)
    rw [sum_St, Finset.sum_eq_zero (fun d _ => v3 c d), zero_add, Finset.sum_eq_single a] at this
    · rw [v5'] at this; exact ((CharTwo.add_eq_zero).1 this).symm
    · intro b _ hb
      exact v4 c b (fun q => hb (Subtype.ext (by rw [← q, h])))
    · intro q; exact absurd (Finset.mem_univ _) q
  have g1 : ∀ u v, B u → G0 u v = 0 := by
    intro u v hu; rw [hG0]; by_cases hv : B v <;> simp [hu, hv]
  have g2 : ∀ u v, G0 u v = G0 v u := by
    intro u v; rw [hG0, hG0]
    by_cases hu : B u <;> by_cases hv : B v <;> simp [hu, hv]
    exact h1 _ _
  have g3 : ∀ u v, ¬ P.adj u v → G0 u v = 0 := by
    intro u v h; rw [hG0]
    by_cases hu : B u <;> by_cases hv : B v <;> simp [hu, hv]
    exact h2 _ _ (by simpa [sadj] using h)
  -- at a vertex outside
  have nbW : ∀ (u : {v : V // ¬ B v}) (Q : ℕ → Prop) [DecidablePred Q],
      ∑ w, (if Q (spos P (rnk kk) (so u) w) then F (so u) w else 0) =
        ∑ v, (if Q (P.pos u.1 v) then FF T root f G0 u.1 v else 0) := by
    intro u Q _
    rw [sum_St, v2', ite_self, zero_add, FF_sum_out S.s hB u.2 (fun v => Q (P.pos u.1 v))]
    congr 1
    · apply Finset.sum_congr rfl
      intro c _
      have hs : spos P (rnk kk) (so u) (sc c) = P.pos u.1 c.1.1 := rfl
      rw [hs, h1 (so u) (sc c)]
      by_cases h4 : c.1.2 = u.1
      · rw [v5 c u h4]
        by_cases h5 : Q (P.pos u.1 c.1.1)
        · rw [ind1 ⟨h4.symm, h5⟩, ite_eq_left h5, mul_one]
        · rw [ind0 (fun q => h5 q.2), ite_eq_right h5, mul_zero]
      · rw [v4 c u h4, ind0 (fun q => h4 q.1.symm), mul_zero, ite_self]
    · rw [← sum_out (B := B)]
      apply Finset.sum_congr rfl
      intro v _
      rw [hG0]
      by_cases hv : B v
      · simp [hv]
      · have hs : spos P (rnk kk) (so u) (so ⟨v, hv⟩) = P.pos u.1 v := rfl
        simp only [hv, not_false_eq_true, dite_true, hs, u.2]
  have even' : ∀ u, ∑ v, FF T root f G0 u v = 0 := by
    intro u
    by_cases hu : B u
    · exact FF_even_in S.s g1 hu e0
    · have := nbW ⟨u, hu⟩ (fun _ => True)
      simp only [ite_true] at this
      rw [← this]; exact h3 _
  have hP : Pc P (FF T root f G0) root root :=
    ⟨FF_symm D g2, FF_supp D S.s g3, fun v => by rw [even', two0]⟩
  obtain ⟨fs, base, hb, hc, hf⟩ := hP.colb D S
  have crnk : ∀ c0 : Ct E B, ca P ent (FF T root f G0) fs c0.1.1 c0.1.2 = fs root +
      ∑ c : Ct E B, (if rnk kk c ≤ rnk kk c0 then f c else 0) := by
    intro c0
    rw [FF_corner D S hB g1 hP.supp hf]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [ind_congr (hk c c0), ← rnk_le kk]
    unfold ind; split_ifs <;> simp
  have hat : ∀ c0 : Ct E B, FF T root f G0 c0.1.1 c0.1.2 = f c0 := FF_at S.s hB g1
  refine ⟨fun w => match w with
    | none => fs root
    | some (Sum.inl c) => ca P ent (FF T root f G0) fs c.1.1 c.1.2
    | some (Sum.inr a) => base a.1, ?_⟩
  -- the sums at the point and at a contact
  have s0 : ∀ (Q : ℕ → Prop) [DecidablePred Q], ∑ d, (if Q (spos P (rnk kk) none d) then F none d else 0) =
      ∑ c, (if Q (rnk kk c) then f c else 0) := by
    intro Q _
    rw [sum_St, v1, ite_self, zero_add, Finset.sum_eq_zero (s := Finset.univ (α := {v : V // ¬ B v}))
      (fun a _ => by rw [v2 a, ite_self]), add_zero]
    exact Finset.sum_congr rfl fun c _ => by rw [hf0]; rfl
  have s1 : ∀ (c : Ct E B) (Q : ℕ → Prop) [DecidablePred Q],
      ∑ d, (if Q (spos P (rnk kk) (sc c) d) then F (sc c) d else 0) =
      (if Q 1 then f c else 0) + (if Q 2 then f c else 0) := by
    intro c Q _
    rw [sum_St, v5', Finset.sum_eq_zero (s := Finset.univ (α := Ct E B))
      (fun d _ => by rw [v3, ite_self]), zero_add]
    congr 1
    rw [Finset.sum_eq_single ⟨c.1.2, c.2.2.2⟩]
    · rw [v5 c _ rfl]; rfl
    · intro b _ hb
      rw [v4 c b (fun q => hb (Subtype.ext q.symm)), ite_self]
    · intro q; exact absurd (Finset.mem_univ _) q
  rintro (_ | c | a) (_ | c' | a') hadj
  · exact absurd hadj (by simp [sadj])
  · -- the point and a contact
    have e1 := s0 (fun n => n < spos P (rnk kk) none (sc c'))
    have e2 := s1 c' (fun n => n ≤ spos P (rnk kk) (sc c') none)
    have p1 : spos P (rnk kk) none (sc c') = rnk kk c' := rfl
    have p2 : spos P (rnk kk) (sc c') none = 1 := rfl
    beta_reduce at e1 e2
    rw [p1] at e1; rw [p2] at e2
    show fs root + ∑ d, (if spos P (rnk kk) none d < rnk kk c' then F none d else 0) =
      ca P ent (FF T root f G0) fs c'.1.1 c'.1.2 +
        ∑ d, (if spos P (rnk kk) (sc c') d ≤ 1 then F (sc c') d else 0)
    rw [e1, e2, crnk c']
    have : ∑ c, (if rnk kk c ≤ rnk kk c' then f c else 0) =
        ∑ c, (if rnk kk c < rnk kk c' then f c else 0) + f c' := by
      have e0 : f c' = ∑ c, if c = c' then f c else 0 := by simp
      rw [e0, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : c = c'
      · subst h; simp
      · have : rnk kk c ≠ rnk kk c' := fun q => h (ki _ _ (le_antisymm ((rnk_le kk _ _).1 q.le)
          ((rnk_le kk _ _).1 q.ge)))
        rw [ite_eq_right h, add_zero]
        by_cases q : rnk kk c ≤ rnk kk c'
        · rw [ite_eq_left q, ite_eq_left (by omega)]
        · rw [ite_eq_right q, ite_eq_right (by omega)]
    rw [this, ite_eq_left le_rfl, ite_eq_right (by omega)]
    linear_combination -two0 (f c')
  · exact absurd hadj (by simp [sadj])
  · -- a contact and the point
    have e1 := s0 (fun n => n ≤ spos P (rnk kk) none (sc c))
    have e2 := s1 c (fun n => n < spos P (rnk kk) (sc c) none)
    have p1 : spos P (rnk kk) none (sc c) = rnk kk c := rfl
    have p2 : spos P (rnk kk) (sc c) none = 1 := rfl
    beta_reduce at e1 e2
    rw [p1] at e1; rw [p2] at e2
    show ca P ent (FF T root f G0) fs c.1.1 c.1.2 +
        ∑ d, (if spos P (rnk kk) (sc c) d < 1 then F (sc c) d else 0) =
      fs root + ∑ d, (if spos P (rnk kk) none d ≤ rnk kk c then F none d else 0)
    rw [e1, e2, crnk c, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  · exact absurd hadj (by simp [sadj])
  · -- a contact and its vertex
    have hca : c.1.2 = a'.1 := by simpa [sadj] using hadj
    have hadj' : P.adj c.1.1 a'.1 := by rw [← hca]; exact D.adj _ _ c.2.1
    have e1 := s1 c (fun n => n < spos P (rnk kk) (sc c) (so a'))
    have e2 := nbW a' (fun n => n ≤ spos P (rnk kk) (so a') (sc c))
    have p1 : spos P (rnk kk) (sc c) (so a') = 2 := rfl
    have p2 : spos P (rnk kk) (so a') (sc c) = P.pos a'.1 c.1.1 := rfl
    beta_reduce at e1 e2
    rw [p1] at e1; rw [p2] at e2
    show ca P ent (FF T root f G0) fs c.1.1 c.1.2 +
        ∑ d, (if spos P (rnk kk) (sc c) d < 2 then F (sc c) d else 0) =
      base a'.1 + ∑ d, (if spos P (rnk kk) (so a') d ≤ P.pos a'.1 c.1.1 then F (so a') d else 0)
    rw [e1, e2, ite_eq_left (by omega), ite_eq_right (by omega), add_zero, ← hc _ _ (P.symm _ _ hadj'),
      ← hf _ _ hadj', ← hca, hat]
  · exact absurd hadj (by simp [sadj])
  · -- a vertex and its contact
    have hca : c'.1.2 = a.1 := by simpa [sadj] using hadj
    have hadj' : P.adj c'.1.1 a.1 := by rw [← hca]; exact D.adj _ _ c'.2.1
    have e1 := s1 c' (fun n => n ≤ spos P (rnk kk) (sc c') (so a))
    have e2 := nbW a (fun n => n < spos P (rnk kk) (so a) (sc c'))
    have p1 : spos P (rnk kk) (sc c') (so a) = 2 := rfl
    have p2 : spos P (rnk kk) (so a) (sc c') = P.pos a.1 c'.1.1 := rfl
    beta_reduce at e1 e2
    rw [p1] at e1; rw [p2] at e2
    show base a.1 + ∑ d, (if spos P (rnk kk) (so a) d < P.pos a.1 c'.1.1 then F (so a) d else 0) =
      ca P ent (FF T root f G0) fs c'.1.1 c'.1.2 +
        ∑ d, (if spos P (rnk kk) (sc c') d ≤ 2 then F (sc c') d else 0)
    rw [e1, e2, ite_eq_left (by omega), ite_eq_left (by omega), two0, add_zero, hb _ _ (P.symm _ _ hadj'),
      hca, hc _ _ hadj']
  · -- two vertices
    have e1 := nbW a (fun n => n < spos P (rnk kk) (so a) (so a'))
    have e2 := nbW a' (fun n => n ≤ spos P (rnk kk) (so a') (so a))
    have p1 : spos P (rnk kk) (so a) (so a') = P.pos a.1 a'.1 := rfl
    have p2 : spos P (rnk kk) (so a') (so a) = P.pos a'.1 a.1 := rfl
    beta_reduce at e1 e2
    rw [p1] at e1; rw [p2] at e2
    show base a.1 + ∑ d, (if spos P (rnk kk) (so a) d < P.pos a.1 a'.1 then F (so a) d else 0) =
      base a'.1 + ∑ d, (if spos P (rnk kk) (so a') d ≤ P.pos a'.1 a.1 then F (so a') d else 0)
    rw [e1, e2]
    exact hb _ _ hadj

end BDP
