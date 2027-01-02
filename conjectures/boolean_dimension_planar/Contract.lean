import conjectures.boolean_dimension_planar.PMap

/-!
Contracting one edge of a plane map. The edge joins `a` and `b`; afterwards `a` has the edges of both
(of two parallel ones only the one of `a` stays) and `b` has none.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V]

theorem sum_le_lt (p : V → ℕ) (f : V → ZMod 2) (c : V) (h : ∀ d, f d ≠ 0 → p d = p c → d = c) :
    ∑ d, (if p d ≤ p c then f d else 0) = ∑ d, (if p d < p c then f d else 0) + f c := by
  have e : f c = ∑ d, if d = c then f d else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h0 : f d = 0
  · simp [h0]
  rcases lt_trichotomy (p d) (p c) with q | q | q
  · rw [ite_eq_left q.le, ite_eq_left q, ite_eq_right (fun w => by rw [w] at q; exact lt_irrefl _ q), add_zero]
  · rw [ite_eq_left q.le, ite_eq_right (by omega), ite_eq_left (h d h0 q), zero_add]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun w => by rw [w] at q; exact lt_irrefl _ q),
      add_zero]

/-- turning the reference direction at a vertex -/
theorem sum_cyc {M : ℕ} (p : V → ℕ) (f : V → ZMod 2) (e c : V) (hM : ∀ d, f d ≠ 0 → p d < M) (he : p e < M)
    (hc : p c < M) (inj : ∀ d, f d ≠ 0 → p d = p e → d = e) (ne : p c ≠ p e) (tot : ∑ d, f d = 0) :
    ∑ d, (if p d ≤ p e then f d else 0) +
      ∑ d, (if d ≠ e ∧ cw M (p e) (p d) < cw M (p e) (p c) then f d else 0) =
      ∑ d, (if p d < p c then f d else 0) := by
  have two : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  have key : ∑ d, (if p d ≤ p e then f d else 0) +
      ∑ d, (if d ≠ e ∧ cw M (p e) (p d) < cw M (p e) (p c) then f d else 0) +
      ∑ d, (if p d < p c then f d else 0) = if p c < p e then ∑ d, f d else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have : (if p c < p e then ∑ d, f d else 0) = ∑ d, if p c < p e then f d else 0 := by
      split_ifs <;> simp
    rw [this]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h0 : f d = 0
    · simp [h0]
    have h1 := hM d h0
    have h2 : d = e ↔ p d = p e := ⟨fun q => by rw [q], inj d h0⟩
    have t := two (f d)
    unfold cw
    by_cases h3 : d = e
    · have h4 := h2.1 h3
      rw [ite_eq_left h4.le, ite_eq_right (fun q => q.1 h3), h4]
      split_ifs <;> first | omega | simp [t]
    · have h4 : p d ≠ p e := fun q => h3 (h2.2 q)
      simp only [ne_eq, h3, not_false_eq_true, true_and]
      split_ifs <;> first | omega | simp [t]
  rw [tot] at key
  have key : _ + ∑ d, (if p d < p c then f d else 0) = 0 := key.trans (by simp)
  exact CharTwo.add_eq_zero.1 key

/-- neighbours after the contraction -/
def cadj (P : PMap V) (a b x y : V) : Prop :=
  x ≠ b ∧ y ≠ b ∧ x ≠ y ∧ (P.adj x y ∨ (x = a ∧ P.adj b y) ∨ (y = a ∧ P.adj x b))

noncomputable def cpos (P : PMap V) (a b x y : V) : ℕ :=
  if x = a then (if P.adj a y then cw P.M (P.pos a b) (P.pos a y) else P.M + cw P.M (P.pos b a) (P.pos b y))
  else if P.adj x y then P.pos x y else P.pos x b

section

variable {P : PMap V} {a b : V}

theorem cw_rng {M e p : ℕ} (he : e < M) (hp : p < M) (ne : p ≠ e) : 0 < cw M e p ∧ cw M e p < M := by
  unfold cw; split_ifs <;> omega

/-- the edge set before the contraction -/
noncomputable def cF (P : PMap V) (a b : V) (F : V → V → ZMod 2) (u v : V) : ZMod 2 :=
  let A := fun v => if P.adj a v then F a v else 0
  let B := fun v => if P.adj a v then 0 else F a v
  let s := ∑ v, B v
  if u = b then (if v = a then s else B v)
  else if u = a then (if v = b then s else A v)
  else if v = a then A u else if v = b then B u else F u v

theorem sum_two (hab : a ≠ b) (g : V → ZMod 2) :
    ∑ d, g d = ∑ d, (if d = a ∨ d = b then 0 else g d) + (g a + g b) := by
  have e1 : g a = ∑ d, if d = a then g d else 0 := by simp
  have e2 : g b = ∑ d, if d = b then g d else 0 := by simp
  conv_rhs => rw [e1, e2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h1 : d = a
  · have : d ≠ b := fun q => hab (h1.symm.trans q)
    simp [h1, hab]
  · by_cases h2 : d = b <;> simp [h1, h2, hab.symm]

end

theorem PMap.cinj (P : PMap V) {a b : V} (h : P.adj a b) : ∀ x y z, cadj P a b x y → cadj P a b x z →
    cpos P a b x y = cpos P a b x z → y = z := by
  rintro x c d ⟨h1, h2, h3, h4⟩ ⟨-, k2, k3, k4⟩ e
  have hb := P.symm _ _ h
  have l1 := P.pos_lt _ _ h
  have l2 := P.pos_lt _ _ hb
  unfold cpos at e
  by_cases hx : x = a
  · subst hx
    rw [ite_eq_left rfl, ite_eq_left rfl] at e
    have w : ∀ y, x ≠ y → ¬ P.adj x y → (P.adj x y ∨ (x = x ∧ P.adj b y) ∨ (y = x ∧ P.adj x b)) → P.adj b y := by
      intro y q1 q2 q3
      rcases q3 with q3 | q3 | q3
      · exact absurd q3 q2
      · exact q3.2
      · exact absurd q3.1.symm q1
    by_cases kc : P.adj x c <;> by_cases kd : P.adj x d
    · rw [ite_eq_left kc, ite_eq_left kd] at e
      exact P.pos_inj _ _ _ kc kd (cw_inj l1.2 (P.pos_lt _ _ kc).2 (P.pos_lt _ _ kd).2 e)
    · rw [ite_eq_left kc, ite_eq_right kd] at e
      have := cw_rng l1.2 (P.pos_lt _ _ kc).2 (fun q => h2 (P.pos_inj _ _ _ kc h q))
      omega
    · rw [ite_eq_right kc, ite_eq_left kd] at e
      have := cw_rng l1.2 (P.pos_lt _ _ kd).2 (fun q => k2 (P.pos_inj _ _ _ kd h q))
      omega
    · rw [ite_eq_right kc, ite_eq_right kd] at e
      have kc := w c h3 kc h4
      have kd := w d k3 kd k4
      exact P.pos_inj _ _ _ kc kd (cw_inj l2.2 (P.pos_lt _ _ kc).2 (P.pos_lt _ _ kd).2 (by omega))
  · rw [ite_eq_right hx, ite_eq_right hx] at e
    have w : ∀ y, ¬ P.adj x y → (P.adj x y ∨ (x = a ∧ P.adj b y) ∨ (y = a ∧ P.adj x b)) → y = a ∧ P.adj x b := by
      intro y q2 q3
      rcases q3 with q3 | q3 | q3
      · exact absurd q3 q2
      · exact absurd q3.1 hx
      · exact q3
    by_cases kc : P.adj x c <;> by_cases kd : P.adj x d
    · rw [ite_eq_left kc, ite_eq_left kd] at e
      exact P.pos_inj _ _ _ kc kd e
    · rw [ite_eq_left kc, ite_eq_right kd] at e
      exact absurd (P.pos_inj _ _ _ kc (w d kd k4).2 e) h2
    · rw [ite_eq_right kc, ite_eq_left kd] at e
      exact absurd (P.pos_inj _ _ _ kd (w c kc h4).2 e.symm) k2
    · rw [(w c kc h4).1, (w d kd k4).1]

noncomputable def PMap.contract (P : PMap V) (irr : ∀ v, ¬ P.adj v v) {a b : V} (h : P.adj a b) : PMap V where
  adj := cadj P a b
  symm := by
    rintro x y ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, h3.symm, ?_⟩
    rcases h4 with h4 | h4 | h4
    · exact Or.inl (P.symm _ _ h4)
    · exact Or.inr (Or.inr ⟨h4.1, P.symm _ _ h4.2⟩)
    · exact Or.inr (Or.inl ⟨h4.1, P.symm _ _ h4.2⟩)
  M := 2 * P.M
  pos := cpos P a b
  pos_lt := by
    rintro x y ⟨h1, h2, h3, h4⟩
    have hb := P.symm _ _ h
    have l1 := P.pos_lt _ _ h
    have l2 := P.pos_lt _ _ hb
    unfold cpos
    by_cases hx : x = a
    · subst hx
      rw [ite_eq_left rfl]
      by_cases k : P.adj x y
      · rw [ite_eq_left k]
        have := cw_rng l1.2 (P.pos_lt _ _ k).2 (fun q => h2 (P.pos_inj _ _ _ k h q))
        omega
      · rw [ite_eq_right k]
        have k' : P.adj b y := by
          rcases h4 with h4 | h4 | h4
          · exact absurd h4 k
          · exact h4.2
          · exact absurd h4.1.symm h3
        have := cw_rng l2.2 (P.pos_lt _ _ k').2 (fun q => h3 (P.pos_inj _ _ _ k' hb q).symm)
        omega
    · rw [ite_eq_right hx]
      by_cases k : P.adj x y
      · rw [ite_eq_left k]
        have := P.pos_lt _ _ k; omega
      · rw [ite_eq_right k]
        have k' : P.adj x b := by
          rcases h4 with h4 | h4 | h4
          · exact absurd h4 k
          · exact absurd h4.1 hx
          · exact h4.2
        have := P.pos_lt _ _ k'; omega
  pos_inj := P.cinj h
  planar := by
    intro F h1 h2 h3
    have hne : a ≠ b := fun q => irr b (by rw [q] at h; exact h)
    have hb := P.symm _ _ h
    have l1 := P.pos_lt _ _ h
    have l2 := P.pos_lt _ _ hb
    have two : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
    have F0 : ∀ v, F v b = 0 := fun v => h2 _ _ fun q => q.2.1 rfl
    have F0' : ∀ v, F b v = 0 := fun v => h2 _ _ fun q => q.1 rfl
    have Fl : ∀ v, F v v = 0 := fun v => h2 _ _ fun q => q.2.2.1 rfl
    let A := fun v => if P.adj a v then F a v else 0
    let B := fun v => if P.adj a v then 0 else F a v
    let s := ∑ v, B v
    have AB : ∀ v, A v + B v = F a v := by
      intro v; show (if P.adj a v then F a v else 0) + (if P.adj a v then 0 else F a v) = _
      split_ifs <;> simp
    have Ab : A b = 0 := by show (if P.adj a b then F a b else 0) = 0; rw [F0]; simp
    have Aa : A a = 0 := ite_eq_right (irr a)
    have Bb : B b = 0 := ite_eq_left h
    have Ba : B a = 0 := by show (if P.adj a a then 0 else F a a) = 0; rw [Fl]; simp
    have As : ∀ v, A v ≠ 0 → P.adj a v ∧ v ≠ b := by
      intro v q
      refine ⟨by by_contra k; exact q (ite_eq_right k), fun k => q (by rw [k]; exact Ab)⟩
    have Bs : ∀ v, B v ≠ 0 → P.adj b v ∧ v ≠ a ∧ ¬ P.adj a v := by
      intro v q
      have k : ¬ P.adj a v := fun k => q (ite_eq_left k)
      have k2 : cadj P a b a v := by
        by_contra k2; exact q (by show (if P.adj a v then 0 else F a v) = 0; rw [ite_eq_right k]; exact h2 _ _ k2)
      refine ⟨?_, fun w => k2.2.2.1 w.symm, k⟩
      rcases k2.2.2.2 with w | w | w
      · exact absurd w k
      · exact w.2
      · exact absurd w.1.symm k2.2.2.1
    have tA : ∑ v, A v = s := by
      have : ∑ v, A v + s = 0 := by
        show ∑ v, A v + ∑ v, B v = 0
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => AB v]; exact h3 a
      exact CharTwo.add_eq_zero.1 this
    let G := cF P a b F
    have Gab : G a b = s := by
      show cF P a b F a b = s
      unfold cF; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
    have Gba : G b a = s := by
      show cF P a b F b a = s
      unfold cF; rw [ite_eq_left rfl, ite_eq_left rfl]
    have Ga : ∀ v, v ≠ b → G a v = A v := by
      intro v q; show cF P a b F a v = _
      unfold cF; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_right q]
    have Gb : ∀ v, v ≠ a → G b v = B v := by
      intro v q; show cF P a b F b v = _
      unfold cF; rw [ite_eq_left rfl, ite_eq_right q]
    have Gxa : ∀ u, u ≠ a → u ≠ b → G u a = A u := by
      intro u q q'; show cF P a b F u a = _
      unfold cF; rw [ite_eq_right q', ite_eq_right q, ite_eq_left rfl]
    have Gxb : ∀ u, u ≠ a → u ≠ b → G u b = B u := by
      intro u q q'; show cF P a b F u b = _
      unfold cF; rw [ite_eq_right q', ite_eq_right q, ite_eq_right hne.symm, ite_eq_left rfl]
    have Gx : ∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → G u v = F u v := by
      intro u v q q' k k'; show cF P a b F u v = _
      unfold cF; rw [ite_eq_right q', ite_eq_right q, ite_eq_right k, ite_eq_right k']
    have Gsymm : ∀ u v, G u v = G v u := by
      intro u v
      by_cases ua : u = a
      · subst ua
        by_cases vb : v = b
        · subst vb; rw [Gab, Gba]
        · by_cases va : v = u
          · rw [va]
          · rw [Ga v vb, Gxa v va vb]
      · by_cases ub : u = b
        · subst ub
          by_cases va : v = a
          · subst va; rw [Gab, Gba]
          · by_cases vb : v = u
            · rw [vb]
            · rw [Gb v va, Gxb v va vb]
        · by_cases va : v = a
          · subst va; rw [Ga u ub, Gxa u ua ub]
          · by_cases vb : v = b
            · subst vb; rw [Gb u ua, Gxb u ua ub]
            · rw [Gx u v ua ub va vb, Gx v u va vb ua ub, h1]
    have Gsupp : ∀ u v, ¬ P.adj u v → G u v = 0 := by
      have sa : ∀ v, ¬ P.adj a v → G a v = 0 := by
        intro v q
        have vb : v ≠ b := fun w => q (by rw [w]; exact h)
        rw [Ga v vb]; by_contra w; exact q (As v w).1
      have sb : ∀ v, ¬ P.adj b v → G b v = 0 := by
        intro v q
        have vb : v ≠ a := fun w => q (by rw [w]; exact hb)
        rw [Gb v vb]; by_contra w; exact q (Bs v w).1
      intro u v q
      by_cases ua : u = a
      · subst ua; exact sa v q
      by_cases ub : u = b
      · subst ub; exact sb v q
      by_cases va : v = a
      · subst va; rw [Gsymm]; exact sa u fun w => q (P.symm _ _ w)
      by_cases vb : v = b
      · subst vb; rw [Gsymm]; exact sb u fun w => q (P.symm _ _ w)
      rw [Gx u v ua ub va vb]
      refine h2 _ _ fun w => ?_
      rcases w.2.2.2 with w | w | w
      · exact q w
      · exact ua w.1
      · exact va w.1
    -- a sum at a third vertex
    have third : ∀ x, x ≠ a → x ≠ b → ∀ t, ∑ d, (if cpos P a b x d < t then F x d else 0) =
        ∑ d, (if P.pos x d < t then G x d else 0) := by
      intro x xa xb t
      rw [sum_two hne (fun d => if cpos P a b x d < t then F x d else 0),
        sum_two hne (fun d => if P.pos x d < t then G x d else 0)]
      congr 1
      · apply Finset.sum_congr rfl
        intro d _
        by_cases q : d = a ∨ d = b
        · rw [ite_eq_left q, ite_eq_left q]
        · rw [ite_eq_right q, ite_eq_right q]
          have q1 : d ≠ a := fun w => q (Or.inl w)
          have q2 : d ≠ b := fun w => q (Or.inr w)
          rw [Gx x d xa xb q1 q2]
          by_cases k : P.adj x d
          · have : cpos P a b x d = P.pos x d := by unfold cpos; rw [ite_eq_right xa, ite_eq_left k]
            rw [this]
          · have : F x d = 0 := h2 _ _ fun w => by
              rcases w.2.2.2 with w | w | w
              · exact k w
              · exact xa w.1
              · exact q1 w.1
            rw [this]; simp
      · beta_reduce
        rw [F0 x, Gxa x xa xb, Gxb x xa xb]
        have e : F x a = F a x := h1 _ _
        rw [e]
        by_cases k : P.adj a x
        · have e1 : A x = F a x := ite_eq_left k
          have e2 : B x = 0 := ite_eq_left k
          have : cpos P a b x a = P.pos x a := by unfold cpos; rw [ite_eq_right xa, ite_eq_left (P.symm _ _ k)]
          rw [e1, e2, this]; simp
        · have e1 : A x = 0 := ite_eq_right k
          have e2 : B x = F a x := ite_eq_right k
          have : cpos P a b x a = P.pos x b := by
            unfold cpos; rw [ite_eq_right xa, ite_eq_right fun w => k (P.symm _ _ w)]
          rw [e1, e2, this]; simp
    have Geven : ∀ v, ∑ c, G v c = 0 := by
      intro v
      by_cases va : v = a
      · subst va
        rw [sum_two hne (fun c => G v c)]
        have t := tA
        rw [sum_two hne A, Aa, Ab, add_zero, add_zero] at t
        beta_reduce
        rw [Gab, Ga v hne, Aa, zero_add]
        refine (congrArg (· + s) ((Finset.sum_congr rfl fun d _ => ?_).trans t)).trans (two s)
        by_cases q : d = v ∨ d = b
        · rw [ite_eq_left q, ite_eq_left q]
        · rw [ite_eq_right q, ite_eq_right q, Ga d fun w => q (Or.inr w)]
      by_cases vb : v = b
      · subst vb
        rw [sum_two hne (fun c => G v c)]
        have t : ∑ v, B v = s := rfl
        rw [sum_two hne B, Ba, Bb, add_zero, add_zero] at t
        beta_reduce
        rw [Gba, Gb v hne.symm, Bb, add_zero]
        refine (congrArg (· + s) ((Finset.sum_congr rfl fun d _ => ?_).trans t)).trans (two s)
        by_cases q : d = a ∨ d = v
        · rw [ite_eq_left q, ite_eq_left q]
        · rw [ite_eq_right q, ite_eq_right q, Gb d fun w => q (Or.inl w)]
      rw [← h3 v, sum_two hne (fun c => G v c), sum_two hne (fun c => F v c)]
      beta_reduce
      rw [Gxa v va vb, Gxb v va vb, AB, F0, add_zero, h1 a v]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      by_cases q : d = a ∨ d = b
      · rw [ite_eq_left q, ite_eq_left q]
      · rw [ite_eq_right q, ite_eq_right q, Gx v d va vb (fun w => q (Or.inl w)) fun w => q (Or.inr w)]
    obtain ⟨base, hbs⟩ := P.planar G Gsymm Gsupp Geven
    have hbs' : ∀ v c, P.adj v c → base v + ∑ d, (if P.pos v d < P.pos v c then G v d else 0) =
        base c + ∑ d, (if P.pos c d ≤ P.pos c v then G c d else 0) := hbs
    have Gadj : ∀ u v, G u v ≠ 0 → P.adj u v := fun u v q => by by_contra k; exact q (Gsupp u v k)
    have Gle : ∀ v c, P.adj v c → ∑ d, (if P.pos v d ≤ P.pos v c then G v d else 0) =
        ∑ d, (if P.pos v d < P.pos v c then G v d else 0) + G v c := fun v c k =>
      sum_le_lt (P.pos v) (G v) c fun d q q' => P.pos_inj _ _ _ (Gadj _ _ q) k q'
    have Fadj : ∀ u v, F u v ≠ 0 → cadj P a b u v := fun u v q => by by_contra k; exact q (h2 u v k)
    have cp : ∀ x y z, cadj P a b x y → cadj P a b x z → cpos P a b x y = cpos P a b x z → y = z := P.cinj h
    have Fle : ∀ v c, cadj P a b v c → ∑ d, (if cpos P a b v d ≤ cpos P a b v c then F v d else 0) =
        ∑ d, (if cpos P a b v d < cpos P a b v c then F v d else 0) + F v c := fun v c k =>
      sum_le_lt (cpos P a b v) (F v) c fun d q q' => cp _ _ _ (Fadj _ _ q) k q'
    have cyc : ∀ v e c, P.adj v e → P.adj v c → c ≠ e →
        ∑ d, (if P.pos v d ≤ P.pos v e then G v d else 0) +
          ∑ d, (if d ≠ e ∧ cw P.M (P.pos v e) (P.pos v d) < cw P.M (P.pos v e) (P.pos v c) then G v d else 0) =
          ∑ d, (if P.pos v d < P.pos v c then G v d else 0) := fun v e c k k' ne =>
      sum_cyc (P.pos v) (G v) e c (fun d q => (P.pos_lt _ _ (Gadj _ _ q)).2) (P.pos_lt _ _ k).2 (P.pos_lt _ _ k').2
        (fun d q q' => P.pos_inj _ _ _ (Gadj _ _ q) k q') (fun q => ne (P.pos_inj _ _ _ k' k q)) (Geven v)
    let Ra := ∑ d, (if P.pos a d ≤ P.pos a b then G a d else 0)
    let base' : V → ZMod 2 := fun v => if v = a then base a + Ra else base v
    have ba : base' a = base a + Ra := ite_eq_left rfl
    have bx : ∀ x, x ≠ a → base' x = base x := fun x q => ite_eq_right q
    have pa1 : ∀ d, P.adj a d → cpos P a b a d = cw P.M (P.pos a b) (P.pos a d) := fun d k => by
      unfold cpos; rw [ite_eq_left rfl, ite_eq_left k]
    have pa2 : ∀ d, ¬ P.adj a d → cpos P a b a d = P.M + cw P.M (P.pos b a) (P.pos b d) := fun d k => by
      unfold cpos; rw [ite_eq_left rfl, ite_eq_right k]
    -- the corner before an edge of `a`
    have c1 : ∀ c, P.adj a c → c ≠ b → base' a + ∑ d, (if cpos P a b a d < cpos P a b a c then F a d else 0) =
        base a + ∑ d, (if P.pos a d < P.pos a c then G a d else 0) := by
      intro c k ne
      rw [ba, add_assoc, ← cyc a b c h k ne]
      congr 2
      apply Finset.sum_congr rfl
      intro d _
      rw [pa1 c k]
      have l := (cw_rng l1.2 (P.pos_lt _ _ k).2 fun q => ne (P.pos_inj _ _ _ k h q)).2
      by_cases db : d = b
      · subst db; rw [F0]; simp
      rw [Ga d db]
      by_cases q : P.adj a d
      · rw [pa1 d q]
        have : A d = F a d := ite_eq_left q
        rw [this]; simp [db]
      · rw [pa2 d q, ite_eq_right (by omega)]
        have : A d = 0 := ite_eq_right q
        rw [this]; simp
    -- the corner before an edge that came from `b`
    have c2 : ∀ c, P.adj b c → ¬ P.adj a c → c ≠ a →
        base' a + ∑ d, (if cpos P a b a d < cpos P a b a c then F a d else 0) =
        base b + ∑ d, (if P.pos b d < P.pos b c then G b d else 0) := by
      intro c k nk ne
      have e1 : ∑ d, (if cpos P a b a d < cpos P a b a c then F a d else 0) = s +
          ∑ d, (if d ≠ a ∧ cw P.M (P.pos b a) (P.pos b d) < cw P.M (P.pos b a) (P.pos b c) then G b d else 0) := by
        rw [← tA, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _
        rw [pa2 c nk]
        by_cases da : d = a
        · subst da; rw [Fl, Aa]; simp
        rw [Gb d da]
        by_cases q : P.adj a d
        · have e2 : A d = F a d := ite_eq_left q
          have e3 : B d = 0 := ite_eq_left q
          rw [pa1 d q, e2, e3]
          have l : cw P.M (P.pos a b) (P.pos a d) < P.M := by
            have := P.pos_lt _ _ q
            unfold cw; split_ifs <;> omega
          rw [ite_eq_left (by omega)]; simp
        · have e2 : A d = 0 := ite_eq_right q
          have e3 : B d = F a d := ite_eq_right q
          rw [pa2 d q, e2, e3]; simp [da]
      have e4 := hbs' a b h
      have e5 : Ra = ∑ d, (if P.pos a d < P.pos a b then G a d else 0) + s := by
        show ∑ d, (if P.pos a d ≤ P.pos a b then G a d else 0) = _
        rw [Gle a b h, Gab]
      rw [ba, e1, e5, ← cyc b a c hb k ne, ← add_assoc (base b), ← e4]
      have := two s
      linear_combination this
    have c3 : ∀ x c, x ≠ a → x ≠ b → P.adj x c → base' x + ∑ d, (if cpos P a b x d < cpos P a b x c then F x d else 0) =
        base x + ∑ d, (if P.pos x d < P.pos x c then G x d else 0) := by
      intro x c xa xb k
      have : cpos P a b x c = P.pos x c := by unfold cpos; rw [ite_eq_right xa, ite_eq_left k]
      rw [bx x xa, this, third x xa xb]
    have c4 : ∀ x, x ≠ a → x ≠ b → ¬ P.adj x a → base' x + ∑ d, (if cpos P a b x d < cpos P a b x a then F x d else 0) =
        base x + ∑ d, (if P.pos x d < P.pos x b then G x d else 0) := by
      intro x xa xb k
      have : cpos P a b x a = P.pos x b := by unfold cpos; rw [ite_eq_right xa, ite_eq_right k]
      rw [bx x xa, this, third x xa xb]
    refine ⟨base', fun v c hvc => ?_⟩
    rw [Fle c v ⟨hvc.2.1, hvc.1, hvc.2.2.1.symm, ?_⟩, ← add_assoc]
    swap
    · rcases hvc.2.2.2 with w | w | w
      · exact Or.inl (P.symm _ _ w)
      · exact Or.inr (Or.inr ⟨w.1, P.symm _ _ w.2⟩)
      · exact Or.inr (Or.inl ⟨w.1, P.symm _ _ w.2⟩)
    obtain ⟨vb, cb, vc, hh⟩ := hvc
    have old : ∀ v c, P.adj v c → base v + ∑ d, (if P.pos v d < P.pos v c then G v d else 0) =
        base c + ∑ d, (if P.pos c d < P.pos c v then G c d else 0) + G c v := fun v c k => by
      rw [hbs' v c k, Gle c v (P.symm _ _ k), add_assoc]
    by_cases va : v = a
    · subst va
      by_cases k : P.adj v c
      · rw [c1 c k cb, c3 c v (Ne.symm vc) cb (P.symm _ _ k), old v c k, Gxa c (Ne.symm vc) cb, h1 c v]
        have : A c = F v c := ite_eq_left k
        rw [this]
      · have k' : P.adj b c := by
          rcases hh with w | w | w
          · exact absurd w k
          · exact w.2
          · exact absurd w.1.symm vc
        rw [c2 c k' k (Ne.symm vc), c4 c (Ne.symm vc) cb (fun w => k (P.symm _ _ w)), old b c k',
          Gxb c (Ne.symm vc) cb, h1 c v]
        have : B c = F v c := ite_eq_right k
        rw [this]
    · by_cases ca : c = a
      · subst ca
        by_cases k : P.adj v c
        · rw [c3 v c va vb k, c1 v (P.symm _ _ k) vb, old v c k, Ga v vb]
          have : A v = F c v := ite_eq_left (P.symm _ _ k)
          rw [this]
        · have k' : P.adj v b := by
            rcases hh with w | w | w
            · exact absurd w k
            · exact absurd w.1 va
            · exact w.2
          have nk : ¬ P.adj c v := fun w => k (P.symm _ _ w)
          rw [c4 v va vb k, c2 v (P.symm _ _ k') nk va, old v b k', Gb v va]
          have : B v = F c v := ite_eq_right nk
          rw [this]
      · have k : P.adj v c := by
          rcases hh with w | w | w
          · exact w
          · exact absurd w.1 va
          · exact absurd w.1 ca
        rw [c3 v c va vb k, c3 c v ca cb (P.symm _ _ k), old v c k, Gx c v ca cb va vb]

theorem contract_adj (P : PMap V) (irr : ∀ v, ¬ P.adj v v) {a b : V} (h : P.adj a b) {u v : V} (k : P.adj u v)
    (ne : (if u = b then a else u) ≠ if v = b then a else v) :
    (P.contract irr h).adj (if u = b then a else u) (if v = b then a else v) := by
  have hne : a ≠ b := fun q => irr b (by rw [q] at h; exact h)
  show cadj P a b _ _
  refine ⟨by split_ifs with q <;> [exact hne; exact q], by split_ifs with q <;> [exact hne; exact q], ne, ?_⟩
  by_cases ub : u = b
  · by_cases vb : v = b
    · rw [ub, vb] at k; exact absurd k (irr b)
    · rw [ite_eq_left ub, ite_eq_right vb]
      exact Or.inr (Or.inl ⟨rfl, by rw [← ub]; exact k⟩)
  · by_cases vb : v = b
    · rw [ite_eq_right ub, ite_eq_left vb]
      exact Or.inr (Or.inr ⟨rfl, by rw [← vb]; exact k⟩)
    · rw [ite_eq_right ub, ite_eq_right vb]; exact Or.inl k

/-- fewer edges -/
def PMap.restrict (P : PMap V) (A : V → V → Prop) (s : ∀ u v, A u v → A v u) (h : ∀ u v, A u v → P.adj u v) : PMap V where
  adj := A
  symm := s
  M := P.M
  pos := P.pos
  pos_lt := fun _ _ q => P.pos_lt _ _ (h _ _ q)
  pos_inj := fun _ _ _ q q' => P.pos_inj _ _ _ (h _ _ q) (h _ _ q')
  planar := fun F h1 h2 h3 => by
    obtain ⟨base, hb⟩ := P.planar F h1 (fun u v q => h2 u v fun w => q (h _ _ w)) h3
    exact ⟨base, fun u v q => hb u v (h _ _ q)⟩

end BDP
