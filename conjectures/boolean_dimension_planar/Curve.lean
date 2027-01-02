import conjectures.boolean_dimension_planar.Map

/-!
PROOF.md, C4: closed curves on a plane map, and the colours of the corners.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {T : SData V}
  {ent : V → ℕ}

/-- a piece of a curve, from `a` to `b` -/
structure Pc (P : PMap V) (F : V → V → ZMod 2) (a b : V) : Prop where
  symm : ∀ v c, F v c = F c v
  supp : ∀ v c, ¬ P.adj v c → F v c = 0
  sum : ∀ v, ∑ c, F v c = ind (v = a) + ind (v = b)

theorem two0 (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem Pc.add {F G : V → V → ZMod 2} {a b c : V} (h : Pc P F a b) (k : Pc P G b c) :
    Pc P (fun v d => F v d + G v d) a c where
  symm v d := by rw [h.symm, k.symm]
  supp v d q := by rw [h.supp _ _ q, k.supp _ _ q, add_zero]
  sum v := by
    rw [Finset.sum_add_distrib, h.sum, k.sum]
    have := two0 (ind (v = b))
    linear_combination this

theorem Pc.rev {F : V → V → ZMod 2} {a b : V} (h : Pc P F a b) : Pc P F b a :=
  ⟨h.symm, h.supp, fun v => by rw [h.sum, add_comm]⟩

/-- one edge -/
noncomputable def Ed (a b v c : V) : ZMod 2 := ind (v = a ∧ c = b) + ind (v = b ∧ c = a)

theorem ind0 {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [ite_eq_right h]

theorem ind1 {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [ite_eq_left h]

theorem sum_if_add (C : V → Prop) [DecidablePred C] (f g : V → ZMod 2) :
    ∑ c, (if C c then f c + g c else 0) = ∑ c, (if C c then f c else 0) + ∑ c, (if C c then g c else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : C c
  · simp [h]
  · simp [h]

theorem sum_if_one (C : V → Prop) [DecidablePred C] (q : Prop) (b : V) :
    ∑ c, (if C c then ind (q ∧ c = b) else 0) = ind (q ∧ C b) := by
  rw [Finset.sum_eq_single b]
  · rw [ite_ind]; exact ind_congr (by tauto)
  · intro c _ hc
    rw [ite_ind, ind0]; tauto
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem Pc.edge {a b : V} (h : P.adj a b) : Pc P (Ed a b) a b where
  symm v c := by
    unfold Ed; rw [add_comm]; congr 1 <;> exact ind_congr and_comm
  supp v c q := by
    unfold Ed; rw [ind0, ind0, add_zero]
    · rintro ⟨rfl, rfl⟩; exact q (P.symm _ _ h)
    · rintro ⟨rfl, rfl⟩; exact q h
  sum v := by
    have h1 := sum_if_one (fun _ : V => True) (v = a) b
    have h2 := sum_if_one (fun _ : V => True) (v = b) a
    simp only [ite_true, and_true] at h1 h2
    unfold Ed; rw [Finset.sum_add_distrib, h1, h2]

/-- a directed path as a piece -/
theorem Dig.pth (D : Dig P E root) {a b : V} (h : Reach E a b) : ∃ F, Pc P F a b ∧
    ∀ v c, F v c ≠ 0 → Reach E a v ∧ Reach E v b := by
  induction h with
  | refl =>
    exact ⟨fun _ _ => 0, ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun v => by simp [two0]⟩,
      fun _ _ q => absurd rfl q⟩
  | @tail b c h1 h2 ih =>
    obtain ⟨F, h3, h4⟩ := ih
    refine ⟨_, h3.add (Pc.edge (D.adj _ _ h2)), ?_⟩
    intro v d q
    by_cases k : F v d = 0
    · simp only [k, zero_add] at q
      unfold Ed at q
      by_cases r : v = b
      · subst r; exact ⟨h1, Relation.ReflTransGen.single h2⟩
      · by_cases r' : v = c
        · subst r'; exact ⟨h1.tail h2, Relation.ReflTransGen.refl⟩
        · rw [ind0 (fun z => r z.1), ind0 (fun z => r' z.1)] at q
          exact absurd (add_zero _) q
    · obtain ⟨k1, k2⟩ := h4 v d k
      exact ⟨k1, k2.tail h2⟩

/-- the way from the root to `x` in the tree -/
noncomputable def Wf (T : SData V) (root x v c : V) : ZMod 2 :=
  ind (onw T root x v c) + ind (onw T root x c v)

variable {rk : V → V → ℕ}

theorem sum_Wf (S : STree0 E rk root T) (x v : V) (C : V → Prop) [DecidablePred C] :
    ∑ c, (if C c then Wf T root x v c else 0) =
      ind (An T v x ∧ C (T.ch v x)) +
        ind (v ≠ root ∧ C (T.par v) ∧ T.pre v ≤ T.pre x ∧ T.pre x ≤ T.lst v) := by
  rw [← sum_child S x v C, ← sum_par x v C, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : C c
  · rw [ite_eq_left h]; unfold Wf; simp only [h, true_and]
  · rw [ite_eq_right h]; simp [h, ind]

theorem Wf_sum (S : STree0 E rk root T) (x v : V) :
    ∑ c, Wf T root x v c = ind (v = root) + ind (v = x) := by
  have h := sum_Wf S x v (fun _ => True)
  simp only [ite_true] at h
  rw [h]
  have h1 := S.top x
  have h2 := S.le x
  have h3 := S.le root
  unfold ind An
  by_cases a : v = root
  · subst a
    by_cases b : v = x
    · subst b; simp; decide
    · have : T.pre v ≠ T.pre x := fun e => b (S.inj _ _ e)
      rw [ite_eq_left ⟨by omega, trivial⟩]
      simp [b]
  · by_cases b : v = x
    · subst b; simp [a, h2]
    · have : T.pre v ≠ T.pre x := fun e => b (S.inj _ _ e)
      by_cases c : T.pre v < T.pre x ∧ T.pre x ≤ T.lst v
      · rw [ite_eq_left ⟨c, trivial⟩, ite_eq_left ⟨a, trivial, by omega, by omega⟩]
        simp [a, b]; decide
      · rw [ite_eq_right (fun q => c q.1), ite_eq_right (by rintro ⟨-, -, q⟩; exact c ⟨by omega, q.2⟩)]
        simp [a, b]

theorem onw_mem (S : STree0 E rk root T) {x a c : V} (h : onw T root x a c) :
    E a c ∧ (T.pre a ≤ T.pre x ∧ T.pre x ≤ T.lst a) ∧ (T.pre c ≤ T.pre x ∧ T.pre x ≤ T.lst c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨p1, p2, p3⟩ := S.par c h1
  rw [h2] at p1 p2 p3
  have := S.lam _ _ p2.le p3
  exact ⟨p1, ⟨by omega, by omega⟩, h3, h4⟩

/-- off the way the piece is empty -/
theorem Wf_off (S : STree0 E rk root T) {x v : V} (h : ¬ (T.pre v ≤ T.pre x ∧ T.pre x ≤ T.lst v)) (c : V) :
    Wf T root x v c = 0 := by
  unfold Wf
  rw [ind0 (fun q => h (onw_mem S q).2.1), ind0 (fun q => h (onw_mem S q).2.2), add_zero]

theorem Pc.way (D : Dig P E root) (S : STree0 E rk root T) (x : V) : Pc P (Wf T root x) root x where
  symm v c := by unfold Wf; rw [add_comm]
  supp v c q := by
    unfold Wf
    rw [ind0 (fun w => q (D.adj _ _ (onw_mem S w).1)),
      ind0 (fun w => q (P.symm _ _ (D.adj _ _ (onw_mem S w).1))), add_zero]
  sum v := Wf_sum S x v

/-! ### colours -/

/-- the colour of the corner after the edge to `c`, clockwise from the entry; `fs v` is the colour
of the first corner -/
noncomputable def ca (P : PMap V) (ent : V → ℕ) (F : V → V → ZMod 2) (fs : V → ZMod 2) (v c : V) :
    ZMod 2 :=
  fs v + ∑ d, (if 0 < rkk P ent v d ∧ rkk P ent v d ≤ rkk P ent v c then F v d else 0)

theorem TE.ent_lt (D : Dig P E root) (S : TE P E root T ent) {v c : V} (h : P.adj v c) :
    ent v < P.M := by
  by_cases q : v = root
  · rw [q, S.e0]; have := P.pos_lt _ _ h; omega
  · rw [S.e1 v q]
    exact (P.pos_lt _ _ (P.symm _ _ (D.adj _ _ (S.s.par v q).1))).2

/-- **No crossing**, as colours: the two sides of an edge have the same colours at both ends. -/
theorem Pc.colb (D : Dig P E root) (S : TE P E root T ent) {F : V → V → ZMod 2} {a : V}
    (h : Pc P F a a) : ∃ fs base : V → ZMod 2,
      (∀ v c, P.adj v c → base v + ∑ d, (if P.pos v d < P.pos v c then F v d else 0) =
        base c + ∑ d, (if P.pos c d ≤ P.pos c v then F c d else 0)) ∧
      (∀ v c, P.adj v c → ca P ent F fs v c =
        base v + ∑ d, (if P.pos v d ≤ P.pos v c then F v d else 0)) ∧
      ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v := by
  have h3 : ∀ v, ∑ c, F v c = 0 := fun v => by rw [h.sum, two0]
  obtain ⟨base, hb⟩ := P.planar F h.symm h.supp h3
  refine ⟨fst' P ent F base, base, hb, ?_⟩
  have key : ∀ v c, P.adj v c → ca P ent F (fst' P ent F base) v c =
      base v + ∑ d, (if P.pos v d ≤ P.pos v c then F v d else 0) := by
    intro p z e
    unfold ca fst'
    rw [add_assoc]
    congr 1
    have le := S.ent_lt D e
    have lz := P.pos_lt _ _ e
    rw [← sub_eq_zero, CharTwo.sub_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have l1 : ∀ c, P.adj p c → P.pos p c < P.M := fun c h => (P.pos_lt _ _ h).2
    rcases Nat.lt_or_ge (P.pos p z) (ent p) with q | q
    · refine Eq.trans ?_ (h3 p)
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : P.adj p c
      · have := l1 c hc
        unfold rkk cw
        by_cases a1 : P.pos p c ≤ ent p
        · by_cases a2 : P.pos p c ≤ P.pos p z
          · rw [ite_eq_left a2, ite_eq_left a1, ite_eq_left, two0, zero_add]
            split_ifs <;> omega
          · rw [ite_eq_right a2, ite_eq_left a1, ite_eq_right, add_zero, add_zero]
            split_ifs <;> omega
        · have a2 : ¬ P.pos p c ≤ P.pos p z := by omega
          rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left, zero_add, add_zero]
          split_ifs <;> omega
      · rw [h.supp p c hc]; simp
    · apply Finset.sum_eq_zero
      intro c _
      by_cases hc : P.adj p c
      · have := l1 c hc
        unfold rkk cw
        by_cases a1 : P.pos p c ≤ ent p
        · have a2 : P.pos p c ≤ P.pos p z := by omega
          rw [ite_eq_left a1, ite_eq_left a2, ite_eq_right, add_zero, two0]
          split_ifs <;> omega
        · by_cases a2 : P.pos p c ≤ P.pos p z
          · rw [ite_eq_left a2, ite_eq_right a1, ite_eq_left, zero_add, two0]
            split_ifs <;> omega
          · rw [ite_eq_right a2, ite_eq_right a1, ite_eq_right, zero_add, zero_add]
            split_ifs <;> omega
      · rw [h.supp p c hc]; simp
  refine ⟨key, ?_⟩
  intro v c hv
  rw [key v c hv, key c v (P.symm _ _ hv), ← hb v c hv, add_assoc]
  congr 1
  have e0 : F v c = ∑ d, if d = c then F v d else 0 := by simp
  rw [e0, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : P.adj v d
  · by_cases hc : d = c
    · subst hc; simp [two0]
    · have : P.pos v d ≠ P.pos v c := fun e => hc (P.pos_inj v d c hd hv e)
      rw [ite_eq_right hc, add_zero]
      by_cases q : P.pos v d ≤ P.pos v c
      · rw [ite_eq_left q, ite_eq_left (by omega)]
      · rw [ite_eq_right q, ite_eq_right (by omega)]
  · simp [h.supp v d hd]

theorem Pc.col (D : Dig P E root) (S : TE P E root T ent) {F : V → V → ZMod 2} {a : V}
    (h : Pc P F a a) : ∃ fs : V → ZMod 2, ∀ v c, P.adj v c →
      ca P ent F fs v c + F v c = ca P ent F fs c v := by
  obtain ⟨fs, _, _, _, hf⟩ := h.colb D S
  exact ⟨fs, hf⟩

/-! ### consequences; `hf` is the statement of `Pc.col` -/

section
variable {F : V → V → ZMod 2} {fs : V → ZMod 2}

theorem ca_free {v c : V} (h : ∀ d, F v d = 0) : ca P ent F fs v c = fs v := by
  unfold ca; rw [Finset.sum_eq_zero, add_zero]; intro d _; rw [h]; simp

/-- the colour of an edge that comes from a vertex off the curve -/
theorem col_into (hs : ∀ v c, F v c = F c v)
    (hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v) {p y : V}
    (h : P.adj p y) (hp : ∀ d, F p d = 0) : ca P ent F fs y p = fs p := by
  rw [← hf p y h, hp, add_zero, ca_free hp]

theorem col_path (D : Dig P E root)
    (hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v) {u w : V}
    (h : Reach E u w) (h0 : ∀ v, Reach E u v → Reach E v w → ∀ d, F v d = 0) : fs u = fs w := by
  induction h with
  | refl => rfl
  | @tail b c h1 h2 ih =>
    have e1 := h0 b h1 (Relation.ReflTransGen.single h2)
    have e2 := h0 c (h1.tail h2) Relation.ReflTransGen.refl
    rw [ih (fun v a b => h0 v a (b.tail h2))]
    have := hf b c (D.adj _ _ h2)
    rw [ca_free e1, ca_free e2, e1, add_zero] at this
    exact this

/-- one step down in the tree -/
theorem TE.col_step (D : Dig P E root) (S : TE P E root T ent)
    (hsp : ∀ v c, ¬ P.adj v c → F v c = 0)
    (hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v) {z : V} (hz : z ≠ root) :
    fs z = fs (T.par z) + ∑ d, (if 0 < rkk P ent (T.par z) d ∧
      rkk P ent (T.par z) d < rkk P ent (T.par z) z then F (T.par z) d else 0) := by
  obtain ⟨e, -, -⟩ := S.s.par z hz
  have h1 := hf _ _ (D.adj _ _ e)
  have h2 : ca P ent F fs z (T.par z) = fs z := by
    unfold ca; rw [S.rk_par hz, Finset.sum_eq_zero, add_zero]
    intro d _; rw [ite_eq_right (by omega)]
  have h3 := S.rk_pos D e
  rw [h2] at h1
  rw [← h1]
  unfold ca
  rw [add_assoc]
  congr 1
  have e0 : F (T.par z) z = ∑ d, if d = z then F (T.par z) d else 0 := by simp
  rw [e0, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : P.adj (T.par z) d
  · by_cases hc : d = z
    · subst hc; rw [ite_eq_left ⟨h3, le_rfl⟩, ite_eq_left rfl, ite_eq_right (by omega), two0]
    · have : rkk P ent (T.par z) d ≠ rkk P ent (T.par z) z := by
        intro q
        have b1 := P.pos_lt _ _ hd
        have b2 := P.pos_lt _ _ (D.adj _ _ e)
        exact hc (P.pos_inj _ _ _ hd (D.adj _ _ e) (cw_inj (S.ent_lt D hd) b1.2 b2.2 q))
      rw [ite_eq_right hc, add_zero]
      by_cases q : 0 < rkk P ent (T.par z) d ∧ rkk P ent (T.par z) d ≤ rkk P ent (T.par z) z
      · rw [ite_eq_left q, ite_eq_left ⟨q.1, by omega⟩]
      · rw [ite_eq_right q, ite_eq_right (fun h => q ⟨h.1, h.2.le⟩)]
  · simp [hsp _ d hd]

/-- down the tree with a potential -/
theorem TE.col_walk (D : Dig P E root) (S : TE P E root T ent)
    (hsp : ∀ v c, ¬ P.adj v c → F v c = 0)
    (hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v) (φ : V → ZMod 2) (z : V)
    (hφ : ∀ v, v ≠ root → T.pre v ≤ T.pre z → T.pre z ≤ T.lst v → φ v = φ (T.par v) +
      ∑ d, (if 0 < rkk P ent (T.par v) d ∧
      rkk P ent (T.par v) d < rkk P ent (T.par v) v then F (T.par v) d else 0)) :
    fs z = fs root + φ z + φ root := by
  have main : ∀ n v, T.pre v = n → T.pre v ≤ T.pre z → T.pre z ≤ T.lst v →
      fs v = fs root + φ v + φ root := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn h1 h2
      by_cases hv : v = root
      · subst hv; rw [add_assoc, two0, add_zero]
      · obtain ⟨-, p1, p2⟩ := S.s.par v hv
        have l := S.s.lam _ _ p1.le p2
        rw [S.col_step D hsp hf hv, ih _ (by omega) (T.par v) rfl (by omega) (by omega), hφ v hv h1 h2]
        ring
  exact main _ z rfl le_rfl (S.s.le z)

end

/-! ### potentials -/

theorem la_step (S : TE P E root T ent) (D : Dig P E root) {z : V} (hz : z ≠ root) (x : V) :
    ind (T.lst x < T.pre z) = ind (T.lst x < T.pre (T.par z)) +
      ∑ c, (if 0 < rkk P ent (T.par z) c ∧ rkk P ent (T.par z) c < rkk P ent (T.par z) z then
        Wf T root x (T.par z) c else 0) := by
  rw [gg_a S.s (fun p c => S.rk_pos D) hz x]
  congr 1
  rw [sum_Wf S.s x (T.par z) (fun c => 0 < rkk P ent (T.par z) c ∧
    rkk P ent (T.par z) c < rkk P ent (T.par z) z), ind0 (p := T.par z ≠ root ∧ _), add_zero]
  rintro ⟨h1, ⟨h2, -⟩, -⟩
  rw [S.rk_par h1] at h2; omega

theorem hb_step (S : TE P E root T ent) {z : V} (hz : z ≠ root) (v w : V) :
    ind (An T v z ∧ 0 < rkk P ent v w ∧ rkk P ent v w < rkk P ent v (T.ch v z)) =
      ind (An T v (T.par z) ∧ 0 < rkk P ent v w ∧ rkk P ent v w < rkk P ent v (T.ch v (T.par z))) +
      ∑ c, (if 0 < rkk P ent (T.par z) c ∧ rkk P ent (T.par z) c < rkk P ent (T.par z) z then
        ind (T.par z = v ∧ c = w) else 0) := by
  rw [gg_b S.s hz v w, sum_if_one]

end BDP
