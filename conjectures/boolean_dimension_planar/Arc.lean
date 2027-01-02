import conjectures.boolean_dimension_planar.Tree

/-!
No crossing (N): the field `arc` of `STree`, from the planarity of the map.
The closed walk: root to `x` in the tree, the edge `x → y`, and back from `y` to the root.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {T : SData V}
  {ent : V → ℕ}

/-- proper ancestor -/
abbrev An (T : SData V) (a b : V) : Prop := T.pre a < T.pre b ∧ T.pre b ≤ T.lst a

/-- the tree edge `a → c` lies on the way to `x` -/
def onw (T : SData V) (root x a c : V) : Prop :=
  c ≠ root ∧ T.par c = a ∧ T.pre c ≤ T.pre x ∧ T.pre x ≤ T.lst c

noncomputable def ind (p : Prop) : ZMod 2 := if p then 1 else 0

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by unfold ind; simp [h]

theorem ind_xor {p q r : Prop} (h1 : p → (q ∧ ¬ r) ∨ (¬ q ∧ r)) (h2 : ¬ p → ¬ q ∧ ¬ r) :
    ind p = ind q + ind r := by
  unfold ind
  by_cases p <;> by_cases q <;> by_cases r <;> simp_all

theorem ite_ind (c p : Prop) [Decidable c] : (if c then ind p else 0) = ind (c ∧ p) := by
  unfold ind; by_cases c <;> by_cases p <;> simp_all

variable {rk : V → V → ℕ}

theorem STree0.par_ch (S : STree0 E rk root T) {x z : V} (h : An T x z) :
    T.ch x z ≠ root ∧ T.par (T.ch x z) = x := by
  obtain ⟨e1, a1, a2, a3⟩ := S.child x z h.1 h.2
  have hne : T.ch x z ≠ root := by
    intro e; rw [e] at a1; have := (S.top x).1; omega
  refine ⟨hne, ?_⟩
  obtain ⟨p1, p2, p3⟩ := S.par _ hne
  have l1 := S.lam x _ a1.le (by omega)
  obtain ⟨b1, b2⟩ := S.par_max hne a1 (by omega)
  by_contra q
  have b3 : T.pre x ≠ T.pre (T.par (T.ch x z)) := fun e => q (S.inj _ _ e).symm
  obtain ⟨e2, c1, c2, c3⟩ := S.child x (T.par (T.ch x z)) (by omega) b2
  have := S.ch_eq (x := x) (d := T.par (T.ch x z)) (w := z) (by omega) (by omega)
    (by have := S.lam _ _ p2.le p3; omega) h.2
  rw [this] at c2; omega

/-- the children on the way: exactly one -/
theorem sum_child (S : STree0 E rk root T) (x v : V) (C : V → Prop) :
    ∑ c, ind (C c ∧ onw T root x v c) = ind (An T v x ∧ C (T.ch v x)) := by
  have h : ∀ c, (C c ∧ onw T root x v c) → An T v x ∧ c = T.ch v x := by
    rintro c ⟨-, h1, h2, h3, h4⟩
    obtain ⟨p1, p2, p3⟩ := S.par c h1
    rw [h2] at p2 p3
    have l := S.lam v c p2.le p3
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := S.chpar c x h1 h3 h4
    rw [h2] at this; exact this.symm
  by_cases q : An T v x ∧ C (T.ch v x)
  · rw [Finset.sum_eq_single (T.ch v x)]
    · refine ind_congr ⟨fun _ => q, fun _ => ⟨q.2, ?_⟩⟩
      obtain ⟨e1, a1, a2, a3⟩ := S.child v x q.1.1 q.1.2
      obtain ⟨b1, b2⟩ := S.par_ch q.1
      exact ⟨b1, b2, a2, a3⟩
    · intro c _ hc
      unfold ind; rw [ite_eq_right]; exact fun hh => hc (h c hh).2
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · have : ind (An T v x ∧ C (T.ch v x)) = 0 := by unfold ind; rw [ite_eq_right q]
    rw [this]
    apply Finset.sum_eq_zero
    intro c _
    unfold ind; rw [ite_eq_right]
    intro hh
    obtain ⟨h1, h2⟩ := h c hh
    exact q ⟨h1, h2 ▸ hh.1⟩

theorem sum_par (x v : V) (C : V → Prop) :
    ∑ c, ind (C c ∧ onw T root x c v) =
      ind (v ≠ root ∧ C (T.par v) ∧ T.pre v ≤ T.pre x ∧ T.pre x ≤ T.lst v) := by
  rw [Finset.sum_eq_single (T.par v)]
  · refine ind_congr ?_
    unfold onw; tauto
  · intro c _ hc
    unfold ind; rw [ite_eq_right]
    rintro ⟨-, -, h, -⟩; exact hc h.symm
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem sum_edge (x y v : V) (C : V → Prop) :
    ∑ c, ind (C c ∧ v = x ∧ c = y) = ind (v = x ∧ C y) := by
  rw [Finset.sum_eq_single y]
  · refine ind_congr ?_; tauto
  · intro c _ hc
    unfold ind; rw [ite_eq_right]; tauto
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- the closed walk -/
noncomputable def clw (T : SData V) (root x y a c : V) : ZMod 2 :=
  (ind (onw T root x a c) + ind (onw T root x c a)) + (ind (onw T root y a c) + ind (onw T root y c a))
    + (ind (a = x ∧ c = y) + ind (a = y ∧ c = x))

theorem sum_clw (S : STree0 E rk root T) (x y v : V) (C : V → Prop) [DecidablePred C] :
    ∑ c, (if C c then clw T root x y v c else 0) =
      (ind (An T v x ∧ C (T.ch v x)) +
        ind (v ≠ root ∧ C (T.par v) ∧ T.pre v ≤ T.pre x ∧ T.pre x ≤ T.lst v)) +
      (ind (An T v y ∧ C (T.ch v y)) +
        ind (v ≠ root ∧ C (T.par v) ∧ T.pre v ≤ T.pre y ∧ T.pre y ≤ T.lst v)) +
      (ind (v = x ∧ C y) + ind (v = y ∧ C x)) := by
  rw [← sum_child S x v C, ← sum_child S y v C, ← sum_par x v C, ← sum_par y v C, ← sum_edge x y v C,
    ← sum_edge y x v C]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : C c
  · rw [ite_eq_left h]; unfold clw; simp only [h, true_and]
  · rw [ite_eq_right h]; simp [h, ind]

theorem clw_even (S : STree0 E rk root T) (x y v : V) : ∑ c, clw T root x y v c = 0 := by
  have h := sum_clw S x y v (fun _ => True)
  simp only [ite_true] at h
  rw [h]
  have key : ∀ x, ind (An T v x ∧ True) + ind (v ≠ root ∧ True ∧ T.pre v ≤ T.pre x ∧ T.pre x ≤ T.lst v)
      = ind (v = x) + ind (v = root) := by
    intro x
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
  rw [key, key]
  have : ∀ a b c : ZMod 2, a + b + (c + b) + (a + c) = 0 := by decide
  have h4 : ∀ x, ind (v = x ∧ True) = ind (v = x) := fun x => ind_congr (by simp)
  rw [h4, h4]; exact this _ _ _

theorem clw_symm (x y v c : V) : clw T root x y v c = clw T root x y c v := by
  unfold clw
  have e1 : ind (v = x ∧ c = y) = ind (c = y ∧ v = x) := ind_congr and_comm
  have e2 : ind (v = y ∧ c = x) = ind (c = x ∧ v = y) := ind_congr and_comm
  rw [e1, e2]; ring

/-- edges of the walk are edges of the digraph, both ends below `y` -/
theorem clw_edge (S : STree0 E rk root T) {x y v c : V} (hE : E x y) (h : clw T root x y v c ≠ 0) :
    (E v c ∨ E c v) ∧ Reach E v y := by
  have key : ∀ x a c, onw T root x a c → E a c ∧ Reach E c x := by
    rintro x a c ⟨h1, h2, h3, h4⟩
    obtain ⟨p1, p2, p3⟩ := S.par c h1
    rw [h2] at p1
    exact ⟨p1, S.reach _ _ h3 h4⟩
  have hxy : Reach E x y := Relation.ReflTransGen.single hE
  by_contra q
  apply h
  unfold clw ind
  rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
  · simp
  · rintro ⟨rfl, rfl⟩; exact q ⟨Or.inr hE, Relation.ReflTransGen.refl⟩
  · rintro ⟨rfl, rfl⟩; exact q ⟨Or.inl hE, hxy⟩
  · intro w; obtain ⟨a, b⟩ := key _ _ _ w; exact q ⟨Or.inr a, b⟩
  · intro w; obtain ⟨a, b⟩ := key _ _ _ w; exact q ⟨Or.inl a, (Relation.ReflTransGen.single a).trans b⟩
  · intro w; obtain ⟨a, b⟩ := key _ _ _ w; exact q ⟨Or.inr a, b.trans hxy⟩
  · intro w; obtain ⟨a, b⟩ := key _ _ _ w
    exact q ⟨Or.inl a, ((Relation.ReflTransGen.single a).trans b).trans hxy⟩

end BDP
