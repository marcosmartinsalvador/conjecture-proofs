import conjectures.boolean_dimension_planar.Arms
import conjectures.boolean_dimension_planar.Cover
import conjectures.boolean_dimension_planar.Map

/-!
PROOF.md, C5 and C1 to C3 together: for a map with two search trees, all of whose
ports are points, the relation "a port that reaches `x` has an arm that covers `b`" has bounded cost.
-/

namespace BDP

open Classical

theorem cw_5 {M e f o p : ℕ} (h1 : e < M) (h2 : f < M) (h3 : o < M) (h4 : p < M) (h0 : 0 < p)
    (ho : o ≠ e) (ho' : o ≠ f) (hx : o ≠ p)
    (k : cw M e o < cw M e p) (k' : cw M (M - f) (M - o) < cw M (M - f) (M - p)) :
    e ≠ f ∧ cw M e f < cw M e p := by
  unfold cw at *; constructor <;> (split_ifs at * <;> omega)

universe u w

variable {V : Type u} {Y : Type w} [Fintype V] {P P' : PMap V} {E : V → V → Prop} {root : V} {T T' : SData V}
  {ent ent' : V → ℕ} {K : V → V → Prop}

theorem Mp.inn (M : Mp P P.mirror E root T T' ent ent' K) : ∀ p y o, y ≠ root → E p y → E y o →
    rkk P ent y o < rkk P ent y p → rkk P.mirror ent' y o < rkk P.mirror ent' y p →
      T.par y ≠ T'.par y ∧ rkk P ent y (T'.par y) < rkk P ent y p := by
  intro p y o hy hp ho h1 h2
  have D := M.D
  have q1 := (M.S.s.par y hy).1
  have q2 := (M.S'.s.par y hy).1
  have a1 := P.symm _ _ (D.adj _ _ q1)
  have a2 := P.symm _ _ (D.adj _ _ q2)
  have a3 := P.symm _ _ (D.adj _ _ hp)
  have a4 := D.adj _ _ ho
  have ne : ∀ x, E x y → P.pos y o ≠ P.pos y x := fun x hx e => by
    have := P.pos_inj _ _ _ a4 (P.symm _ _ (D.adj _ _ hx)) e
    rw [this] at ho; exact D.noback hx (Relation.ReflTransGen.single ho)
  have rk1' : ∀ c, rkk P.mirror ent' y c = cw P.M (ent' y) (P.M - P.pos y c) := fun _ => rfl
  have e1 := M.S.e1 y hy
  have e2 : ent' y = P.M - P.pos y (T'.par y) := M.S'.e1 y hy
  rw [rk1', rk1', e2] at h2
  unfold rkk at *
  rw [e1] at h1 ⊢
  obtain ⟨r1, r2⟩ := cw_5 (P.pos_lt _ _ a1).2 (P.pos_lt _ _ a2).2 (P.pos_lt _ _ a4).2 (P.pos_lt _ _ a3).2
    (P.pos_lt _ _ a3).1 (ne _ q1) (ne _ q2) (ne _ hp) h1 h2
  exact ⟨fun e => r1 (by rw [e]), r2⟩

/-- (AX) for the ports of the corner points -/
theorem Mp.pf0 (M : Mp P P' E root T T' ent ent' K) (κ : {e // E root e} → ℤ)
    (hκ : ∀ e f, κ e < κ f ↔ rkk P ent root e.1 < rkk P ent root f.1) (D : {x // x ≠ root} → V)
    (hD : ∀ x, IsD T T' root (D x) x.1) :
    PF (fun x (e : {e // E root e}) => Reach E e.1 (D x)) κ (fun x => - (T.pre (D x) : ℤ)) where
  inj := fun u v h => by
    have h1 := (hκ u v).not.1 (by omega)
    have h2 := (hκ v u).not.1 (by omega)
    exact Subtype.ext (M.S.s.rkinj _ _ _ u.2 v.2 (by omega))
  ax := fun x n p e q z h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [hκ, hκ] at h8
    have := M.ax0 ((hD x).self M) p.2 q.2 e.2 z.2 h1 h2 h4 h3 h5 ((hκ _ _).1 h6) ((hκ _ _).1 h7) h8
    exact ⟨this.1, by have := this.2; beta_reduce; omega⟩

/-- (AX) for the ports that come from the right -/
theorem Mp.pf1 (M : Mp P P' E root T T' ent ent' K) (κ : {e // E root e} → ℤ)
    (hκ : ∀ e f, κ e < κ f ↔ rkk P ent root e.1 < rkk P ent root f.1) (D : {x // x ≠ root} → V)
    (hD : ∀ x, IsD T T' root (D x) x.1) :
    ∃ ρ, PF (fun x (e : {e // E root e}) => Bs E root T (rkk P ent) (D x) x.1 e.1) κ ρ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ v, T.pre v ≤ N := ⟨Finset.univ.sup T.pre, fun v => Finset.le_sup (Finset.mem_univ v)⟩
  have key : ∀ n x, Lv T n x → (T.lst n : ℤ) * (N + 1) - T.pre n < (T.lst x : ℤ) * (N + 1) - T.pre x := by
    intro n x h
    have h1 := hN x
    have h2 := M.S.s.le x
    have h3 := M.S.s.lam x n
    have h5 : (0 : ℤ) ≤ T.pre n := Int.natCast_nonneg _
    rcases h with h | h
    · have h4 : (T.lst n : ℤ) + 1 ≤ T.lst x := by omega
      have := mul_le_mul_of_nonneg_right h4 (show (0 : ℤ) ≤ N + 1 by omega)
      have h6 : (T.pre x : ℤ) ≤ N := by exact_mod_cast h1
      linarith [add_mul (T.lst n : ℤ) 1 (N + 1)]
    · have h4 : (T.lst n : ℤ) ≤ T.lst x := by exact_mod_cast h3 h.1.le h.2
      have := mul_le_mul_of_nonneg_right h4 (show (0 : ℤ) ≤ N + 1 by omega)
      have h6 : (T.pre x : ℤ) < T.pre n := by exact_mod_cast h.1
      linarith
  refine ⟨fun x => (T.lst x.1 : ℤ) * (N + 1) - T.pre x.1, ?_, ?_⟩
  · intro u v h
    have h1 := (hκ u v).not.1 (by omega)
    have h2 := (hκ v u).not.1 (by omega)
    exact Subtype.ext (M.S.s.rkinj _ _ _ u.2 v.2 (by omega))
  · intro x n p e q z h1 h2 h3 h4 h5 h6 h7 h8
    rw [hκ, hκ] at h8
    have := M.ax1 (hD x) (hD n) h1 h2 h3 h5 h4 ((hκ _ _).1 h6) ((hκ _ _).1 h7) h8
    exact ⟨this.1, key _ _ this.2⟩

/-- **The arms of the ports that reach `x`** -/
theorem Mp.arms (M : Mp P P.mirror E root T T' ent ent' K) (κ _f : {e // E root e} → ℤ)
    (hκ : ∀ e f, κ e < κ f ↔ rkk P ent root e.1 < rkk P ent root f.1)
    (R : {e // E root e} → Y → Prop)
    (hR : ∀ {X : Type u} [Finite X] (S : X → {e // E root e} → Prop) (ρ : X → ℤ), PF S κ ρ →
      Cost 74 (fun x y => ∃ e, S x e ∧ R e y)) :
    Cost 222 (fun (x : {x // x ≠ root}) (y : Y) => ∃ e : {e // E root e}, Reach E e.1 x.1 ∧ R e y) := by
  have hex : ∀ x : {x // x ≠ root}, ∃ d, IsD T T' root d x.1 := fun x => M.exD x.2
  choose D hD using hex
  have F0 := M.pf0 κ hκ D hD
  obtain ⟨ρ1, F1⟩ := M.pf1 κ hκ D hD
  obtain ⟨ρ2, F2⟩ := M.symm.pf1 (fun e => - κ e) (fun e f => by
    rw [← M.rk_mirror f.2 e.2, ← hκ]; omega) D (fun x => (hD x).symm)
  have F2' := F2.neg
  simp only [neg_neg] at F2'
  refine ((hR _ _ F0).or ((hR _ _ F1).or (hR _ _ F2'))).congr fun x y => ?_
  constructor
  · rintro ⟨e, h1, h2⟩
    rcases (M.cover M.inn (hD x) e.2).1 h1 with h | h | h
    · exact Or.inl ⟨e, h, h2⟩
    · exact Or.inr (Or.inl ⟨e, h, h2⟩)
    · exact Or.inr (Or.inr ⟨e, h, h2⟩)
  · rintro (⟨e, h, h2⟩ | ⟨e, h, h2⟩ | ⟨e, h, h2⟩)
    · exact ⟨e, (M.cover M.inn (hD x) e.2).2 (Or.inl h), h2⟩
    · exact ⟨e, (M.cover M.inn (hD x) e.2).2 (Or.inr (Or.inl h)), h2⟩
    · exact ⟨e, (M.cover M.inn (hD x) e.2).2 (Or.inr (Or.inr h)), h2⟩

end BDP
