import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import conjectures.tripartite_c7.Statement

/-! The two formulas of §2. Both start with an edge partition into closed
walks and use a bijection on copy indices at each step. The second base
walk repeats vertices, so simplicity is checked after adding indices. -/

namespace TripartiteC7

variable {a b d n m : ℕ}

def inflate : V a b d × Fin m ≃ V (a*m) (b*m) (d*m) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)))

lemma inflate_part (u : V a b d) (i : Fin m) : part (inflate (u, i)) = part u := by
  rcases u with _ | _ | _ <;> rfl

def covers (c : Fin n → Fin 7 → V a b d) :=
  ∀ u v : V a b d, part u ≠ part v →
    (Finset.univ.filter fun p : Fin n × Fin 7 =>
      (c p.1 p.2 = u ∧ c p.1 (p.2+1) = v) ∨ (c p.1 p.2 = v ∧ c p.1 (p.2+1) = u)).card = 1

def sides (f : Fin m × Fin m → Fin 7 → Fin m) (i : Fin 7) (q : Fin m × Fin m) :=
  (f q i, f q (i+1))

theorem lift_walk (c : Fin n → Fin 7 → V a b d) (f : Fin m × Fin m → Fin 7 → Fin m)
    (hc : covers c) (hp : ∀ k i, part (c k i) ≠ part (c k (i+1)))
    (hs : ∀ i, Function.Injective (sides f i))
    (hi : ∀ k q, Function.Injective fun i => (c k i, f q i)) :
    HasC7Decomposition (a*m) (b*m) (d*m) := by
  let e := (Fintype.equivFin (Fin n × Fin m × Fin m)).symm
  let C := fun k i => inflate (c (e k).1 i, f (e k).2 i)
  refine ⟨_, C, fun k i j h => hi _ _ (inflate.injective h), ?_, ?_⟩
  · intro k i
    simp only [C, inflate_part]
    exact hp _ _
  intro u v huv
  obtain ⟨⟨x, i⟩, rfl⟩ := inflate.surjective u
  obtain ⟨⟨y, j⟩, rfl⟩ := inflate.surjective v
  rw [inflate_part, inflate_part] at huv
  obtain ⟨⟨k, l⟩, hk⟩ := Finset.card_eq_one.mp (hc x y huv)
  have he := Finset.ext_iff.mp hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he
  have bij := (Fintype.bijective_iff_injective_and_card (sides f l)).mpr ⟨hs l, rfl⟩
  have proj : ∀ p : Fin (Fintype.card (Fin n × Fin m × Fin m)) × Fin 7,
      s(C p.1 p.2, C p.1 (p.2 + 1)) = s(inflate (x,i), inflate (y,j)) →
      ((e p.1).1, p.2) = (k,l) := by
    intro p h
    apply (he _).mp
    simp only [C, Sym2.eq_iff, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact h.imp (fun a => ⟨a.1.1, a.2.1⟩) (fun a => ⟨a.1.1, a.2.1⟩)
  have hxy : x ≠ y := fun h => huv (congrArg part h)
  have orient := (he (k,l)).mpr rfl
  change (c k l = x ∧ c k (l+1) = y) ∨ (c k l = y ∧ c k (l+1) = x) at orient
  rcases orient with h | h
  · obtain ⟨q,hq⟩ := bij.2 (i,j)
    change (_, _) = (_, _) at hq
    have hq' := Prod.mk.inj hq
    refine ⟨(e.symm (k,q), l), ?_, ?_⟩
    · simp [C, h.1, h.2, hq'.1, hq'.2]
    · rintro ⟨z,t⟩ hz
      obtain ⟨ha, rfl⟩ := Prod.mk.inj (proj _ hz)
      change (e z).1 = k at ha
      simp only [C, ha, h.1, h.2, Sym2.eq_iff, Equiv.apply_eq_iff_eq,
        Prod.mk.injEq, hxy, false_and, or_false] at hz
      have hh : (e z).2 = q := hs _ ((Prod.ext hz.1.2 hz.2.2).trans hq.symm)
      exact Prod.ext (e.eq_symm_apply.mpr (Prod.ext ha hh)) rfl
  · obtain ⟨q,hq⟩ := bij.2 (j,i)
    change (_, _) = (_, _) at hq
    have hq' := Prod.mk.inj hq
    refine ⟨(e.symm (k,q), l), ?_, ?_⟩
    · simp [C, h.1, h.2, hq'.1, hq'.2]
    · rintro ⟨z,t⟩ hz
      obtain ⟨ha, rfl⟩ := Prod.mk.inj (proj _ hz)
      change (e z).1 = k at ha
      simp only [C, ha, h.1, h.2, Sym2.eq_iff, Equiv.apply_eq_iff_eq,
        Prod.mk.injEq, hxy.symm, false_and, false_or] at hz
      have hh : (e z).2 = q := hs _ ((Prod.ext hz.1.2 hz.2.2).trans hq.symm)
      exact Prod.ext (e.eq_symm_apply.mpr (Prod.ext ha hh)) rfl

def c1 (i : Fin 5) : Fin 7 → V 1 5 5 :=
  ![.inl 0, .inr (.inl i), .inr (.inr i), .inr (.inl (i+1)),
    .inr (.inr (i+2)), .inr (.inl (i+4)), .inr (.inr (i+1))]

def c2 (_ : Fin 1) : Fin 7 → V 1 1 3 :=
  ![.inl 0, .inr (.inl 0), .inr (.inr 0), .inl 0, .inr (.inr 1),
    .inr (.inl 0), .inr (.inr 2)]

def f1 (q : Fin m × Fin m) : Fin 7 → Fin m :=
  ![q.1,q.2,q.1,q.2,q.1,q.2,q.1+q.2]

def f2 [NeZero m] (q : Fin m × Fin m) : Fin 7 → Fin m :=
  ![q.1,q.2,q.1+q.2,q.1+1,q.1+q.2,q.2+1,q.1+q.2]

lemma family1 (m : ℕ) (hm : 0 < m) : HasC7Decomposition m (5*m) (5*m) := by
  let : NeZero m := ⟨by omega⟩
  have h : HasC7Decomposition (1*m) (5*m) (5*m) := by
    refine lift_walk c1 f1 (by unfold covers; decide +kernel) (by decide +kernel) ?_ ?_
    · rintro i ⟨x,y⟩ ⟨z,w⟩ h
      fin_cases i <;> simp [sides, f1] at h <;> simp_all
      all_goals obtain ⟨ha,hb⟩ := h; subst_vars; simp_all
    · have inj : ∀ k, Function.Injective (c1 k) := by unfold Function.Injective; decide +kernel
      exact fun k _ _ _ h => inj k (congrArg Prod.fst h)
  simpa using h

lemma family2 (m : ℕ) (hm : 2 ≤ m) : HasC7Decomposition m m (3*m) := by
  let : NeZero m := ⟨by omega⟩
  have h : HasC7Decomposition (1*m) (1*m) (3*m) := by
    refine lift_walk c2 f2 (by unfold covers; decide +kernel) (by decide +kernel) ?_ ?_
    · rintro i ⟨x,y⟩ ⟨z,w⟩ h
      fin_cases i <;> simp [sides, f2] at h <;> simp_all
      all_goals obtain ⟨ha,hb⟩ := h; subst_vars; simp_all
    · have h1 : (1 : Fin m) ≠ 0 := by
        apply Fin.ne_of_val_ne
        rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m)]
        omega
      intro k q i j hij
      fin_cases i <;> fin_cases j <;> simp [c2, f2, h1] at hij ⊢
  simpa using h

end TripartiteC7
