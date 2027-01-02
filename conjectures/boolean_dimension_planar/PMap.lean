import conjectures.boolean_dimension_planar.OneSource

/-!
Plane maps without drawings: the neighbours of every vertex in clockwise order (`pos`, counted from a
fixed direction), and one fact that says that there are no crossings (`planar`):
for a set `F` of edges that is even at every vertex, the corners of the map can be coloured with 0 and 1
so that the colour changes exactly when one steps over an edge of `F`.
-/

namespace BDP

open Classical

structure PMap (V : Type*) [Fintype V] where
  adj : V → V → Prop
  symm : ∀ v c, adj v c → adj c v
  M : ℕ
  pos : V → V → ℕ
  pos_lt : ∀ v c, adj v c → 0 < pos v c ∧ pos v c < M
  pos_inj : ∀ v c d, adj v c → adj v d → pos v c = pos v d → c = d
  planar : ∀ F : V → V → ZMod 2, (∀ v c, F v c = F c v) → (∀ v c, ¬ adj v c → F v c = 0) →
    (∀ v, ∑ c, F v c = 0) → ∃ base : V → ZMod 2, ∀ v c, adj v c →
      base v + ∑ d, (if pos v d < pos v c then F v d else 0) =
        base c + ∑ d, (if pos c d ≤ pos c v then F c d else 0)

/-- clockwise distance from position `e` to position `p` -/
def cw (M e p : ℕ) : ℕ := if e ≤ p then p - e else p + M - e

theorem cw_inj {M e p q : ℕ} (he : e < M) (hp : p < M) (hq : q < M) (h : cw M e p = cw M e q) : p = q := by
  unfold cw at h; split_ifs at h <;> omega

/-- the mirror image -/
noncomputable def PMap.mirror {V : Type*} [Fintype V] (P : PMap V) : PMap V where
  adj := P.adj
  symm := P.symm
  M := P.M
  pos := fun v c => P.M - P.pos v c
  pos_lt := fun v c h => by have := P.pos_lt v c h; omega
  pos_inj := fun v c d h h' e => by
    have := P.pos_lt v c h; have := P.pos_lt v d h'
    exact P.pos_inj v c d h h' (by omega)
  planar := by
    intro F h1 h2 h3
    obtain ⟨base, hb⟩ := P.planar F h1 h2 h3
    refine ⟨base, fun v c h => ?_⟩
    have l1 := P.pos_lt v c h
    have l2 := P.pos_lt c v (P.symm v c h)
    have e1 : ∑ d, (if P.M - P.pos v d < P.M - P.pos v c then F v d else 0)
        = ∑ d, (if P.pos v d < P.pos v c then F v d else 0) + F v c := by
      have : ∑ d, (if P.M - P.pos v d < P.M - P.pos v c then F v d else 0)
          + (∑ d, (if P.pos v d < P.pos v c then F v d else 0) + F v c) = ∑ d, F v d := by
        have e0 : F v c = ∑ d, if d = c then F v d else 0 := by simp
        rw [e0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : P.adj v d
        · have l3 := P.pos_lt v d hd
          by_cases hc : d = c
          · subst hc; simp
          · have : P.pos v d ≠ P.pos v c := fun e => hc (P.pos_inj v d c hd h e)
            rcases Nat.lt_or_ge (P.pos v d) (P.pos v c) with q | q
            · rw [ite_eq_right (by omega), ite_eq_left q, ite_eq_right hc]; ring
            · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right hc]; ring
        · simp [h2 v d hd]
      rw [h3] at this
      exact (CharTwo.add_eq_zero).1 this
    have e2 : ∑ d, (if P.M - P.pos c d ≤ P.M - P.pos c v then F c d else 0)
        = ∑ d, (if P.pos c d ≤ P.pos c v then F c d else 0) + F v c := by
      have : ∑ d, (if P.M - P.pos c d ≤ P.M - P.pos c v then F c d else 0)
          + (∑ d, (if P.pos c d ≤ P.pos c v then F c d else 0) + F v c) = ∑ d, F c d + (F c v + F v c) := by
        rw [← add_assoc, ← add_assoc]
        congr 1
        have e0 : F c v = ∑ d, if d = v then F c d else 0 := by simp
        rw [e0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : P.adj c d
        · have l3 := P.pos_lt c d hd
          by_cases hc : d = v
          · subst hc; simp
          · have : P.pos c d ≠ P.pos c v := fun e => hc (P.pos_inj c d v hd (P.symm v c h) e)
            rcases Nat.lt_or_ge (P.pos c d) (P.pos c v) with q | q
            · rw [ite_eq_right (by omega), ite_eq_left q.le, ite_eq_right hc]; ring
            · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right hc]; try ring
        · simp [h2 c d hd]
      rw [h3, h1 c v, CharTwo.add_self_eq_zero, add_zero] at this
      exact (CharTwo.add_eq_zero).1 this
    rw [e1, e2, ← add_assoc, ← add_assoc, hb v c h]

end BDP
