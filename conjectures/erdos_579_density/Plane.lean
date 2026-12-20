import conjectures.erdos_579_density.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
A deterministic alternative to random sparsification.
In the full plane use the symmetric incidence relation (x-s)^2 = y+t,
allowing loops. It is regular, with codegrees at most one. On a suitable
set of ordinates it has no triangles.
-/
open Finset Classical
namespace Oct

variable {K : Type} [Field K]

def link (x y : K × K) : Prop := (x.1 - y.1)^2 = x.2 + y.2

lemma reverse_link {x y : K × K} (h : link x y) : link y x := by
  unfold link at *
  rw [sub_sq_comm, add_comm]
  exact h

lemma unique_link (two : (2 : K) ≠ 0) {x y u v : K × K} (ne : x ≠ y)
    (a : link x u) (b : link y u) (c : link x v) (d : link y v) : u = v := by
  unfold link at *
  have gap : x.1 - y.1 ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    rw [e,b] at a
    exact ne (Prod.ext e (add_right_cancel a.symm))
  have eq : 2 * (x.1-y.1) * (v.1-u.1) = 0 := by
    linear_combination a - b - c + d
  have vu := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero two gap))
  rw [vu, a] at c
  exact Prod.ext vu.symm (add_left_cancel c)

lemma triangle (two : (2 : K) ≠ 0) {x y z : K × K} {c : K} (ns : ¬IsSquare c)
    {i j k : K} (ni : i ≠ 0) (nj : j ≠ 0) (nk : k ≠ 0)
    (xi : x.2 = -c*i^2) (yj : y.2 = -c*j^2) (zk : z.2 = -c*k^2)
    (a : link x y) (b : link x z) (d : link y z) : False := by
  unfold link at *
  have xx : x.2 = (x.1-y.1)*(x.1-z.1) := by
    apply mul_left_cancel₀ two
    linear_combination -a - b + d
  have yy : y.2 = (y.1-x.1)*(y.1-z.1) := by
    apply mul_left_cancel₀ two
    linear_combination -a + b - d
  have zz : z.2 = (z.1-x.1)*(z.1-y.1) := by
    apply mul_left_cancel₀ two
    linear_combination a - b - d
  have nc : c ≠ 0 := fun h => ns (by rw [h]; exact ⟨0, by simp⟩)
  have eq : c ^ 3 * i^2 * j^2 * k^2 = ((x.1-y.1)*(x.1-z.1)*(y.1-z.1))^2 := by
    calc
      _ = -(x.2*y.2*z.2) := by rw [xi,yj,zk]; ring
      _ = _ := by rw [xx,yy,zz]; ring
  apply ns
  refine ⟨((x.1-y.1)*(x.1-z.1)*(y.1-z.1)) / (c*i*j*k), ?_⟩
  rw [← sq, div_pow, ← eq]
  field_simp

variable [Fintype K]

noncomputable def inc (x y : K × K) : ℕ := if link x y then 1 else 0

lemma regular (x : K × K) : ∑ y, inc x y = Fintype.card K := by
  rw [Fintype.sum_prod_type]
  have aux (s : K) : ∑ t : K, inc x (s,t) = 1 := by
    rw [sum_eq_single ((x.1-s)^2-x.2)]
    · exact ite_eq_left (show link x (s,(x.1-s)^2-x.2) by
        unfold link; simp)
    · intro t _ ht
      apply ite_eq_right
      intro he
      simp only [link] at he
      exact ht (by rw [he]; ring)
    · simp
  simp [aux]

lemma codegree (two : (2 : K) ≠ 0) (x y : K × K) :
    (∑ u, inc x u * inc y u) ≤ 1 + (if y = x then Fintype.card K else 0) := by
  by_cases e : y = x
  · subst y
    have b : ∀ u, inc x u * inc x u = inc x u := by intro u; unfold inc; split <;> simp
    simp [b, regular]
  rw [ite_eq_right e, add_zero]
  let S := univ.filter (fun u => link x u ∧ link y u)
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨a,b⟩ := (mem_filter.mp hu).2
    obtain ⟨c,d⟩ := (mem_filter.mp hv).2
    exact unique_link two (Ne.symm e) a b c d
  apply le_trans _ one
  unfold S
  rw [card_filter]
  apply sum_le_sum
  intro u _
  unfold inc
  by_cases a : link x u <;> by_cases b : link y u <;> simp [a,b]

lemma hole (two : (2 : K) ≠ 0) (S T : Finset (K × K))
    (miss : ∀ x ∈ S, ∀ y ∈ T, ¬link x y) :
    S.card * T.card ≤ Fintype.card K ^ 3 := by
  let p := Fintype.card K
  let D (u : K × K) := ∑ x ∈ S, inc x u
  have first : (∑ u, D u) = S.card * p := by
    unfold D
    rw [sum_comm]
    simp [regular,p]
  have second : (∑ u, D u ^ 2) ≤ S.card * (S.card + p) := by
    have row (x : K × K) (hx : x ∈ S) : (∑ u, inc x u * D u) ≤ S.card + p := by
      unfold D
      simp only [mul_sum]
      rw [sum_comm]
      apply le_trans (sum_le_sum (fun y _ => codegree two x y))
      rw [sum_add_distrib, sum_ite_eq']
      simp [hx,p]
    simp only [sq]
    calc
      _ = ∑ x ∈ S, ∑ u, inc x u * D u := by
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_mul S (fun x => inc x u) (D u)
      _ ≤ ∑ _x ∈ S, (S.card + p) := sum_le_sum row
      _ = _ := by simp
  let U := univ \ T
  have zero (u) (hu : u ∈ T) : D u = 0 :=
    sum_eq_zero fun x hx => ite_eq_right (miss x hx u hu)
  have ss : ∑ u ∈ U, D u = S.card * p := by
    rw [← first]
    apply sum_subset (subset_univ _)
    intro u h hu
    exact zero u (by by_contra ht; exact hu (mem_sdiff.mpr ⟨h, ht⟩))
  have b := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) D
  simp only [one_mul, one_pow, ss, sum_const, smul_eq_mul, mul_one] at b
  have bound : (S.card * p)^2 ≤ U.card * (S.card * (S.card + p)) :=
    b.trans (Nat.mul_le_mul_left _ ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans second))
  have eq : U.card + T.card = p ^ 2 := by
    rw [show U = univ \ T from rfl, card_sdiff_of_subset (subset_univ T),
      card_univ, Nat.sub_add_cancel (card_le_univ _), Fintype.card_prod, sq]
  by_cases pos : 0 < S.card
  · have aux : S.card * p^2 ≤ U.card * (S.card + p) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [bound]
    change S.card * T.card ≤ p^3
    nlinarith only [aux, congrArg (fun r => S.card * r) eq,
      Nat.mul_le_mul_right p (show U.card ≤ p^2 by omega)]
  · simp [Nat.eq_zero_of_not_pos pos]

end Oct
