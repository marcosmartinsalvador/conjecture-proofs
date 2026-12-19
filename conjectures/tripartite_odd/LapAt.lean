import conjectures.tripartite_odd.Seeds

/-!
# The laps of the squares, and lengthened walks (PROOF.md, section 3)

`lapAt i b prev` is the lap inserted at the type `b` when the walk arrives from `prev`, for a
walk whose singleton part is `i` (`prev` in part `i`, `b` in another part). `extW i k β` is
the walk `β` of the base length with `hof k` such laps inserted after its position 1.
-/

open Finset

namespace TripartiteOdd

private theorem lapAt_len_all : ∀ i : Fin 3, ∀ b prev : Ty, tp prev = i → tp b ≠ i →
    (((lapL.getD i.val []).getD b.val []).getD prev.val []).length = 4 := by
  decide +kernel

private theorem lapAt_zero_all : ∀ i : Fin 3, ∀ b prev : Ty, tp prev = i → tp b ≠ i →
    lapAt i b prev 0 = b := by
  decide +kernel

private theorem lapAt_turn_all : ∀ i : Fin 3, ∀ b prev : Ty, tp prev = i → tp b ≠ i →
    turnB sig1 (lapAt i b prev) 4 = true := by
  decide +kernel

private theorem lapAt_first_all : ∀ i : Fin 3, ∀ b prev : Ty, tp prev = i → tp b ≠ i →
    sig1 b prev ≠ sig1 b (lapAt i b prev 1) := by
  decide +kernel

private theorem lapAt_tp_all : ∀ i : Fin 3, ∀ b prev : Ty, tp prev = i → tp b ≠ i →
    ∀ j : Fin 4, tp (lapAt i b prev j.val) ≠ i := by
  decide +kernel

private theorem lapAt_vis_all : ∀ i : Fin 3, ∀ b prev : Ty, tp prev = i → tp b ≠ i →
    ∀ x : Ty, visL (lapAt i b prev) 4 x ≤ 1 := by
  decide +kernel

private def lapRev (l : List Ty) : List Ty := [l.getD 0 0, l.getD 3 0, l.getD 2 0, l.getD 1 0]

private theorem lapAt_rev_all : ∀ i : Fin 3, ∀ b prev prev' : Ty, tp prev = i → tp prev' = i →
    tp b ≠ i →
    (((lapL.getD i.val []).getD b.val []).getD prev'.val [] =
        ((lapL.getD i.val []).getD b.val []).getD prev.val [] ∨
      ((lapL.getD i.val []).getD b.val []).getD prev'.val [] =
        lapRev (((lapL.getD i.val []).getD b.val []).getD prev.val [])) := by
  decide +kernel

private theorem lapAt_edge_swap (x y a b : Ty) : edge x y a b = edge y x a b := by
  unfold edge
  by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rw [if_pos h1, if_pos (by tauto)]
  · rw [if_neg h1, if_neg (by tauto)]

private theorem lapAt_ecnt_rev (l : List Ty) (hl : l.length = 4) (x y : Ty) :
    ecnt 4 (seqOf (lapRev l)) x y = ecnt 4 (seqOf l) x y := by
  match l, hl with
  | [a, b, c, d], _ =>
    simp only [ecnt, Finset.sum_range_succ, Finset.sum_range_zero, seqOf, lapRev]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil]
    norm_num
    rw [lapAt_edge_swap a d, lapAt_edge_swap d c, lapAt_edge_swap c b, lapAt_edge_swap b a]
    ac_rfl

private theorem lapAt_per' (i : Fin 3) (b prev : Ty) (hp : tp prev = i) (hb : tp b ≠ i) :
    Per 4 (lapAt i b prev) := by
  have := bc_seqOf_per (((lapL.getD i.val []).getD b.val []).getD prev.val [])
  rw [lapAt_len_all i b prev hp hb] at this
  exact this

section lap

variable (i : Fin 3) (b prev : Ty) (hp : tp prev = i) (hb : tp b ≠ i)

include hp hb

theorem lapAt_per : Per 4 (lapAt i b prev) := by
  exact lapAt_per' i b prev hp hb

theorem lapAt_zero : lapAt i b prev 0 = b := by
  exact lapAt_zero_all i b prev hp hb

theorem lapAt_turning : Turning tp sig1 (lapAt i b prev) := by
  exact bc_turn (lapAt_turn_all i b prev hp hb) (lapAt_per' i b prev hp hb) (by norm_num)

/-- The first step of the lap has the sign opposite to the incoming one. -/
theorem lapAt_first : sig1 b prev ≠ sig1 b (lapAt i b prev 1) := by
  exact lapAt_first_all i b prev hp hb

/-- The lap stays in the two other parts. -/
theorem lapAt_tp (j : ℕ) : tp (lapAt i b prev j) ≠ i := by
  rw [← (lapAt_per' i b prev hp hb).mod j]
  exact lapAt_tp_all i b prev hp hb ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩

theorem lapAt_vis (x : Ty) : vis 4 (lapAt i b prev) x ≤ 1 := by
  rw [← bc_visL]
  exact lapAt_vis_all i b prev hp hb x

/-- The sides of the lap do not depend on where the walk comes from. -/
theorem lapAt_ecnt (prev' : Ty) (hp' : tp prev' = i) (x y : Ty) :
    ecnt 4 (lapAt i b prev) x y = ecnt 4 (lapAt i b prev') x y := by
  have hl := lapAt_len_all i b prev hp hb
  rcases lapAt_rev_all i b prev prev' hp hp' hb with h | h
  · unfold lapAt; rw [h]
  · unfold lapAt; rw [h, lapAt_ecnt_rev _ hl]

end lap

private theorem lapAt_three (k : ℕ) : 3 ≤ 2 * k0of k + 1 := by
  unfold k0of; split_ifs <;> omega

section extw

variable (i : Fin 3) (k : ℕ) (hk : 4 ≤ k) (β : ℕ → Ty)

include hk

theorem extW_per : Per (2 * k + 1) (extW i k β) := by
  have := ext_per (2 * k0of k + 1) (hof k) β (lapAt i (β 1) (β 0))
  rw [len_eq k hk] at this
  exact this

theorem extW_zero : extW i k β 0 = β 0 := by
  exact ext_zero (hof k) β _ (lapAt_three k)

theorem extW_one : extW i k β 1 = β 1 := by
  have h3 := lapAt_three k
  have hm : 1 % (2 * k0of k + 1 + 4 * hof k) = 1 := Nat.mod_eq_of_lt (by omega)
  unfold extW ext
  rw [hm, if_pos le_rfl]

variable (hβ : Per (2 * k0of k + 1) β) (h0 : tp (β 0) = i) (h1 : tp (β 1) ≠ i)

include hβ h0 h1

/-- The inserted part: positions `1, …, 1 + 4 (hof k)` follow the lap. -/
theorem extW_lap (j : ℕ) (hj : j ≤ 4 * hof k) :
    extW i k β (1 + j) = lapAt i (β 1) (β 0) j := by
  exact ext_lap (lapAt_three k) (lapAt_zero i (β 1) (β 0) h0 h1) j hj

/-- Within one period, everything from position 1 on is found again `4 (hof k)` places
later. -/
theorem extW_shift (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * k0of k + 2) :
    extW i k β (j + 4 * hof k) = β j := by
  exact ext_shift hβ (lapAt_per i (β 1) (β 0) h0 h1) (lapAt_three k)
    (lapAt_zero i (β 1) (β 0) h0 h1) j hj hj'

theorem extW_turning (tβ : Turning tp sig1 β) : Turning tp sig1 (extW i k β) := by
  exact ext_turning hβ (lapAt_per i (β 1) (β 0) h0 h1) (lapAt_three k)
    (lapAt_zero i (β 1) (β 0) h0 h1) tβ (lapAt_turning i (β 1) (β 0) h0 h1)
    (lapAt_first i (β 1) (β 0) h0 h1)

theorem ecnt_extW (a b : Ty) :
    ecnt (2 * k + 1) (extW i k β) a b =
      ecnt (2 * k0of k + 1) β a b + hof k * ecnt 4 (lapAt i (β 1) (β 0)) a b := by
  unfold extW
  rw [← len_eq k hk]
  exact ecnt_ext hβ (lapAt_per i (β 1) (β 0) h0 h1) (lapAt_three k)
    (lapAt_zero i (β 1) (β 0) h0 h1) a b

theorem vis_extW (x : Ty) :
    vis (2 * k + 1) (extW i k β) x =
      vis (2 * k0of k + 1) β x + hof k * vis 4 (lapAt i (β 1) (β 0)) x := by
  unfold extW
  rw [← len_eq k hk]
  exact vis_ext hβ (lapAt_per i (β 1) (β 0) h0 h1) (lapAt_three k)
    (lapAt_zero i (β 1) (β 0) h0 h1) x

end extw

end TripartiteOdd
