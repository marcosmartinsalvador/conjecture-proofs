import conjectures.tight_triples_lift.Laps
import conjectures.tight_triples_lift.Pairs

/-!
# Doubling: `H(m)` implies `H(2m)` for `m ≥ 6`

The new orders are the lap orders with two laps (four binary forms for each old order) and
the `m - 1` doubled rings.
-/

namespace TightLift

private theorem double_choose (n : ℕ) : 6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
  have := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  simp [Nat.descFactorial, Nat.factorial] at this
  rw [← this]; ring

private theorem double_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private theorem double_pair (q : ℕ) (hq : 2 ≤ q) (u v w : Fin (q + 1) × ZMod 2)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hg : u.1 = v.1) :
    ∃ s < q, ∃ p, ({u, v, w} : Finset _) = win (pairOrder q s) p := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  simp only at hg
  subst hg
  have huv2 : u2 ≠ v2 := fun h => huv (by rw [h])
  have hPS : u1 ≠ w1 := by
    intro h
    subst h
    have h1 : u2 ≠ w2 := fun h => huw (by rw [h])
    have h2 : v2 ≠ w2 := fun h => hvw (by rw [h])
    rcases double_two u2 with rfl | rfl <;> rcases double_two v2 with rfl | rfl <;>
      rcases double_two w2 with rfl | rfl <;> simp_all
  obtain ⟨s, hs, p, hp⟩ := pair_cover q hq u1 w1 hPS w2
  refine ⟨s, hs, p, ?_⟩
  rw [hp]
  rcases double_two u2 with rfl | rfl <;> rcases double_two v2 with rfl | rfl
  · exact absurd rfl huv2
  · rfl
  · ext a; simp; tauto
  · exact absurd rfl huv2

theorem tight_double (m : ℕ) (hm : 6 ≤ m) [NeZero m] [NeZero (2 * m)] (h : Tight m) :
    Tight (2 * m) := by
  obtain ⟨M, old, hham, hcnt, hcov⟩ := cover_of_tight m (by omega) h
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hq : 5 ≤ q := by omega
  let ord : (Fin M × Fin 4) ⊕ Fin q → ℕ → Fin (q + 1) × ZMod 2
    | Sum.inl (i, a) => lapOrder (q + 1) 2 (old i) (fun x => phi2 a (digit (q + 1) x))
    | Sum.inr s => pairOrder q s.val
  refine tight_of_cover (2 * (q + 1)) (by omega) (by simp [ZMod.card, mul_comm]) ord
    ?_ ?_ ?_
  · rintro (⟨i, a⟩ | s)
    · exact lapOrder_ham (q + 1) 2 (by omega) (old i) (hham i) _
    · exact pairOrder_ham q s.val (by omega)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    obtain ⟨j, rfl⟩ : ∃ j, q = j + 5 := ⟨q - 5, by omega⟩
    have hA := double_choose (j + 4)
    have hB := double_choose (2 * (j + 5 + 1) - 2)
    have e2 : 2 * (j + 5 + 1) - 2 + 2 = 2 * (j + 5 + 1) := by omega
    rw [e2] at hB
    have e1 : j + 4 + 2 = j + 5 + 1 := by omega
    rw [e1] at hA
    have h6M : 6 * M = (j + 5) * (j + 4) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < j + 5 + 1 by omega)
      rw [show (j + 5 + 1) * (6 * M) = 6 * (M * (j + 5 + 1)) by ring, hcnt, hA]
      ring
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 6 by norm_num)
    rw [hB]
    have f2 : 2 * (j + 5 + 1) - 2 + 1 = 2 * j + 11 := by omega
    have f3 : 2 * (j + 5 + 1) - 2 = 2 * j + 10 := by omega
    rw [f2, f3]
    have : 6 * ((M * 4 + (j + 5)) * (2 * (j + 5 + 1)))
        = (4 * (6 * M) + 6 * (j + 5)) * (2 * (j + 5 + 1)) := by ring
    rw [this, h6M]; ring
  · intro T hT
    by_cases hinj : ∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 → u = v
    · obtain ⟨i, a, p, hp⟩ := three_cover (q + 1) 2 (by omega) old
        (fun i j => (hham i).1 j) hcov phi2 solving_two T hT hinj
      exact ⟨Sum.inl (i, a), p, hp⟩
    · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT
      have key : x.1 = y.1 ∨ x.1 = z.1 ∨ y.1 = z.1 := by
        by_contra hne
        push Not at hne
        apply hinj
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | rfl | (exfalso; tauto)
      rcases key with h1 | h1 | h1
      · obtain ⟨s, hs, pos, hw⟩ := double_pair q (by omega) x y z hxy hxz hyz h1
        exact ⟨Sum.inr ⟨s, hs⟩, pos, hw⟩
      · obtain ⟨s, hs, pos, hw⟩ := double_pair q (by omega) x z y hxz hxy (Ne.symm hyz) h1
        refine ⟨Sum.inr ⟨s, hs⟩, pos, ?_⟩
        rw [← hw]; ext a; simp; tauto
      · obtain ⟨s, hs, pos, hw⟩ := double_pair q (by omega) y z x hyz (Ne.symm hxy)
          (Ne.symm hxz) h1
        refine ⟨Sum.inr ⟨s, hs⟩, pos, ?_⟩
        rw [← hw]; ext a; simp; tauto

end TightLift
