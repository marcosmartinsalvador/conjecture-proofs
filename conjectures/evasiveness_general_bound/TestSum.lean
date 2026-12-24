import conjectures.evasiveness_general_bound.Bits

/-!
# From Oliver's sum over sets of orbits to the sum over the list `unions`
-/

namespace Evasive.Fin20

/-- The elements whose class is in the mask. -/
def pick {D : Type} [Fintype D] (κ : D → ℕ) (M : ℕ) : Finset D :=
  Finset.univ.filter (fun e => M.testBit (κ e) = true)

theorem mem_pick {D : Type} [Fintype D] (κ : D → ℕ) (M : ℕ) (e : D) :
    e ∈ pick κ M ↔ M.testBit (κ e) = true := by simp [pick]

theorem pick_zero {D : Type} [Fintype D] (κ : D → ℕ) : pick κ 0 = ∅ := by
  ext e; simp [mem_pick]

theorem pick_or {D : Type} [Fintype D] [DecidableEq D] (κ : D → ℕ) (M N : ℕ) :
    pick κ (M ||| N) = pick κ M ∪ pick κ N := by
  ext e; simp [mem_pick, Nat.testBit_or]

open Classical in
theorem sum_powerset_unions {D : Type} [Fintype D] [DecidableEq D] (κ : D → ℕ)
    (g : Finset D → Prop) :
    ∀ (L : List ℕ), (L.map (pick κ)).Nodup → ∀ (U : Finset D) (c : ℤ),
      ∑ W ∈ (L.map (pick κ)).toFinset.powerset,
        (if g (U ∪ W.biUnion id) then (0 : ℤ) else c * (-1) ^ W.card) =
      ((unions L).map (fun q => if g (U ∪ pick κ q.2) then (0 : ℤ) else c * q.1)).sum
  | [], _, U, c => by simp [unions, pick_zero]
  | o :: os, hnd, U, c => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hno : pick κ o ∉ (os.map (pick κ)).toFinset := by
      rw [List.mem_toFinset]; exact hnd.1
    rw [List.map_cons, List.toFinset_cons, Finset.sum_powerset_insert hno,
      sum_powerset_unions κ g os hnd.2 U c]
    have h2 : ∑ W ∈ (os.map (pick κ)).toFinset.powerset,
        (if g (U ∪ (insert (pick κ o) W).biUnion id) then (0 : ℤ)
          else c * (-1) ^ (insert (pick κ o) W).card) =
        ∑ W ∈ (os.map (pick κ)).toFinset.powerset,
        (if g ((U ∪ pick κ o) ∪ W.biUnion id) then (0 : ℤ) else (-c) * (-1) ^ W.card) := by
      refine Finset.sum_congr rfl fun W hW => ?_
      have hn : pick κ o ∉ W := fun h => hno (Finset.mem_powerset.mp hW h)
      rw [Finset.card_insert_of_notMem hn, Finset.biUnion_insert, id, ← Finset.union_assoc,
        pow_succ]
      congr 1
      ring
    rw [h2, sum_powerset_unions κ g os hnd.2 (U ∪ pick κ o) (-c)]
    simp only [unions, List.map_append, List.sum_append, List.map_map]
    congr 2
    apply List.map_congr_left
    intro q _
    simp only [Function.comp, pick_or]
    rw [Finset.union_comm (pick κ q.2), ← Finset.union_assoc]
    congr 1
    ring

/-- The unions of a list of masks inside `D` lie in `D`. -/
theorem unions_sub (D : ℕ) : ∀ (L : List ℕ), (∀ M ∈ L, M &&& D = M) →
    ∀ q ∈ unions L, q.2 &&& D = q.2
  | [], _, q, hq => by
    simp only [unions, List.mem_singleton] at hq
    subst hq; simp
  | o :: os, h, q, hq => by
    have ih := unions_sub D os (fun M hM => h M (List.mem_cons_of_mem _ hM))
    simp only [unions, List.mem_append, List.mem_map] at hq
    rcases hq with hq | ⟨q', hq', rfl⟩
    · exact ih q hq
    · show (q'.2 ||| o) &&& D = q'.2 ||| o
      rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm D, Nat.and_comm D, ih q' hq',
        h o List.mem_cons_self]

/-- `weight2` as a sum. -/
theorem weight2_eq (D : ℕ) :
    weight2 D = ∑ j ∈ Finset.range 20, if D.testBit j then (if j < 12 then 1 else 2) else 0 := by
  have h : ∀ (l : List ℕ) (w : ℕ),
      l.foldl (fun w j => if D.testBit j then w + (if j < 12 then 1 else 2) else w) w =
      w + (l.map (fun j => if D.testBit j then (if j < 12 then 1 else 2) else 0)).sum := by
    intro l
    induction l with
    | nil => intro w; simp
    | cons a l ih =>
      intro w
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      split_ifs <;> omega
  unfold weight2
  rw [h, zero_add]
  rfl

/-- The classes of an orbit. -/
theorem testBit_orbit (g : List ℕ) (j k : ℕ) : (orbit g j).testBit k = true ↔
    (k = j ∨ k = classImg g j ∨ k = classImg g (classImg g j) ∨
      k = classImg g (classImg g (classImg g j))) := by
  simp only [orbit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, or_assoc]
  rw [@eq_comm _ k j, @eq_comm _ k (classImg g j), @eq_comm _ k (classImg g (classImg g j)),
    @eq_comm _ k (classImg g (classImg g (classImg g j)))]

theorem orbit_classImg : ∀ g ∈ syms, ∀ j ≤ 20, orbit g (classImg g j) = orbit g j := by
  decide +kernel

theorem act_bits {g : List ℕ} (hg : g ∈ syms) {S : ℕ} (h : act g S = S) :
    ∀ j ≤ 20, S.testBit (classImg g j) = S.testBit j := by
  intro j hj
  rcases Nat.lt_or_ge j 20 with hj' | hj'
  · conv_lhs => rw [← h]
    exact act_testBit_img hg S hj'
  · have : j = 20 := by omega
    subst this
    rfl

end Evasive.Fin20
