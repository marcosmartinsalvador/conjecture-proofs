import conjectures.tight_triples_lift.Laps
import conjectures.tight_triples_lift.Walecki
import conjectures.tight_triples_lift.RingCover

/-!
# Sevenfold: `H(t)` implies `H(7t)` for odd `t ≥ 7`

The new orders are the lap orders with seven laps (49 quadratics for each old order), the
42 orders of each of the `(t-1)/2` rings, and five more on the first ring.
-/

namespace TightLift

private theorem seven_choose (n : ℕ) : 6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
  have := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  simp [Nat.descFactorial, Nat.factorial] at this
  rw [← this]; ring

/-- A dummy template used as a default. -/
private def seven_dflt : Template := ⟨[], [], 1⟩

/-- The orders of the rings. -/
private def seven_ringOrd (k : ℕ) :
    (Fin k × Fin 6 × ZMod 7) ⊕ Fin 5 → ℕ → Fin (2 * k + 1) × ZMod 7
  | Sum.inl (b, r, c) =>
      tmplOrder (2 * k + 1) (ringSeq (2 * k) b.val)
        ((rows (decide (b.val = 0))).getD r.val (seven_dflt, 0)).1
        ((rows (decide (b.val = 0))).getD r.val (seven_dflt, 0)).2 c
  | Sum.inr i => tmplOrder (2 * k + 1) (ringSeq (2 * k) 0) (singles.getD i.val seven_dflt) 0 0

private theorem seven_rows_len (sp : Bool) : (rows sp).length = 6 := by
  cases sp <;> rfl

private theorem seven_allowed (k : ℕ) (b : Fin k) (τ : Template) (s c : ZMod 7)
    (h : Allowed (decide (b.val = 0)) τ s c) :
    ∃ x, seven_ringOrd k x = tmplOrder (2 * k + 1) (ringSeq (2 * k) b.val) τ s c := by
  rcases h with h | ⟨hsp, hτ, hs, hc⟩
  · obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.mp h
    have hr6 : r < 6 := by rw [seven_rows_len] at hr; exact hr
    refine ⟨Sum.inl (b, ⟨r, hr6⟩, c), ?_⟩
    simp only [seven_ringOrd]
    rw [List.getD_eq_getElem _ _ hr, he]
  · have hb : b.val = 0 := by simpa using hsp
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hτ
    have hi5 : i < 5 := by simpa [singles] using hi
    refine ⟨Sum.inr ⟨i, hi5⟩, ?_⟩
    simp only [seven_ringOrd]
    rw [List.getD_eq_getElem _ _ hi, he, hb, hs, hc]

private theorem seven_edge (k : ℕ) (hk : 3 ≤ k) (b : Fin k) (I : ℕ)
    (e0 e1 e2 : ℕ) (y0 y1 y2 : ZMod 7) (he0 : e0 ≤ 1) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1)
    (h01 : (e0, y0) ≠ (e1, y1)) (h12 : (e1, y1) ≠ (e2, y2)) (h02 : (e0, y0) ≠ (e2, y2))
    (hv : if decide (b.val = 0) = true then ¬(e0 = 1 ∧ e1 = 1 ∧ e2 = 1)
      else ¬(e0 = e1 ∧ e1 = e2)) :
    ∃ x pos, win (seven_ringOrd k x) pos =
      {(ringSeq (2 * k) b.val (I + e0), y0), (ringSeq (2 * k) b.val (I + e1), y1),
        (ringSeq (2 * k) b.val (I + e2), y2)} := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hper := (ringSeq_ham (2 * k) b.val (by omega)).1
  obtain ⟨τ, s, c, hA, pos, hw⟩ := ring_cover (2 * k + 1) hodd (by omega)
    (ringSeq (2 * k) b.val) hper (decide (b.val = 0)) I e0 e1 e2 y0 y1 y2 he0 he1 he2
    h01 h12 h02 hv
  obtain ⟨x, hx⟩ := seven_allowed k b τ s c hA
  exact ⟨x, pos, by rw [hx]; exact hw⟩

/-- Three distinct vertices, two of them in one group, lie in a window of a ring order. -/
private theorem seven_pair (k : ℕ) (hk : 3 ≤ k) (u v w : Fin (2 * k + 1) × ZMod 7)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hg : u.1 = v.1) :
    ∃ x pos, ({u, v, w} : Finset _) = win (seven_ringOrd k x) pos := by
  have huv2 : u.2 ≠ v.2 := fun h => huv (Prod.ext hg h)
  by_cases hw : w.1 = u.1
  · obtain ⟨I, hI⟩ := ring_vertex (2 * k) 0 (by omega) u.1
    have huw2 : u.2 ≠ w.2 := fun h => huw (Prod.ext hw.symm h)
    have hvw2 : v.2 ≠ w.2 := fun h => hvw (Prod.ext (hg ▸ hw.symm) h)
    obtain ⟨x, pos, h⟩ := seven_edge k hk ⟨0, by omega⟩ I 0 0 0 u.2 v.2 w.2
      (by omega) (by omega) (by omega)
      (by simpa using huv2) (by simpa using hvw2) (by simpa using huw2) (by simp)
    refine ⟨x, pos, ?_⟩
    rw [h]
    simp only [Nat.add_zero, hI]
    rw [show ((u.1, v.2) : _ × _) = v from Prod.ext hg rfl,
      show ((u.1, w.2) : _ × _) = w from Prod.ext hw.symm rfl]
  · obtain ⟨b, hb, I, hI⟩ := ring_edge k (by omega) u.1 w.1 (fun h => hw h.symm)
    rcases hI with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · obtain ⟨x, pos, h⟩ := seven_edge k hk ⟨b, hb⟩ I 0 0 1 u.2 v.2 w.2
        (by omega) (by omega) (by omega)
        (by simpa using huv2) (by simp) (by simp) (by split <;> simp)
      refine ⟨x, pos, ?_⟩
      rw [h]
      simp only [Nat.add_zero, h0, h1]
      rw [show ((u.1, v.2) : _ × _) = v from Prod.ext hg rfl]
    · obtain ⟨x, pos, h⟩ := seven_edge k hk ⟨b, hb⟩ I 1 1 0 u.2 v.2 w.2
        (by omega) (by omega) (by omega)
        (by simpa using huv2) (by simp) (by simp) (by split <;> simp)
      refine ⟨x, pos, ?_⟩
      rw [h]
      simp only [Nat.add_zero, h0, h1]
      rw [show ((u.1, v.2) : _ × _) = v from Prod.ext hg rfl]

theorem tight_seven (t : ℕ) (ht : Odd t) (h7 : 7 ≤ t) [NeZero t] [NeZero (7 * t)]
    (h : Tight t) : Tight (7 * t) := by
  obtain ⟨M, old, hham, hcnt, hcov⟩ := cover_of_tight t (by omega) h
  obtain ⟨k, rfl⟩ := ht
  have hk : 3 ≤ k := by omega
  let ord : (Fin M × (ZMod 7 × ZMod 7)) ⊕ ((Fin k × Fin 6 × ZMod 7) ⊕ Fin 5) →
      ℕ → Fin (2 * k + 1) × ZMod 7
    | Sum.inl (i, ab) => lapOrder (2 * k + 1) 7 (old i) (fun x => phi7 ab (digit (2 * k + 1) x))
    | Sum.inr x => seven_ringOrd k x
  refine tight_of_cover (7 * (2 * k + 1)) (by omega) (by simp [ZMod.card, mul_comm]) ord
    ?_ ?_ ?_
  · rintro (⟨i, ab⟩ | (⟨b, r, c⟩ | i))
    · exact lapOrder_ham (2 * k + 1) 7 (by omega) (old i) (hham i) _
    · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      have hr : r.val < (rows (decide (b.val = 0))).length := by
        rw [seven_rows_len]; exact r.isLt
      refine tmplOrder_ham (2 * k + 1) hodd _ (ringSeq_ham (2 * k) b.val (by omega)) _ ?_ _ _
      rw [List.getD_eq_getElem _ _ hr]
      exact rows_good _ _ (List.getElem_mem hr)
    · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      have hi : i.val < singles.length := by simp [singles]
      refine tmplOrder_ham (2 * k + 1) hodd _ (ringSeq_ham (2 * k) 0 (by omega)) _ ?_ _ _
      show (singles.getD i.val seven_dflt).Good
      rw [List.getD_eq_getElem _ _ hi]
      exact singles_good _ (List.getElem_mem hi)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hA := seven_choose (2 * (j + 3) - 1)
    have hB := seven_choose (7 * (2 * (j + 3) + 1) - 2)
    have e1 : 2 * (j + 3) - 1 + 2 = 2 * (j + 3) + 1 := by omega
    have e2 : 7 * (2 * (j + 3) + 1) - 2 + 2 = 7 * (2 * (j + 3) + 1) := by omega
    rw [e1] at hA
    rw [e2] at hB
    have h6M : 6 * M = (2 * (j + 3)) * (2 * (j + 3) - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (j + 3) + 1 by omega)
      rw [show (2 * (j + 3) + 1) * (6 * M) = 6 * (M * (2 * (j + 3) + 1)) by ring, hcnt, hA]
      have : 2 * (j + 3) - 1 + 1 = 2 * (j + 3) := by omega
      rw [this]; ring
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 6 by norm_num)
    rw [hB]
    have f1 : 2 * (j + 3) - 1 = 2 * j + 5 := by omega
    have f2 : 7 * (2 * (j + 3) + 1) - 2 + 1 = 14 * j + 48 := by omega
    have f3 : 7 * (2 * (j + 3) + 1) - 2 = 14 * j + 47 := by omega
    rw [f1] at h6M
    rw [f2, f3]
    have : 6 * ((M * (7 * 7) + ((j + 3) * (6 * 7) + 5)) * (7 * (2 * (j + 3) + 1)))
        = (49 * (6 * M) + 6 * ((j + 3) * 42 + 5)) * (7 * (2 * (j + 3) + 1)) := by ring
    rw [this, h6M]; ring
  · intro T hT
    by_cases hinj : ∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 → u = v
    · obtain ⟨i, ab, p, hp⟩ := three_cover (2 * k + 1) 7 (by omega) old
        (fun i j => (hham i).1 j) hcov phi7 solving_seven T hT hinj
      exact ⟨Sum.inl (i, ab), p, hp⟩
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
      · obtain ⟨x', pos, hw⟩ := seven_pair k hk x y z hxy hxz hyz h1
        exact ⟨Sum.inr x', pos, hw⟩
      · obtain ⟨x', pos, hw⟩ := seven_pair k hk x z y hxz hxy (Ne.symm hyz) h1
        refine ⟨Sum.inr x', pos, ?_⟩
        rw [← hw]; ext a; simp; tauto
      · obtain ⟨x', pos, hw⟩ := seven_pair k hk y z x hyz (Ne.symm hxy) (Ne.symm hxz) h1
        refine ⟨Sum.inr x', pos, ?_⟩
        rw [← hw]; ext a; simp; tauto

end TightLift
