import conjectures.tripartite_odd.Tables
import conjectures.tripartite_odd.LiftP

/-!
# Moving one unit along a tree edge of a link (PROOF.md, section 4)
-/

open Finset

namespace TripartiteOdd

/-- Three consecutive types of a walk. -/
def fo_tri (β : ℕ → Ty) (st : ℕ) (a b c : Ty) : Bool :=
  β st == a && β (st + 1) == b && β (st + 2) == c

/-- The witness test for one tree edge, read from the lists. -/
def fo_okUV (k0 : ℕ) (u v : Ty) : Bool :=
  let p := par0 k0 u v
  let x := wit0 k0 u v
  let lA := if k0 = 4 then tabAL4 else tabAL5
  let lR := if k0 = 4 then tabArL4 else tabArL5
  let fo_or : (ℕ → Ty) → Bool := fun β =>
    fo_tri β x.2.2.1 v u p || fo_tri β x.2.2.1 p u v
  decide (x.2.1 < 64) && decide (1 ≤ x.2.2.1) && decide (x.2.2.1 ≤ 2 * k0) &&
    (tp p != tp u) &&
    ((x.1 == 0 && fo_or (seqOf (lA.getD x.2.1 []))) ||
      (x.1 == 1 && fo_or (seqOf (lR.getD x.2.1 []))))

def fo_ok (k0 : ℕ) : Bool :=
  (List.finRange 12).all fun u => (List.finRange 12).all fun v =>
    tp v == tp u || par0 k0 u v == v || fo_okUV k0 u v

theorem fo_ok4 : fo_ok 4 = true := by decide +kernel

theorem fo_ok5 : fo_ok 5 = true := by decide +kernel

private lemma fo_sound (k0 : ℕ) (hok : fo_ok k0 = true) (u v : Ty) (hu : tp v ≠ tp u)
    (hne : par0 k0 u v ≠ v) :
    ∃ (wi : Fin 64) (st : ℕ) (β : ℕ → Ty), (β = tabA0 k0 wi ∨ β = tabAr0 k0 wi) ∧
      1 ≤ st ∧ st ≤ 2 * k0 ∧ tp (par0 k0 u v) ≠ tp u ∧
      ((β st = v ∧ β (st + 1) = u ∧ β (st + 2) = par0 k0 u v) ∨
        (β st = par0 k0 u v ∧ β (st + 1) = u ∧ β (st + 2) = v)) := by
  simp only [fo_ok, List.all_eq_true, List.mem_finRange, forall_const] at hok
  have h := hok u v
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact absurd h hu
  · exact absurd h hne
  simp only [fo_okUV, fo_tri, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hwi, h1⟩, h2⟩, hp⟩, hc⟩ := h
  rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
  · refine ⟨⟨_, hwi⟩, _, tabA0 k0 ⟨_, hwi⟩, Or.inl rfl, h1, h2, hp, ?_⟩
    have e : tabA0 k0 ⟨_, hwi⟩ =
        seqOf ((if k0 = 4 then tabAL4 else tabAL5).getD (wit0 k0 u v).2.1 []) := rfl
    rw [e]
    exact hc.imp (fun h => ⟨h.1.1, h.1.2, h.2⟩) (fun h => ⟨h.1.1, h.1.2, h.2⟩)
  · refine ⟨⟨_, hwi⟩, _, tabAr0 k0 ⟨_, hwi⟩, Or.inr rfl, h1, h2, hp, ?_⟩
    have e : tabAr0 k0 ⟨_, hwi⟩ =
        seqOf ((if k0 = 4 then tabArL4 else tabArL5).getD (wit0 k0 u v).2.1 []) := rfl
    rw [e]
    exact hc.imp (fun h => ⟨h.1.1, h.1.2, h.2⟩) (fun h => ⟨h.1.1, h.1.2, h.2⟩)

/-- The base walks have length `2 k0 + 1`, start in part 0 and leave it at position 1. -/
def fo_bw (k0 : ℕ) (L : List (List Ty)) : Bool :=
  (List.range 64).all fun i => (L.getD i []).length == 2 * k0 + 1 &&
    tp (seqOf (L.getD i []) 0) == 0 && tp (seqOf (L.getD i []) 1) != 0

theorem fo_bwA4 : fo_bw 4 tabAL4 = true := by decide +kernel
theorem fo_bwA5 : fo_bw 5 tabAL5 = true := by decide +kernel
theorem fo_bwR4 : fo_bw 4 tabArL4 = true := by decide +kernel
theorem fo_bwR5 : fo_bw 5 tabArL5 = true := by decide +kernel

private lemma fo_base (k0 : ℕ) (L : List (List Ty)) (hL : fo_bw k0 L = true) (wi : Fin 64) :
    Per (2 * k0 + 1) (seqOf (L.getD wi.val [])) ∧ tp (seqOf (L.getD wi.val []) 0) = 0 ∧
      tp (seqOf (L.getD wi.val []) 1) ≠ 0 := by
  simp only [fo_bw, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at hL
  obtain ⟨⟨hl, h0⟩, h1⟩ := hL wi.val wi.isLt
  have hp := bc_seqOf_per (L.getD wi.val [])
  rw [hl] at hp
  exact ⟨hp, h0, h1⟩

private lemma fo_baseA (k0 : ℕ) (hk0 : k0 = 4 ∨ k0 = 5) (wi : Fin 64) :
    Per (2 * k0 + 1) (tabA0 k0 wi) ∧ tp (tabA0 k0 wi 0) = 0 ∧ tp (tabA0 k0 wi 1) ≠ 0 := by
  rcases hk0 with rfl | rfl
  · exact fo_base 4 _ fo_bwA4 wi
  · exact fo_base 5 _ fo_bwA5 wi

private lemma fo_baseR (k0 : ℕ) (hk0 : k0 = 4 ∨ k0 = 5) (wi : Fin 64) :
    Per (2 * k0 + 1) (tabAr0 k0 wi) ∧ tp (tabAr0 k0 wi 0) = 0 ∧ tp (tabAr0 k0 wi 1) ≠ 0 := by
  rcases hk0 with rfl | rfl
  · exact fo_base 4 _ fo_bwR4 wi
  · exact fo_base 5 _ fo_bwR5 wi

/-- The two lifts of `lift_prescribed` as the two words of `Gen`. -/
private lemma fo_gen (k : ℕ) (hk : 1 ≤ k) (e : ℕ → Ty) (he : Per (2 * k + 1) e)
    (hv : ∀ x, vis (2 * k + 1) e x ≤ k) (hW : ∀ w, IsLift (k + 1) (2 * k + 1) e w → WA k w)
    (J : ℕ) (cv cw j : ZMod (k + 1)) (hj : j ≠ 0)
    (h1 : e J ≠ e (J + 1)) (h2 : e (J + 1) ≠ e (J + 2)) (h3 : e J ≠ e (J + 2)) :
    Gen (2 * k + 1) (WA k) 2
      (fun a b => eU (e (J + 1), j) (e J, cv) a b + eU (e (J + 1), j) (e (J + 2), cw) a b
          - eU (e (J + 1), (0 : ZMod (k + 1))) (e J, cv) a b
          - eU (e (J + 1), (0 : ZMod (k + 1))) (e (J + 2), cw) a b) := by
  obtain ⟨wp, wm, hp, hm, hd⟩ := lift_prescribed (m := k + 1) (L := 2 * k + 1) e he
    (by omega) (fun x => by have := hv x; omega) J cv cw j hj h1 h2 h3
  refine ⟨[wp], [wm], ?_, ?_, by simp, ?_⟩
  · intro w hw; rw [List.mem_singleton] at hw; subst hw; exact hW _ hp
  · intro w hw; rw [List.mem_singleton] at hw; subst hw; exact hW _ hm
  · intro x y
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hd x y]

/-- For a tree edge from the type `v'` to its parent in the link at `u`: moving the two
sides at `u` from clone `0` to clone `j`, for any clones of the two neighbours, is the
difference of two lifts of a table walk. -/
theorem move_gen (k : ℕ) (hk : 4 ≤ k) (u v' : Ty) (hu : tp v' ≠ tp u)
    (hne : par0 (k0of k) u v' ≠ v') (j cv cw : ZMod (k + 1)) (hj : j ≠ 0) :
    Gen (2 * k + 1) (WA k) 2
      (fun a b => eU (u, j) (v', cv) a b + eU (u, j) (par0 (k0of k) u v', cw) a b
        - eU (u, (0 : ZMod (k + 1))) (v', cv) a b
        - eU (u, (0 : ZMod (k + 1))) (par0 (k0of k) u v', cw) a b) := by
  have hk0 : k0of k = 4 ∨ k0of k = 5 := by unfold k0of; split_ifs <;> simp
  have hok : fo_ok (k0of k) = true := by rcases hk0 with h | h <;> rw [h]
    <;> [exact fo_ok4; exact fo_ok5]
  obtain ⟨wi, st, β, hβ, hs1, hs2, hpu, hc⟩ := fo_sound (k0of k) hok u v' hu hne
  -- the lengthened walk and its properties
  have hB : Per (2 * k0of k + 1) β ∧ tp (β 0) = 0 ∧ tp (β 1) ≠ 0 := by
    rcases hβ with rfl | rfl
    · exact fo_baseA _ hk0 wi
    · exact fo_baseR _ hk0 wi
  have hE : Per (2 * k + 1) (extW 0 k β) ∧ (∀ x, vis (2 * k + 1) (extW 0 k β) x ≤ k) ∧
      ∀ w, IsLift (k + 1) (2 * k + 1) (extW 0 k β) w → WA k w := by
    rcases hβ with rfl | rfl
    · exact ⟨(extA_tab k hk).per wi, (extA_tab k hk).visits wi, fun w hw => Or.inl ⟨wi, hw⟩⟩
    · exact ⟨(extAr_tab k hk).per wi, (extAr_tab k hk).visits wi,
        fun w hw => Or.inr ⟨wi, hw⟩⟩
  obtain ⟨hper, hvis, hW⟩ := hE
  have sh := extW_shift 0 k hk β hB.1 hB.2.1 hB.2.2
  set J := st + 4 * hof k with hJ
  have e0 : extW 0 k β J = β st := sh st hs1 (by omega)
  have e1 : extW 0 k β (J + 1) = β (st + 1) := by
    rw [show J + 1 = (st + 1) + 4 * hof k by omega]; exact sh _ (by omega) (by omega)
  have e2 : extW 0 k β (J + 2) = β (st + 2) := by
    rw [show J + 2 = (st + 2) + 4 * hof k by omega]; exact sh _ (by omega) (by omega)
  have hvu : v' ≠ u := fun h => hu (by rw [h])
  have hpu' : par0 (k0of k) u v' ≠ u := fun h => hpu (by rw [h])
  rcases hc with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · have := fo_gen k (by omega) (extW 0 k β) hper hvis hW J cv cw j hj
      (by rw [e0, e1, c0, c1]; exact hvu) (by rw [e1, e2, c1, c2]; exact hpu'.symm)
      (by rw [e0, e2, c0, c2]; exact hne.symm)
    rw [e0, e1, e2, c0, c1, c2] at this
    exact this
  · have := fo_gen k (by omega) (extW 0 k β) hper hvis hW J cw cv j hj
      (by rw [e0, e1, c0, c1]; exact hpu') (by rw [e1, e2, c1, c2]; exact hvu.symm)
      (by rw [e0, e2, c0, c2]; exact hne)
    rw [e0, e1, e2, c0, c1, c2] at this
    obtain ⟨p, q, hp, hq, hl, hd⟩ := this
    refine ⟨p, q, hp, hq, hl, fun x y => ?_⟩
    rw [← hd x y]
    ring

end TripartiteOdd
