import conjectures.dudeney_round_table.TwoGood

/-! A good order for `r = 2h`, `h` odd, gives the round tables for `4h + 3` people. -/

namespace DudeneyRoundTable
namespace Ord2
variable {h : ℕ} (O : Ord2 h)

section
variable (G : O.Good)
include G

/-- `W` is kept by the links. -/
theorem link_mem {c : ZMod (2 * h)} {b b' : ℕ} (h2 : b < h) (h2' : b' < h)
    (hn : b ≠ b') (hs : b + b' = h ∨ b + b' = h - 1) (hc : ((2 * (b + b') : ℕ) : ZMod (2 * h)) = c) :
    (O.o b true ∈ O.W G.H → O.scheme.C c (O.o b true) ∈ O.W G.H) ∧
    (O.o b false ∈ O.W G.H → O.scheme.C c (O.o b false) ∈ O.W G.H) ∧
    (O.e b true ∈ O.W G.H → O.scheme.C c (O.e b true) ∈ O.W G.H) := by
  have hc' : ((2 * (b' + b) : ℕ) : ZMod (2 * h)) = c := by rw [add_comm b' b]; exact hc
  rcases Nat.lt_or_gt_of_ne (O.v_ne h2 h2' hn) with hv | hv
  · have st := G.step b b' h2 h2' hs hv
    refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
    · rw [O.W_ot G.H h2] at hd
      rw [O.oo h2 h2' hv hc, O.W_of G.H h2']; omega
    · rw [O.W_of G.H h2] at hd
      rw [O.oe h2 h2' hv.le hc, O.W_et G.H h2']; omega
    · rw [O.W_et G.H h2] at hd
      rw [O.eo h2 h2' hv hc, O.W_ot G.H h2']; omega
  · have st := G.step b' b h2' h2 (by omega) hv
    refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
    · rw [O.W_ot G.H h2] at hd
      rw [O.flip (O.eo h2' h2 hv hc'), O.W_et G.H h2']; omega
    · rw [O.W_of G.H h2] at hd
      rw [O.flip (O.oo h2' h2 hv hc'), O.W_ot G.H h2']; omega
    · rw [O.W_et G.H h2] at hd
      rw [O.flip (O.oe h2' h2 hv.le hc'), O.W_of G.H h2']; omega

theorem keep0 (v : Pt (2 * h)) (hv : v ∈ O.W G.H) : O.scheme.C 0 v ∈ O.W G.H := by
  have h3 := O.h3
  have hodd := O.odd
  have H0 := G.H0
  rcases O.points v with rfl | rfl | ⟨b, s, h2, rfl⟩ | ⟨b, s, h2, rfl⟩
  · rw [O.oi.1, O.W_ot G.H (by omega)]; omega
  · rw [O.e0.1]; exact O.W_ef G.H (by omega)
  · by_cases hb : b = 0
    · subst hb
      cases s
      · rw [O.W_of G.H h2] at hv; omega
      · rw [O.oi.2]; exact O.W_none G.H
    · obtain ⟨l1, l2, _⟩ := O.link_mem G (b := b) (b' := h - b) h2 (by omega) (by omega) (by omega) (cast0 1 (by omega))
      cases s
      · exact l2 hv
      · exact l1 hv
  · cases s
    · by_cases hb : b = (h - 1) / 2
      · subst hb; rw [O.e0.2]; exact O.W_zero G.H
      · rw [O.ee h2 (b' := h - 1 - b) (by omega) (by omega) (cast0 1 (by omega))]
        exact O.W_ef G.H (by omega)
    · by_cases hb : b = 0
      · subst hb; rw [O.W_et G.H h2] at hv; omega
      · exact (O.link_mem G (b := b) (b' := h - b) h2 (by omega) (by omega) (by omega) (cast0 1 (by omega))).2.2 hv

theorem keepP (v : Pt (2 * h)) (hv : v ∈ O.W G.H) : O.scheme.C (cP h) v ∈ O.W G.H := by
  have h3 := O.h3
  have hodd := O.odd
  have Hz := G.Hz
  rcases O.points v with rfl | rfl | ⟨b, s, h2, rfl⟩ | ⟨b, s, h2, rfl⟩
  · rw [O.ei.1]; exact O.W_ef G.H (by omega)
  · rw [O.o0.1, O.W_ot G.H (by omega)]; omega
  · by_cases hb : b = (h - 1) / 2
    · subst hb
      cases s
      · rw [O.W_of G.H h2] at hv; omega
      · rw [O.o0.2]; exact O.W_zero G.H
    · obtain ⟨l1, l2, _⟩ := O.link_mem G (b := b) (b' := h - 1 - b) h2 (by omega) (by omega) (by omega) (castP 0 (by omega))
      cases s
      · exact l2 hv
      · exact l1 hv
  · cases s
    · by_cases hb : b = h - 1
      · subst hb; rw [O.ei.2]; exact O.W_none G.H
      · rw [O.ee h2 (b' := h - 2 - b) (by omega) (by omega) (castP 0 (by omega))]
        exact O.W_ef G.H (by omega)
    · by_cases hb : b = (h - 1) / 2
      · subst hb; rw [O.W_et G.H h2] at hv; omega
      · exact (O.link_mem G (b := b) (b' := h - 1 - b) h2 (by omega) (by omega) (by omega) (castP 0 (by omega))).2.2 hv

omit G in
/-- The chain pair inside the block at place `b`. -/
theorem hit_block {c : ZMod (2 * h)} {b : ℕ} (h1 : b ≠ 0) (h2 : b < h)
    (hc : ((4 * b : ℕ) : ZMod (2 * h)) = c) : O.scheme.C c (O.o b false) = A (O.o b false) := by
  have m := O.v_mem b h2
  have w := O.v_one h2
  rw [O.oe h2 h2 le_rfl (by rw [← hc]; congr 1; omega)]
  simp only [o, e, h1, ite_false]
  rw [A_sp (by omega)]
  congr 1; omega

theorem hit (c : ZMod (2 * h)) (hc : c ≠ 0) : ∃ v, O.scheme.C c v = A v := by
  have h3 := O.h3
  have hodd := O.odd
  have : NeZero (2 * h) := ⟨by omega⟩
  have m0 := ZMod.natCast_self (2 * h)
  have hn : ((c.val : ℕ) : ZMod (2 * h)) = c := ZMod.natCast_zmod_val c
  have hlt := ZMod.val_lt c
  have h0 : c.val ≠ 0 := fun h => hc (by rw [← hn, h]; simp)
  set n := c.val
  have key : ∀ a k, a = n + 2 * h * k → ((a : ℕ) : ZMod (2 * h)) = c := by
    intro a k h; rw [cast_eq k h, hn]
  rcases Nat.mod_two_eq_zero_or_one n with p | p
  · rcases Nat.mod_two_eq_zero_or_one (n / 2) with p' | p'
    · exact ⟨_, O.hit_block (b := n / 4) (by omega) (by omega) (key _ 0 (by omega))⟩
    · exact ⟨_, O.hit_block (b := (n / 2 + h) / 2) (by omega) (by omega) (key _ 1 (by omega))⟩
  · by_cases hl : n = 2 * h - 1
    · refine ⟨_, O.scheme.chain_zero (by omega) ?_⟩
      show 2 * ((O.P 1 : ℕ) : ZMod (2 * h)) - tv (2 * h) (O.z 1) = c
      rw [O.P_one, ← hn, hl, Nat.cast_sub (by omega), m0]; simp [z, tv]
    · by_cases hf : n = 1
      · refine ⟨_, O.scheme.chain (x := 1) le_rfl (by omega) ?_⟩
        show ((O.P 1 : ℕ) : ZMod (2 * h)) + (O.P (2 * 1) : ℕ) - tv (2 * h) false = c
        rw [O.P_one, O.P_even, O.u_one, ← hn, hf]; simp [tv]
      · obtain ⟨j, j1, j2, j3⟩ := G.sums ((n - 1) / 2) (by omega) (by omega)
        refine ⟨_, O.scheme.chain (x := 2 * j) (by omega) (by omega) ?_⟩
        have e1 : od (2 * j) = false := by simp only [od, decide_eq_false_iff_not]; omega
        have e2 : 2 * j ≠ 1 := by omega
        show ((O.P (2 * j) : ℕ) : ZMod (2 * h)) + (O.P (2 * j + 1) : ℕ) - tv (2 * h) (if 2 * j = 1 then false else od (2 * j)) = c
        rw [ite_eq_right e2, e1, O.P_even, show 2 * j + 1 = 2 * (j + 1) - 1 by omega, O.P_odd _ (by omega)]
        simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
        rw [← Nat.cast_add]
        rcases j3 with j3 | j3
        · exact key _ 0 (by omega)
        · exact key _ 1 (by omega)

/-- A good order gives the round tables. -/
theorem covers : Covers (4 * h + 3) := by
  classical
  have h3 := O.h3
  have hodd := O.odd
  have Hz := G.Hz
  have : NeZero (2 * h) := ⟨by omega⟩
  have hP : cP h ≠ 0 := by
    intro hh
    have := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
    omega
  have hvl : O.v (h - 1) = h := by rw [← G.u_last, O.vu _ (by omega) le_rfl]
  have e : 2 * (2 * h) + 3 = 4 * h + 3 := by ring
  rw [← e]
  refine O.scheme.split.repair (ZMod.card _) O.scheme.disj (cP h) 0 hP (fun j hj => O.hit G j hj) (O.W G.H)
    (O.keepP G) (O.keep0 G) ⟨O.e (h - 1) false, O.W_ef G.H (by omega), ?_⟩
    ⟨O.o ((h - 1) / 2) false, ?_, O.hit_block (by omega) (by omega) (castP 0 (by omega))⟩ ?_ ?_
  · have := O.scheme.chain_last (c := cP h) (by omega) (by have := O.last; rwa [hvl] at this)
    rw [Ord2.e, hvl]; exact this
  · rw [O.W_of G.H (by omega)]; omega
  · refine conn_of_fun fun Y f h1 h2 => O.roundA G f h1 (fun v hv => ?_) (fun v hv => ?_)
    · have := h2 v; simpa only [swap, hv, Scheme.split, ite_true, ite_false] using this
    · have := h2 v; rw [Set.mem_compl_iff] at hv
      simpa only [swap, hv, Scheme.split, ite_true, ite_false] using this
  · refine conn_of_fun fun Y f h1 h2 => O.roundB G f h1 (fun v hv => ?_) (fun v hv => ?_)
    · have := h2 v; simpa only [swap, hv, Scheme.split, hP.symm, ite_true, ite_false] using this
    · have := h2 v; rw [Set.mem_compl_iff] at hv
      simpa only [swap, hv, Scheme.split, hP.symm, ite_true, ite_false] using this

end
end Ord2
end DudeneyRoundTable
