import conjectures.dudeney_round_table.OddGood

/-! A good order for `r = 2h + 1` gives the round tables for `4h + 5` people. -/

namespace DudeneyRoundTable
namespace Ord
variable {h : ℕ} (O : Ord h)

section
variable (G : O.Good)
include G

/-- `W` is kept by the links. -/
theorem link_mem {c : ZMod (2 * h + 1)} {b b' : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1)
    (hn : b ≠ b') (hs : b + b' = h + 2 ∨ b + b' = h + 3) (hc : ((2 * (b + b') - 2 : ℕ) : ZMod (2 * h + 1)) = c) :
    (O.o b true ∈ O.W G.H → O.scheme.C c (O.o b true) ∈ O.W G.H) ∧
    (b' ≤ h → O.o b false ∈ O.W G.H → O.scheme.C c (O.o b false) ∈ O.W G.H) ∧
    (b ≤ h → O.e b true ∈ O.W G.H → O.scheme.C c (O.e b true) ∈ O.W G.H) := by
  have hc' : ((2 * (b' + b) - 2 : ℕ) : ZMod (2 * h + 1)) = c := by rw [add_comm b' b]; exact hc
  have m := O.v_mem' b h1 h2
  have m' := O.v_mem' b' h1' h2'
  rcases Nat.lt_or_gt_of_ne (O.v_ne h1 h2 h1' h2' hn) with hv | hv
  · have st := G.step b b' h1 h2 h1' h2' hs hv
    refine ⟨fun hd => ?_, fun hb hd => ?_, fun hb hd => ?_⟩
    · rw [O.W_ot G.H h1 h2] at hd
      rw [O.oo h1 h2 h1' h2' hv hc, O.W_of G.H h1' h2']; omega
    · rw [O.W_of G.H h1 h2] at hd
      rw [O.oe h1 h2 h1' hb hv.le hc, O.W_et G.H h1' hb]; omega
    · rw [O.W_et G.H h1 hb] at hd
      rw [O.eo h1 hb h1' h2' hv hc, O.W_ot G.H h1' h2']; omega
  · have st := G.step b' b h1' h2' h1 h2 (by omega) hv
    have hb' : b' ≤ h := by omega
    refine ⟨fun hd => ?_, fun _ hd => ?_, fun hb hd => ?_⟩
    · rw [O.W_ot G.H h1 h2] at hd
      rw [O.flip (O.eo h1' hb' h1 h2 hv hc'), O.W_et G.H h1' hb']; omega
    · rw [O.W_of G.H h1 h2] at hd
      rw [O.flip (O.oo h1' h2' h1 h2 hv hc'), O.W_ot G.H h1' h2']; omega
    · rw [O.W_et G.H h1 hb] at hd
      rw [O.flip (O.oe h1' h2' h1 hb hv.le hc'), O.W_of G.H h1' h2']; omega

theorem keep1 (v : Pt (2 * h + 1)) (hv : v ∈ O.W G.H) : O.scheme.C (col h 1) v ∈ O.W G.H := by
  have h3 := G.h3
  have H1 := G.H1
  have Hz := G.Hz
  have c1 : ∀ a k, a = 1 + (2 * h + 1) * k → ((a : ℕ) : ZMod (2 * h + 1)) = col h 1 := fun a k h => cast_eq k h
  rcases O.points v with rfl | rfl | ⟨b, s, h1, h2, rfl⟩ | ⟨b, s, h1, h2, rfl⟩
  · rw [(O.oi le_rfl (by omega) (c1 (4 * 1 - 3) 0 (by omega))).1, O.W_of G.H le_rfl (by omega)]; omega
  · rcases Nat.even_or_odd' h with ⟨a, ha | ha⟩
    · have hz : (h + 3) / 2 = a + 1 := by omega
      rw [hz] at Hz
      rw [(O.o0 (b := a + 1) (by omega) (by omega) (c1 _ 1 (by omega))).1, O.W_ot G.H (by omega) (by omega)]; omega
    · rw [(O.e0 (b := a + 1) (by omega) (by omega) (c1 _ 1 (by omega))).1]
      exact O.W_ef G.H (by omega) (by omega)
  · by_cases hb : 2 * b = h + 2
    · have hz : (h + 3) / 2 = b := by omega
      rw [hz] at Hz
      cases s
      · rw [O.W_of G.H h1 h2] at hv; omega
      · rw [(O.o0 (b := b) (by omega) (by omega) (c1 _ 1 (by omega))).2]; exact O.W_zero G.H
    · obtain ⟨l1, l2, _⟩ := O.link_mem G (b := b) (b' := h + 2 - b) h1 h2 (by omega) (by omega) (by omega) (by omega)
        (c1 _ 1 (by omega))
      cases s
      · rcases Nat.lt_or_ge 1 b with h4 | h4
        · exact l2 (by omega) hv
        · obtain rfl : b = 1 := by omega
          rw [(O.oi le_rfl (by omega) (c1 (4 * 1 - 3) 0 (by omega))).2]; exact O.W_none G.H
      · exact l1 hv
  · cases s
    · by_cases hb : 2 * b = h + 1
      · rw [(O.e0 (b := b) (by omega) (by omega) (c1 _ 1 (by omega))).2]; exact O.W_zero G.H
      · rw [O.ee h1 h2 (b' := h + 1 - b) (by omega) (by omega) (by omega) (c1 _ 1 (by omega))]
        exact O.W_ef G.H (by omega) (by omega)
    · by_cases hb : 2 * b = h + 2
      · have hz : (h + 3) / 2 = b := by omega
        rw [hz] at Hz
        rw [O.W_et G.H h1 h2] at hv; omega
      · exact (O.link_mem G (b := b) (b' := h + 2 - b) h1 (by omega) (by omega) (by omega) (by omega) (by omega)
          (c1 _ 1 (by omega))).2.2 h2 hv

theorem keep3 (v : Pt (2 * h + 1)) (hv : v ∈ O.W G.H) : O.scheme.C (col h 3) v ∈ O.W G.H := by
  have h3 := G.h3
  have H1 := G.H1
  have Hz := G.Hz
  have c3 : ∀ a k, a = 3 + (2 * h + 1) * k → ((a : ℕ) : ZMod (2 * h + 1)) = col h 3 := fun a k h => cast_eq k h
  have H2 : G.H 2 % 3 = 0 ∧ G.H (h + 1) % 3 = 1 := by
    have a6 : O.v 2 < O.v (h + 1) := by
      have := O.v_mem 2 (by omega) (by omega); rw [O.v_top]; omega
    have a7 := G.step 2 (h + 1) (by omega) (by omega) (by omega) le_rfl (by omega) a6
    have a6' : O.v 1 < O.v (h + 1) := by
      have := O.v_mem 1 le_rfl (by omega); rw [O.v_top]; omega
    have a7' := G.step 1 (h + 1) le_rfl (by omega) (by omega) le_rfl (by omega) a6'
    omega
  rcases O.points v with rfl | rfl | ⟨b, s, h1, h2, rfl⟩ | ⟨b, s, h1, h2, rfl⟩
  · rw [(O.ei le_rfl (by omega) (c3 (4 * 1 - 1) 0 (by omega))).1]; exact O.W_ef G.H le_rfl (by omega)
  · rcases Nat.even_or_odd' h with ⟨a, ha | ha⟩
    · rw [(O.e0 (b := a + 1) (by omega) (by omega) (c3 _ 1 (by omega))).1]
      exact O.W_ef G.H (by omega) (by omega)
    · have hz : (h + 3) / 2 = a + 2 := by omega
      rw [hz] at Hz
      rw [(O.o0 (b := a + 2) (by omega) (by omega) (c3 _ 1 (by omega))).1, O.W_ot G.H (by omega) (by omega)]; omega
  · by_cases hb1 : b = 1
    · subst hb1
      cases s
      · rw [O.oo' le_rfl (by omega) (b' := 2) (by omega) (by omega) (by omega) (c3 _ 0 (by omega)),
          O.W_of G.H (by omega) (by omega)]; omega
      · rw [O.W_ot G.H h1 h2] at hv; omega
    · by_cases hb : 2 * b = h + 3
      · have hz : (h + 3) / 2 = b := by omega
        rw [hz] at Hz
        cases s
        · rw [O.W_of G.H h1 h2] at hv; omega
        · rw [(O.o0 (b := b) (by omega) (by omega) (c3 _ 1 (by omega))).2]; exact O.W_zero G.H
      · obtain ⟨l1, l2, _⟩ := O.link_mem G (b := b) (b' := h + 3 - b) h1 h2 (by omega) (by omega) (by omega) (by omega)
          (c3 _ 1 (by omega))
        cases s
        · by_cases h4 : b = 2
          · subst h4
            rw [O.oo' (by omega) (by omega) (b' := 1) (by omega) (by omega) (by omega) (c3 _ 0 (by omega)),
              O.W_of G.H (by omega) (by omega)]; omega
          · exact l2 (by omega) hv
        · exact l1 hv
  · by_cases hb1 : b = 1
    · subst hb1
      cases s
      · rw [(O.ei le_rfl (by omega) (c3 (4 * 1 - 1) 0 (by omega))).2]; exact O.W_none G.H
      · rw [O.W_et G.H h1 h2] at hv; omega
    · cases s
      · by_cases hb : 2 * b = h + 2
        · rw [(O.e0 (b := b) (by omega) (by omega) (c3 _ 1 (by omega))).2]; exact O.W_zero G.H
        · rw [O.ee h1 h2 (b' := h + 2 - b) (by omega) (by omega) (by omega) (c3 _ 1 (by omega))]
          exact O.W_ef G.H (by omega) (by omega)
      · by_cases hb : 2 * b = h + 3
        · have hz : (h + 3) / 2 = b := by omega
          rw [hz] at Hz
          rw [O.W_et G.H h1 h2] at hv; omega
        · exact (O.link_mem G (b := b) (b' := h + 3 - b) h1 (by omega) (by omega) (by omega) (by omega) (by omega)
            (c3 _ 1 (by omega))).2.2 h2 hv

omit G in
/-- The chain pair inside the block at place `b`. -/
theorem hit_block {c : ZMod (2 * h + 1)} {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h)
    (hc : ((4 * b - 2 : ℕ) : ZMod (2 * h + 1)) = c) : O.scheme.C c (O.o b false) = A (O.o b false) := by
  have m := O.v_mem b h1 h2
  rw [O.oe h1 (by omega) h1 h2 le_rfl (by rw [← hc]; congr 1; omega), o, e, A_sp (by omega)]
  congr 1; omega

omit G in
/-- The chain pair between two blocks. -/
theorem hit_link {c : ZMod (2 * h + 1)} {j s : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ h) (hs : O.u j + O.u (j + 1) = s)
    (hc : ((2 * s - 1 : ℕ) : ZMod (2 * h + 1)) = c) : ∃ v, O.scheme.C c v = A v := by
  have m := O.u_mem' j h1 (by omega)
  have m' := O.u_mem' (j + 1) (by omega) (by omega)
  refine ⟨_, O.scheme.chain (x := 2 * j) (by omega) (by omega) ?_⟩
  show ((O.P (2 * j) : ℕ) : ZMod (2 * h + 1)) + (O.P (2 * j + 1) : ℕ) - tv (2 * h + 1) (od (2 * j)) = c
  have e1 : od (2 * j) = false := by simp only [od, decide_eq_false_iff_not]; omega
  rw [e1, O.P_even, show 2 * j + 1 = 2 * (j + 1) - 1 by omega, O.P_odd _ (by omega), ← hc]
  simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
  rw [← Nat.cast_add]; congr 1; omega

theorem hit (c : ZMod (2 * h + 1)) (hc : c ≠ if h % 2 = 1 then col h 1 else col h 3) :
    ∃ v, O.scheme.C c v = A v := by
  have h3 := G.h3
  have hn : ((c.val : ℕ) : ZMod (2 * h + 1)) = c := ZMod.natCast_zmod_val c
  have hlt := ZMod.val_lt c
  set n := c.val
  have key : ∀ a k, a = n + (2 * h + 1) * k → ((a : ℕ) : ZMod (2 * h + 1)) = c := by
    intro a k h; rw [cast_eq k h, hn]
  have hodd : h % 2 = 1 → n ≠ 1 := by
    rintro h1 h2; apply hc; rw [if_pos h1, ← hn, h2]
  have heven : h % 2 = 0 → n ≠ 3 := by
    rintro h1 h2; apply hc; rw [if_neg (by omega), ← hn, h2]
  have sums : ∀ s, 3 ≤ s → s < 2 * h + (h % 2) → (s ≤ h ∧ s % 2 = h % 2 ∨ h < s ∧ s % 2 ≠ h % 2) →
      ((2 * s - 1 : ℕ) : ZMod (2 * h + 1)) = c → ∃ v, O.scheme.C c v = A v := by
    intro s a1 a2 a3 a4
    obtain ⟨j, j1, j2, j3⟩ := G.sums s a1 a2 a3
    exact O.hit_link j1 j2 j3 a4
  obtain ⟨q, hq | hq | hq | hq⟩ : ∃ q, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 := ⟨n / 4, by omega⟩
  · by_cases hl : n = 2 * h
    · refine ⟨_, O.scheme.chain_last (by omega) ?_⟩
      show 2 * ((O.P (2 * h + 1) : ℕ) : ZMod (2 * h + 1)) - tv (2 * h + 1) (!false) = c
      have m : O.P (2 * h + 1) = 2 * h + 1 := by
        have := O.P_odd (h + 1) (by omega)
        rw [O.u_top, show 2 * (h + 1) - 1 = 2 * h + 1 by omega] at this
        exact this
      rw [m, ← hn, hl]
      have := ZMod.natCast_self (2 * h + 1)
      simp only [tv, Bool.not_false, ite_true]
      push_cast at this ⊢
      linear_combination this
    · exact sums (h + 1 + 2 * q) (by omega) (by omega) (by omega) (key _ 1 (by omega))
  · rcases Nat.even_or_odd' h with ⟨a, ha | ha⟩
    · exact ⟨_, O.hit_block (b := q + a + 1) (by omega) (by omega) (key _ 1 (by omega))⟩
    · exact sums (2 * q + 1) (by omega) (by omega) (by omega) (key _ 0 (by omega))
  · exact ⟨_, O.hit_block (b := q + 1) (by omega) (by omega) (key _ 0 (by omega))⟩
  · rcases Nat.even_or_odd' h with ⟨a, ha | ha⟩
    · exact sums (2 * q + 2) (by omega) (by omega) (by omega) (key _ 0 (by omega))
    · exact ⟨_, O.hit_block (b := q + a + 2) (by omega) (by omega) (key _ 1 (by omega))⟩

/-- A good order gives the round tables. -/
theorem covers : Covers (4 * h + 5) := by
  classical
  have h3 := G.h3
  have Hz := G.Hz
  have vz := G.vz
  have h13 : col h 1 ≠ col h 3 := by
    intro hh
    have := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega
  have hu : O.u 1 = (h + 3) / 2 := by rw [← vz, O.uv' _ (by omega) (by omega)]
  -- the two chain pairs of the same colour
  have two : ∀ c, ((4 * ((h + 3) / 2) - 2 : ℕ) : ZMod (2 * h + 1)) = c →
      (∃ v ∈ O.W G.H, O.scheme.C c v = A v) ∧ ∃ v, v ∉ O.W G.H ∧ O.scheme.C c v = A v := by
    intro c hc
    refine ⟨⟨_, O.W_zero G.H, O.scheme.chain_zero (by omega) ?_⟩, ⟨_, ?_, O.hit_block (by omega) (by omega) hc⟩⟩
    · show 2 * ((O.P 1 : ℕ) : ZMod (2 * h + 1)) - tv (2 * h + 1) false = c
      have := O.P_odd 1 le_rfl
      rw [show 2 * 1 - 1 = 1 by rfl] at this
      rw [this, hu, ← hc]
      simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
      rw [show (2 : ZMod (2 * h + 1)) = ((2 : ℕ) : ZMod (2 * h + 1)) by norm_cast, ← Nat.cast_mul]; congr 1; omega
    · rw [O.W_of G.H (by omega) (by omega)]; omega
  have hF : ∀ {Y : Type} (f : Pt (2 * h + 1) → Y), (∀ v, f (F v) = f v) → ∀ v, f (F v) = f v := fun _ h => h
  have e : 2 * (2 * h + 1) + 3 = 4 * h + 5 := by ring
  rw [← e]
  by_cases hodd : h % 2 = 1
  · obtain ⟨w1, w2⟩ := two (col h 3) (cast_eq 1 (by omega))
    refine O.scheme.split.repair (ZMod.card _) O.scheme.disj (col h 3) (col h 1) h13.symm ?_ (O.W G.H) (O.keep3 G) (O.keep1 G)
      w1 w2 ?_ ?_
    · intro j hj; exact O.hit G j (by rwa [if_pos hodd])
    · refine conn_of_fun fun Y f h1 h2 => O.round3 f G h1 (fun v hv => ?_) (fun v hv => ?_)
      · have := h2 v; simpa [swap, hv, Scheme.split] using this
      · have := h2 v; rw [Set.mem_compl_iff] at hv; simpa [swap, hv, Scheme.split] using this
    · refine conn_of_fun fun Y f h1 h2 => O.round1 f G h1 (fun v hv => ?_) (fun v hv => ?_)
      · have := h2 v; simpa only [swap, hv, Scheme.split, h13, ite_true, ite_false] using this
      · have := h2 v; rw [Set.mem_compl_iff] at hv
        simpa only [swap, hv, Scheme.split, h13, ite_true, ite_false] using this
  · obtain ⟨w1, w2⟩ := two (col h 1) (cast_eq 1 (by omega))
    refine O.scheme.split.repair (ZMod.card _) O.scheme.disj (col h 1) (col h 3) h13 ?_ (O.W G.H) (O.keep1 G) (O.keep3 G)
      w1 w2 ?_ ?_
    · intro j hj; exact O.hit G j (by rwa [if_neg hodd])
    · refine conn_of_fun fun Y f h1 h2 => O.round1 f G h1 (fun v hv => ?_) (fun v hv => ?_)
      · have := h2 v; simpa only [swap, hv, Scheme.split, ite_true, ite_false] using this
      · have := h2 v; rw [Set.mem_compl_iff] at hv
        simpa only [swap, hv, Scheme.split, ite_true, ite_false] using this
    · refine conn_of_fun fun Y f h1 h2 => O.round3 f G h1 (fun v hv => ?_) (fun v hv => ?_)
      · have := h2 v; simpa only [swap, hv, Scheme.split, h13.symm, ite_true, ite_false] using this
      · have := h2 v; rw [Set.mem_compl_iff] at hv
        simpa only [swap, hv, Scheme.split, h13.symm, ite_true, ite_false] using this

end
end Ord
end DudeneyRoundTable
