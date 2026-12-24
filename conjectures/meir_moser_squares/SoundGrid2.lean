import conjectures.meir_moser_squares.SoundGrid1

/-!
**The checker is right, part 8**: reading the blocks of a grid.
-/

namespace MeirMoser.Check

open Finset

variable {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {C : ℕ → ℝ} {r : ℕ}

/-- The blocks as the checker keeps them. -/
def up : Bl → Up
  | [] => .nil
  | (n, q, _) :: l => .cons n q (up l)

/-- The blocks fit: first columns under the ceilings, ceilings under the top. -/
def Fits (r : ℕ) (H : ℝ) (l : Bl) : Prop := ∀ n q z, (n, q, z) ∈ l → hsum n r ≤ z ∧ z ≤ H ∧ q ≤ 2 ^ 28

/-- The state while the blocks are read. The box `H` high is not cut yet; before the grid the books have `Rw` and `E`, the labels `La` are used, and the boxes
`S` wait. `Sn` and `Rn` are the tops of the blocks. -/
structure BSt (T : Tab) (C : ℕ → ℝ) (r : ℕ) (H : ℝ) (S Rw E : Multiset (ℝ × ℝ)) (La : Finset ℕ) (l : Bl) (a₀ pe c : ℕ) (bl : Up) (s : Stk) (t A V : ℕ) (tr : Tr) :
    Prop where
  hbl : bl = up l
  hc : c = ncol l
  hpe : pe = fin' r l
  ha : l ≠ [] → a₀ = col r l 0
  ok : BlOk r l
  fits : Fits r H l
  t_pos : 1 ≤ t
  dis : Disjoint La (labs r l)
  used : Used T t (La ∪ labs r l)
  bk : ∃ Sn Rn L, StkR s (Sn + S) ∧ Mv (topsF r H l) ∅ (Sn + Rn) ∧ TrOk tr L ∧ Bk C (Rw + Rn) E A V L

theorem mv_wide0 (w : ℝ) {H Z : ℝ} (h : H - Z = 0) : Mv {(w, H - Z)} ∅ 0 := fun R => by
  rw [h, zero_add, Multiset.singleton_add]; exact Move.drop (mul_zero w) R

variable {H : ℝ} {S Rw E : Multiset (ℝ × ℝ)} {La : Finset ℕ}

theorem blk3_sound {K : Stk → ℕ → ℕ → ℕ → List ℕ → ℕ → Tr → Bool} {l : Bl} {Y e md z cur n q t A V : ℕ} {tp : List ℕ} {s : Stk} {tr : Tr}
    (hr : 1 ≤ r) (hr2 : r ≤ 2 ^ 28) (hY : Near e Y H) (hn : 1 ≤ n) (hq : 1 ≤ q) (hq2 : q ≤ 2 ^ 28) (hfit : csum r n + (E0 + e) ≤ Y)
    (hb : ∃ Sn Rn L, StkR s (Sn + S) ∧ Mv (topsF r H l) ∅ (Sn + Rn) ∧ TrOk tr L ∧ Bk C (Rw + Rn) E A V L)
    (hc : blk3 K r Y e md z s t A cur tp V tr n (q * r) q = true) :
    ∃ Z s' A' cur' tp' V' tr', K s' t A' cur' tp' V' tr' = true ∧ hsum n r ≤ Z ∧ Z ≤ H ∧
      ∃ Sn Rn L, StkR s' (Sn + S) ∧ Mv (topsF r H ((n, q, Z) :: l)) ∅ (Sn + Rn) ∧ TrOk tr' L ∧ Bk C (Rw + Rn) E A' V' L := by
  obtain ⟨Sn, Rn, L, b1, b2, b3, b4⟩ := hb
  have hnear := csum_near (r := r) hn hr2
  have hnH : hsum n r ≤ H := by
    have a1 := hnear.hi; have a2 := hY.lo
    have a3 : ((csum r n + (E0 + e) : ℕ) : ℝ) ≤ Y := by exact_mod_cast hfit
    push_cast at a3
    exact le_of_mul_le_mul_left (by linarith) U_pos
  have tops : ∀ Z, topsF r H ((n, q, Z) :: l) = topsF r H l + (topF r n q Z + {(ssum (n + (r - 1)) q r, H - Z)}) := fun Z => rfl
  unfold blk3 at hc
  rw [br_eq] at hc
  split_ifs at hc with m0
  · -- the tops wait as boxes
    refine ⟨H, _, _, _, _, _, _, hc, hnH, le_rfl, topF r n q H + Sn, Rn, L, ?_, ?_, b3, b4⟩
    · rw [add_assoc]; exact tbx_sound hY hr hr2 q n s _ hn hnH b1
    · have := b2.par ((Mv.refl (topF r n q H)).par (mv_wide0 (ssum (n + (r - 1)) q r) (sub_self H)) (by simp)) (by simp)
      rw [tops]
      convert this using 1
      · simp
      · abel
  · rw [br_eq] at hc
    split_ifs at hc with z0
    · -- the tops are rows, up to the top of the box
      obtain ⟨A', cur', tp', V', tr', L', hc, g1, g2⟩ := top_sound hY hn hq hr hr2 b3 b4 hc
      refine ⟨H, _, _, _, _, _, _, hc, hnH, le_rfl, Sn, Rn + topF r n q H, L', b1, ?_, g1, by rw [← add_assoc]; exact g2⟩
      have := b2.par ((Mv.refl (topF r n q H)).par (mv_wide0 (ssum (n + (r - 1)) q r) (sub_self H)) (by simp)) (by simp)
      rw [tops]
      convert this using 1
      · simp
      · abel
    · -- the tops are rows under a ceiling of their own
      obtain ⟨m, cur1, tp1, hc⟩ := rd_sound hc
      have hc : br (Nat.ble (csum r n + (E0 + m * P36) + e) Y)
          (top (K (Stk.box (sum (n + r - 1) q r) (Y - (csum r n + (E0 + m * P36))) (e + E0) s) t) (Nat.sub md 1) n (n + q * r) r q
            (csum r n + (E0 + m * P36)) (0 + E0) (topH r (n + q * r) (csum r n + (E0 + m * P36)) (0 + E0)) A cur1 tp1 V tr) false = true := by
        rw [Nat.zero_add]; exact hc
      rw [br_and, ble_iff] at hc
      obtain ⟨c1, hc⟩ := hc
      generalize hce : csum r n + (E0 + m * P36) = ce at hc c1
      have c2 : ((ce + e : ℕ) : ℝ) ≤ Y := by exact_mod_cast c1
      have c3 : ((csum r n + E0 : ℕ) : ℝ) ≤ ce := by exact_mod_cast (by omega : csum r n + E0 ≤ ce)
      push_cast at c2 c3
      have hZ1 : hsum n r ≤ (ce : ℝ) / U := by rw [le_div_iff₀ U_pos, mul_comm]; exact hnear.hi.trans c3
      have hZ2 : (ce : ℝ) / U ≤ H := by rw [div_le_iff₀ U_pos, mul_comm]; have := hY.lo; linarith
      obtain ⟨A', cur', tp', V', tr', L', hc, g1, g2⟩ := top_sound (Near.exact ce) hn hq hr hr2 b3 b4 hc
      refine ⟨ce / U, _, _, _, _, _, _, hc, hZ1, hZ2, {(ssum (n + (r - 1)) q r, H - ce / U)} + Sn, Rn + topF r n q (ce / U), L', ?_, ?_, g1,
        by rw [← add_assoc]; exact g2⟩
      · have hw : Near E0 (sum (n + r - 1) q r) (ssum (n + (r - 1)) q r) := by
          rw [sum_eq, show n + r - 1 = n + (r - 1) by omega]; exact sumV_near (by omega) hr hq2
        have hbox : Near e (Y - ce) (H - ce / U) := by simpa using hY.sub (Near.exact ce) (by omega)
        exact ⟨_, _, Sn + S, hw.mono (by omega), hbox.mono (by omega), ssum_nonneg _ _ _, by linarith, b1, by rw [add_assoc, Multiset.singleton_add]⟩
      · have := b2.add (T := topF r n q (ce / U) + {(ssum (n + (r - 1)) q r, H - ce / U)})
        rw [tops]
        convert this using 1
        abel

theorem blk_sound {K : Gc} {Y e : ℕ} (hT : TabOk T N) (hr : 1 ≤ r) (hr2 : r ≤ 2 ^ 28) (hY : Near e Y H) : ∀ (B : ℕ) {l : Bl} {a₀ pe c : ℕ} {bl : Up} {s : Stk}
    {t A cur : ℕ} {tp : List ℕ} {V : ℕ} {tr : Tr}, BSt T C r H S Rw E La l a₀ pe c bl s t A V tr → blk T r Y e B K a₀ pe c bl s t A cur tp V tr = true →
    ∃ l' a₀' pe' c' bl' s' t' A' cur' tp' V' tr', l'.length = l.length + B ∧ BSt T C r H S Rw E La l' a₀' pe' c' bl' s' t' A' V' tr' ∧
      K a₀' pe' c' bl' s' t' A' cur' tp' V' tr' = true := by
  intro B
  induction B with
  | zero => intro l a₀ pe c bl s t A cur tp V tr h hc; exact ⟨l, _, _, _, _, _, _, _, _, _, _, _, rfl, h, hc⟩
  | succ B ih =>
    intro l a₀ pe c bl s t A cur tp V tr h hc
    obtain ⟨x, cur1, tp1, hc⟩ := rd_sound (c := fun x cur tp =>
      T.look (Nat.mod x P21) (blk1 (blk T r Y e B K) r Y e (Nat.mod (Nat.div x P21) 8) (Nat.div x 0x1000000) a₀ pe c bl s t A cur tp V tr)) hc
    rw [look_eq] at hc
    generalize Nat.mod x P21 = i at hc
    unfold blk1 blk2 at hc
    rw [br_and, br_and, br_and, br_and, beq_iff, beq_iff, ble_iff, ble_iff] at hc
    obtain ⟨hp, c1, c2, c3, hc⟩ := hc
    have ht := h.t_pos
    have hiN := hT.ok i (by omega)
    have hn := hT.lo i hiN
    have hk := hT.pos i hiN
    have hk2 := hT.short i hiN
    have hlab := h.used.succ hT ht hp
    unfold Tab.lab at hlab
    generalize (T.ent i).1 = n at *
    generalize (T.ent i).2.1 = k at *
    generalize Nat.div k r = q at *
    have c2 : q * r = k := c2
    subst c2
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · rw [Nat.zero_mul] at hk; omega
      · exact h
    have hq2 : q ≤ 2 ^ 28 := (Nat.le_mul_of_pos_right q hr).trans hk2
    obtain ⟨Z, s', A', cur', tp', V', tr', hc, g1, g2, g3⟩ := blk3_sound (l := l) hr hr2 hY (by omega) hq hq2 c3 h.bk hc
    have hnew : BSt T C r H S Rw E La ((n, q, Z) :: l) (bn (Nat.beq pe 0) n a₀) (n + q * r) (c + q) (Up.cons n q bl) s' (t + 1) A' V' tr' := by
      refine ⟨by rw [h.hbl]; rfl, by rw [h.hc]; rfl, rfl, fun _ => ?_, ⟨h.ok, by omega, hq, h.hpe ▸ c1⟩, fun n' q' z' hm => ?_, by omega, ?_, ?_, g3⟩
      · rw [bn_eq]
        split_ifs with hp0
        · rw [beq_iff, h.hpe] at hp0
          cases l with
          | nil =>
            have e : col r [(n, q, Z)] 0 = n + 0 * r := col_ge n q Z [] 0
            rw [e, Nat.zero_mul, Nat.add_zero]
          | cons x l =>
            obtain ⟨n', q', z'⟩ := x
            have : n' + q' * r = 0 := hp0
            have := h.ok.2.1; omega
        · rw [beq_iff, h.hpe] at hp0
          have hl : l ≠ [] := by rintro rfl; exact hp0 rfl
          rw [h.ha hl, col_lt (ncol_pos h.ok hl)]
      · rcases List.mem_cons.1 hm with e | e
        · cases e; exact ⟨g1, g2, hq2⟩
        · exact h.fits _ _ _ e
      · show Disjoint La (labs r l ∪ Ico n (n + q * r))
        rw [disjoint_union_right]
        exact ⟨h.dis, (disjoint_union_left.1 hlab.1).1⟩
      · show Used T (t + 1) (La ∪ (labs r l ∪ Ico n (n + q * r)))
        rw [← union_assoc]; exact hlab.2
    obtain ⟨l', a₀', pe', c', bl', s'', t', A'', cur'', tp'', V'', tr'', f1, f2, f3⟩ := ih hnew hc
    exact ⟨l', _, _, _, _, _, _, _, _, _, _, _, by rw [f1, List.length_cons]; omega, f2, f3⟩

end MeirMoser.Check
