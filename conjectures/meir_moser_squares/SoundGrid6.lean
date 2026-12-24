import conjectures.meir_moser_squares.SoundGrid5

/-!
**The checker is right, part 12**: a grid.
-/

namespace MeirMoser.Check

open Finset

variable {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {C : ℕ → ℝ} {r : ℕ}

theorem rest_sound {K : Mc} {B sm cm X Y e a₀ pe c : ℕ} {bl : Up} {s : Stk} {t A cur : ℕ} {tp : List ℕ} {V : ℕ} {tr : Tr} {l : Bl} {W H : ℝ}
    {S Rw E : Multiset (ℝ × ℝ)} {La : Finset ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2 ^ 28) (hX : Near e X W) (hY : Near e Y H)
    (hm : Move S₀ La ((W, H) ::ₘ S + (Rw + E))) (hl : l ≠ []) (hB : l.length = B) (hB2 : B ≤ 512) (b : BSt T C r H S Rw E La l a₀ pe c bl s t A V tr)
    (hc : rest K r B sm cm X Y e a₀ pe c bl s t A cur tp V tr = true) : Reach T S₀ C K := by
  obtain ⟨Sn, Rn, L, b1, b2, b3, b4⟩ := b.bk
  have ok := b.ok
  have ft := b.fits
  have ha := b.ha hl
  have ha1 : 1 ≤ a₀ := ha ▸ col_pos ok
  have hbl := b.hbl
  subst hbl
  have hc : rest1 K r sm cm X Y (e + (B + 1) * E0) a₀ pe c (up l) (sum a₀ (r - 1) 1) s t A cur tp V tr = true := hc
  unfold rest1 at hc
  rw [br_and, ble_iff] at hc
  obtain ⟨c1, hc⟩ := hc
  simp only [n_add, n_sub, n_succ] at c1 hc
  have hrow : ∀ i, Near (B * E0) (rsum r (up l) i) (rowS r l i) := fun i => hB ▸ rsum_near hr i ok ft
  have he : e + (B + 1) * E0 = e + B * E0 + E0 := by ring
  have hE1 : 1 ≤ E0 := by norm_num [E0]
  have hX0 : rowS r l 0 ≤ W := by
    have h1 := (hrow 0).hi; have h2 := hX.lo
    have h3 : ((rsum r (up l) 0 + (e + B * E0) : ℕ) : ℝ) ≤ X := by exact_mod_cast (by omega)
    push_cast at h3 h1
    exact le_of_mul_le_mul_left (by linarith) U_pos
  have hrowW : ∀ i, rowS r l i ≤ W := fun i => (rowS_anti (Nat.zero_le i) ok).trans hX0
  have hG : Near E0 (sum a₀ (r - 1) 1) (hsum a₀ (r - 1)) := csum_near ha1 (by omega)
  have hGH : hsum a₀ (r - 1) ≤ H := by
    have h1 := first_fits hl ok ft
    rw [← ha] at h1
    obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
    rw [hsum_succ] at h1
    rw [Nat.add_sub_cancel]
    have : (0 : ℝ) ≤ 1 / ((a₀ + R : ℕ) : ℝ) := by positivity
    linarith
  -- the squares of the grid stand
  have g := grid_mv hr hl ok hX0 fun n q z h => ⟨(ft n q z h).1, (ft n q z h).2.1⟩
  have m1 : Move S₀ (La ∪ labs r l) (stripF r W H l + (cellsF r l + (Sn + S)) + (Rw + Rn + E)) := by
    have h1 := hm.trans (by have := g (S + (Rw + E)); rwa [← add_assoc, Multiset.singleton_add] at this) b.dis
    have h2 := h1.trans (by have := b2 (stripF r W H l + cellsF r l + S + (Rw + E)); rwa [show topsF r H l + (stripF r W H l + cellsF r l + S + (Rw + E)) =
      stripF r W H l + (topsF r H l + cellsF r l) + (S + (Rw + E)) by abel] at this) (by simp)
    rw [union_empty] at h2
    convert h2 using 1
    abel
  have hlast : Near (e + (B + 1) * E0) (Y - sum a₀ (r - 1) 1) (H - hsum a₀ (r - 1)) := (hY.sub' hG hGH).mono (by rw [he]; omega)
  rw [br_eq] at hc
  split_ifs at hc with h0
  · -- the strips wait as boxes
    have s1 := sbx_sound (lh := Y - sum a₀ (r - 1) 1) (e := e + (B + 1) * E0) hr hl ok ft ha (fun i => (hX.sub' (hrow i) (hrowW i)).mono (by rw [he]; omega)) hX0 hlast
      (by rw [he]; omega) r 0 s (Sn + S) (by omega) b1
    have e1 : fams r (fun t => W - rowS r l (0 + t)) (fun t => sH r H l (0 + t)) = stripF r W H l := by
      simp only [Nat.zero_add]; rfl
    rw [e1] at s1
    refine cells_sound hr ok hl ha b.hpe b.hc s1 b3 ⟨b.t_pos, Rw + Rn, E, _, ?_, b.used, b4⟩ hc
    convert m1 using 1
    abel
  · -- the strips are rows
    have m2 : Move S₀ (La ∪ labs r l) (Sn + S + cellsF r l + (Rw + Rn + fams r (sH r H l) (fun i => W - rowS r l i) + E)) := by
      have h1 := m1.trans (by
        have h2 := mv_fams_swap r (fun i => W - rowS r l i) (sH r H l) (cellsF r l + (Sn + S) + (Rw + Rn + E))
        have e1 : fams r (fun i => W - rowS r l i) (sH r H l) = stripF r W H l := rfl
        rwa [e1, ← add_assoc] at h2) (by simp)
      rw [union_empty] at h1
      convert h1 using 1
      abel
    rw [b.hpe, b.hc] at hc
    -- the bound for the heights of the strips
    have hWb : ∀ i < r, U * sH r H l i ≤ (bn (Nat.ble (inv a₀ + 1) (Y + (e + (B + 1) * E0) - sum a₀ (r - 1) 1)) (Y + (e + (B + 1) * E0) - sum a₀ (r - 1) 1) (inv a₀ + 1) : ℕ) := fun i _ => by
      have k : ∀ x y : ℕ, x ≤ bn (Nat.ble y x) x y ∧ y ≤ bn (Nat.ble y x) x y := fun x y => by
        rw [bn_eq]; split_ifs with h
        · rw [ble_iff] at h; omega
        · rw [ble_iff] at h; omega
      obtain ⟨k1, k2⟩ := k (Y + (e + (B + 1) * E0) - sum a₀ (r - 1) 1) (inv a₀ + 1)
      unfold sH
      split_ifs with h1
      · rw [← ha]
        refine le_trans ?_ (Nat.cast_le.2 k1)
        have h2 := hlast.hi
        have h3 := hY.hi; have h4 := hG.lo
        have h5 : ((Y + (e + (B + 1) * E0) : ℕ) : ℝ) ≤ ((Y + (e + (B + 1) * E0) - sum a₀ (r - 1) 1 : ℕ) : ℝ) + sum a₀ (r - 1) 1 := by exact_mod_cast (by omega)
        have h6 : ((e + E0 : ℕ) : ℝ) ≤ ((e + (B + 1) * E0 : ℕ) : ℝ) := by exact_mod_cast (by rw [he]; omega)
        rw [Nat.cast_add Y] at h5
        rw [Nat.cast_add e E0] at h6
        rw [mul_sub]; linarith
      · refine le_trans ?_ (Nat.cast_le.2 k2)
        have h2 := (lt_inv ha1).le
        rw [Nat.cast_add (inv a₀) 1, Nat.cast_one]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ U_pos.le) h2
        rw [← ha]
        exact one_div_le_one_div_of_le (by exact_mod_cast ha1) (by exact_mod_cast Nat.le_add_right a₀ i)
    obtain ⟨A', cur', tp', V', tr', L', hc, g1, g2⟩ := strp_sound (H := H) hX rfl hB hB2 hr hl ok ft hWb b3 b4 hc
    exact cells_sound hr ok hl ha rfl rfl b1 g1 ⟨b.t_pos, _, E, _, m2, b.used, g2⟩ hc

theorem grid_sound {K : Mc} {B : ℕ} {cur tp w h e s t A V tr} (hT : TabOk T N) (g : Good T S₀ C w h e s t A V tr) (hr2 : r ≤ 2 ^ 28) (hB2 : B ≤ 512)
    (hc : grid T K r B w h e s t A cur tp V tr = true) : Reach T S₀ C K := by
  obtain ⟨W, H, S, L, g1, g2, g3, g4, g5, g6, ht, Rw, E, La, g7, g8, g9⟩ := g
  unfold grid at hc
  rw [br_eq] at hc
  split_ifs at hc with h0
  rw [beq_iff] at h0
  have hrB : r * B ≠ 0 := h0
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => hrB (by rw [h, Nat.zero_mul])
  have hB : B ≠ 0 := fun h => hrB (by rw [h, Nat.mul_zero])
  obtain ⟨x, cur1, tp1, hc⟩ := rd_sound hc
  have b0 : BSt T C r H S Rw E La [] 0 0 0 Up.nil s t A V tr :=
    ⟨rfl, rfl, rfl, fun h => absurd rfl h, trivial, fun _ _ _ h => absurd h List.not_mem_nil, ht, disjoint_empty_right _, by
      show Used T t (La ∪ ∅); rw [union_empty]; exact g8, 0, 0, L, by rw [zero_add]; exact g6, Mv.refl _, g1, by rw [add_zero]; exact g9⟩
  obtain ⟨l, a₀, pe, c, bl, s', t', A', cur', tp', V', tr', f1, f2, f3⟩ := blk_sound hT hr hr2 g3 B b0 hc
  rw [List.length_nil, Nat.zero_add] at f1
  exact rest_sound hr hr2 g2 g3 g7 (fun h => hB (by rw [← f1, h]; rfl)) f1 hB2 f2 f3

end MeirMoser.Check
