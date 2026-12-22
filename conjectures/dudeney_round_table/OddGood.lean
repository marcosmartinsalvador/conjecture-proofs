import conjectures.dudeney_round_table.OddSwap

/-! When the repair works for `r = 2h + 1`: counting to three along a zigzag. -/

namespace DudeneyRoundTable
namespace Ord
variable {h : ℕ} (O : Ord h)

/-- The numbers behind a good order. `H` is the height along the zigzag `1, h+1, 2, h, 3, ...`: one step up to a later
block, one step down to an earlier one. `st` counts to three along the zigzag. -/
structure Good where
  H : ℕ → ℤ
  st : ℕ → ℕ
  step : ∀ b b', 1 ≤ b → b ≤ h + 1 → 1 ≤ b' → b' ≤ h + 1 → (b + b' = h + 2 ∨ b + b' = h + 3) →
    O.v b < O.v b' → (H b' - H b) % 3 = 1
  H1 : H 1 % 3 = 0
  Hz : H ((h + 3) / 2) % 3 = 2
  vz : O.v ((h + 3) / 2) = 1
  h3 : 3 ≤ h
  st0 : st 0 = 0
  st_step : ∀ i, 1 ≤ i → 2 * i + 3 ≤ h →
    ((H (h + 1 - i) % 3 = 1 ∨ H (2 + i) % 3 = 1) ∧ st (i - 1) ≠ 2 ∧ st i = 0) ∨
    (H (h + 1 - i) % 3 ≠ 1 ∧ H (2 + i) % 3 ≠ 1 ∧ st i = (st (i - 1) + 1) % 3)
  st_last : (h % 2 = 1 ∧ st ((h - 3) / 2) ≠ 2) ∨ (h % 2 = 0 ∧ st ((h - 3) / 2) ≠ 0)
  sums : ∀ s, 3 ≤ s → s < 2 * h + (h % 2) → (s ≤ h ∧ s % 2 = h % 2 ∨ h < s ∧ s % 2 ≠ h % 2) →
    ∃ j, 1 ≤ j ∧ j ≤ h ∧ O.u j + O.u (j + 1) = s

/-- Colour number `a`. -/
abbrev col (h a : ℕ) : ZMod (2 * h + 1) := (a : ZMod (2 * h + 1))

section
variable {Y : Type} (f : Pt (2 * h + 1) → Y)

theorem links {c : ZMod (2 * h + 1)} {D : Set (Pt (2 * h + 1))} (hD : ∀ v ∈ D, f (O.scheme.C c v) = f v)
    {b b' : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1) (hv : O.v b < O.v b')
    (hc : ((2 * (b + b') - 2 : ℕ) : ZMod (2 * h + 1)) = c) :
    (O.o b true ∈ D → f (O.o b' false) = f (O.o b true)) ∧
    (b' ≤ h → O.o b false ∈ D → f (O.e b' true) = f (O.o b false)) ∧
    (O.e b true ∈ D → f (O.o b' true) = f (O.e b true)) := by
  have hb : b ≤ h := by
    have := O.v_mem' b h1 h2
    have := O.v_mem' b' h1' h2'
    omega
  refine ⟨fun hd => ?_, fun hb' hd => ?_, fun hd => ?_⟩
  · rw [← hD _ hd, O.oo h1 h2 h1' h2' hv hc]
  · rw [← hD _ hd, O.oe h1 h2 h1' hb' hv.le hc]
  · rw [← hD _ hd, O.eo h1 hb h1' h2' hv hc]

theorem flip_o (hF : ∀ v, f (F v) = f v) {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) :
    f (O.o b false) = f (O.o b true) := by
  have m := O.v_mem' b h1 h2
  rw [← hF (O.o b true), o, o, F_sp (by omega) (by omega)]; rfl

theorem flip_e (hF : ∀ v, f (F v) = f v) {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h) :
    f (O.e b false) = f (O.e b true) := by
  have m := O.v_mem b h1 h2
  rw [← hF (O.e b true), e, e, F_sp (by omega) (by omega)]; rfl

/-- The point of block `b` on the strand that is exchanged. -/
def S1 (H : ℕ → ℤ) (b : ℕ) (I : Y) : Prop :=
  ((0 - H b) % 3 = 1 → f (O.o b true) = I) ∧ ((1 - H b) % 3 = 1 → f (O.o b false) = I) ∧
    ((2 - H b) % 3 = 1 → f (O.e b true) = I)

variable (G : O.Good)
include G

/-- Along a link that is used by the exchanged strand. -/
theorem S1_link {c : ZMod (2 * h + 1)} (hD : ∀ v ∈ O.W G.H, f (O.scheme.C c v) = f v) {b b' : ℕ} {I : Y}
    (h1 : 1 ≤ b) (h2 : b ≤ h) (h1' : 1 ≤ b') (h2' : b' ≤ h) (hn : b ≠ b')
    (hs : b + b' = h + 2 ∨ b + b' = h + 3)
    (hc : ((2 * (b + b') - 2 : ℕ) : ZMod (2 * h + 1)) = c) (hI : O.S1 f G.H b I) : O.S1 f G.H b' I := by
  have hc' : ((2 * (b' + b) - 2 : ℕ) : ZMod (2 * h + 1)) = c := by rw [add_comm b' b]; exact hc
  obtain ⟨i1, i2, i3⟩ := hI
  rcases Nat.lt_or_gt_of_ne (O.v_ne h1 (by omega) h1' (by omega) hn) with hv | hv
  · have st := G.step b b' h1 (by omega) h1' (by omega) hs hv
    obtain ⟨l1, l2, l3⟩ := O.links f hD h1 (by omega) h1' (by omega) hv hc
    rw [O.W_ot G.H h1 (by omega)] at l1
    rw [O.W_of G.H h1 (by omega)] at l2
    rw [O.W_et G.H h1 h2] at l3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [l3 (by omega)]; exact i3 (by omega)
    · rw [l1 (by omega)]; exact i1 (by omega)
    · rw [l2 h2' (by omega)]; exact i2 (by omega)
  · have st := G.step b' b h1' (by omega) h1 (by omega) (by omega) hv
    obtain ⟨l1, l2, l3⟩ := O.links f hD h1' (by omega) h1 (by omega) hv hc'
    rw [O.W_ot G.H h1' (by omega)] at l1
    rw [O.W_of G.H h1' (by omega)] at l2
    rw [O.W_et G.H h1' h2'] at l3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [← l1 (by omega)]; exact i2 (by omega)
    · rw [← l2 h2 (by omega)]; exact i3 (by omega)
    · rw [← l3 (by omega)]; exact i1 (by omega)

/-- What the two other strands give between two linked blocks. -/
theorem S0_link {c : ZMod (2 * h + 1)} (hD : ∀ v ∈ (O.W G.H)ᶜ, f (O.scheme.C c v) = f v) {b b' : ℕ}
    (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1) (hn : b ≠ b')
    (hs : b + b' = h + 2 ∨ b + b' = h + 3)
    (hc : ((2 * (b + b') - 2 : ℕ) : ZMod (2 * h + 1)) = c) :
    ((G.H b' - G.H b) % 3 = 1 ∧ (G.H b % 3 ≠ 2 → f (O.o b' false) = f (O.o b true)) ∧
      (b' ≤ h → G.H b % 3 ≠ 0 → f (O.e b' true) = f (O.o b false)) ∧
      (G.H b % 3 ≠ 1 → f (O.o b' true) = f (O.e b true))) ∨
    ((G.H b - G.H b') % 3 = 1 ∧ (G.H b' % 3 ≠ 2 → f (O.o b false) = f (O.o b' true)) ∧
      (b ≤ h → G.H b' % 3 ≠ 0 → f (O.e b true) = f (O.o b' false)) ∧
      (G.H b' % 3 ≠ 1 → f (O.o b true) = f (O.e b' true))) := by
  have hc' : ((2 * (b' + b) - 2 : ℕ) : ZMod (2 * h + 1)) = c := by rw [add_comm b' b]; exact hc
  have m := O.v_mem' b h1 h2
  have m' := O.v_mem' b' h1' h2'
  rcases Nat.lt_or_gt_of_ne (O.v_ne h1 (by omega) h1' (by omega) hn) with hv | hv
  · left
    have st := G.step b b' h1 (by omega) h1' (by omega) hs hv
    obtain ⟨l1, l2, l3⟩ := O.links f hD h1 (by omega) h1' (by omega) hv hc
    rw [Set.mem_compl_iff, O.W_ot G.H h1 (by omega)] at l1
    rw [Set.mem_compl_iff, O.W_of G.H h1 (by omega)] at l2
    rw [Set.mem_compl_iff, O.W_et G.H h1 (by omega)] at l3
    exact ⟨st, fun h => l1 (by omega), fun hb h => l2 hb (by omega), fun h => l3 (by omega)⟩
  · right
    have st := G.step b' b h1' (by omega) h1 (by omega) (by omega) hv
    obtain ⟨l1, l2, l3⟩ := O.links f hD h1' (by omega) h1 (by omega) hv hc'
    rw [Set.mem_compl_iff, O.W_ot G.H h1' (by omega)] at l1
    rw [Set.mem_compl_iff, O.W_of G.H h1' (by omega)] at l2
    rw [Set.mem_compl_iff, O.W_et G.H h1' (by omega)] at l3
    exact ⟨st, fun h => l1 (by omega), fun hb h => l2 hb (by omega), fun h => l3 (by omega)⟩

/-- All points of a block have the value `I`. -/
def All (b : ℕ) (I : Y) : Prop :=
  f (O.o b true) = I ∧ f (O.o b false) = I ∧ (b ≤ h → f (O.e b true) = I ∧ f (O.e b false) = I)

omit G in
theorem All.S1 {O : Ord h} {f : Pt (2 * h + 1) → Y} {b : ℕ} {I : Y} (hb : b ≤ h) (hA : O.All f b I) (H : ℕ → ℤ) :
    O.S1 f H b I := ⟨fun _ => hA.1, fun _ => hA.2.1, fun _ => (hA.2.2 hb).1⟩

/-- The first new matching is one round. -/
theorem round1 (hF : ∀ v, f (F v) = f v) (hW : ∀ v ∈ O.W G.H, f (O.scheme.C (col h 3) v) = f v)
    (hN : ∀ v ∈ (O.W G.H)ᶜ, f (O.scheme.C (col h 1) v) = f v) (v w : Pt (2 * h + 1)) : f v = f w := by
  have h3 := G.h3
  have H1 := G.H1
  have c1 : ∀ a k, a = 1 + (2 * h + 1) * k → ((a : ℕ) : ZMod (2 * h + 1)) = col h 1 := fun a k h => cast_eq k h
  have c3 : ∀ a k, a = 3 + (2 * h + 1) * k → ((a : ℕ) : ZMod (2 * h + 1)) = col h 3 := fun a k h => cast_eq k h
  have f0 : f (some 0) = f none := by simpa [F] using hF none
  have fo := fun b h1 h2 => O.flip_o f hF (b := b) h1 h2
  have fe := fun b h1 h2 => O.flip_e f hF (b := b) h1 h2
  -- blocks 1 and h + 1
  have b1 : O.All f 1 (f none) ∧ O.All f (h + 1) (f none) := by
    have a1 : f (O.e 1 false) = f none := by
      have := hW _ (O.W_ef G.H (b := 1) le_rfl (by omega))
      rw [(O.ei le_rfl (by omega) (c3 (4 * 1 - 1) 0 (by omega))).2] at this
      exact this.symm
    have a2 := O.S0_link f G hN (b := 1) (b' := h + 1) le_rfl (by omega) (by omega) le_rfl (by omega) (by omega)
      (c1 _ 1 (by omega))
    have a3 := fo 1 le_rfl (by omega)
    have a4 := fe 1 le_rfl (by omega)
    have a5 := fo (h + 1) (by omega) le_rfl
    have a6 : O.v 1 < O.v (h + 1) := by
      have := O.v_mem 1 le_rfl (by omega); rw [O.v_top]; omega
    have a7 := G.step 1 (h + 1) le_rfl (by omega) (by omega) le_rfl (by omega) a6
    rcases a2 with ⟨_, l1, _, l3⟩ | ⟨s, _⟩
    · have l1 := l1 (by omega)
      have l3 := l3 (by omega)
      refine ⟨⟨?_, ?_, fun _ => ⟨?_, a1⟩⟩, ⟨?_, ?_, fun hh => absurd hh (by omega)⟩⟩ <;> simp_all
    · omega
  -- a linked pair of blocks
  have pair : ∀ b b', 2 ≤ b → b ≤ h → 2 ≤ b' → b' ≤ h → b ≠ b' → b + b' = h + 2 → O.S1 f G.H b (f none) →
      O.All f b (f none) ∧ O.All f b' (f none) := by
    intro b b' h1 h2 h1' h2' hn hs hI
    have a2 := O.S0_link f G hN (b := b) (b' := b') (by omega) (by omega) (by omega) (by omega) hn (by omega)
      (c1 _ 1 (by omega))
    have a3 := fo b (by omega) (by omega)
    have a4 := fe b (by omega) (by omega)
    have a5 := fo b' (by omega) (by omega)
    have a6 := fe b' (by omega) (by omega)
    have a7 : f (O.e b' false) = f (O.e b false) := by
      rw [← hW _ (O.W_ef G.H (b := b) (by omega) h2), O.ee (by omega) h2 (by omega) h2' hn (c3 _ 1 (by omega))]
    obtain ⟨i1, i2, i3⟩ := hI
    have hm : G.H b % 3 = 0 ∨ G.H b % 3 = 1 ∨ G.H b % 3 = 2 := by omega
    unfold All
    rcases a2 with ⟨st, l1, l2, l3⟩ | ⟨st, l1, l2, l3⟩ <;> rcases hm with hm | hm | hm
    · have := l1 (by omega); have := l3 (by omega); have := i2 (by omega); simp_all
    · have := l1 (by omega); have := l2 h2' (by omega); have := i3 (by omega); simp_all
    · have := l2 h2' (by omega); have := l3 (by omega); have := i1 (by omega); simp_all
    · have := l2 h2 (by omega); have := l3 (by omega); have := i2 (by omega); simp_all
    · have := l1 (by omega); have := l3 (by omega); have := i3 (by omega); simp_all
    · have := l1 (by omega); have := l2 h2 (by omega); have := i1 (by omega); simp_all
  have pairs : ∀ i, 2 * i < h → O.All f (1 + i) (f none) ∧ O.All f (h + 1 - i) (f none) := by
    intro i
    induction i with
    | zero => intro _; exact b1
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      refine (fun (hh : O.S1 f G.H (1 + (i + 1)) (f none)) =>
        pair (1 + (i + 1)) (h + 1 - (i + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hh) ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · -- from block 1 to block 2
        have g1 : f (O.o 2 false) = f none := by
          have := hW _ ((O.W_of G.H (b := 1) le_rfl (by omega)).2 (by omega))
          rw [O.oo' le_rfl (by omega) (b' := 2) (by omega) (by omega) (by omega) (c3 _ 0 (by omega))] at this
          rw [this]; exact ih.1.2.1
        have g2 : G.H 2 % 3 = 0 := by
          have a6 : O.v 2 < O.v (h + 1) := by
            have := O.v_mem 2 (by omega) (by omega); rw [O.v_top]; omega
          have a7 := G.step 2 (h + 1) (by omega) (by omega) (by omega) le_rfl (by omega) a6
          have a6' : O.v 1 < O.v (h + 1) := by
            have := O.v_mem 1 le_rfl (by omega); rw [O.v_top]; omega
          have a7' := G.step 1 (h + 1) le_rfl (by omega) (by omega) le_rfl (by omega) a6'
          omega
        show O.S1 f G.H 2 (f none)
        exact ⟨fun h => absurd h (by omega), fun _ => g1, fun h => absurd h (by omega)⟩
      · exact O.S1_link f G hW (b := h + 1 - i) (b' := 1 + (i + 1)) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (c3 _ 1 (by omega)) (ih.2.S1 (by omega) _)
  have blocks : ∀ b, 1 ≤ b → b ≤ h + 1 → O.All f b (f none) := by
    intro b hb hb'
    rcases Nat.lt_trichotomy (2 * b) (h + 2) with hlt | heq | hgt
    · have := (pairs (b - 1) (by omega)).1
      rwa [show 1 + (b - 1) = b by omega] at this
    · -- the middle block
      have hz : (h + 3) / 2 = b := by omega
      have Hz := G.Hz
      rw [hz] at Hz
      have a1 := (pairs (b - 2) (by omega)).2
      rw [show h + 1 - (b - 2) = b + 1 by omega] at a1
      have a2 := O.S1_link f G hW (b := b + 1) (b' := b) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (c3 _ 1 (by omega)) (a1.S1 (by omega) _)
      have a3 := a2.1 (by omega)
      have a4 := fo b hb hb'
      have a5 := fe b hb (by omega)
      have a6 : f (O.e b true) = f (O.o b false) := by
        rw [← hN (O.o b false) (by rw [Set.mem_compl_iff, O.W_of G.H hb hb']; omega),
          O.oe hb hb' hb (by omega) le_rfl (c1 _ 1 (by omega))]
      exact ⟨a3, by rw [a4, a3], fun _ => ⟨by rw [a6, a4, a3], by rw [a5, a6, a4, a3]⟩⟩
    · have := (pairs (h + 1 - b) (by omega)).2
      rwa [show h + 1 - (h + 1 - b) = b by omega] at this
  have all : ∀ v, f v = f none := by
    intro v
    rcases O.points v with rfl | rfl | ⟨b, s, h1, h2, rfl⟩ | ⟨b, s, h1, h2, rfl⟩
    · rfl
    · exact f0
    · have := blocks b h1 h2
      cases s
      · exact this.2.1
      · exact this.1
    · have := (blocks b h1 (by omega)).2.2 h2
      cases s
      · exact this.2
      · exact this.1
  rw [all v, all w]

/-- The second new matching is one round. -/
theorem round3 (hF : ∀ v, f (F v) = f v) (hW : ∀ v ∈ O.W G.H, f (O.scheme.C (col h 1) v) = f v)
    (hN : ∀ v ∈ (O.W G.H)ᶜ, f (O.scheme.C (col h 3) v) = f v) (v w : Pt (2 * h + 1)) : f v = f w := by
  have h3 := G.h3
  have H1 := G.H1
  have c1 : ∀ a k, a = 1 + (2 * h + 1) * k → ((a : ℕ) : ZMod (2 * h + 1)) = col h 1 := fun a k h => cast_eq k h
  have c3 : ∀ a k, a = 3 + (2 * h + 1) * k → ((a : ℕ) : ZMod (2 * h + 1)) = col h 3 := fun a k h => cast_eq k h
  have f0 : f (some 0) = f none := by simpa [F] using hF none
  have fo := fun b h1 h2 => O.flip_o f hF (b := b) h1 h2
  have fe := fun b h1 h2 => O.flip_e f hF (b := b) h1 h2
  have Hz := G.Hz
  have H2 : G.H 2 % 3 = 0 ∧ G.H (h + 1) % 3 = 1 := by
    have a6 : O.v 2 < O.v (h + 1) := by
      have := O.v_mem 2 (by omega) (by omega); rw [O.v_top]; omega
    have a7 := G.step 2 (h + 1) (by omega) (by omega) (by omega) le_rfl (by omega) a6
    have a6' : O.v 1 < O.v (h + 1) := by
      have := O.v_mem 1 le_rfl (by omega); rw [O.v_top]; omega
    have a7' := G.step 1 (h + 1) le_rfl (by omega) (by omega) le_rfl (by omega) a6'
    omega
  -- block 1
  have b1 : O.All f 1 (f none) := by
    have a1 : f (O.o 1 false) = f none := by
      have := hW _ ((O.W_of G.H (b := 1) le_rfl (by omega)).2 (by omega))
      rw [(O.oi le_rfl (by omega) (c1 (4 * 1 - 3) 0 (by omega))).2] at this
      exact this.symm
    have a2 : f (O.e 1 true) = f (O.o 1 true) := by
      rw [← hN (O.o 1 true) (by rw [Set.mem_compl_iff, O.W_ot G.H le_rfl (by omega)]; omega),
        O.oe' le_rfl (by omega) (c3 _ 0 (by omega))]
    have a3 := fo 1 le_rfl (by omega)
    have a4 := fe 1 le_rfl (by omega)
    refine ⟨?_, a1, fun _ => ⟨?_, ?_⟩⟩ <;> simp_all
  -- `e⁻` points
  have elink : ∀ b b', 1 ≤ b → 1 ≤ b' → b + b' = h + 1 → b ≠ b' → f (O.e b' false) = f (O.e b false) := by
    intro b b' h1 h1' hs hn
    rw [← hW _ (O.W_ef G.H (b := b) h1 (by omega)), O.ee h1 (by omega) h1' (by omega) hn (c1 _ 1 (by omega))]
  -- the state after pair number `i`
  let Two : ℕ → Y → Prop := fun b y =>
    (f (O.o b true) = f none ∨ f (O.o b true) = y) ∧ (b ≤ h → f (O.e b true) = f none ∨ f (O.e b true) = y)
  -- inside a pair
  have inner : ∀ b b', 2 ≤ b → b ≤ h → 2 ≤ b' → b' ≤ h → b ≠ b' → b + b' = h + 3 → ∀ x y, O.S1 f G.H b x → O.S1 f G.H b' y →
      ((G.H b % 3 = 1 ∨ G.H b' % 3 = 1) → f (O.e b false) = x ∧ f (O.e b' false) = y) ∧
      (G.H b % 3 ≠ 1 → G.H b' % 3 ≠ 1 → f (O.e b' false) = x ∧ f (O.e b false) = y) ∧
      (f (O.o b true) = x ∨ f (O.o b true) = y) ∧ (f (O.e b true) = x ∨ f (O.e b true) = y) ∧
      (f (O.o b' true) = x ∨ f (O.o b' true) = y) ∧ (f (O.e b' true) = x ∨ f (O.e b' true) = y) := by
    intro b b' h1 h2 h1' h2' hn hs x y hx hy
    have a2 := O.S0_link f G hN (b := b) (b' := b') (by omega) (by omega) (by omega) (by omega) hn (by omega)
      (c3 _ 1 (by omega))
    have a3 := fo b (by omega) (by omega)
    have a4 := fe b (by omega) (by omega)
    have a5 := fo b' (by omega) (by omega)
    have a6 := fe b' (by omega) (by omega)
    obtain ⟨i1, i2, i3⟩ := hx
    obtain ⟨j1, j2, j3⟩ := hy
    have hm : G.H b % 3 = 0 ∨ G.H b % 3 = 1 ∨ G.H b % 3 = 2 := by omega
    rcases a2 with ⟨st, l1, l2, l3⟩ | ⟨st, l1, l2, l3⟩ <;> rcases hm with hm | hm | hm
    · have hm' : G.H b' % 3 = 1 := by omega
      have := l1 (by omega); have := l3 (by omega); have := i2 (by omega); have := j3 (by omega); simp_all
    · have hm' : G.H b' % 3 = 2 := by omega
      have := l1 (by omega); have := l2 h2' (by omega); have := i3 (by omega); have := j1 (by omega); simp_all
    · have hm' : G.H b' % 3 = 0 := by omega
      have := l2 h2' (by omega); have := l3 (by omega); have := i1 (by omega); have := j2 (by omega)
      refine ⟨fun h => absurd h (by omega), fun _ _ => ?_, ?_⟩ <;> simp_all
    · have hm' : G.H b' % 3 = 2 := by omega
      have := l2 h2 (by omega); have := l3 (by omega); have := i2 (by omega); have := j1 (by omega)
      refine ⟨fun h => absurd h (by omega), fun _ _ => ?_, ?_⟩ <;> simp_all
    · have hm' : G.H b' % 3 = 0 := by omega
      have := l1 (by omega); have := l3 (by omega); have := i3 (by omega); have := j2 (by omega); simp_all
    · have hm' : G.H b' % 3 = 1 := by omega
      have := l1 (by omega); have := l2 h2 (by omega); have := i1 (by omega); have := j3 (by omega); simp_all
  have ex1 : ∀ b, 1 ≤ b → b ≤ h → ∃ x, O.S1 f G.H b x := by
    intro b _ _
    have hm : G.H b % 3 = 0 ∨ G.H b % 3 = 1 ∨ G.H b % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · exact ⟨f (O.o b false), fun h => absurd h (by omega), fun _ => rfl, fun h => absurd h (by omega)⟩
    · exact ⟨f (O.e b true), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => rfl⟩
    · exact ⟨f (O.o b true), fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  have inv : ∀ i, 2 * i + 3 ≤ h → ∃ y w,
      O.S1 f G.H (2 + i) w ∧
      ((G.st i = 0 ∧ f (O.e (1 + i) false) = f none ∧ w = y ∧ f (O.e (2 + i) false) = y) ∨
       (G.st i = 1 ∧ w = f none ∧ f (O.e (1 + i) false) = y ∧ f (O.e (2 + i) false) = y) ∨
       (G.st i = 2 ∧ f (O.e (2 + i) false) = f none ∧ w = y ∧ f (O.e (1 + i) false) = y)) ∧
      (∀ b, 1 ≤ b → b ≤ 2 + i → Two b y) ∧ (∀ b, h + 1 - i ≤ b → b ≤ h + 1 → Two b y) := by
    intro i
    induction i with
    | zero =>
      intro _
      have a2 := O.S0_link f G hN (b := 2) (b' := h + 1) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
        (c3 _ 1 (by omega))
      have a3 := fo 2 (by omega) (by omega)
      have a4 := fe 2 (by omega) (by omega)
      have a5 := fo (h + 1) (by omega) le_rfl
      rcases a2 with ⟨st, l1, l2, l3⟩ | ⟨st, _⟩
      · have l1 := l1 (by omega)
        have l3 := l3 (by omega)
        have a6 : O.S1 f G.H 2 (f (O.o 2 true)) :=
          ⟨fun h => absurd h (by omega), fun _ => a3, fun h => absurd h (by omega)⟩
        refine ⟨f (O.o 2 true), f (O.o 2 true), a6,
          Or.inl ⟨G.st0, (b1.2.2 (by omega)).2, rfl, ?_⟩, ?_, ?_⟩
        · show f (O.e 2 false) = _
          simp_all
        · intro b hb hb'
          have : b = 1 ∨ b = 2 := by omega
          rcases this with rfl | rfl
          · exact ⟨Or.inl b1.1, fun _ => Or.inl (b1.2.2 (by omega)).1⟩
          · refine ⟨Or.inr rfl, fun _ => Or.inr ?_⟩
            simp_all
        · intro b hb hb'
          obtain rfl : b = h + 1 := by omega
          refine ⟨Or.inr ?_, fun h => absurd h (by omega)⟩
          simp_all
      · omega
    | succ i ih =>
      intro hi
      obtain ⟨y, w, hw, hs, hb, hb'⟩ := ih (by omega)
      obtain ⟨w', hw'⟩ := ex1 (2 + (i + 1)) (by omega) (by omega)
      have ha := O.S1_link f G hW (b := 2 + i) (b' := h - i) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (c1 _ 1 (by omega)) hw
      have hin := inner (h - i) (2 + (i + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w w' ha hw'
      have he := elink (h - i) (1 + i) (by omega) (by omega) (by omega) (by omega)
      have hst := G.st_step (i + 1) (by omega) (by omega)
      rw [show h + 1 - (i + 1) = h - i by omega, Nat.add_sub_cancel] at hst
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hin
      have key : ∃ y', ((w' = y' ∨ w' = f none) ∧ (y = f none ∨ y = y')) ∧
          ((G.st (i + 1) = 0 ∧ f (O.e (1 + (i + 1)) false) = f none ∧ w' = y' ∧ f (O.e (2 + (i + 1)) false) = y') ∨
           (G.st (i + 1) = 1 ∧ w' = f none ∧ f (O.e (1 + (i + 1)) false) = y' ∧ f (O.e (2 + (i + 1)) false) = y') ∨
           (G.st (i + 1) = 2 ∧ f (O.e (2 + (i + 1)) false) = f none ∧ w' = y' ∧ f (O.e (1 + (i + 1)) false) = y')) := by
        have e2 : 1 + (i + 1) = 2 + i := by omega
        rw [e2]
        rcases hst with ⟨hU, hn2, hs0⟩ | ⟨hX, hX', hs1⟩
        · obtain ⟨q1, q2⟩ := p1 hU
          rcases hs with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, _⟩
          · refine ⟨w', ⟨Or.inl rfl, Or.inl ?_⟩, Or.inl ⟨hs0, ?_, rfl, q2⟩⟩
            · rw [← s3, ← q1, ← he, s2]
            · rw [s4, ← s3, ← q1, ← he, s2]
          · refine ⟨w', ⟨Or.inl rfl, Or.inl ?_⟩, Or.inl ⟨hs0, ?_, rfl, q2⟩⟩
            · rw [← s3, he, q1, s2]
            · rw [s4, ← s3, he, q1, s2]
          · exact absurd s1 hn2
        · obtain ⟨q1, q2⟩ := p2 hX hX'
          rcases hs with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
          · refine ⟨y, ⟨Or.inr ?_, Or.inr rfl⟩, Or.inr (Or.inl ⟨by rw [hs1, s1], ?_, s4, by rw [q1, s3]⟩)⟩ <;>
              rw [← q2, ← he, s2]
          · refine ⟨y, ⟨Or.inl ?_, Or.inr rfl⟩, Or.inr (Or.inr ⟨by rw [hs1, s1], by rw [q1, s2], ?_, s4⟩)⟩ <;>
              rw [← q2, ← he, s3]
          · refine ⟨y, ⟨Or.inl ?_, Or.inr rfl⟩, Or.inl ⟨by rw [hs1, s1], s2, ?_, by rw [q1, s3]⟩⟩ <;>
              rw [← q2, ← he, s4]
      obtain ⟨y', ⟨k1, k2⟩, k3⟩ := key
      have hwy : w = f none ∨ w = y := by
        rcases hs with ⟨_, _, s, _⟩ | ⟨_, s, _⟩ | ⟨_, _, s, _⟩
        · exact Or.inr s
        · exact Or.inl s
        · exact Or.inr s
      have mono : ∀ t, t = f none ∨ t = y → t = f none ∨ t = y' := by
        rintro t (rfl | rfl)
        · exact Or.inl rfl
        · exact k2
      have two : ∀ t, t = w ∨ t = w' → t = f none ∨ t = y' := by
        rintro t (rfl | rfl)
        · exact mono _ hwy
        · exact k1.symm
      refine ⟨y', w', hw', k3, ?_, ?_⟩
      · intro b h1 h2
        rcases Nat.lt_or_ge b (2 + (i + 1)) with hlt | hge
        · obtain ⟨g1, g2⟩ := hb b h1 (by omega)
          exact ⟨mono _ g1, fun hh => mono _ (g2 hh)⟩
        · obtain rfl : b = 2 + (i + 1) := by omega
          exact ⟨two _ p5, fun _ => two _ p6⟩
      · intro b h1 h2
        rcases Nat.lt_or_ge (h - i) b with hlt | hge
        · obtain ⟨g1, g2⟩ := hb' b (by omega) h2
          exact ⟨mono _ g1, fun hh => mono _ (g2 hh)⟩
        · obtain rfl : b = h - i := by omega
          exact ⟨two _ p3, fun _ => two _ p4⟩
  -- the end of the zigzag
  have blocks : ∀ b, 1 ≤ b → b ≤ h + 1 → f (O.o b true) = f none ∧ (b ≤ h → f (O.e b true) = f none) := by
    obtain ⟨y, w, hw, hs, hb, hb'⟩ := inv ((h - 3) / 2) (by omega)
    have hz1 := fo ((h + 3) / 2) (by omega) (by omega)
    have hz2 := fe ((h + 3) / 2) (by omega) (by omega)
    rcases G.st_last with ⟨hodd, hst⟩ | ⟨heven, hst⟩
    · -- `h` odd
      have e1 : 2 + (h - 3) / 2 = (h + 1) / 2 := by omega
      have e2 : 1 + (h - 3) / 2 = (h - 1) / 2 := by omega
      rw [e1] at hw hb
      rw [e1, e2] at hs
      have a1 := O.S1_link f G hW (b := (h + 1) / 2) (b' := (h + 3) / 2) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (c1 _ 1 (by omega)) hw
      have a2 := a1.1 (by omega)
      have a3 := elink ((h - 1) / 2) ((h + 3) / 2) (by omega) (by omega) (by omega) (by omega)
      have a4 : f (O.e ((h + 3) / 2) true) = f (O.o ((h + 3) / 2) false) := by
        rw [← hN (O.o ((h + 3) / 2) false) (by rw [Set.mem_compl_iff, O.W_of G.H (by omega) (by omega)]; omega),
          O.oe (by omega) (by omega) (by omega) (by omega) le_rfl (c3 _ 1 (by omega))]
      have a5 : f (O.e ((h + 1) / 2) false) = f none := by
        rw [← f0, ← hW _ (O.W_zero G.H), (O.e0 (b := (h + 1) / 2) (by omega) (by omega) (c1 _ 1 (by omega))).1]
      have hy : y = f none ∧ w = f none := by
        rcases hs with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, _⟩
        · have : y = f none := by rw [← s4, a5]
          exact ⟨this, by rw [s3, this]⟩
        · exact ⟨by rw [← s4, a5], s2⟩
        · exact absurd s1 hst
      obtain ⟨rfl, rfl⟩ := hy
      intro b h1 h2
      rcases Nat.lt_trichotomy b ((h + 3) / 2) with hlt | rfl | hgt
      · obtain ⟨g1, g2⟩ := hb b h1 (by omega)
        exact ⟨by simpa using g1, fun hh => by simpa using g2 hh⟩
      · exact ⟨a2, fun _ => by rw [a4, hz1, a2]⟩
      · obtain ⟨g1, g2⟩ := hb' b (by omega) h2
        exact ⟨by simpa using g1, fun hh => by simpa using g2 hh⟩
    · -- `h` even
      have e1 : 2 + (h - 3) / 2 = h / 2 := by omega
      have e2 : 1 + (h - 3) / 2 = h / 2 - 1 := by omega
      have e3 : (h + 3) / 2 = h / 2 + 1 := by omega
      rw [e1] at hw hb
      rw [e1, e2] at hs
      have vz := G.vz
      rw [e3] at Hz hz1 hz2 vz
      have a1 := O.S1_link f G hW (b := h / 2) (b' := h / 2 + 2) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (c1 _ 1 (by omega)) hw
      have a2 : f (O.o (h / 2 + 1) true) = f none := by
        rw [← f0, ← hW _ (O.W_zero G.H), (O.o0 (b := h / 2 + 1) (by omega) (by omega) (c1 _ 1 (by omega))).1]
      have a3 : O.S1 f G.H (h / 2 + 1) (f none) :=
        ⟨fun _ => a2, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      have a4 : G.H (h / 2 + 2) % 3 = 0 := by
        have hv := O.v_mem (h / 2 + 2) (by omega) (by omega)
        have hv' := O.v_ne (b := h / 2 + 1) (b' := h / 2 + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        have := G.step (h / 2 + 1) (h / 2 + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      obtain ⟨_, p2, p3, p4, p5, p6⟩ := inner (h / 2 + 2) (h / 2 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) _ _ a1 a3
      obtain ⟨q1, q2⟩ := p2 (by omega) (by omega)
      have a5 := elink (h / 2) (h / 2 + 1) (by omega) (by omega) (by omega) (by omega)
      have a6 := elink (h / 2 - 1) (h / 2 + 2) (by omega) (by omega) (by omega) (by omega)
      have hy : y = f none ∧ w = f none := by
        rcases hs with ⟨s1, _⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
        · exact absurd s1 hst
        · exact ⟨by rw [← s4, ← a5, q1, s2], s2⟩
        · have : w = f none := by rw [← q1, a5, s2]
          exact ⟨by rw [← s3, this], this⟩
      obtain ⟨rfl, rfl⟩ := hy
      intro b h1 h2
      have hbs : b ≤ h / 2 ∨ b = h / 2 + 1 ∨ b = h / 2 + 2 ∨ h / 2 + 3 ≤ b := by omega
      rcases hbs with hh | rfl | rfl | hh
      · obtain ⟨g1, g2⟩ := hb b h1 hh
        exact ⟨by simpa using g1, fun hh => by simpa using g2 hh⟩
      · exact ⟨by simpa using p5, fun _ => by simpa using p6⟩
      · exact ⟨by simpa using p3, fun _ => by simpa using p4⟩
      · obtain ⟨g1, g2⟩ := hb' b (by omega) h2
        exact ⟨by simpa using g1, fun hh => by simpa using g2 hh⟩
  have all : ∀ v, f v = f none := by
    intro v
    rcases O.points v with rfl | rfl | ⟨b, s, h1, h2, rfl⟩ | ⟨b, s, h1, h2, rfl⟩
    · rfl
    · exact f0
    · have := (blocks b h1 h2).1
      cases s
      · rw [fo b h1 h2]; exact this
      · exact this
    · have := (blocks b h1 (by omega)).2 h2
      cases s
      · rw [fe b h1 h2]; exact this
      · exact this
  rw [all v, all w]

end
end Ord
end DudeneyRoundTable
