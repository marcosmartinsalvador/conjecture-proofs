import conjectures.dudeney_round_table.TwoSwap

/-! When the repair works for `r = 2h`, `h` odd. -/

namespace DudeneyRoundTable
namespace Ord2
variable {h : ℕ} (O : Ord2 h)

/-- The numbers behind a good order. The zigzag is `z, z + 1, z - 1, z + 2, ..., h - 1, 0` with `z = (h - 1) / 2`. -/
structure Good where
  H : ℕ → ℤ
  st : ℕ → ℕ
  u_last : O.u h = h - 1
  step : ∀ b b', b < h → b' < h → (b + b' = h ∨ b + b' = h - 1) → O.v b < O.v b' → (H b' - H b) % 3 = 1
  H0 : H 0 % 3 = 2
  Hz : H ((h - 1) / 2) % 3 = 2
  st0 : st 0 = 1
  st_step : ∀ i, 2 * i + 3 ≤ h →
    ((H ((h - 1) / 2 - i) % 3 = 1 ∨ H ((h + 1) / 2 + i) % 3 = 1) ∧ st i ≠ 2 ∧ st (i + 1) = 0) ∨
    (H ((h - 1) / 2 - i) % 3 ≠ 1 ∧ H ((h + 1) / 2 + i) % 3 ≠ 1 ∧ st (i + 1) = (st i + 1) % 3)
  st_last : st ((h - 1) / 2) ≠ 2
  sums : ∀ s, 1 ≤ s → s ≤ h - 2 → ∃ j, 1 ≤ j ∧ j < h ∧ (O.u j + O.u (j + 1) = s ∨ O.u j + O.u (j + 1) = s + h)

theorem flip_o {Y : Type} {f : Pt (2 * h) → Y} (hF : ∀ v, f (F v) = f v) {b : ℕ} (h2 : b < h) :
    f (O.o b false) = f (O.o b true) := by
  have m := O.v_mem b h2
  rw [← hF (O.o b true), o, o, F_sp (by omega) (by omega)]; split_ifs <;> rfl

theorem flip_e {Y : Type} {f : Pt (2 * h) → Y} (hF : ∀ v, f (F v) = f v) {b : ℕ} (h2 : b < h) :
    f (O.e b false) = f (O.e b true) := by
  have m := O.v_mem b h2
  rw [← hF (O.e b true), e, e, F_sp (by omega) (by omega)]; rfl

section
variable (G : O.Good) {Y : Type} (f : Pt (2 * h) → Y) (hF : ∀ v, f (F v) = f v)
include G hF

/-- Along a link that is used by the exchanged strand. -/
theorem on_link {c : ZMod (2 * h)} (hD : ∀ v ∈ O.W G.H, f (O.scheme.C c v) = f v) {b b' : ℕ} {I : Y}
    (h2 : b < h) (h2' : b' < h) (hn : b ≠ b') (hs : b + b' = h ∨ b + b' = h - 1)
    (hc : ((2 * (b + b') : ℕ) : ZMod (2 * h)) = c)
    (hI : On (fun b => f (O.o b true)) (fun b => f (O.e b true)) G.H b I) :
    On (fun b => f (O.o b true)) (fun b => f (O.e b true)) G.H b' I := by
  have hc' : ((2 * (b' + b) : ℕ) : ZMod (2 * h)) = c := by rw [add_comm b' b]; exact hc
  obtain ⟨i1, i2, i3⟩ := hI
  have fo := O.flip_o hF h2
  have fo' := O.flip_o hF h2'
  rcases Nat.lt_or_gt_of_ne (O.v_ne h2 h2' hn) with hv | hv
  · have st := G.step b b' h2 h2' hs hv
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hD _ ((O.W_et G.H h2).2 (by omega)); rw [O.eo h2 h2' hv hc] at this
      exact this.trans (i3 (by omega))
    · have := hD _ ((O.W_ot G.H h2).2 (by omega)); rw [O.oo h2 h2' hv hc, fo'] at this
      exact this.trans (i1 (by omega))
    · have := hD _ ((O.W_of G.H h2).2 (by omega)); rw [O.oe h2 h2' hv.le hc, fo] at this
      exact this.trans (i2 (by omega))
  · have st := G.step b' b h2' h2 (by omega) hv
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hD _ ((O.W_ot G.H h2').2 (by omega)); rw [O.oo h2' h2 hv hc', fo] at this
      exact this.symm.trans (i2 (by omega))
    · have := hD _ ((O.W_of G.H h2').2 (by omega)); rw [O.oe h2' h2 hv.le hc', fo'] at this
      exact this.symm.trans (i3 (by omega))
    · have := hD _ ((O.W_et G.H h2').2 (by omega)); rw [O.eo h2' h2 hv hc'] at this
      exact this.symm.trans (i1 (by omega))

/-- What the two other strands give between two linked blocks. -/
theorem off_link {c : ZMod (2 * h)} (hD : ∀ v ∈ (O.W G.H)ᶜ, f (O.scheme.C c v) = f v) {b b' : ℕ}
    (h2 : b < h) (h2' : b' < h) (hn : b ≠ b') (hs : b + b' = h ∨ b + b' = h - 1)
    (hc : ((2 * (b + b') : ℕ) : ZMod (2 * h)) = c) :
    Up (fun b => f (O.o b true)) (fun b => f (O.e b true)) G.H b b' ∨
      Up (fun b => f (O.o b true)) (fun b => f (O.e b true)) G.H b' b := by
  have hc' : ((2 * (b' + b) : ℕ) : ZMod (2 * h)) = c := by rw [add_comm b' b]; exact hc
  have fo := O.flip_o hF h2
  have fo' := O.flip_o hF h2'
  rcases Nat.lt_or_gt_of_ne (O.v_ne h2 h2' hn) with hv | hv
  · left
    refine ⟨G.step b b' h2 h2' hs hv, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hD (O.o b true) (by rw [Set.mem_compl_iff, O.W_ot G.H h2]; omega); rwa [O.oo h2 h2' hv hc, fo'] at this
    · have := hD (O.o b false) (by rw [Set.mem_compl_iff, O.W_of G.H h2]; omega); rwa [O.oe h2 h2' hv.le hc, fo] at this
    · have := hD (O.e b true) (by rw [Set.mem_compl_iff, O.W_et G.H h2]; omega); rwa [O.eo h2 h2' hv hc] at this
  · right
    refine ⟨G.step b' b h2' h2 (by omega) hv, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hD (O.o b' true) (by rw [Set.mem_compl_iff, O.W_ot G.H h2']; omega); rwa [O.oo h2' h2 hv hc', fo] at this
    · have := hD (O.o b' false) (by rw [Set.mem_compl_iff, O.W_of G.H h2']; omega); rwa [O.oe h2' h2 hv.le hc', fo'] at this
    · have := hD (O.e b' true) (by rw [Set.mem_compl_iff, O.W_et G.H h2']; omega); rwa [O.eo h2' h2 hv hc'] at this

omit G in
/-- It is enough to look at the blocks. -/
theorem all_of (hb : ∀ b, b < h → f (O.o b true) = f none ∧ f (O.e b true) = f none) (v w : Pt (2 * h)) : f v = f w := by
  have f0 : f (some 0) = f none := by simpa [F] using hF none
  have all : ∀ v, f v = f none := by
    intro v
    rcases O.points v with rfl | rfl | ⟨b, s, h2, rfl⟩ | ⟨b, s, h2, rfl⟩
    · rfl
    · exact f0
    · cases s
      · rw [O.flip_o hF h2]; exact (hb b h2).1
      · exact (hb b h2).1
    · cases s
      · rw [O.flip_e hF h2]; exact (hb b h2).2
      · exact (hb b h2).2
  rw [all v, all w]

/-- The first new matching is one round. -/
theorem roundA (hW : ∀ v ∈ O.W G.H, f (O.scheme.C 0 v) = f v)
    (hN : ∀ v ∈ (O.W G.H)ᶜ, f (O.scheme.C (cP h) v) = f v) (v w : Pt (2 * h)) : f v = f w := by
  have h3 := O.h3
  have hodd := O.odd
  have Hz := G.Hz
  have f0 : f (some 0) = f none := by simpa [F] using hF none
  have start : f (O.o ((h - 1) / 2) true) = f none ∧ f (O.e ((h - 1) / 2) true) = f none := by
    have a1 := hW _ (O.W_ef G.H (b := (h - 1) / 2) (by omega))
    rw [O.e0.2, f0, O.flip_e hF (by omega)] at a1
    have a2 := hN (O.o ((h - 1) / 2) false) (by rw [Set.mem_compl_iff, O.W_of G.H (by omega)]; omega)
    rw [O.oe (by omega) (by omega) le_rfl (castP 0 (by omega)), O.flip_o hF (by omega)] at a2
    exact ⟨a2.symm.trans a1.symm, a1.symm⟩
  have main : ∀ i, 2 * i + 1 ≤ h → (f (O.o ((h - 1) / 2 - i) true) = f none ∧ f (O.e ((h - 1) / 2 - i) true) = f none) ∧
      (1 ≤ i → f (O.o ((h - 1) / 2 + i) true) = f none ∧ f (O.e ((h - 1) / 2 + i) true) = f none) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨start, fun h => absurd h (by omega)⟩
    | succ i ih =>
      intro hi
      obtain ⟨⟨a1, a2⟩, _⟩ := ih (by omega)
      have b1 := O.on_link G f hF hW (b := (h - 1) / 2 - i) (b' := (h - 1) / 2 + (i + 1)) (I := f none) (by omega) (by omega) (by omega)
        (by omega) (cast0 1 (by omega)) ⟨fun _ => a1, fun _ => a1, fun _ => a2⟩
      have b2 := O.off_link G f hF hN (b := (h - 1) / 2 + (i + 1)) (b' := (h - 1) / 2 - (i + 1)) (by omega) (by omega) (by omega)
        (by omega) (castP 0 (by omega))
      have b3 := hW _ (O.W_ef G.H (b := (h - 1) / 2 + (i + 1)) (by omega))
      rw [O.ee (b' := (h - 1) / 2 - (i + 1)) (by omega) (by omega) (by omega) (cast0 1 (by omega)), O.flip_e hF (by omega),
        O.flip_e hF (by omega)] at b3
      obtain ⟨c1, c2, c3, c4⟩ := pair b2 b1 b3
      exact ⟨⟨c3, c4⟩, fun _ => ⟨c1, c2⟩⟩
  refine O.all_of f hF (fun b hb => ?_) v w
  rcases Nat.lt_or_ge ((h - 1) / 2) b with hlt | hge
  · have := (main (b - (h - 1) / 2) (by omega)).2 (by omega)
    rwa [show (h - 1) / 2 + (b - (h - 1) / 2) = b by omega] at this
  · have := (main ((h - 1) / 2 - b) (by omega)).1
    rwa [show (h - 1) / 2 - ((h - 1) / 2 - b) = b by omega] at this

/-- The second new matching is one round. -/
theorem roundB (hW : ∀ v ∈ O.W G.H, f (O.scheme.C (cP h) v) = f v)
    (hN : ∀ v ∈ (O.W G.H)ᶜ, f (O.scheme.C 0 v) = f v) (v w : Pt (2 * h)) : f v = f w := by
  have h3 := O.h3
  have hodd := O.odd
  have Hz := G.Hz
  have H0 := G.H0
  have f0 : f (some 0) = f none := by simpa [F] using hF none
  set p : ℕ → Y := fun b => f (O.o b true) with hp
  set q : ℕ → Y := fun b => f (O.e b true) with hq
  have elink : ∀ b b', b < h → b' < h → b ≠ b' → b + b' = h - 2 → q b' = q b := by
    intro b b' h2 h2' hn hs
    have := hW _ (O.W_ef G.H (b := b) h2)
    rwa [O.ee h2 h2' hn (castP 0 (by omega)), O.flip_e hF h2, O.flip_e hF h2'] at this
  have start : On p q G.H ((h - 1) / 2) (f none) := by
    have a1 := hW _ (O.W_zero G.H)
    rw [O.o0.1, f0] at a1
    exact ⟨fun _ => a1, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  let Two : ℕ → Y → Prop := fun b y => (p b = f none ∨ p b = y) ∧ (q b = f none ∨ q b = y)
  have inv : ∀ i, 2 * i + 3 ≤ h → ∃ y w,
      On p q G.H ((h + 1) / 2 + i) w ∧
      ((G.st (i + 1) = 0 ∧ q ((h - 1) / 2 - (i + 1)) = f none ∧ w = y ∧ q ((h + 1) / 2 + i) = y) ∨
       (G.st (i + 1) = 1 ∧ w = f none ∧ q ((h - 1) / 2 - (i + 1)) = y ∧ q ((h + 1) / 2 + i) = y) ∨
       (G.st (i + 1) = 2 ∧ q ((h + 1) / 2 + i) = f none ∧ w = y ∧ q ((h - 1) / 2 - (i + 1)) = y)) ∧
      (∀ b, (h - 1) / 2 ≤ b + i → b ≤ (h + 1) / 2 + i → Two b y) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨w, hw⟩ := exists_on p q G.H ((h + 1) / 2)
      have hin := inner (p := p) (q := q) (O.off_link G f hF hN (b := (h - 1) / 2) (b' := (h + 1) / 2) (by omega) (by omega) (by omega)
        (by omega) (cast0 1 (by omega))) start hw
      have he := elink ((h - 1) / 2) ((h - 1) / 2 - 1) (by omega) (by omega) (by omega) (by omega)
      have hst := G.st_step 0 (by omega)
      have s0 := G.st0
      simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at hst ⊢
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hin
      refine ⟨w, w, hw, ?_, ?_⟩
      · rcases hst with ⟨hU, hn2, hs0⟩ | ⟨hX, hX', hs1⟩
        · obtain ⟨q1, q2⟩ := p1 hU
          exact Or.inl ⟨hs0, by rw [he]; exact q1, rfl, q2⟩
        · obtain ⟨q1, q2⟩ := p2 hX hX'
          exact Or.inr (Or.inr ⟨by rw [hs1, s0], q1, rfl, by rw [he]; exact q2⟩)
      · intro b h1 h2
        have : b = (h - 1) / 2 ∨ b = (h + 1) / 2 := by omega
        rcases this with rfl | rfl
        · exact ⟨p3, p4⟩
        · exact ⟨p5, p6⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, w, hw, hs, hb⟩ := ih (by omega)
      obtain ⟨w', hw'⟩ := exists_on p q G.H ((h + 1) / 2 + (i + 1))
      have ha : On p q G.H ((h - 1) / 2 - (i + 1)) w := O.on_link G f hF hW (b := (h + 1) / 2 + i) (b' := (h - 1) / 2 - (i + 1)) (by omega) (by omega) (by omega)
        (by omega) (castP 0 (by omega)) hw
      have hin := inner (p := p) (q := q) (O.off_link G f hF hN (b := (h - 1) / 2 - (i + 1)) (b' := (h + 1) / 2 + (i + 1)) (by omega) (by omega)
        (by omega) (by omega) (cast0 1 (by omega))) ha hw'
      have he := elink ((h + 1) / 2 + i) ((h - 1) / 2 - (i + 1 + 1)) (by omega) (by omega) (by omega) (by omega)
      have hst := G.st_step (i + 1) (by omega)
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hin
      have key : ∃ y', ((w' = y' ∨ w' = f none) ∧ (y = f none ∨ y = y')) ∧
          ((G.st (i + 1 + 1) = 0 ∧ q ((h - 1) / 2 - (i + 1 + 1)) = f none ∧ w' = y' ∧ q ((h + 1) / 2 + (i + 1)) = y') ∨
           (G.st (i + 1 + 1) = 1 ∧ w' = f none ∧ q ((h - 1) / 2 - (i + 1 + 1)) = y' ∧ q ((h + 1) / 2 + (i + 1)) = y') ∨
           (G.st (i + 1 + 1) = 2 ∧ q ((h + 1) / 2 + (i + 1)) = f none ∧ w' = y' ∧ q ((h - 1) / 2 - (i + 1 + 1)) = y')) := by
        rw [he]
        rcases hst with ⟨hU, hn2, hs0⟩ | ⟨hX, hX', hs1⟩
        · obtain ⟨q1, q2⟩ := p1 hU
          rcases hs with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, _⟩
          · have : y = f none := by rw [← s3, ← q1, s2]
            exact ⟨w', ⟨Or.inl rfl, Or.inl this⟩, Or.inl ⟨hs0, by rw [s4, this], rfl, q2⟩⟩
          · have : y = f none := by rw [← s3, q1, s2]
            exact ⟨w', ⟨Or.inl rfl, Or.inl this⟩, Or.inl ⟨hs0, by rw [s4, this], rfl, q2⟩⟩
          · exact absurd s1 hn2
        · obtain ⟨q1, q2⟩ := p2 hX hX'
          rcases hs with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
          · have : w' = f none := by rw [← q2, s2]
            exact ⟨y, ⟨Or.inr this, Or.inr rfl⟩, Or.inr (Or.inl ⟨by rw [hs1, s1], this, s4, by rw [q1, s3]⟩)⟩
          · have : w' = y := by rw [← q2, s3]
            exact ⟨y, ⟨Or.inl this, Or.inr rfl⟩, Or.inr (Or.inr ⟨by rw [hs1, s1], by rw [q1, s2], this, s4⟩)⟩
          · have : w' = y := by rw [← q2, s4]
            exact ⟨y, ⟨Or.inl this, Or.inr rfl⟩, Or.inl ⟨by rw [hs1, s1], s2, this, by rw [q1, s3]⟩⟩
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
      refine ⟨y', w', hw', k3, ?_⟩
      intro b h1 h2
      by_cases c1 : (h - 1) / 2 ≤ b + i ∧ b ≤ (h + 1) / 2 + i
      · obtain ⟨g1, g2⟩ := hb b c1.1 c1.2
        exact ⟨mono _ g1, mono _ g2⟩
      · have : b = (h - 1) / 2 - (i + 1) ∨ b = (h + 1) / 2 + (i + 1) := by omega
        rcases this with rfl | rfl
        · exact ⟨two _ p3, two _ p4⟩
        · exact ⟨two _ p5, two _ p6⟩
  obtain ⟨y, w, hw, hs, hb⟩ := inv ((h - 3) / 2) (by omega)
  have hst := G.st_last
  rw [show (h - 1) / 2 = (h - 3) / 2 + 1 by omega] at hst
  have e1 : (h + 1) / 2 + (h - 3) / 2 = h - 1 := by omega
  have e2 : (h - 1) / 2 - ((h - 3) / 2 + 1) = 0 := by omega
  rw [e1] at hw hs
  rw [e2] at hs
  have a1 : On p q G.H 0 w := O.on_link G f hF hW (b := h - 1) (b' := 0) (by omega) (by omega) (by omega) (by omega) (castP 0 (by omega)) hw
  have a2 : p 0 = w := a1.1 (by omega)
  have a3 : q 0 = p 0 := by
    have := hN (O.o 0 false) (by rw [Set.mem_compl_iff, O.W_of G.H (by omega)]; omega)
    rwa [O.oe (by omega) (by omega) le_rfl (cast0 0 (by omega)), O.flip_o hF (by omega)] at this
  have a4 : q (h - 1) = f none := by
    have := hW _ (O.W_ef G.H (b := h - 1) (by omega))
    rw [O.ei.2, O.flip_e hF (by omega)] at this
    exact this.symm
  have hy : y = f none ∧ w = f none := by
    rcases hs with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, _⟩
    · have : w = f none := by rw [← a2, ← a3, s2]
      exact ⟨by rw [← s3, this], this⟩
    · exact ⟨by rw [← s4, a4], s2⟩
    · exact absurd s1 hst
  obtain ⟨rfl, rfl⟩ := hy
  refine O.all_of f hF (fun b h2 => ?_) v w
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · exact ⟨a2, a3.trans a2⟩
  · obtain ⟨g1, g2⟩ := hb b (by omega) (by omega)
    exact ⟨by simpa using g1, by simpa using g2⟩

end
end Ord2
end DudeneyRoundTable
