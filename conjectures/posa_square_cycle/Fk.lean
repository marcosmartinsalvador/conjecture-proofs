import conjectures.posa_square_cycle.Chord
import Mathlib.Tactic.Abel

/-!
The chord bound (Fan and Kierstead): a point outside an optimal square cycle does not see the
pattern 1110(110)..(110)111.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

/-- closes goals `l₁ ~ l₂` for explicit lists -/
macro "perm_tac" : tactic => `(tactic| (
  rw [← Multiset.coe_eq_coe]
  simp only [seg_succ, seg_zero, List.cons_append, List.nil_append, List.append_nil,
    ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_assoc, add_zero,
    Nat.reduceAdd]
  try abel))

theorem Opt.no_move_perm (hC : Opt G c f) {t s : ℕ} (h1 : t + 2 ≤ s) (h2 : s ≤ t + c)
    (P Q : List V) (a m : ℕ) (hperm : P.Perm (Q ++ seg f a m)) (hQ : Q.Nodup)
    (hQo : ∀ q ∈ Q, ∀ t, f t ≠ q) (ha : t + 2 ≤ a) (hm : a + m ≤ s)
    (hp : SqP G (f t :: f (t + 1) :: (P ++ [f s, f (s + 1)]))) : Q.length + m + t + 2 ≤ s := by
  have h3 := hC.three
  have hl : P.length = Q.length + m := by rw [hperm.length_eq]; simp
  have := hC.no_move h1 h2 P ?_ ?_ hp
  · omega
  · rw [hperm.nodup_iff]
    refine List.Nodup.append hQ (seg_nodup hC.inj (by omega) a) ?_
    intro v hv hv'
    obtain ⟨i, _, _, rfl⟩ := mem_seg.1 hv'
    exact hQo _ hv i rfl
  · intro p hp i hi1 hi2
    rcases List.mem_append.1 (hperm.mem_iff.1 hp) with h | h
    · exact hQo _ h i
    · obtain ⟨k, hk1, hk2, rfl⟩ := mem_seg.1 h
      exact (hC.inj k i (by omega) (by omega)).symm

theorem Opt.no_four (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) (t : ℕ)
    (h0 : G.Adj x (f t)) (h1 : G.Adj x (f (t + 1))) (h2 : G.Adj x (f (t + 2)))
    (h3 : G.Adj x (f (t + 3))) : False := by
  have hc := hC.three
  have := hC.no_move_perm (t := t) (s := t + 2) le_rfl (by omega) [x] [x] (t + 2) 0
    (by perm_tac) (by simp) (by simpa using hx) le_rfl (by omega)
    (by simp [h0.symm, h1.symm, h2, h3, hC.adj1])
  simp at this

/-- blocks `q+1, q, q+2 | q+4, q+3, q+5 | ..` -/
def blk (f : ℕ → V) (q : ℕ) : ℕ → List V
  | 0 => [f (q + 1), f q, f (q + 2)]
  | i + 1 => blk f q i ++ [f (q + 3 * i + 4), f (q + 3 * i + 3), f (q + 3 * i + 5)]

theorem blk_perm (f : ℕ → V) (q i : ℕ) : (blk f q i).Perm (seg f q (3 * i + 3)) := by
  induction i with
  | zero => simp only [blk]; perm_tac
  | succ i ih =>
    rw [blk, show 3 * (i + 1) + 3 = 3 * i + 3 + 3 by ring, seg_add]
    refine ih.append ?_
    rw [← add_assoc]
    perm_tac

theorem blk_end (f : ℕ → V) (q i : ℕ) :
    ∃ pre, blk f q i = pre ++ [f (q + 3 * i), f (q + 3 * i + 2)] := by
  cases i with
  | zero => exact ⟨[f (q + 1)], by simp [blk]⟩
  | succ i =>
    exact ⟨blk f q i ++ [f (q + 3 * i + 4)], by
      simp [blk, show q + 3 * (i + 1) = q + 3 * i + 3 by ring]⟩

theorem blk_path (hC : CycF G c f) {x : V} {p : ℕ} (h1 : G.Adj x (f (p + 1)))
    (h2 : G.Adj x (f (p + 2))) (h3 : G.Adj x (f (p + 3))) (h5 : G.Adj x (f (p + 5))) (i : ℕ)
    (hF : ∀ l < i, G.Adj (f (p + 4 + 3 * l)) (f (p + 4 + 3 * l + 4))) :
    SqP G (f (p + 1) :: f (p + 2) :: x :: f (p + 3) :: blk f (p + 4) i) := by
  induction i with
  | zero =>
    simp [blk, h1.symm, h2.symm, h3, h5, hC.adj1, hC.adj2, (hC.adj1 (p + 4)).symm]
  | succ i ih =>
    have ih := ih (fun l hl => hF l (by omega))
    obtain ⟨pre, hpre⟩ := blk_end f (p + 4) i
    rw [blk]
    rw [hpre] at ih ⊢
    have := sqP_glue (f (p + 1) :: f (p + 2) :: x :: f (p + 3) :: pre) (f (p + 4 + 3 * i))
      (f (p + 4 + 3 * i + 2)) [f (p + 4 + 3 * i + 4), f (p + 4 + 3 * i + 3), f (p + 4 + 3 * i + 5)]
      (by simpa using ih) (by
        have := hF i (by omega)
        simp [this, hC.adj1, hC.adj2, (hC.adj1 (p + 4 + 3 * i + 3)).symm])
    simpa using this

/-- the exchanged cycles -/
theorem swap_zero (hC : CycF G c f) (hc : 5 ≤ c) {x : V} (hx : ∀ t, f t ≠ x) {p j : ℕ}
    (h2 : G.Adj x (f (p + 2))) (h3 : G.Adj x (f (p + 3)))
    (ha : ∀ i ≤ j, G.Adj x (f (p + 4 + 3 * i + 1)))
    (hb : ∀ i ≤ j, G.Adj x (f (p + 4 + 3 * i + 2))) :
    ∀ i ≤ j, CycF G c (swap c f (p + 4 + 3 * i) x) := by
  intro i hi
  have hl : G.Adj x (f (p + 2 + 3 * i)) ∧ G.Adj x (f (p + 2 + 3 * i + 1)) := by
    cases i with
    | zero => exact ⟨h2, h3⟩
    | succ i =>
      have h6 := ha i (by omega)
      have h7 := hb i (by omega)
      exact ⟨by convert h6 using 2; ring, by convert h7 using 2; ring⟩
  have := swap_cycF (z := p + 2 + 3 * i) hC hc hx hl.1 hl.2
    (by convert ha i hi using 2; ring) (by convert hb i hi using 2; ring)
  convert this using 2; ring

open Classical in
theorem chords_swap' (hC : CycF G c f) (z : ℕ) (x : V) {m : ℕ} (hm : 0 < m) (hmc : 2 * m < c) :
    chords G c m (swap c f (z + m) x) + (if G.Adj (f z) (f (z + m)) then 1 else 0)
      + (if G.Adj (f (z + m)) (f (z + 2 * m)) then 1 else 0)
    = chords G c m f + (if G.Adj (f z) x then 1 else 0)
      + (if G.Adj x (f (z + 2 * m)) then 1 else 0) :=
  chords_swap hC.per (fun z x t => by simp only [swap, Nat.add_mod_right, hC.per]) hm hmc

/-- with `x` at places 1, 2, 3 (also 5, 6): the chords 0-4 and 1-4 are not both there -/
theorem Opt.no_04 (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) (p : ℕ) (hc : 5 ≤ c)
    (h2 : G.Adj x (f (p + 2))) (h3 : G.Adj x (f (p + 3)))
    (h5 : G.Adj x (f (p + 5))) (h6 : G.Adj x (f (p + 6)))
    (h14 : G.Adj (f (p + 1)) (f (p + 4))) : ¬ G.Adj (f p) (f (p + 4)) := by
  intro h04
  have := hC.no_move_perm (t := p) (s := p + 5) (by omega) (by omega)
    [f (p + 4), f (p + 2), f (p + 3), x] [x] (p + 2) 3 (by perm_tac) (by simp)
    (by simpa using hx) (by omega) (by omega) (by
      simp [h04, h14, h2.symm, h3.symm, h5, h6, hC.adj1, hC.adj2, (hC.adj2 (p + 2)).symm,
        (hC.adj1 (p + 3)).symm])
  simp at this
  omega

/-- **The pattern 1110(110)..(110)**: consecutive zeros are not joined, and the 4-chords from the
zeros are there. -/
theorem Opt.fk_core (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) (p j : ℕ) (hj : 7 + 3 * j ≤ c)
    (h1 : G.Adj x (f (p + 1))) (h2 : G.Adj x (f (p + 2))) (h3 : G.Adj x (f (p + 3)))
    (hz : ∀ i ≤ j, ¬ G.Adj x (f (p + 4 + 3 * i)))
    (ha : ∀ i ≤ j, G.Adj x (f (p + 4 + 3 * i + 1)))
    (hb : ∀ i ≤ j, G.Adj x (f (p + 4 + 3 * i + 2))) :
    (∀ i ≤ j, ¬ G.Adj (f (p + 4 + 3 * i)) (f (p + 4 + 3 * i + 3))) ∧
      ∀ i < j, G.Adj (f (p + 4 + 3 * i)) (f (p + 4 + 3 * i + 4)) := by
  classical
  have ha0 := ha 0 (by omega)
  have hb0 := hb 0 (by omega)
  -- the longer cycle
  have hN : ∀ i ≤ j, (∀ l < i, G.Adj (f (p + 4 + 3 * l)) (f (p + 4 + 3 * l + 4))) →
      ¬ G.Adj (f (p + 4 + 3 * i)) (f (p + 4 + 3 * i + 3)) := by
    intro i hi hF hadj
    have hpath := blk_path hC.toCycF h1 h2 h3 ha0 i hF
    obtain ⟨pre, hpre⟩ := blk_end f (p + 4) i
    have hperm : (x :: f (p + 3) :: blk f (p + 4) i).Perm ([x] ++ seg f (p + 3) (3 * i + 4)) := by
      rw [show 3 * i + 4 = (3 * i + 3) + 1 by ring, seg_succ]
      simpa using (blk_perm f (p + 4) i)
    have := hC.no_move_perm (t := p + 1) (s := p + 4 + 3 * i + 3) (by omega) (by omega)
      _ _ _ _ hperm (by simp) (by simpa using hx) (by omega) (by omega) (by
        rw [hpre] at hpath ⊢
        have := sqP_glue (f (p + 1) :: f (p + 2) :: x :: f (p + 3) :: pre) (f (p + 4 + 3 * i))
          (f (p + 4 + 3 * i + 2)) [f (p + 4 + 3 * i + 3), f (p + 4 + 3 * i + 3 + 1)]
          (by simpa using hpath) (by simp [hadj, hC.adj1, hC.adj2])
        simpa using this)
    simp at this
    omega
  have hsw := swap_zero hC.toCycF (by omega) hx h2 h3 ha hb
  have h3c : ∀ i ≤ j, chords G c 3 (swap c f (p + 4 + 3 * i) x)
      + (if G.Adj (f (p + 1 + 3 * i)) (f (p + 4 + 3 * i)) then 1 else 0)
      + (if G.Adj (f (p + 4 + 3 * i)) (f (p + 4 + 3 * i + 3)) then 1 else 0)
      = chords G c 3 f + (if G.Adj (f (p + 1 + 3 * i)) x then 1 else 0)
      + (if G.Adj x (f (p + 4 + 3 * i + 3)) then 1 else 0) := by
    intro i _
    have := chords_swap' hC.toCycF (p + 1 + 3 * i) x (m := 3) (by omega) (by omega)
    rw [show p + 1 + 3 * i + 3 = p + 4 + 3 * i by ring,
      show p + 1 + 3 * i + 2 * 3 = p + 4 + 3 * i + 3 by ring] at this
    exact this
  have h4c : ∀ i ≤ j, 1 ≤ j → chords G c 4 (swap c f (p + 4 + 3 * i) x)
      + (if G.Adj (f (p + 3 * i)) (f (p + 4 + 3 * i)) then 1 else 0)
      + (if G.Adj (f (p + 4 + 3 * i)) (f (p + 4 + 3 * i + 4)) then 1 else 0)
      = chords G c 4 f + (if G.Adj (f (p + 3 * i)) x then 1 else 0)
      + (if G.Adj x (f (p + 4 + 3 * i + 4)) then 1 else 0) := by
    intro i _ _
    have := chords_swap' hC.toCycF (p + 3 * i) x (m := 4) (by omega) (by omega)
    rw [show p + 3 * i + 4 = p + 4 + 3 * i by ring,
      show p + 3 * i + 2 * 4 = p + 4 + 3 * i + 4 by ring] at this
    exact this
  -- the 4-chords, one after the other
  have hF : ∀ i < j, G.Adj (f (p + 4 + 3 * i)) (f (p + 4 + 3 * i + 4)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hNi := hN i (by omega) (fun l hl => ih l hl (by omega))
      have hopt := hC.opt _ (hsw i (by omega))
      have e3 := h3c i (by omega)
      have e4 := h4c i (by omega) (by omega)
      have hzn : ¬ G.Adj x (f (p + 4 + 3 * i + 3)) := by
        have := hz (i + 1) (by omega)
        rwa [show p + 4 + 3 * (i + 1) = p + 4 + 3 * i + 3 by ring] at this
      have ha8 : G.Adj x (f (p + 4 + 3 * i + 4)) := by
        have := ha (i + 1) (by omega)
        rwa [show p + 4 + 3 * (i + 1) + 1 = p + 4 + 3 * i + 4 by ring] at this
      rw [ite_eq_right hNi, ite_eq_right hzn] at e3
      rw [ite_eq_left ha8] at e4
      by_contra hno
      rw [ite_eq_right hno] at e4
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at e3 e4 hopt
        rw [ite_eq_left h1.symm] at e3
        have h14 : G.Adj (f (p + 1)) (f (p + 4)) := by
          by_contra h; rw [ite_eq_right h] at e3; omega
        rw [ite_eq_left h14] at e3
        have := hopt.2 (by omega)
        have h04 : G.Adj (f p) (f (p + 4)) := by
          by_contra h; rw [ite_eq_right h] at e4; omega
        exact hC.no_04 hx p (by omega) h2 h3 ha0 hb0 h14 h04
      | succ i =>
        have hN' := hN i (by omega) (fun l hl => ih l (by omega) (by omega))
        have hz' := hz i (by omega)
        rw [show p + 1 + 3 * (i + 1) = p + 4 + 3 * i by ring,
          show p + 4 + 3 * (i + 1) = p + 4 + 3 * i + 3 by ring, ite_eq_right hN',
          ite_eq_right (fun h => hz' h.symm)] at e3
        have hl : G.Adj (f (p + 3 * (i + 1))) x := by
          cases i with
          | zero => exact h3.symm
          | succ i =>
            have := (hb i (by omega)).symm
            rwa [show p + 4 + 3 * i + 2 = p + 3 * (i + 1 + 1) by ring] at this
        rw [ite_eq_left hl] at e4
        have := hopt.2 (by
          rw [show p + 4 + 3 * (i + 1) = p + 4 + 3 * i + 3 by ring]; omega)
        split_ifs at e4 <;> omega
  exact ⟨fun i hi => hN i hi (fun l hl => hF l (by omega)), hF⟩

/-- **No pattern 1110(110)..(110)111** on fewer than `c` places. -/
theorem Opt.no_fk (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) (p j : ℕ) (hj : 7 + 3 * j < c)
    (h1 : G.Adj x (f (p + 1))) (h2 : G.Adj x (f (p + 2))) (h3 : G.Adj x (f (p + 3)))
    (hz : ∀ i ≤ j, ¬ G.Adj x (f (p + 4 + 3 * i)))
    (ha : ∀ i ≤ j, G.Adj x (f (p + 4 + 3 * i + 1)))
    (hb : ∀ i ≤ j, G.Adj x (f (p + 4 + 3 * i + 2)))
    (he : G.Adj x (f (p + 4 + 3 * j + 3))) : False := by
  classical
  obtain ⟨hN, -⟩ := hC.fk_core hx p j hj.le h1 h2 h3 hz ha hb
  have hNj := hN j le_rfl
  have e3 := chords_swap' hC.toCycF (p + 1 + 3 * j) x (m := 3) (by omega) (by omega)
  rw [show p + 1 + 3 * j + 3 = p + 4 + 3 * j by ring,
    show p + 1 + 3 * j + 2 * 3 = p + 4 + 3 * j + 3 by ring] at e3
  have hopt := (hC.opt _ (swap_zero hC.toCycF (by omega) hx h2 h3 ha hb j le_rfl)).1
  rw [ite_eq_right hNj, ite_eq_left he] at e3
  cases j with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at e3 hopt
    rw [ite_eq_left h1.symm] at e3
    split_ifs at e3 <;> omega
  | succ j =>
    have hN' := hN j (by omega)
    rw [show p + 1 + 3 * (j + 1) = p + 4 + 3 * j by ring] at e3
    rw [show p + 4 + 3 * j + 3 = p + 4 + 3 * (j + 1) by ring] at hN'
    rw [ite_eq_right hN'] at e3
    omega

end Posa
