import conjectures.meir_moser_squares.SoundGrid6
import conjectures.meir_moser_squares.SoundPart

/-!
**The checker is right, part 13**: one step, a part.
-/

namespace MeirMoser.Check

open Finset

variable {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {C : ℕ → ℝ}

theorem oth_sound {K : Mc} {op i cur tp w h e s t A V tr} (hT : TabOk T N) (hi : i < P21) (g : Good T S₀ C w h e s t A V tr)
    (hc : oth T K op i w h e s t A cur tp V tr = true) : Reach T S₀ C K := by
  unfold oth at hc
  simp only [br_eq] at hc
  split_ifs at hc
  · exact dump_sound g hc
  · exact fin_sound g hc
  · obtain ⟨m₀, cur1, tp1, hc⟩ := rd_sound (c := fun m₀ cur tp => rd cur tp fun m₁ cur tp =>
      cut K w h e s t A V tr cur tp (Nat.shiftLeft (Nat.add m₀ (Nat.mul P29 m₁)) i)) hc
    obtain ⟨m₁, cur2, tp2, hc⟩ := rd_sound hc
    exact cut_sound g hc
  · refine grid_sound hT g ((Nat.mod_lt i (by norm_num)).le.trans (by norm_num)) ?_ hc
    have : P21 = 2097152 := by norm_num [P21]
    show i / 0x1000 ≤ 512
    omega

theorem step2_sound {K : Mc} {op tl i cur tp w h e s t A V tr} (hT : TabOk T N) (hi : i < P21) (g : Good T S₀ C w h e s t A V tr)
    (hc : step2 T K op tl i w h e s t A cur tp V tr = true) : Reach T S₀ C K := by
  unfold step2 at hc
  rw [br_eq] at hc
  split_ifs at hc
  · exact squ_sound hT g hc
  · exact oth_sound hT hi g hc

theorem step_sound {K : Mc} {cur tp w h e s t A V tr} (hT : TabOk T N) (g : Good T S₀ C w h e s t A V tr)
    (hc : step T K w h e s t A cur tp V tr = true) : Reach T S₀ C K := by
  unfold step at hc
  rw [br_and] at hc
  obtain ⟨x, cur1, tp1, hc⟩ := rd_sound hc.2
  unfold step1 at hc
  rw [br_eq] at hc
  have hi : Nat.mod x P21 < P21 := Nat.mod_lt x (by norm_num [P21])
  split_ifs at hc
  · exact step2_sound hT hi g hc
  · exact step2_sound hT hi g.turn hc

theorem steps_sound {K : Mc} (hT : TabOk T N) : ∀ n, Reach T S₀ C (steps T K n) → Reach T S₀ C K := by
  intro n
  induction n with
  | zero => exact id
  | succ n ih =>
    rintro ⟨w, h, e, s, t, A, cur, tp, V, tr, hc, g⟩
    exact ih (step_sound hT g hc)

/-- **A part that is accepted leads from the first state to the last one.** -/
theorem part_sound {n : ℕ} {tp : List ℕ} {w h e : ℕ} {B : List ℕ} {t A w' h' e' : ℕ} {B' : List ℕ} {t' A' : ℕ} {co cn : List ℕ} (hT : TabOk T N)
    (g : Mid T S₀ (unC co) w h e B t A) (hc : part T n tp w h e B t A w' h' e' B' t' A' co cn = true) : Mid T S₀ (unC cn) w' h' e' B' t' A' := by
  unfold part at hc
  rw [unB_eq] at hc
  obtain ⟨tr, e1, e2⟩ := zero_eq 13 1024 fun tr => steps T (stop w' h' e' B' t' A' co cn) n w h e (unS B Stk.nil) t A 1 tp 0 tr
  rw [e1] at hc
  exact stop_sound (steps_sound hT n ⟨_, _, _, _, _, _, _, _, _, _, hc, g.good e2⟩)

end MeirMoser.Check
