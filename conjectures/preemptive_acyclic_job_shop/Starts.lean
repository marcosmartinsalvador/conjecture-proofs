import conjectures.preemptive_acyclic_job_shop.Step

/-!
# The starts

From coarse to fine, all digits of all delays are chosen. At the end every machine has, near every
time and for every class, only the work that fits.
-/

namespace JobShop

open Finset

variable {O M : Type} [Fintype O] [DecidableEq M]
variable {Sg : Type} [DecidableEq Sg]

/-- `step`, for segments named in any way. -/
theorem step_any (cls : O → ℕ) (mach : O → M) (seg : O → Sg) (n : ℕ) (A : O → ℤ)
    (h1 : ∀ o o', seg o = seg o' → mach o = mach o' → o = o')
    (h2 : ∀ s i, i + 18 ≤ n → (univ.filter fun o => seg o = s ∧ cls o = i).card ≤ 64 ^ (n + 1 - i))
    (Q : M → ℕ → ℝ) (hQ1 : ∀ m i, i + 18 ≤ n → Q m i ≤ 1)
    (hQ : ∀ m i, i + 18 ≤ n → ∀ x, dens cls mach (n + 1) A m i x ≤ Q m i) :
    ∃ d : Sg → ℕ, (∀ s, d s ≤ 62) ∧ ∀ m i, i + 18 ≤ n → ∀ x,
      dens cls mach n (fun o => A o + (d (seg o) : ℤ) * 32 ^ n) m i x ≤ Q m i + 7154 / 2 ^ (n + 1 - i) := by
  classical
  set seg' : O → (univ.image seg) := fun o => ⟨seg o, mem_image_of_mem _ (mem_univ _)⟩ with hseg
  obtain ⟨d, hd, hd'⟩ := step cls mach seg' n A
    (fun o o' h => h1 o o' (by simpa [hseg] using h))
    (fun s i hi => by
      refine le_trans (card_le_card fun o ho => ?_) (h2 s.1 i hi)
      rw [mem_filter] at ho ⊢
      exact ⟨ho.1, by rw [← ho.2.1], ho.2.2⟩) Q hQ1 hQ
  refine ⟨fun s => if h : s ∈ univ.image seg then d ⟨s, h⟩ else 0, fun s => ?_, fun m i hi x => ?_⟩
  · dsimp only; split_ifs with h
    · exact hd _
    · omega
  · have h3 : (fun o => A o + ((if h : seg o ∈ univ.image seg then d ⟨seg o, h⟩ else 0 : ℕ) : ℤ) * 32 ^ n) =
        fun o => A o + (d (seg' o) : ℤ) * 32 ^ n := by
      funext o
      rw [dite_eq_left (mem_image_of_mem _ (mem_univ _))]
    rw [h3]; exact hd' m i hi x

/-- The position after the digits of levels above `t`. -/
def posAt (base : O → ℕ) (seg : ℕ → O → Sg) (d : ℕ → Sg → ℕ) (S t : ℕ) (o : O) : ℤ :=
  base o + ∑ n ∈ Ico t S, (d n (seg n o) : ℤ) * 32 ^ n

/-- The part of the machine's load in class `i`, against the longest time scale. -/
noncomputable def part (cls : O → ℕ) (mach : O → M) (S : ℕ) (m : M) (i : ℕ) : ℝ :=
  ((ops cls mach m i).card : ℝ) * 32 ^ i / 32 ^ S

theorem digits (cls : O → ℕ) (mach : O → M) (base : O → ℕ) (seg : ℕ → O → Sg) (S : ℕ)
    (h1 : ∀ n o o', seg n o = seg n o' → mach o = mach o' → o = o')
    (h2 : ∀ n s i, i + 18 ≤ n →
      (univ.filter fun o => seg n o = s ∧ cls o = i).card ≤ 64 ^ (n + 1 - i))
    (hp : ∀ m i, part cls mach S m i ≤ 1 / 2) :
    ∀ j t, t + j = S → ∃ d : ℕ → Sg → ℕ, (∀ n s, d n s ≤ 62) ∧ ∀ t', t ≤ t' → t' ≤ S →
      ∀ m i, i + 18 ≤ t' → ∀ x, dens cls mach t' (posAt base seg d S t') m i x ≤
        part cls mach S m i + 7154 / 2 ^ (t' - i) := by
  intro j
  induction j with
  | zero =>
    intro t ht
    refine ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun t' h3 h4 m i hi x => ?_⟩
    obtain rfl : t' = S := by omega
    rw [dens_eq_share]
    have h5 : ∀ o ∈ ops cls mach m i, share cls t' (posAt base seg (fun _ _ => 0) t' t') o x ≤
        32 ^ i / 32 ^ t' := by
      intro o ho
      refine (share_le _ _ _ _ _).trans (le_of_eq ?_)
      rw [ops, mem_filter] at ho; rw [ho.2.2]
    refine (sum_le_sum h5).trans ?_
    rw [sum_const, nsmul_eq_mul, part, mul_div_assoc']
    have : (0 : ℝ) ≤ 7154 / 2 ^ (t' - i) := by positivity
    linarith
  | succ j ih =>
    intro t ht
    obtain ⟨d, hd, hd'⟩ := ih (t + 1) (by omega)
    obtain ⟨e, he, he'⟩ := step_any cls mach (seg t) t (posAt base seg d S (t + 1)) (h1 t) (h2 t)
      (fun m i => part cls mach S m i + 7154 / 2 ^ (t + 1 - i))
      (fun m i hi => by
        have h3 := hp m i
        have h4 : (7154 : ℝ) / 2 ^ (t + 1 - i) ≤ 7154 / 2 ^ 19 := by
          gcongr
          · norm_num
          · omega
        have h5 : (7154 : ℝ) / 2 ^ 19 ≤ 1 / 2 := by norm_num
        linarith)
      (fun m i hi x => hd' (t + 1) le_rfl (by omega) m i (by omega) x)
    refine ⟨Function.update d t e, fun n s => ?_, fun t' h3 h4 m i hi x => ?_⟩
    · by_cases hn : n = t
      · subst hn; rw [Function.update_self]; exact he s
      · rw [Function.update_of_ne hn]; exact hd n s
    · have hsame : ∀ t'', t + 1 ≤ t'' →
          posAt base seg (Function.update d t e) S t'' = posAt base seg d S t'' := by
        intro t'' ht''
        funext o
        unfold posAt
        congr 1
        refine sum_congr rfl fun n hn => ?_
        rw [mem_Ico] at hn
        rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_or_ge t t' with h5 | h5
      · rw [hsame t' h5]; exact hd' t' h5 h4 m i hi x
      · obtain rfl : t' = t := by omega
        have h6 : posAt base seg (Function.update d t' e) S t' =
            fun o => posAt base seg d S (t' + 1) o + (e (seg t' o) : ℤ) * 32 ^ t' := by
          funext o
          rw [← hsame (t' + 1) le_rfl]
          unfold posAt
          rw [sum_eq_sum_Ico_succ_bot (by omega), Function.update_self]
          ring
        rw [h6]
        refine (he' m i hi x).trans (le_of_eq ?_)
        rw [add_assoc, show t' + 1 - i = (t' - i) + 1 by omega, pow_succ]
        congr 1
        field_simp
        norm_num

omit [Fintype O] [DecidableEq Sg] in
/-- What is still to come after level `t` is short. -/
theorem posAt_near (base : O → ℕ) (seg : ℕ → O → Sg) (d : ℕ → Sg → ℕ) (hd : ∀ n s, d n s ≤ 62)
    (S t : ℕ) (ht : t ≤ S) (o : O) :
    posAt base seg d S t o ≤ posAt base seg d S 0 o ∧
      posAt base seg d S 0 o < posAt base seg d S t o + 2 * 32 ^ t := by
  have h1 : posAt base seg d S 0 o = posAt base seg d S t o + ∑ n ∈ range t, (d n (seg n o) : ℤ) * 32 ^ n := by
    unfold posAt
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le t) ht]
    ring
  have h2 : ∀ t : ℕ, ∑ n ∈ range t, (d n (seg n o) : ℤ) * 32 ^ n + 2 ≤ 2 * 32 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, pow_succ]
      have h3 : (d t (seg t o) : ℤ) ≤ 62 := by exact_mod_cast hd t _
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℤ) ≤ 32 ^ t)
      linarith
  have h3 : 0 ≤ ∑ n ∈ range t, (d n (seg n o) : ℤ) * 32 ^ n := sum_nonneg fun n _ => by positivity
  constructor
  · linarith
  · linarith [h2 t]

/-- **The starts.** Shifts, one for each segment and level, after which the work of all small classes
that starts in any window fits. -/
theorem starts (cls : O → ℕ) (mach : O → M) (base : O → ℕ) (seg : ℕ → O → Sg) (S C : ℕ)
    (h1 : ∀ n o o', seg n o = seg n o' → mach o = mach o' → o = o')
    (h2 : ∀ n s i, i + 18 ≤ n →
      (univ.filter fun o => seg n o = s ∧ cls o = i).card ≤ 64 ^ (n + 1 - i))
    (hC : ∀ m, ∑ o ∈ univ.filter (mach · = m), 32 ^ cls o ≤ C) (hS : 16 * C ≤ 32 ^ S) :
    ∃ d : ℕ → Sg → ℕ, (∀ n s, d n s ≤ 62) ∧ ∀ m t, t ≤ S → ∀ x : ℤ,
      ∑ o ∈ univ.filter (fun o => (mach o = m ∧ cls o + 18 ≤ t) ∧
        x ≤ posAt base seg d S 0 o ∧ posAt base seg d S 0 o < x + 2 * 32 ^ t), 32 ^ cls o ≤ 32 ^ t := by
  classical
  have hSr : (16 : ℝ) * C ≤ 32 ^ S := by exact_mod_cast hS
  have hpow : (0 : ℝ) < 32 ^ S := by positivity
  have hpart : ∀ m N, ∑ i ∈ range N, part cls mach S m i ≤ 1 / 16 := by
    intro m N
    unfold part
    rw [← sum_div, div_le_iff₀ hpow]
    have h3 : ∑ i ∈ range N, (ops cls mach m i).card * 32 ^ i ≤ C := by
      refine le_trans ?_ (hC m)
      have h4 : ∀ i ∈ range N, (ops cls mach m i).card * 32 ^ i =
          ∑ o ∈ (univ.filter (mach · = m)).filter (cls · = i), 32 ^ cls o := by
        intro i _
        rw [filter_filter, ← smul_eq_mul, ← sum_const]
        unfold ops
        refine sum_congr rfl fun o ho => ?_
        rw [(mem_filter.1 ho).2.2]
      rw [sum_congr rfl h4]
      exact sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun _ _ => Nat.zero_le _)
    have h5 : ∑ i ∈ range N, ((ops cls mach m i).card : ℝ) * 32 ^ i ≤ C := by exact_mod_cast h3
    linarith
  have hnn : ∀ m i, 0 ≤ part cls mach S m i := fun m i => by unfold part; positivity
  have hp : ∀ m i, part cls mach S m i ≤ 1 / 2 := by
    intro m i
    have h3 := single_le_sum (fun j _ => hnn m j) (mem_range.2 (Nat.lt_succ_self i))
    have := hpart m (i + 1)
    linarith
  obtain ⟨d, hd, hd'⟩ := digits cls mach base seg S h1 h2 hp S 0 (Nat.zero_add _)
  refine ⟨d, hd, fun m t ht x => ?_⟩
  set P := univ.filter (fun o => (mach o = m ∧ cls o + 18 ≤ t) ∧
        x ≤ posAt base seg d S 0 o ∧ posAt base seg d S 0 o < x + 2 * 32 ^ t) with hP
  have h3 : ∑ o ∈ P, 32 ^ cls o = ∑ i ∈ range (t - 17), ∑ o ∈ P.filter (cls · = i), 32 ^ cls o := by
    refine (sum_fiberwise_of_maps_to (fun o ho => ?_) _).symm
    have := (mem_filter.1 ho).2.1.2
    rw [mem_range]; omega
  have h4 : ∀ i ∈ range (t - 17), ((∑ o ∈ P.filter (cls · = i), 32 ^ cls o : ℕ) : ℝ) ≤
      4 * (2 * 32 ^ t * (part cls mach S m i + 7154 / 2 ^ (t - i))) := by
    intro i hi
    rw [mem_range] at hi
    have h5 := mass_le_mul cls mach (by omega) (hd' t (Nat.zero_le _) ht m i (by omega)) (x - 2 * 32 ^ t) 4
    refine le_trans ?_ (h5.trans (le_of_eq (by push_cast; ring)))
    have h6 : ∑ o ∈ P.filter (cls · = i), 32 ^ cls o = (P.filter (cls · = i)).card * 32 ^ i := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun o ho => by rw [(mem_filter.1 ho).2]
    rw [h6]
    push_cast
    gcongr
    intro o ho
    rw [mem_filter, hP, mem_filter] at ho
    obtain ⟨⟨_, ⟨hm, _⟩, hx1, hx2⟩, hc⟩ := ho
    have h7 := posAt_near base seg d hd S t ht o
    rw [mem_filter, ops, mem_filter]
    refine ⟨⟨mem_univ _, hm, hc⟩, ?_, ?_⟩
    · linarith [h7.2]
    · linarith [h7.1]
  have h5 : ((∑ o ∈ P, 32 ^ cls o : ℕ) : ℝ) ≤ 32 ^ t := by
    rw [h3]
    push_cast
    push_cast at h4
    refine (sum_le_sum h4).trans ?_
    have h6 : ∑ i ∈ range (t - 17), 4 * (2 * 32 ^ t * (part cls mach S m i + 7154 / 2 ^ (t - i))) =
        8 * 32 ^ t * (∑ i ∈ range (t - 17), part cls mach S m i +
          14308 * ∑ i ∈ range (t - 17), (1 / 2 : ℝ) ^ (t - 17 + 18 - i)) := by
      rw [mul_sum (range (t - 17)) _ (14308 : ℝ), ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show t - 17 + 18 - i = (t - i) + 1 by omega, pow_succ, one_div, inv_pow]
      ring
    rw [h6]
    have h7 := hpart m (t - 17)
    have h8 := geom_half (t - 17)
    have h9 : (∑ i ∈ range (t - 17), part cls mach S m i +
          14308 * ∑ i ∈ range (t - 17), (1 / 2 : ℝ) ^ (t - 17 + 18 - i)) ≤ 1 / 8 := by
      norm_num at h8 h7 ⊢
      linarith
    calc _ ≤ 8 * (32 : ℝ) ^ t * (1 / 8) := by gcongr
      _ = 32 ^ t := by ring
  exact_mod_cast h5

end JobShop
