import conjectures.preemptive_acyclic_job_shop.Statement
import conjectures.preemptive_acyclic_job_shop.Starts
import conjectures.preemptive_acyclic_job_shop.Greedy
import conjectures.preemptive_acyclic_job_shop.Count
import Mathlib.Data.Nat.Log

/-!
# Every acyclic job shop has a preemptive schedule of length `O(C + D)`
-/

namespace JobShop

open Finset

variable {J M : Type} (I : JobShop J M)

/-- The class of an operation: the least `i` with length at most `32 ^ i`. -/
def cls (j : J) (k : Fin (I.numOps j)) : ℕ := Nat.clog 32 (I.time j k)

theorem time_le (j : J) (k : Fin (I.numOps j)) : I.time j k ≤ 32 ^ I.cls j k :=
  Nat.le_pow_clog (by norm_num) _

theorem pow_clog_le {x : ℕ} (hx : 0 < x) : 32 ^ Nat.clog 32 x ≤ 32 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 32 h
    have h2 : 0 < Nat.clog 32 x := Nat.clog_pos (by norm_num) h
    calc 32 ^ Nat.clog 32 x = 32 * 32 ^ (Nat.clog 32 x).pred := by
          rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h2]
      _ ≤ 32 * x := by omega
  · have : x = 1 := by omega
    subst this; simp

theorem pow_cls_le (j : J) (k : Fin (I.numOps j)) : 32 ^ I.cls j k ≤ 32 * I.time j k :=
  pow_clog_le (I.time_pos j k)

theorem sum_cls_le {D : ℕ} (hD : ∀ j, I.jobLength j ≤ D) (j : J) : ∑ k, 32 ^ I.cls j k ≤ 32 * D := by
  refine (sum_le_sum fun k _ => I.pow_cls_le j k).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (hD j)

/-- The starts before the shifts: the windows of the earlier operations, and room for the shifts. -/
def baseOf (S : ℕ) (j : J) (k : Fin (I.numOps j)) : ℕ :=
  ∑ k' ∈ univ.filter (· < k), 32 ^ (I.cls j k' + 18) + ∑ n ∈ range S, 64 * 32 ^ n * idx (I.cls j) n k

/-- The starts. -/
def startOf (S : ℕ) (d : ℕ → J × ℕ → ℕ) (j : J) (k : Fin (I.numOps j)) : ℕ :=
  I.baseOf S j k + ∑ n ∈ range S, d n (j, idx (I.cls j) n k) * 32 ^ n

/-- The windows of a job follow one another. -/
theorem startOf_lt (S : ℕ) (d : ℕ → J × ℕ → ℕ) (hd : ∀ n s, d n s ≤ 62) (j : J)
    {k k' : Fin (I.numOps j)} (h : k < k') :
    I.startOf S d j k + 32 ^ (I.cls j k + 18) ≤ I.startOf S d j k' := by
  classical
  unfold startOf baseOf
  have h1 : ∑ l ∈ univ.filter (· < k), 32 ^ (I.cls j l + 18) + 32 ^ (I.cls j k + 18) ≤
      ∑ l ∈ univ.filter (· < k'), 32 ^ (I.cls j l + 18) := by
    rw [add_comm, ← sum_insert (f := fun l => 32 ^ (I.cls j l + 18)) (by simp)]
    refine sum_le_sum_of_subset fun l hl => ?_
    rw [mem_insert, mem_filter] at hl
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hl with rfl | hl
    · exact h
    · exact hl.2.trans h
  have h2 : ∑ n ∈ range S, 64 * 32 ^ n * idx (I.cls j) n k +
      ∑ n ∈ range S, d n (j, idx (I.cls j) n k) * 32 ^ n ≤
      ∑ n ∈ range S, 64 * 32 ^ n * idx (I.cls j) n k' +
      ∑ n ∈ range S, d n (j, idx (I.cls j) n k') * 32 ^ n := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rcases (idx_mono (I.cls j) n h.le).eq_or_lt with h3 | h3
    · rw [h3]
    · have h4 := hd n (j, idx (I.cls j) n k)
      have h5 := Nat.mul_le_mul_right (32 ^ n) h4
      have h6 := Nat.mul_le_mul_left (64 * 32 ^ n) (Nat.succ_le_of_lt h3)
      rw [Nat.mul_succ] at h6
      have h7 : 0 ≤ d n (j, idx (I.cls j) n k') * 32 ^ n := Nat.zero_le _
      omega
  omega

/-- All windows end in time. -/
theorem startOf_le (S : ℕ) (d : ℕ → J × ℕ → ℕ) (hd : ∀ n s, d n s ≤ 62) {D : ℕ}
    (hD : ∀ j, I.jobLength j ≤ D) (j : J) (k : Fin (I.numOps j)) :
    I.startOf S d j k + 32 ^ (I.cls j k + 18) ≤ 32 ^ 19 * D + 32 * D + 2 * 32 ^ S := by
  classical
  unfold startOf baseOf
  have h1 : ∑ l ∈ univ.filter (· < k), 32 ^ (I.cls j l + 18) + 32 ^ (I.cls j k + 18) ≤ 32 ^ 19 * D := by
    rw [add_comm, ← sum_insert (f := fun l => 32 ^ (I.cls j l + 18)) (by simp)]
    refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
    have h2 := I.sum_cls_le hD j
    simp only [pow_add]
    rw [← sum_mul]
    calc _ ≤ (32 * D) * 32 ^ 18 := Nat.mul_le_mul_right _ h2
      _ = 32 ^ 19 * D := by ring
  have h2 : ∑ n ∈ range S, 64 * 32 ^ n * idx (I.cls j) n k ≤ 32 * D :=
    (room (I.cls j) S k).trans (I.sum_cls_le hD j)
  have h3 : ∀ S, ∑ n ∈ range S, d n (j, idx (I.cls j) n k) * 32 ^ n + 2 ≤ 2 * 32 ^ S := by
    intro S
    induction S with
    | zero => simp
    | succ S ih =>
      rw [sum_range_succ, pow_succ]
      have h4 := Nat.mul_le_mul_right (32 ^ S) (hd S (j, idx (I.cls j) S k))
      omega
  have h4 := h3 S
  omega

theorem schedule_exists [Fintype J] [DecidableEq M] (hI : I.Acyclic) {C D : ℕ}
    (hC : ∀ m, I.machineLoad m ≤ C) (hD : ∀ j, I.jobLength j ≤ D) :
    ∃ σ, I.IsSchedule (66 * 32 ^ 19 * (C + D)) σ := by
  classical
  set X := 512 * C + 32 ^ 19 * D with hX
  set S := Nat.clog 32 X with hS
  have hXS : X ≤ 32 ^ S := Nat.le_pow_clog (by norm_num) _
  let cl : (Σ j, Fin (I.numOps j)) → ℕ := fun o => I.cls o.1 o.2
  let mach : (Σ j, Fin (I.numOps j)) → M := fun o => I.machine o.1 o.2
  let seg : ℕ → (Σ j, Fin (I.numOps j)) → J × ℕ := fun n o => (o.1, idx (I.cls o.1) n o.2)
  have hD1 : ∀ j (k : Fin (I.numOps j)), I.time j k ≤ D := fun j k =>
    (single_le_sum (f := fun k => I.time j k) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans (hD j)
  have hcS : ∀ o, cl o + 18 ≤ S := by
    intro o
    have h1 : 32 ^ (cl o + 18) ≤ 32 ^ S := by
      refine le_trans ?_ hXS
      have h2 := I.pow_cls_le o.1 o.2
      have h3 := hD1 o.1 o.2
      calc 32 ^ (cl o + 18) = 32 ^ I.cls o.1 o.2 * 32 ^ 18 := pow_add _ _ _
        _ ≤ (32 * D) * 32 ^ 18 := Nat.mul_le_mul_right _ (h2.trans (Nat.mul_le_mul_left _ h3))
        _ ≤ X := by rw [hX]; ring_nf; omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  obtain ⟨d, hd, hd'⟩ := starts cl mach (fun o => I.baseOf S o.1 o.2) seg S (32 * C)
    (by
      rintro n ⟨j, k⟩ ⟨j', k'⟩ h1 h2
      obtain rfl : j = j' := congrArg Prod.fst h1
      exact congrArg (Sigma.mk j) (hI j h2))
    (by
      rintro n ⟨j, v⟩ i hi
      refine le_trans ?_ (seg_card (I.cls j) n v i hi)
      refine le_trans (card_le_card (t := (univ.filter fun k => idx (I.cls j) n k = v ∧ I.cls j k = i).map
        (Function.Embedding.sigmaMk (β := fun j => Fin (I.numOps j)) j)) ?_) (card_map _).le
      rintro ⟨j', k⟩ hk
      rw [mem_filter] at hk
      obtain rfl : j' = j := congrArg Prod.fst hk.2.1
      rw [mem_map]
      exact ⟨k, mem_filter.2 ⟨mem_univ _, congrArg Prod.snd hk.2.1, hk.2.2⟩, rfl⟩)
    (by
      intro m
      refine le_trans ?_ (Nat.mul_le_mul_left 32 (hC m))
      unfold machineLoad
      rw [sum_filter, Fintype.sum_sigma, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      by_cases h : I.machine j k = m
      · rw [ite_eq_left h, ite_eq_left h]; exact I.pow_cls_le j k
      · rw [ite_eq_right h, ite_eq_right h, mul_zero])
    (by omega)
  have hpos : ∀ o, posAt (fun o => I.baseOf S o.1 o.2) seg d S 0 o = (I.startOf S d o.1 o.2 : ℤ) := by
    intro o
    unfold posAt startOf
    push_cast
    rw [range_eq_Ico]
  obtain ⟨T, hT1, hT2, hT3⟩ := greedy cl mach (fun o => I.time o.1 o.2) (fun o => I.startOf S d o.1 o.2)
    (fun o => I.time_le o.1 o.2)
    (by
      intro o x
      have h1 := hd' (mach o) (cl o + 18) (hcS o) x
      simp only [hpos] at h1
      exact h1)
  have huniq : ∀ j t (k k' : Fin (I.numOps j)), t ∈ T ⟨j, k⟩ → t ∈ T ⟨j, k'⟩ → ¬ k < k' := by
    intro j t k k' h1 h2 h3
    have h4 := mem_Ico.1 (hT2 _ h1)
    have h5 := mem_Ico.1 (hT2 _ h2)
    have h6 := I.startOf_lt S d hd j h3
    exact absurd (h4.2.trans_le h6) (not_lt.2 h5.1)
  let σ : (j : J) → ℕ → Option (Fin (I.numOps j)) := fun j t =>
    if h : ∃ k, t ∈ T ⟨j, k⟩ then some h.choose else none
  have hσ : ∀ j t k, σ j t = some k ↔ t ∈ T ⟨j, k⟩ := by
    intro j t k
    by_cases h : ∃ k, t ∈ T ⟨j, k⟩
    · have h1 : σ j t = some h.choose := dite_eq_left h
      rw [h1, Option.some_inj]
      refine ⟨fun h2 => h2 ▸ h.choose_spec, fun h2 => ?_⟩
      rcases lt_trichotomy h.choose k with h3 | h3 | h3
      · exact absurd h3 (huniq j t _ _ h.choose_spec h2)
      · exact h3
      · exact absurd h3 (huniq j t _ _ h2 h.choose_spec)
    · have h1 : σ j t = none := dite_eq_right h
      rw [h1]
      exact ⟨fun h2 => by simp at h2, fun h2 => absurd ⟨k, h2⟩ h⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro j k
    rw [← hT1 ⟨j, k⟩]
    congr 1
    ext t
    rw [mem_filter, hσ, mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h1 := (mem_Ico.1 (hT2 _ h)).2
    have h2 := I.startOf_le S d hd hD j k
    have h3 : 1 ≤ D := (I.time_pos j k).trans_le (hD1 j k)
    have h4 : 32 ^ S ≤ 32 * X := pow_clog_le (by omega)
    have h5 : t < I.startOf S d j k + 32 ^ (I.cls j k + 18) := h1
    omega
  · intro t j j' k k' h1 h2 hm
    rw [hσ] at h1 h2
    by_contra hne
    exact disjoint_left.1 (hT3 ⟨j, k⟩ ⟨j', k'⟩ (fun h => hne (congrArg Sigma.fst h)) hm) h1 h2
  · intro j t t' k k' h1 h2 h3
    rw [hσ] at h1 h2
    have h4 := mem_Ico.1 (hT2 _ h1)
    have h5 := mem_Ico.1 (hT2 _ h2)
    exact (h4.2.trans_le (I.startOf_lt S d hd j h3)).trans_le h5.1

end JobShop

/-- **Theorem.** Every acyclic job shop has a preemptive schedule of length `O(C + D)`. -/
theorem result : Claim :=
  ⟨66 * 32 ^ 19, fun _ _ _ _ I hI _ _ hC hD => I.schedule_exists hI hC hD⟩
