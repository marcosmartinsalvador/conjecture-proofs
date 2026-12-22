import conjectures.stanley_lmn_scd.Box

/-!
# Cutting a set of tuples by its top row
-/

namespace StanleyLmn

open Finset

/-- the tuples of `A` with top row `f`, without that row -/
def tsl {q : ℕ} (A : Finset (Fin (q + 1) → ℕ)) (f : ℕ) : Finset (Fin q → ℕ) :=
  (A.filter fun y => y (Fin.last q) = f).image fun y a => y a.castSucc

/-- put a top row on -/
def put {q : ℕ} (w : Fin q → ℕ) (f : ℕ) : Fin (q + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) w f

theorem put_last {q : ℕ} (w : Fin q → ℕ) (f : ℕ) : put w f (Fin.last q) = f := by simp [put]
theorem put_cast {q : ℕ} (w : Fin q → ℕ) (f : ℕ) (a : Fin q) : put w f a.castSucc = w a := by
  simp [put]

theorem put_eq {q : ℕ} (y : Fin (q + 1) → ℕ) :
    put (fun a => y a.castSucc) (y (Fin.last q)) = y := by
  funext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · rw [put_last]
  · rw [put_cast]

theorem put_inj {q : ℕ} {w w' : Fin q → ℕ} {f : ℕ} (h : put w f = put w' f) : w = w' := by
  funext a
  have := congrFun h a.castSucc
  rwa [put_cast, put_cast] at this

theorem sum_put {q : ℕ} (w : Fin q → ℕ) (f : ℕ) : ∑ a, put w f a = ∑ a, w a + f := by
  rw [Fin.sum_univ_castSucc, put_last]
  simp only [put_cast]

theorem mem_tsl {q : ℕ} {A : Finset (Fin (q + 1) → ℕ)} {f : ℕ} {w : Fin q → ℕ} :
    w ∈ tsl A f ↔ put w f ∈ A := by
  rw [tsl, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    rw [← h2, put_eq]; exact h1
  · intro h
    refine ⟨put w f, mem_filter.2 ⟨h, put_last _ _⟩, ?_⟩
    funext a; exact put_cast _ _ _

theorem card_tsl {q : ℕ} (A : Finset (Fin (q + 1) → ℕ)) (f : ℕ) :
    #(tsl A f) = #(A.filter fun y => y (Fin.last q) = f) := by
  rw [tsl]
  refine card_image_of_injOn ?_
  intro y hy y' hy' h
  have h1 := (mem_filter.1 hy).2
  have h2 := (mem_filter.1 hy').2
  rw [← put_eq y, ← put_eq y', h1, h2]
  exact congrArg (fun w => put w f) h

theorem mono_put {q : ℕ} {w : Fin q → ℕ} {f : ℕ} : Monotone (put w f) ↔ Monotone w ∧ ∀ a, w a ≤ f := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · have := h (Fin.castSucc_le_castSucc_iff.2 hab)
      rwa [put_cast, put_cast] at this
    · have := h (Fin.le_last a.castSucc)
      rwa [put_last, put_cast] at this
  · rintro ⟨h1, h2⟩ a b
    refine Fin.lastCases (fun h => ?_) (fun b h => ?_) b
    · refine Fin.lastCases (fun _ => le_rfl) (fun a _ => ?_) a h
      rw [put_last, put_cast]; exact h2 a
    · refine Fin.lastCases (fun h => ?_) (fun a h => ?_) a h
      · exact absurd (Fin.le_castSucc_iff.1 h) (not_lt.2 (Fin.le_last _))
      · rw [put_cast, put_cast]; exact h1 (Fin.castSucc_le_castSucc_iff.1 h)

theorem tsl_srt {q v : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k) (f : ℕ) :
    tsl A f ⊆ srt f q (k - f) := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := mem_srt.1 (hA (mem_tsl.1 hw))
  rw [sum_put] at h2
  obtain ⟨h4, h5⟩ := mono_put.1 h3
  exact mem_srt.2 ⟨h5, by push_cast at h2 ⊢; linarith, h4⟩

theorem card_cut {q v : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k) (t : ℕ) :
    #A = #(lowT A t) + ∑ f ∈ Icc t v, #(tsl A f) := by
  classical
  have h1 := card_filter_add_card_filter_not (s := A) (fun y => y (Fin.last q) < t)
  have h2 := card_eq_sum_card_fiberwise (f := fun y : Fin (q + 1) → ℕ => y (Fin.last q))
    (s := A.filter fun y => ¬ y (Fin.last q) < t) (t := Icc t v) (fun y hy => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hy
      exact mem_coe.2 (mem_Icc.2 ⟨not_lt.1 h4, (mem_srt.1 (hA h3)).1 _⟩))
  rw [← h1, h2, lowT]
  congr 1
  refine sum_congr rfl fun f hf => ?_
  rw [card_tsl, filter_filter]
  congr 1
  ext y
  simp only [mem_filter, and_congr_right_iff]
  intro _
  have := (mem_Icc.1 hf).1
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by omega, h⟩

/-- elements of slice `f` whose raise in the top row is not already a raise inside slice `f+1` -/
noncomputable def ls {q : ℕ} (k : ℤ) (A : Finset (Fin (q + 1) → ℕ)) (f : ℕ) : ℕ :=
  #(tsl A f \ upS (f + 1) q (k - (f + 1 : ℕ)) (tsl A (f + 1)))

theorem slice_ineq {q v t : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k)
    (ht : 1 ≤ t) (htv : t ≤ v) :
    #(upS (t - 1) (q + 1) k (lowT A t)) + ∑ f ∈ Icc t v, #(upS f q (k - f) (tsl A f))
      + ∑ f ∈ Ico t v, ls k A f ≤ #(upS v (q + 1) k A) := by
  classical
  have hU : upS v (q + 1) k A ⊆ srt v (q + 1) (k + 1) := filter_subset _ _
  have h0 := card_cut hU t
  have h1 : upS (t - 1) (q + 1) k (lowT A t) ⊆ lowT (upS v (q + 1) k A) t := by
    intro x hx
    rw [upS, mem_filter, mem_srt] at hx
    obtain ⟨⟨a1, a2, a3⟩, y, hy, hyx⟩ := hx
    rw [lowT, mem_filter, upS, mem_filter, mem_srt]
    refine ⟨⟨⟨fun a => (a1 a).trans (by omega), a2, a3⟩, y, (mem_filter.1 hy).1, hyx⟩, ?_⟩
    have := a1 (Fin.last q); omega
  -- one slice
  have h2 : ∀ f ∈ Icc t v, upS f q (k - f) (tsl A f) ⊆ tsl (upS v (q + 1) k A) f := by
    intro f hf u hu
    rw [upS, mem_filter, mem_srt] at hu
    obtain ⟨⟨a1, a2, a3⟩, w, hw, hwu⟩ := hu
    rw [mem_tsl, upS, mem_filter, mem_srt]
    refine ⟨⟨fun a => ?_, ?_, mono_put.2 ⟨a3, a1⟩⟩, put w f, mem_tsl.1 hw, fun a => ?_⟩
    · refine Fin.lastCases ?_ (fun b => ?_) a
      · rw [put_last]; exact (mem_Icc.1 hf).2
      · rw [put_cast]; exact (a1 b).trans (mem_Icc.1 hf).2
    · rw [sum_put]; push_cast at a2 ⊢; linarith
    · refine Fin.lastCases ?_ (fun b => ?_) a
      · rw [put_last, put_last]
      · rw [put_cast, put_cast]; exact hwu b
  have h3 : ∀ f, f + 1 ≤ v → tsl A f ⊆ tsl (upS v (q + 1) k A) (f + 1) := by
    intro f hf w hw
    obtain ⟨a1, a2, a3⟩ := mem_srt.1 (tsl_srt hA f hw)
    rw [mem_tsl, upS, mem_filter, mem_srt]
    refine ⟨⟨fun a => ?_, ?_, mono_put.2 ⟨a3, fun a => (a1 a).trans (Nat.le_succ _)⟩⟩, put w f,
      mem_tsl.1 hw, fun a => ?_⟩
    · refine Fin.lastCases ?_ (fun b => ?_) a
      · rw [put_last]; exact hf
      · rw [put_cast]; exact (a1 b).trans (by omega)
    · rw [sum_put]; push_cast at a2 ⊢; linarith
    · refine Fin.lastCases ?_ (fun b => ?_) a
      · rw [put_last, put_last]; exact Nat.le_succ _
      · rw [put_cast, put_cast]
  -- slice `f+1` holds both
  have h4 : ∀ f, t ≤ f → f + 1 ≤ v → #(upS (f + 1) q (k - (f + 1 : ℕ)) (tsl A (f + 1))) + ls k A f
      ≤ #(tsl (upS v (q + 1) k A) (f + 1)) := by
    intro f hf hfv
    have := card_sdiff_add_card (tsl A f) (upS (f + 1) q (k - (f + 1 : ℕ)) (tsl A (f + 1)))
    unfold ls
    rw [add_comm, this]
    exact card_le_card (union_subset (h3 f hfv) (h2 (f + 1) (mem_Icc.2 ⟨by omega, hfv⟩)))
  have h5 : ∀ g : ℕ → ℕ, ∑ f ∈ Icc t v, g f = g t + ∑ f ∈ Ico t v, g (f + 1) := by
    intro g
    have e : Icc t v = Ico t (v + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [e, sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_add' g t v 1]
  rw [h0, h5, h5]
  have h6 := card_le_card h1
  have h7 := card_le_card (h2 t (mem_Icc.2 ⟨le_rfl, htv⟩))
  have h8 := sum_le_sum fun f (hf : f ∈ Ico t v) => h4 f (mem_Ico.1 hf).1 (mem_Ico.1 hf).2
  rw [sum_add_distrib] at h8
  omega

end StanleyLmn
