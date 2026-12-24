import conjectures.hibbard_deletion_coin.Decay
import conjectures.hibbard_deletion_coin.Survive

/-! Two walkers of the textbook rule, stopped at the first contact. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Killed walkers against fair walkers -/

lemma E_nonneg' (hn : 2 ≤ n) (out : Way) (w : ℕ) {F : (Fin n → Fin M) → (ι → Walker) → ℝ}
    (hF : ∀ c s, 0 ≤ F c s) (A : Fin n → Finset (Fin M)) (s : ι → Walker) : 0 ≤ E out w F A s := by
  have h : ∀ w (out : Way) c s, 0 ≤ (itr Q out w F) c s := by
    intro w
    induction w with
    | zero => exact fun _ => hF
    | succ w ih =>
      intro out c s
      rw [itr_succ]
      unfold Q
      refine div_nonneg (sum_nonneg fun j _ => sum_nonneg fun b _ =>
        mul_nonneg (out.wt_nonneg _) (div_nonneg (sum_nonneg fun x _ => ih _ _ _) ?_)) ?_ <;>
        positivity
  exact cav_nonneg fun c _ => h w out c s

/-- Killing at a contact gives less than fair walking. -/
lemma kill_le_E (hn : 3 ≤ n) (out : Way) (u v : ι) (e : Bool)
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} {F : (Fin n → Fin M) → (ι → Walker) → ℝ}
    (hF : ∀ c s, 0 ≤ F c s) (hB : ∀ A s, Ok A s → B A s ≤ cav A fun c => F c s) (k : ℕ)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (hw : Wf s) :
    (itr (fun o => TT 1 0 true o u v e) out k B) A s ≤ E out k F A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  refine (TT_iter_class hn2 zero_le_one le_rfl (cl_ok hn true out u v e) k
    (fun A s hs => hB A s hs.1) A s ⟨h, hw⟩).trans ?_
  clear hB B
  induction k generalizing out A s with
  | zero => exact le_rfl
  | succ k ih =>
    rw [itr_succ]
    refine (TT_class hn2 zero_le_one le_rfl (cl_ok hn true out u v e)
      (fun A s hs => ih out.sw hs.1 hs.2) ⟨h, hw⟩).trans ?_
    rw [TT_kill, ← TT_fair hn2 out u v e k F h]
    exact TT_weight hn2 zero_le_one (cl_ok hn false out u v e)
      (fun A s _ => E_nonneg' hn2 out.sw k hF A s) ⟨h, hw⟩

/-! ### Two walkers -/

/-- The gap, in units of `M`. -/
noncomputable def gq (M : ℕ) (e : Bool) (s : Fin 2 → Walker) : ℝ :=
  ((sg e * ((s 1).loc - (s 0).loc) : ℤ) : ℝ) / M

/-- The two walkers have not met. -/
noncomputable def nm (n : ℕ) [NeZero n] (s : Fin 2 → Walker) : ℝ :=
  if slot n (s 0).loc = slot n (s 1).loc then 0 else 1

lemma nm_nonneg (s : Fin 2 → Walker) : 0 ≤ nm n s := by unfold nm; split_ifs <;> norm_num

lemma nm_le (s : Fin 2 → Walker) : nm n s ≤ 1 := by unfold nm; split_ifs <;> norm_num

lemma PC.gq_pos {e : Bool} {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (h : PC 0 1 e A s) : 0 < gq M e s := by
  unfold gq
  have h1 : (0 : ℝ) < ((sg e * ((s 1).loc - (s 0).loc) : ℤ) : ℝ) := by exact_mod_cast h.pos
  exact div_pos h1 M_pos'

lemma PC.gq_le {e : Bool} {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (h : PC 0 1 e A s) : gq M e s ≤ n := by
  unfold gq
  rw [div_le_iff₀ M_pos']
  exact_mod_cast h.le

/-- The lower walker and the upper walker, in the numbering of `Survive`. -/
def tri (e : Bool) : Fin 3 → Fin 2 := if e then ![0, 0, 1] else ![0, 1, 0]

omit [DecidableEq ι] in
lemma slots_comp {κ : Type*} [Fintype κ] {g : κ → ι} (hg : Surjective g) (s : ι → Walker) :
    slots n (s ∘ g) = slots n s := by
  ext j
  simp only [mem_slots, comp_apply]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨g a, ha⟩
  · rintro ⟨a, ha⟩; obtain ⟨b, rfl⟩ := hg a; exact ⟨b, ha⟩

lemma tri_surj (e : Bool) : Surjective (tri e) := by
  cases e <;> decide

lemma DD_tri (e : Bool) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) :
    DD A (s ∘ tri e) = DD A s := by unfold DD; rw [slots_comp (tri_surj e)]

lemma uu_tri (e : Bool) (s : Fin 2 → Walker) : uu n (s ∘ tri e) = nm n s := by
  unfold uu nm
  cases e
  · simp only [tri, comp_apply]
    simp [eq_comm]
  · simp [tri]

lemma gp_tri (e : Bool) (s : Fin 2 → Walker) : gp M (s ∘ tri e) = gq M e s := by
  unfold gp gq
  cases e <;> simp [tri, sg]

lemma tri_le {e : Bool} {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    ((s ∘ tri e) 1).loc ≤ ((s ∘ tri e) 2).loc := by
  have := h.pos
  cases e <;> simp [tri, sg] at this ⊢ <;> omega

/-- The chance that there was no contact and the two have not met. -/
lemma alive_le (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) {e : Bool} (k : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    (itr (fun o => TT 1 0 true o 0 1 e) out k fun _ s => nm n s) A s ≤
      Cm * (gq M e s + 1 + DD A s) / tt n k := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  refine (kill_le_E (by have := N0_ge'; omega) out 0 1 e (F := fun _ s => nm n s) (fun _ s => nm_nonneg s)
    (fun A s hs => (cav_const hs.ne _).ge) k h.ok h.wf).trans ?_
  have h1 := meet3 hn hnM out k (h.ok.comp (tri e)) (fun a => h.wf (tri e a)) (tri_le h)
  rw [T_iter_eq_E hn2 out k (fun s => uu n s) A _ (h.ok.comp (tri e)), ← E_comp, DD_tri, gp_tri] at h1
  simp only [uu_tri] at h1
  exact h1

end Coin
