import conjectures.hibbard_deletion_coin.Stay2

/-! More walkers under the true rule: the pair alone, and the others alone. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι κ : Type*} [Fintype ι] [DecidableEq ι]

lemma stt_pair (tr : Bool) (out : ℤ → Bool) {u v : ι} (huv : u ≠ v) (e : Bool) (j : Fin n) (b : Bool)
    (zp zm zv : ℕ) (s : ι → Walker) :
    stt tr out u v e j b zp zm zv s ∘ ![u, v] = stt tr out 0 1 e j b zp zm zv (s ∘ ![u, v]) := by
  have hC : isC u v e j b zp zm s ↔ isC (0 : Fin 2) 1 e j b zp zm (s ∘ ![u, v]) := Iff.rfl
  funext i
  simp only [comp_apply]
  unfold stt
  by_cases h : tr = true ∧ isC u v e j b zp zm s
  · have h' : tr = true ∧ isC (0 : Fin 2) 1 e j b zp zm (s ∘ ![u, v]) := h
    rw [if_pos h, if_pos h']
    fin_cases i
    · simp; rfl
    · simp [huv.symm]
  · have h' : ¬ (tr = true ∧ isC (0 : Fin 2) 1 e j b zp zm (s ∘ ![u, v])) := h
    rw [if_neg h, if_neg h']
    fin_cases i <;> rfl

lemma stt_other (tr : Bool) (out : ℤ → Bool) {u v : ι} (e : Bool) (j : Fin n) (b : Bool)
    (zp zm zv : ℕ) (s : ι → Walker) {g : κ → ι} (hg : ∀ k, g k ≠ u ∧ g k ≠ v) :
    stt tr out u v e j b zp zm zv s ∘ g = mvf out e j b zp zm (s ∘ g) := by
  funext k
  simp only [comp_apply]
  unfold stt
  by_cases h : tr = true ∧ isC u v e j b zp zm s
  · rw [if_pos h]
    beta_reduce
    rw [if_neg (hg k).1, if_neg (hg k).2]; rfl
  · rw [if_neg h]; rfl

/-- The pair alone. -/
lemma QQ_pair (out : Way) {u v : ι} (huv : u ≠ v) (e : Bool)
    (F : (Fin n → Fin M) → (Fin 2 → Walker) → ℝ) :
    QQ 1 1 true out u v e (fun c s => F c (s ∘ ![u, v])) =
      fun c s => QQ 1 1 true out 0 1 e F c (s ∘ ![u, v]) := by
  funext c s
  unfold QQ
  simp only [stt_pair true out huv, ite_self]
  rfl

lemma QQ_iter_pair (out : Way) {u v : ι} (huv : u ≠ v) (e : Bool) (w : ℕ)
    (F : (Fin n → Fin M) → (Fin 2 → Walker) → ℝ) :
    itr (fun o => QQ 1 1 true o u v e) out w (fun c s => F c (s ∘ ![u, v])) =
      fun c s => (itr (fun o => QQ 1 1 true o 0 1 e) out w F) c (s ∘ ![u, v]) := by
  induction w generalizing F with
  | zero => rfl
  | succ w ih =>
    rw [itr_last (fun o => QQ 1 1 true o u v e), QQ_pair (out.at w) huv, ih,
      itr_last (fun o => QQ 1 1 true o 0 1 e)]

/-- The others alone. -/
lemma QQ_other [Fintype κ] (out : Way) {u v : ι} (e : Bool) {g : κ → ι} (hg : ∀ k, g k ≠ u ∧ g k ≠ v)
    (F : (Fin n → Fin M) → (κ → Walker) → ℝ) :
    QQ 1 1 true out u v e (fun c s => F c (s ∘ g)) = fun c s => Q out F c (s ∘ g) := by
  have h1 := QQ_fair (n := n) (M := M) out u v e (fun c s => F c (s ∘ g))
  have h2 : QQ (n := n) (M := M) 1 1 true out u v e (fun c s => F c (s ∘ g)) =
      QQ 1 1 false out u v e (fun c s => F c (s ∘ g)) := by
    funext c s
    unfold QQ
    simp only [stt_other true out e _ _ _ _ _ _ hg, stt_other false out e _ _ _ _ _ _ hg, ite_self]
  rw [h2, h1, Q_comp]

lemma QQ_iter_other [Fintype κ] (out : Way) {u v : ι} (e : Bool) {g : κ → ι}
    (hg : ∀ k, g k ≠ u ∧ g k ≠ v) (w : ℕ) (F : (Fin n → Fin M) → (κ → Walker) → ℝ) :
    itr (fun o => QQ 1 1 true o u v e) out w (fun c s => F c (s ∘ g)) =
      fun c s => (itr Q out w F) c (s ∘ g) := by
  induction w generalizing F with
  | zero => rfl
  | succ w ih =>
    rw [itr_last (fun o => QQ 1 1 true o u v e), QQ_other (out.at w) e hg, ih, itr_last Q]

/-- For a function of the walkers alone the two ways to average agree. -/
lemma TT_iter_eq_EE (hn : 3 ≤ n) (out : Way) (u v : ι) (e : Bool) (w : ℕ)
    (f : (ι → Walker) → ℝ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → Wf s →
      (itr (fun o => TT 1 1 true o u v e) out w fun _ s => f s) A s = EE 1 out u v e w (fun _ s => f s) A s := by
  have hcl := cl_ok (M := M) hn true out u v e
  induction w generalizing out with
  | zero =>
    intro A s h _
    simp only [itr_zero]
    unfold EE
    rw [itr_zero, cav_const h.ne]
  | succ w ih =>
    intro A s h hw
    rw [EE_succ (by omega) 1 out u v e w _ h, itr_succ]
    exact le_antisymm
      (TT_class (by omega) zero_le_one zero_le_one hcl (fun A s h => (ih out.sw hcl A s h.1 h.2).le) ⟨h, hw⟩)
      (TT_class (by omega) zero_le_one zero_le_one hcl (fun A s h => (ih out.sw hcl A s h.1 h.2).ge) ⟨h, hw⟩)

lemma TT_iter_pair (hn : 3 ≤ n) (out : Way) {u v : ι} (huv : u ≠ v) (e : Bool) (w : ℕ)
    (f : (Fin 2 → Walker) → ℝ) {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s)
    (hw : Wf s) :
    (itr (fun o => TT 1 1 true o u v e) out w fun _ s => f (s ∘ ![u, v])) A s =
      (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s => f s) A (s ∘ ![u, v]) := by
  rw [TT_iter_eq_EE hn out u v e w (fun s => f (s ∘ ![u, v])) A s h hw,
    TT_iter_eq_EE hn out 0 1 e w f A (s ∘ ![u, v]) (h.comp _) (fun a => hw _)]
  unfold EE
  rw [QQ_iter_pair out huv e w (fun _ s => f s)]

lemma TT_iter_other [Fintype κ] [DecidableEq κ] (hn : 3 ≤ n) (out : Way) {u v : ι} (e : Bool)
    {g : κ → ι} (hg : ∀ k, g k ≠ u ∧ g k ≠ v) (w : ℕ) (f : (κ → Walker) → ℝ)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (hw : Wf s) :
    (itr (fun o => TT 1 1 true o u v e) out w fun _ s => f (s ∘ g)) A s =
      (itr T out w fun _ s => f s) A (s ∘ g) := by
  rw [TT_iter_eq_EE hn out u v e w (fun s => f (s ∘ g)) A s h hw,
    T_iter_eq_E (by omega) out w f A (s ∘ g) (h.comp g)]
  unfold EE E
  rw [QQ_iter_other out e hg w (fun _ s => f s)]

end Coin
