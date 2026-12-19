import conjectures.tripartite_odd.Walks

/-!
# Tables of sixteen walks, and inserting laps of squares (PROOF.md, sections 3 and 8)

`SqOK σ S`: for each of the three pairs of parts, four turning squares that use each of the
sixteen type edges of that pair once. `Fam σ S ℓ V P W mk`: sixteen turning closed walks of
length `ℓ` on the twelve types, no type visited more than `V` times by a walk, every type
edge of the pair with index `e` used `P e` times in all, and every walk given, for each pair
`e`, a square `mk j e` of that pair which shares a type with it, each square given to four
walks. Inserting one lap of its square into every walk (`fam_step`) raises the length by 4
and `P e` by 4.
-/

namespace TripartiteOdd

open Finset

/-- The squares: for each pair of parts `e`, four turning closed walks of length 4 which
together use each type edge of that pair exactly once (and no other edge). -/
structure SqOK (σ : Ty → Ty → Bool) (S : Fin 3 → Fin 4 → ℕ → Ty) : Prop where
  per : ∀ e c, Per 4 (S e c)
  turn : ∀ e c, Turning tp σ (S e c)
  once : ∀ e c x, vis 4 (S e c) x ≤ 1
  count : ∀ e a b, tp a ≠ tp b → ∑ c, ecnt 4 (S e c) a b = if pairIdx a b = e then 1 else 0

/-- A table of sixteen walks with uniform counts `P` (see the file header). -/
structure Fam (σ : Ty → Ty → Bool) (S : Fin 3 → Fin 4 → ℕ → Ty) (ℓ V : ℕ) (P : Fin 3 → ℕ)
    (W : Fin 16 → ℕ → Ty) (mk : Fin 16 → Fin 3 → Fin 4) : Prop where
  per : ∀ j, Per ℓ (W j)
  turn : ∀ j, Turning tp σ (W j)
  visits : ∀ j x, vis ℓ (W j) x ≤ V
  share : ∀ j e, ∃ i h, W j i = S e (mk j e) h
  marks : ∀ e c, (univ.filter fun j => mk j e = c).card = 4
  count : ∀ a b, tp a ≠ tp b → ∑ j, ecnt ℓ (W j) a b = P (pairIdx a b)

/-- Inserting one lap of a turning square `q` into a turning closed walk `w` at a common
type: the new walk is 4 longer, turns everywhere, and has the sides and the visits of both. -/
theorem lap_one (σ : Ty → Ty → Bool) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (w q : ℕ → Ty)
    (hw : Per ℓ w) (tw : Turning tp σ w) (hq : Per 4 q) (tq : Turning tp σ q)
    (hs : ∃ i h, w i = q h) :
    ∃ w' : ℕ → Ty, Per (ℓ + 4) w' ∧ Turning tp σ w' ∧
      (∀ a b, ecnt (ℓ + 4) w' a b = ecnt ℓ w a b + ecnt 4 q a b) ∧
      (∀ x, vis (ℓ + 4) w' x = vis ℓ w x + vis 4 q x) := by
  obtain ⟨i, h, hih⟩ := hs
  have hu : Per ℓ (rot i w) := rot_per hw i
  have tu : Turning tp σ (rot i w) := rot_turning tw i
  have hq1 : Per 4 (rot h q) := rot_per hq h
  have tq1 : Turning tp σ (rot h q) := rot_turning tq h
  have h0 : rot i w 0 = rot h q 0 := by simp only [rot, Nat.zero_add]; exact hih
  have hq2 : Per 4 (rv 4 (rot h q)) := rv_per hq1
  have tq2 : Turning tp σ (rv 4 (rot h q)) := rv_turning hq1 (by norm_num) tq1
  have h02 : rot i w 0 = rv 4 (rot h q) 0 := by rw [rv_zero]; exact h0
  have hq21 : rv 4 (rot h q) 1 = rot h q 3 := rv_one 4 (rot h q)
  have key : σ (rot i w 0) (rot h q 3) ≠ σ (rot i w 0) (rot h q 1) := by
    have t3 := (tq1 3).2
    have e4 : rot h q (3 + 1) = rot h q 0 := hq1 0
    have e5 : rot h q (3 + 2) = rot h q 1 := hq1 1
    rw [e4, e5, ← h0] at t3
    exact t3
  have fin : ∀ q' : ℕ → Ty, Per 4 q' → Turning tp σ q' → rot i w 0 = q' 0 →
      σ (rot i w 0) (rot i w (ℓ - 1)) ≠ σ (rot i w 0) (q' 1) →
      (∀ a b, ecnt 4 q' a b = ecnt 4 q a b) → (∀ x, vis 4 q' x = vis 4 q x) →
      ∃ w' : ℕ → Ty, Per (ℓ + 4) w' ∧ Turning tp σ w' ∧
        (∀ a b, ecnt (ℓ + 4) w' a b = ecnt ℓ w a b + ecnt 4 q a b) ∧
        (∀ x, vis (ℓ + 4) w' x = vis ℓ w x + vis 4 q x) := by
    intro q' hq' tq' h0' hx he hv
    refine ⟨cat ℓ 4 (rot i w) q', cat_per _ _ _ _,
      cat_turning hu hq' hℓ (by norm_num) h0' tu tq' hx, ?_, ?_⟩
    · intro a b
      rw [ecnt_cat hu hq' (by omega) (by norm_num) h0', ecnt_rot hw, he]
    · intro x
      rw [vis_cat, vis_rot hw, hv]
  by_cases hc : σ (rot i w 0) (rot i w (ℓ - 1)) ≠ σ (rot i w 0) (rot h q 1)
  · exact fin (rot h q) hq1 tq1 h0 hc (fun a b => ecnt_rot hq h a b) (fun x => vis_rot hq h x)
  · simp only [ne_eq, not_not] at hc
    refine fin (rv 4 (rot h q)) hq2 tq2 h02 ?_ ?_ ?_
    · rw [hq21, hc]; exact fun hh => key hh.symm
    · intro a b; rw [ecnt_rv hq1 (by norm_num), ecnt_rot hq h]
    · intro x; rw [vis_rv hq1 (by norm_num), vis_rot hq h]

/-- One more lap of its square of the pair `e` in every walk of a table. -/
theorem fam_step {σ : Ty → Ty → Bool} {S : Fin 3 → Fin 4 → ℕ → Ty} {ℓ V : ℕ} {P : Fin 3 → ℕ}
    {W : Fin 16 → ℕ → Ty} {mk : Fin 16 → Fin 3 → Fin 4}
    (hS : SqOK σ S) (hℓ : 2 ≤ ℓ) (hF : Fam σ S ℓ V P W mk) (e : Fin 3) :
    ∃ W' : Fin 16 → ℕ → Ty, Fam σ S (ℓ + 4) (V + 1) (Function.update P e (P e + 4)) W' mk := by
  have H : ∀ j, ∃ w' : ℕ → Ty, Per (ℓ + 4) w' ∧ Turning tp σ w' ∧
      (∀ a b, ecnt (ℓ + 4) w' a b = ecnt ℓ (W j) a b + ecnt 4 (S e (mk j e)) a b) ∧
      (∀ x, vis (ℓ + 4) w' x = vis ℓ (W j) x + vis 4 (S e (mk j e)) x) := fun j =>
    lap_one σ ℓ hℓ (W j) (S e (mk j e)) (hF.per j) (hF.turn j) (hS.per e (mk j e))
      (hS.turn e (mk j e)) (hF.share j e)
  choose W' h1 h2 h3 h4 using H
  refine ⟨W', ⟨h1, h2, ?_, ?_, hF.marks, ?_⟩⟩
  · intro j x
    rw [h4]
    have := hF.visits j x
    have := hS.once e (mk j e) x
    omega
  · intro j e'
    obtain ⟨i, h, hih⟩ := hF.share j e'
    have hp : 0 < vis ℓ (W j) (S e' (mk j e') h) := by
      rw [← hih]; exact vis_pos (hF.per j) (by omega) i
    have hp' : 0 < vis (ℓ + 4) (W' j) (S e' (mk j e') h) := by
      rw [h4]; omega
    obtain ⟨i', _, hi'⟩ := exists_of_vis_pos hp'
    exact ⟨i', h, hi'⟩
  · intro a b hab
    simp only [h3]
    rw [Finset.sum_add_distrib, hF.count a b hab]
    have hfib : ∑ j, ecnt 4 (S e (mk j e)) a b = 4 * ∑ c, ecnt 4 (S e c) a b := by
      rw [← Finset.sum_fiberwise univ (fun j => mk j e) (fun j => ecnt 4 (S e (mk j e)) a b),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_congr rfl (g := fun _ => ecnt 4 (S e c) a b)
        (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.sum_const, hF.marks e c,
        smul_eq_mul]
    rw [hfib, hS.count e a b hab, Function.update_apply]
    split_ifs with hpe
    · rw [hpe]
    · ring

/-- `x e` more laps on the pair `e`, for each of the three pairs. -/
theorem fam_iter {σ : Ty → Ty → Bool} {S : Fin 3 → Fin 4 → ℕ → Ty} {ℓ V : ℕ} {P : Fin 3 → ℕ}
    {W : Fin 16 → ℕ → Ty} {mk : Fin 16 → Fin 3 → Fin 4}
    (hS : SqOK σ S) (hℓ : 2 ≤ ℓ) (hF : Fam σ S ℓ V P W mk) (x : Fin 3 → ℕ) :
    ∃ W' : Fin 16 → ℕ → Ty,
      Fam σ S (ℓ + 4 * (x 0 + x 1 + x 2)) (V + (x 0 + x 1 + x 2)) (fun e => P e + 4 * x e)
        W' mk := by
  have one : ∀ (e : Fin 3) (N : ℕ) (ℓ₀ V₀ : ℕ) (P₀ : Fin 3 → ℕ) (W₀ : Fin 16 → ℕ → Ty),
      2 ≤ ℓ₀ → Fam σ S ℓ₀ V₀ P₀ W₀ mk →
      ∃ W' : Fin 16 → ℕ → Ty,
        Fam σ S (ℓ₀ + 4 * N) (V₀ + N) (Function.update P₀ e (P₀ e + 4 * N)) W' mk := by
    intro e N
    induction N with
    | zero =>
      intro ℓ₀ V₀ P₀ W₀ _ hF₀
      refine ⟨W₀, ?_⟩
      simp only [Nat.mul_zero, Nat.add_zero, Function.update_eq_self]
      exact hF₀
    | succ N ih =>
      intro ℓ₀ V₀ P₀ W₀ h₀ hF₀
      obtain ⟨W₁, hW₁⟩ := ih ℓ₀ V₀ P₀ W₀ h₀ hF₀
      obtain ⟨W₂, hW₂⟩ := fam_step hS (by omega) hW₁ e
      refine ⟨W₂, ?_⟩
      have eP : Function.update (Function.update P₀ e (P₀ e + 4 * N)) e
          (Function.update P₀ e (P₀ e + 4 * N) e + 4) =
          Function.update P₀ e (P₀ e + 4 * (N + 1)) := by
        rw [Function.update_self, Function.update_idem]
        congr 1
      rw [eP, show ℓ₀ + 4 * N + 4 = ℓ₀ + 4 * (N + 1) by ring,
        show V₀ + N + 1 = V₀ + (N + 1) by ring] at hW₂
      exact hW₂
  obtain ⟨W1, hW1⟩ := one 0 (x 0) ℓ V P W hℓ hF
  obtain ⟨W2, hW2⟩ := one 1 (x 1) _ _ _ W1 (by omega) hW1
  obtain ⟨W3, hW3⟩ := one 2 (x 2) _ _ _ W2 (by omega) hW2
  refine ⟨W3, ?_⟩
  have eP : Function.update (Function.update (Function.update P 0 (P 0 + 4 * x 0)) 1
      (Function.update P 0 (P 0 + 4 * x 0) 1 + 4 * x 1)) 2
      (Function.update (Function.update P 0 (P 0 + 4 * x 0)) 1
        (Function.update P 0 (P 0 + 4 * x 0) 1 + 4 * x 1) 2 + 4 * x 2) =
      fun e => P e + 4 * x e := by
    funext e
    fin_cases e <;> simp [Function.update]
  rw [eP, show ℓ + 4 * x 0 + 4 * x 1 + 4 * x 2 = ℓ + 4 * (x 0 + x 1 + x 2) by ring,
    show V + x 0 + x 1 + x 2 = V + (x 0 + x 1 + x 2) by ring] at hW3
  exact hW3

end TripartiteOdd
