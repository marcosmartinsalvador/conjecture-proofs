import conjectures.shuffle_sorting.Statement
import conjectures.shuffle_sorting.Bf

/-! One pass: `k` steps, one along each bit, with any boxes. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- The item on the side `b` of a box. -/
def side (o : Op) (b p q : Bool) : Bool := if b then (o.out (p, q)).2 else (o.out (p, q)).1

/-- The boxes of one pass on `k` bits. -/
def Ops : ℕ → Type
  | 0 => Unit
  | k + 1 => (V k → Op) × (Bool → Ops k)

/-- One pass: along the last bit, then on in both halves. -/
def gb : (k : ℕ) → Ops k → (V k → Bool) → V k → Bool
  | 0, _, x, v => x v
  | k + 1, o, x, v => gb k (o.2 (v (Fin.last k))) (fun u => side (o.1 u) (v (Fin.last k)) (x (Fin.snoc u false)) (x (Fin.snoc u true))) (Fin.init v)

def allOps (o : Op) : (k : ℕ) → Ops k
  | 0 => ()
  | k + 1 => (fun _ => o, fun _ => allOps o k)

lemma side_minmax (b p q : Bool) : side .minmax b p q = cmp b p q := by
  revert b p q; decide

lemma side_keep (b p q : Bool) : side .keep b p q = if b then q else p := by
  revert b p q; decide

lemma side_swap (b p q : Bool) : side .swap b p q = if b then p else q := by
  revert b p q; decide

lemma side_mono (o : Op) (b : Bool) {p q p' q' : Bool} (h : p ≤ p') (h' : q ≤ q') : side o b p q ≤ side o b p' q' := by
  cases o <;> revert h h' <;> revert b p q p' q' <;> decide

lemma side_count (o : Op) (p q : Bool) : ((if side o true p q = false then 1 else 0) + (if side o false p q = false then 1 else 0) : ℕ) =
    (if q = false then 1 else 0) + (if p = false then 1 else 0) := by
  cases o <;> revert p q <;> decide

lemma gb_minmax : ∀ (k : ℕ) (x : V k → Bool), gb k (allOps .minmax k) x = bf k x
  | 0, _ => rfl
  | k + 1, x => by
    funext v
    simp only [gb, allOps, bf, side_minmax]
    rw [gb_minmax k]

lemma gb_keep : ∀ (k : ℕ) (x : V k → Bool), gb k (allOps .keep k) x = x
  | 0, _ => rfl
  | k + 1, x => by
    funext v
    simp only [gb, allOps, side_keep]
    rw [gb_keep k]
    conv_rhs => rw [← Fin.snoc_init_self v]
    cases h : v (Fin.last k) <;> simp

lemma gb_mono : ∀ (k : ℕ) (o : Ops k) {x y : V k → Bool}, x ≤ y → gb k o x ≤ gb k o y
  | 0, _, _, _, h => h
  | k + 1, _, x, y, h => fun v => gb_mono k _ (fun _ => side_mono _ _ (h _) (h _)) _

lemma zr_gb : ∀ (k : ℕ) (o : Ops k) (x : V k → Bool), zr (gb k o x) = zr x
  | 0, _, _ => rfl
  | k + 1, o, x => by
    rw [zr_eq_sum, sum_snoc]
    have h : ∀ b : Bool, ∑ u : V k, (if gb (k + 1) o x (Fin.snoc u b) = false then 1 else 0) =
        ∑ u : V k, (if side (o.1 u) b (x (Fin.snoc u false)) (x (Fin.snoc u true)) = false then 1 else 0) := by
      intro b
      rw [← zr_eq_sum, ← zr_eq_sum, ← zr_gb k (o.2 b) (fun u => side (o.1 u) b (x (Fin.snoc u false)) (x (Fin.snoc u true)))]
      unfold zr
      congr 1
      ext u
      simp only [gb, Fin.snoc_last, Fin.init_snoc]
    simp only [h]
    rw [zr_eq_sum, sum_snoc, Fintype.sum_bool, Fintype.sum_bool, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => side_count _ _ _

/-- The low `K` bits and the `r` high ones. -/
def splitE (K : ℕ) : (r : ℕ) → V (K + r) ≃ V r × V K
  | 0 => (Equiv.uniqueProd (V K) (V 0)).symm
  | r + 1 => (snocE (K + r)).symm.trans
      { toFun := fun p => (Fin.snoc (splitE K r p.1).1 p.2, (splitE K r p.1).2)
        invFun := fun q => ((splitE K r).symm (Fin.init q.1, q.2), q.1 (Fin.last r))
        left_inv := fun p => by simp
        right_inv := fun q => by simp }

lemma splitE_succ (K r : ℕ) (v : V (K + (r + 1))) :
    splitE K (r + 1) v = (Fin.snoc (splitE K r (Fin.init v : V (K + r))).1 (v (Fin.last (K + r))), (splitE K r (Fin.init v : V (K + r))).2) := rfl

lemma splitE_succ_symm (K r : ℕ) (q : V r) (b : Bool) (u : V K) :
    (splitE K (r + 1)).symm (Fin.snoc q b, u) = (Fin.snoc ((splitE K r).symm (q, u)) b : V (K + r + 1)) := by
  have : (splitE K (r + 1)).symm (Fin.snoc q b, u) = (Fin.snoc ((splitE K r).symm (Fin.init (Fin.snoc q b : V (r + 1)), u)) ((Fin.snoc q b : V (r + 1)) (Fin.last r)) : V (K + r + 1)) := rfl
  rw [this]; simp

/-- Passes on `K` bits side by side. -/
def parOps (K : ℕ) : (r : ℕ) → (V r → Ops K) → Ops (K + r)
  | 0, o => o default
  | r + 1, o => (fun _ => .keep, fun b => parOps K r fun u => o (Fin.snoc u b))

lemma gb_par (K : ℕ) : ∀ (r : ℕ) (o : V r → Ops K) (x : V (K + r) → Bool) (v : V (K + r)),
    gb (K + r) (parOps K r o) x v = gb K (o (splitE K r v).1) (fun u => x ((splitE K r).symm ((splitE K r v).1, u))) (splitE K r v).2
  | 0, o, x, v => by
    have h : ∀ q : V 0, q = default := fun q => Subsingleton.elim _ _
    rw [h (splitE K 0 v).1]; rfl
  | r + 1, o, x, v => by
    have h1 : gb (K + (r + 1)) (parOps K (r + 1) o) x v = gb (K + r) (parOps K r fun u => o (Fin.snoc u (v (Fin.last (K + r)))))
        (fun u => side .keep (v (Fin.last (K + r))) (x (Fin.snoc u false : V (K + r + 1))) (x (Fin.snoc u true : V (K + r + 1)))) (Fin.init v : V (K + r)) := rfl
    rw [h1, gb_par K r, splitE_succ]
    congr 1
    funext u
    rw [splitE_succ_symm, side_keep]
    cases v (Fin.last (K + r)) <;> simp

/-- Some passes, one after the other. -/
def runP {k : ℕ} (l : List (Ops k)) (x : V k → Bool) : V k → Bool := l.foldl (fun y o => gb k o y) x

@[simp] lemma runP_nil {k : ℕ} (x : V k → Bool) : runP [] x = x := rfl
@[simp] lemma runP_cons {k : ℕ} (o : Ops k) (l : List (Ops k)) (x : V k → Bool) : runP (o :: l) x = runP l (gb k o x) := rfl
lemma runP_append {k : ℕ} (l l' : List (Ops k)) (x : V k → Bool) : runP (l ++ l') x = runP l' (runP l x) := List.foldl_append ..

lemma runP_mono {k : ℕ} (l : List (Ops k)) {x y : V k → Bool} (h : x ≤ y) : runP l x ≤ runP l y := by
  induction l generalizing x y with
  | nil => exact h
  | cons o l ih => exact ih (gb_mono k o h)

lemma zr_runP {k : ℕ} (l : List (Ops k)) (x : V k → Bool) : zr (runP l x) = zr x := by
  induction l generalizing x with
  | nil => rfl
  | cons o l ih => rw [runP_cons, ih, zr_gb]

lemma runP_par (K r T : ℕ) (l : V r → List (Ops K)) (hl : ∀ q, (l q).length = T) :
    ∃ L : List (Ops (K + r)), L.length = T ∧ ∀ x v, runP L x v =
      runP (l (splitE K r v).1) (fun u => x ((splitE K r).symm ((splitE K r v).1, u))) (splitE K r v).2 := by
  induction T generalizing l with
  | zero =>
    refine ⟨[], rfl, fun x v => ?_⟩
    rw [List.length_eq_zero_iff.1 (hl _)]; simp
  | succ T ih =>
    have h1 : ∀ q, ∃ o l', l q = o :: l' ∧ l'.length = T := by
      intro q
      rcases h : l q with _ | ⟨o, l'⟩
      · have := hl q; rw [h] at this; simp at this
      · have := hl q; rw [h] at this; exact ⟨o, l', rfl, by simpa using this⟩
    choose o l' h2 h3 using h1
    obtain ⟨L, hL, hr⟩ := ih l' h3
    refine ⟨parOps K r o :: L, by simp [hL], fun x v => ?_⟩
    rw [runP_cons, hr, h2, runP_cons]
    congr 1
    funext u
    rw [gb_par]; simp

/-- A small butterfly is a pass with idle high bits. -/
lemma bf_pad (g r : ℕ) (x : V (g + r) → Bool) (v : V (g + r)) :
    gb (g + r) (parOps g r fun _ => allOps .minmax g) x v = bf g (fun u => x ((splitE g r).symm ((splitE g r v).1, u))) (splitE g r v).2 := by
  rw [gb_par, gb_minmax]

end ShuffleSort
