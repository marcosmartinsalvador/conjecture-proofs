import Mathlib

/-! One butterfly on `k` bits, for contents `false < true` ("zeros" are the small items). -/

namespace ShuffleSort

open Finset

abbrev V (k : ℕ) := Fin k → Bool

/-- The output of a comparator on the side `b`: the smaller item on the side `false`. -/
def cmp (b p q : Bool) : Bool := if b then p || q else p && q

/-- The butterfly: compare along the last bit, then go on in both halves. -/
def bf : (k : ℕ) → (V k → Bool) → V k → Bool
  | 0, x, v => x v
  | k + 1, x, v => bf k (fun u => cmp (v (Fin.last k)) (x (Fin.snoc u false)) (x (Fin.snoc u true))) (Fin.init v)

/-- The number of zeros. -/
def zr {W : Type*} [Fintype W] (x : W → Bool) : ℕ := #{w | x w = false}

/-- The number of ones. -/
def on {W : Type*} [Fintype W] (x : W → Bool) : ℕ := #{w | x w = true}

lemma zr_add_on {W : Type*} [Fintype W] (x : W → Bool) : zr x + on x = Fintype.card W := by
  unfold zr on
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset W)) (fun w => x w = false)
  simpa using this

lemma zr_comp {W W' : Type*} [Fintype W] [Fintype W'] (e : W ≃ W') (x : W' → Bool) : zr (x ∘ e) = zr x := by
  unfold zr
  exact Finset.card_equiv e (by simp)

lemma cmp_mono (b : Bool) {p q p' q' : Bool} (h : p ≤ p') (h' : q ≤ q') : cmp b p q ≤ cmp b p' q' := by
  revert h h'; revert b p q p' q'; decide

lemma cmp_mono_side {b b' : Bool} (h : b ≤ b') (p q : Bool) : cmp b p q ≤ cmp b' p q := by
  revert h; revert b b' p q; decide

lemma bf_mono : ∀ (k : ℕ) {x y : V k → Bool}, x ≤ y → bf k x ≤ bf k y
  | 0, _, _, h => h
  | k + 1, x, y, h => fun v => bf_mono k (fun _ => cmp_mono _ (h _) (h _)) _

lemma bf_monotone : ∀ (k : ℕ) (x : V k → Bool), Monotone (bf k x)
  | 0, x => fun u v _ => by rw [Subsingleton.elim u v]
  | k + 1, x => fun u v h => by
    have h1 : Fin.init u ≤ Fin.init v := fun i => h _
    exact (bf_monotone k _ h1).trans (bf_mono k (fun w => cmp_mono_side (h _) _ _) _)

/-- Words of length `k + 1` as pairs. -/
def snocE (k : ℕ) : V k × Bool ≃ V (k + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last k))
  left_inv p := by simp
  right_inv v := by simp

lemma sum_snoc {M : Type*} [AddCommMonoid M] (k : ℕ) (f : V (k + 1) → M) :
    ∑ v, f v = ∑ b : Bool, ∑ u : V k, f (Fin.snoc u b) := by
  rw [← (snocE k).sum_comp, Fintype.sum_prod_type, sum_comm]; rfl

lemma zr_eq_sum {W : Type*} [Fintype W] (x : W → Bool) : zr x = ∑ w, (if x w = false then 1 else 0) := by
  exact card_filter _ _

lemma zr_bf : ∀ (k : ℕ) (x : V k → Bool), zr (bf k x) = zr x
  | 0, _ => rfl
  | k + 1, x => by
    rw [zr_eq_sum, sum_snoc]
    have h : ∀ b : Bool, ∑ u : V k, (if bf (k + 1) x (Fin.snoc u b) = false then 1 else 0) =
        ∑ u : V k, (if cmp b (x (Fin.snoc u false)) (x (Fin.snoc u true)) = false then 1 else 0) := by
      intro b
      rw [← zr_eq_sum, ← zr_eq_sum, ← zr_bf k (fun u => cmp b (x (Fin.snoc u false)) (x (Fin.snoc u true)))]
      unfold zr
      congr 1
      ext u
      simp only [bf, Fin.snoc_last, Fin.init_snoc]
    simp only [h]
    rw [zr_eq_sum, sum_snoc, Fintype.sum_bool, Fintype.sum_bool, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    generalize x (Fin.snoc u false) = p
    generalize x (Fin.snoc u true) = q
    revert p q; decide

lemma bf_not : ∀ (k : ℕ) (x : V k → Bool) (v : V k),
    bf k (fun u => !x (fun i => !u i)) v = !bf k x (fun i => !v i)
  | 0, x, v => by simp only [bf]
  | k + 1, x, v => by
    simp only [bf]
    have key : (fun u : V k => cmp (v (Fin.last k)) (!x fun i => !(Fin.snoc u false : V (k + 1)) i)
        (!x fun i => !(Fin.snoc u true : V (k + 1)) i)) =
        fun u => !(fun u' : V k => cmp (!v (Fin.last k)) (x (Fin.snoc u' false)) (x (Fin.snoc u' true))) (fun i => !u i) := by
      funext u
      have h1 : ∀ b : Bool, (fun i => !(Fin.snoc u b : V (k + 1)) i) = (Fin.snoc (fun i => !u i) (!b) : V (k + 1)) := by
        intro b
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      simp only [h1, Bool.not_false, Bool.not_true]
      generalize v (Fin.last k) = b
      generalize x _ = p
      generalize x _ = q
      revert b p q; decide
    rw [key]
    exact bf_not k (fun u' : V k => cmp (!v (Fin.last k)) (x (Fin.snoc u' false)) (x (Fin.snoc u' true))) (Fin.init v)

/-- The weight of a word. -/
def wt {k : ℕ} (v : V k) : ℕ := #{i | v i = true}

lemma card_below {k : ℕ} (v : V k) : #{u : V k | u ≤ v} = 2 ^ wt v := by
  have h : ({u : V k | u ≤ v} : Finset (V k)) = Fintype.piFinset fun i => if v i = true then univ else {false} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    rcases hv : v i <;> rcases hu : u i <;> simp
  rw [h, Fintype.card_piFinset]
  have : ∀ i, #(if v i = true then (univ : Finset Bool) else {false}) = if v i = true then 2 else 1 := by
    intro i; split <;> simp
  simp only [this]
  rw [prod_ite]
  simp [wt]

/-- A zero at weight `w` after a butterfly comes with `2 ^ w` zeros. -/
lemma two_pow_wt_le {k : ℕ} (x : V k → Bool) (v : V k) (h : bf k x v = false) : 2 ^ wt v ≤ zr x := by
  rw [← card_below, ← zr_bf]
  refine card_le_card fun u hu => ?_
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  have := bf_monotone k x hu
  rw [h] at this
  exact Bool.eq_false_of_le_false this

end ShuffleSort
