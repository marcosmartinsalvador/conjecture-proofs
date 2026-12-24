import conjectures.hibbard_deletion_coin.Cell

/-! Runs: lists of updates, each one a slot, a coin and a new key; and averages over them. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*}

/-- The keys after the updates in the list. -/
def crun (c : Fin n → Fin M) : List (Fin n × Bool × Fin M) → Fin n → Fin M
  | [] => c
  | p :: l => crun (update c p.1 p.2.2) l

/-- The walkers after the updates in the list. -/
def wrun (out : ℤ → Bool) (c : Fin n → Fin M) (s : ι → Walker) :
    List (Fin n × Bool × Fin M) → ι → Walker
  | [] => s
  | p :: l => wrun out (update c p.1 p.2.2) (mv out p.1 (sg p.2.1 * next c p.1 p.2.1) s) l

/-- The average over all lists of `w` updates. -/
noncomputable def lav (n M : ℕ) : ℕ → (List (Fin n × Bool × Fin M) → ℝ) → ℝ
  | 0, G => G []
  | w + 1, G => (∑ j, (∑ b : Bool, (∑ v, lav n M w (fun l => G ((j, b, v) :: l))) / M) / 2) / n

lemma crun_append (c : Fin n → Fin M) (l l' : List (Fin n × Bool × Fin M)) :
    crun c (l ++ l') = crun (crun c l) l' := by
  induction l generalizing c with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, crun, ih]

lemma wrun_append (out : ℤ → Bool) (c : Fin n → Fin M) (s : ι → Walker)
    (l l' : List (Fin n × Bool × Fin M)) :
    wrun out c s (l ++ l') = wrun out (crun c l) (wrun out c s l) l' := by
  induction l generalizing c s with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, crun, wrun, ih]

/-- Each walker moves on its own. -/
lemma wrun_apply (out : ℤ → Bool) (c : Fin n → Fin M) (s : ι → Walker)
    (l : List (Fin n × Bool × Fin M)) (i : ι) :
    wrun out c s l i = wrun out c (fun _ : Unit => s i) l () := by
  induction l generalizing c s with
  | nil => rfl
  | cons p l ih => simp only [wrun]; rw [ih]; rfl

omit [NeZero n] [NeZero M] in
lemma lav_mono {w : ℕ} {G H : List (Fin n × Bool × Fin M) → ℝ}
    (h : ∀ l, l.length = w → G l ≤ H l) : lav n M w G ≤ lav n M w H := by
  induction w generalizing G H with
  | zero => exact h [] rfl
  | succ w ih =>
    unfold lav
    gcongr with j _ b _ v _
    exact ih fun l hl => h _ (by simp [hl])

omit [NeZero n] [NeZero M] in
lemma lav_congr {w : ℕ} {G H : List (Fin n × Bool × Fin M) → ℝ}
    (h : ∀ l, l.length = w → G l = H l) : lav n M w G = lav n M w H :=
  le_antisymm (lav_mono fun l h1 => (h l h1).le) (lav_mono fun l h1 => (h l h1).ge)

omit [NeZero n] [NeZero M] in
lemma lav_add (w : ℕ) (G H : List (Fin n × Bool × Fin M) → ℝ) :
    lav n M w (fun l => G l + H l) = lav n M w G + lav n M w H := by
  induction w generalizing G H with
  | zero => rfl
  | succ w ih => simp only [lav, ih, sum_add_distrib, add_div]

omit [NeZero n] [NeZero M] in
lemma lav_const_mul (w : ℕ) (a : ℝ) (G : List (Fin n × Bool × Fin M) → ℝ) :
    lav n M w (fun l => a * G l) = a * lav n M w G := by
  induction w generalizing G with
  | zero => rfl
  | succ w ih => simp only [lav, ih, ← mul_sum, mul_div_assoc]

omit [NeZero n] [NeZero M] in
lemma lav_sum {κ : Type*} (w : ℕ) (s : Finset κ) (G : κ → List (Fin n × Bool × Fin M) → ℝ) :
    lav n M w (fun l => ∑ a ∈ s, G a l) = ∑ a ∈ s, lav n M w (G a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have := lav_const_mul (n := n) (M := M) w 0 (fun _ => 0)
    simpa using this
  | insert a s ha ih => simp only [sum_insert ha, lav_add, ih]

lemma lav_const (w : ℕ) (a : ℝ) : lav n M w (fun _ => a) = a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [lav, ih, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    field_simp
    push_cast; ring

omit [NeZero n] [NeZero M] in
lemma lav_append (v w : ℕ) (G : List (Fin n × Bool × Fin M) → ℝ) :
    lav n M (v + w) G = lav n M v (fun l => lav n M w (fun l' => G (l ++ l'))) := by
  induction v generalizing G with
  | zero => simp [lav]
  | succ v ih =>
    rw [Nat.succ_add]
    simp only [lav, ih, List.cons_append]

/-- The means of the last files are averages over runs. -/
lemma Q_iter_eq_lav (out : ℤ → Bool) (F : (Fin n → Fin M) → (ι → Walker) → ℝ) (w : ℕ) :
    ∀ c s, ((Q out)^[w] F) c s = lav n M w (fun l => F (crun c l) (wrun out c s l)) := by
  induction w with
  | zero => intro c s; rfl
  | succ w ih =>
    intro c s
    rw [iterate_succ_apply']
    simp only [lav, crun, wrun, ← ih]
    rfl

/-- Updates do not change the distribution. -/
lemma stat (m : ℕ) (F : (Fin n → Fin M) → ℝ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M m (fun l => F (crun c l))) =
      cav (fun _ => univ) F := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [lav, crun]
    have h1 : ∀ (i : Fin n) (G : (Fin n → Fin M) → ℝ), cav (fun _ => univ)
        (fun c : Fin n → Fin M => (∑ v, G (update c i v)) / M) = cav (fun _ => univ) G := by
      intro i G
      rw [cav_fresh (A := fun _ => univ) (i := i) univ_nonempty G]
      congr 1
      exact update_eq_self i _
    rw [cav_div, cav_sum]
    have h2 : ∀ i : Fin n, cav (fun _ => univ) (fun c : Fin n → Fin M =>
        (∑ _b : Bool, (∑ v, lav n M m (fun l => F (crun (update c i v) l))) / M) / 2) =
        cav (fun _ => univ) F := by
      intro i
      rw [cav_div, cav_sum]
      have := h1 i (fun c => lav n M m (fun l => F (crun c l)))
      rw [sum_congr rfl fun _ _ => this, ih, sum_const, card_univ, Fintype.card_bool]
      simp
    rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Only the last updates matter. -/
lemma stat_append (m w : ℕ) (F : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M =>
      lav n M m (fun l => lav n M w (fun l' => F (crun c l) l'))) =
      cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M w (fun l' => F c l')) :=
  stat m (fun c => lav n M w (F c))

end Coin
