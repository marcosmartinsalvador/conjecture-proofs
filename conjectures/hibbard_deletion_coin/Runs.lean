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

/-- The same sides with other places to stop. -/
@[reducible] def Way.wi (o : Way) (out : ℤ → Bool) : Way := ⟨out, o.p, o.p0, o.p1⟩

lemma Way.wi_at (o : Way) (out : ℤ → Bool) (k : ℕ) : (o.wi out).at k = (o.at k).wi out := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [Way.at_succ, Way.at_succ, ← ih]

/-- The average over all lists of `w` updates, when the sides go as `o` says. -/
noncomputable def lav (n M : ℕ) : Way → ℕ → (List (Fin n × Bool × Fin M) → ℝ) → ℝ
  | _, 0, G => G []
  | o, w + 1, G => (∑ j, ∑ b : Bool, o.wt b *
      ((∑ v, lav n M o.sw w (fun l => G ((j, b, v) :: l))) / M)) / n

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
lemma lav_mono {o : Way} {w : ℕ} {G H : List (Fin n × Bool × Fin M) → ℝ}
    (h : ∀ l, l.length = w → G l ≤ H l) : lav n M o w G ≤ lav n M o w H := by
  induction w generalizing o G H with
  | zero => exact h [] rfl
  | succ w ih =>
    unfold lav
    refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left ?_ (o.wt_nonneg b)) (Nat.cast_nonneg _)
    gcongr with v _
    exact ih fun l hl => h _ (by simp [hl])

omit [NeZero n] [NeZero M] in
lemma lav_congr {o : Way} {w : ℕ} {G H : List (Fin n × Bool × Fin M) → ℝ}
    (h : ∀ l, l.length = w → G l = H l) : lav n M o w G = lav n M o w H :=
  le_antisymm (lav_mono fun l h1 => (h l h1).le) (lav_mono fun l h1 => (h l h1).ge)

omit [NeZero n] [NeZero M] in
lemma lav_add (o : Way) (w : ℕ) (G H : List (Fin n × Bool × Fin M) → ℝ) :
    lav n M o w (fun l => G l + H l) = lav n M o w G + lav n M o w H := by
  induction w generalizing o G H with
  | zero => rfl
  | succ w ih => simp only [lav, ih, sum_add_distrib, add_div, mul_add]

omit [NeZero n] [NeZero M] in
lemma lav_const_mul (o : Way) (w : ℕ) (a : ℝ) (G : List (Fin n × Bool × Fin M) → ℝ) :
    lav n M o w (fun l => a * G l) = a * lav n M o w G := by
  induction w generalizing o G with
  | zero => rfl
  | succ w ih =>
    simp only [lav, ih, ← mul_sum, mul_div_assoc]
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring

omit [NeZero n] [NeZero M] in
lemma lav_sum (o : Way) {κ : Type*} (w : ℕ) (s : Finset κ) (G : κ → List (Fin n × Bool × Fin M) → ℝ) :
    lav n M o w (fun l => ∑ a ∈ s, G a l) = ∑ a ∈ s, lav n M o w (G a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have := lav_const_mul (n := n) (M := M) o w 0 (fun _ => 0)
    simpa using this
  | insert a s ha ih => simp only [sum_insert ha, lav_add, ih]

lemma lav_const (o : Way) (w : ℕ) (a : ℝ) : lav n M o w (fun _ => a) = a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  induction w generalizing o with
  | zero => rfl
  | succ w ih =>
    simp only [lav, ih, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hM', o.sum_const, mul_div_cancel_left₀ _ hn']

omit [NeZero n] [NeZero M] in
lemma lav_append (o : Way) (v w : ℕ) (G : List (Fin n × Bool × Fin M) → ℝ) :
    lav n M o (v + w) G = lav n M o v (fun l => lav n M (o.at v) w (fun l' => G (l ++ l'))) := by
  induction v generalizing o G with
  | zero => simp [lav, Way.at_zero]
  | succ v ih =>
    rw [Nat.succ_add]
    simp only [lav, ih, List.cons_append, Way.at_succ]

/-- The means of the last files are averages over runs. -/
lemma Q_iter_eq_lav (o : Way) (out : ℤ → Bool) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    (w : ℕ) : ∀ c s, (itr Q (o.wi out) w F) c s = lav n M o w (fun l => F (crun c l) (wrun out c s l)) := by
  induction w generalizing o with
  | zero => intro c s; rfl
  | succ w ih =>
    intro c s
    rw [itr_succ]
    simp only [lav, crun, wrun, ← ih]
    rfl

/-- Updates do not change the distribution. -/
lemma stat (o : Way) (m : ℕ) (F : (Fin n → Fin M) → ℝ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o m (fun l => F (crun c l))) =
      cav (fun _ => univ) F := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  induction m generalizing o F with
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
        ∑ b : Bool, o.wt b * ((∑ v, lav n M o.sw m (fun l => F (crun (update c i v) l))) / M)) =
        cav (fun _ => univ) F := by
      intro i
      rw [cav_sum]
      simp only [cav_const_mul]
      have := h1 i (fun c => lav n M o.sw m (fun l => F (crun c l)))
      rw [sum_congr rfl fun b _ => by rw [this, ih], o.sum_const]
    rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Only the last updates matter. -/
lemma stat_append (o : Way) (m w : ℕ) (F : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M =>
      lav n M o m (fun l => lav n M (o.at m) w (fun l' => F (crun c l) l'))) =
      cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M (o.at m) w (fun l' => F c l')) :=
  stat o m (fun c => lav n M (o.at m) w (F c))

end Coin
