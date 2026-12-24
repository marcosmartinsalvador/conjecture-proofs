import conjectures.hibbard_deletion.Bounds

/-! Runs: a list of updates, each one a slot and its new key; and averages over them. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-- The keys after the updates in the list. -/
def run (c : Fin n → ℕ) : List (Fin n × ℕ) → Fin n → ℕ
  | [] => c
  | p :: l => run (update c p.1 p.2) l

/-- The keys are different at all times. -/
def Good (c : Fin n → ℕ) : List (Fin n × ℕ) → Prop
  | [] => Injective c
  | p :: l => Injective c ∧ Good (update c p.1 p.2) l

/-- Where a walker is after the updates in the list. -/
def go {S : Type*} (hop : (Fin n → ℕ) → Fin n → S → S) (c : Fin n → ℕ) (s : S) :
    List (Fin n × ℕ) → S
  | [] => s
  | p :: l => go hop (update c p.1 p.2) (hop c p.1 s) l

/-- The average over all lists of `w` updates. -/
noncomputable def lav (n M : ℕ) : ℕ → (List (Fin n × ℕ) → ℝ) → ℝ
  | 0, G => G []
  | w + 1, G => (∑ i, (∑ u ∈ Icc 1 M, lav n M w (fun l => G ((i, u) :: l))) / M) / n

lemma run_append (c : Fin n → ℕ) (l l' : List (Fin n × ℕ)) :
    run c (l ++ l') = run (run c l) l' := by
  induction l generalizing c with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, run, ih]

lemma go_append {S : Type*} (hop : (Fin n → ℕ) → Fin n → S → S) (c : Fin n → ℕ) (s : S)
    (l l' : List (Fin n × ℕ)) : go hop c s (l ++ l') = go hop (run c l) (go hop c s l) l' := by
  induction l generalizing c s with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, run, go, ih]

lemma good_append {c : Fin n → ℕ} {l l' : List (Fin n × ℕ)} :
    Good c (l ++ l') ↔ Good c l ∧ Good (run c l) l' := by
  induction l generalizing c with
  | nil =>
    simp only [List.nil_append, run, Good]
    constructor
    · intro h
      refine ⟨?_, h⟩
      cases l' with
      | nil => exact h
      | cons p l' => exact h.1
    · exact fun h => h.2
  | cons p l ih => simp only [List.cons_append, run, Good, ih, and_assoc]

lemma Good.inj {c : Fin n → ℕ} {l : List (Fin n × ℕ)} (h : Good c l) : Injective c := by
  cases l with
  | nil => exact h
  | cons p l => exact h.1

lemma good_run {c : Fin n → ℕ} {l : List (Fin n × ℕ)} (h : Good c l) : Injective (run c l) := by
  have := (good_append (l' := [])).1 (by rwa [List.append_nil])
  exact this.2

lemma go_hop2 (c : Fin n → ℕ) (x y : ℕ) (l : List (Fin n × ℕ)) :
    go (hop2 M) c (x, y) l = (go (hop1 M) c x l, go (hop1 M) c y l) := by
  induction l generalizing c x y with
  | nil => rfl
  | cons p l ih => simp only [go, hop2, ih]

/-- The new keys are in the range. -/
def Fits (M : ℕ) (l : List (Fin n × ℕ)) : Prop := ∀ p ∈ l, p.2 ∈ Icc 1 M

lemma run_mem {c : Fin n → ℕ} (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l) :
    ∀ k, run c l k ∈ Icc 1 M := by
  induction l generalizing c with
  | nil => exact hc
  | cons p l ih =>
    refine ih (fun k => ?_) fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases hk : k = p.1
    · subst hk; simpa using hl p (List.mem_cons_self)
    · simpa [hk] using hc k

lemma lav_mono {w : ℕ} {G H : List (Fin n × ℕ) → ℝ}
    (h : ∀ l, l.length = w → Fits M l → G l ≤ H l) : lav n M w G ≤ lav n M w H := by
  induction w generalizing G H with
  | zero => exact h [] rfl (by simp [Fits])
  | succ w ih =>
    unfold lav
    gcongr with i _ u hu
    refine ih fun l hl hf => h _ (by simp [hl]) ?_
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hu
    · exact hf p hp

lemma lav_congr {w : ℕ} {G H : List (Fin n × ℕ) → ℝ}
    (h : ∀ l, l.length = w → Fits M l → G l = H l) : lav n M w G = lav n M w H :=
  le_antisymm (lav_mono fun l h1 h2 => (h l h1 h2).le) (lav_mono fun l h1 h2 => (h l h1 h2).ge)

lemma lav_add (w : ℕ) (G H : List (Fin n × ℕ) → ℝ) :
    lav n M w (fun l => G l + H l) = lav n M w G + lav n M w H := by
  induction w generalizing G H with
  | zero => rfl
  | succ w ih => simp only [lav, ih, sum_add_distrib, add_div]

lemma lav_const_mul (w : ℕ) (a : ℝ) (G : List (Fin n × ℕ) → ℝ) :
    lav n M w (fun l => a * G l) = a * lav n M w G := by
  induction w generalizing G with
  | zero => rfl
  | succ w ih => simp only [lav, ih, ← mul_sum, mul_div_assoc]

lemma lav_sum {ι : Type*} (w : ℕ) (s : Finset ι) (G : ι → List (Fin n × ℕ) → ℝ) :
    lav n M w (fun l => ∑ a ∈ s, G a l) = ∑ a ∈ s, lav n M w (G a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have := lav_const_mul (n := n) (M := M) w 0 (fun _ => 0)
    simpa using this
  | insert a s ha ih => simp only [sum_insert ha, lav_add, ih]

lemma lav_const (hn : 0 < n) (hM : 0 < M) (w : ℕ) (a : ℝ) : lav n M w (fun _ => a) = a := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hM' : (M : ℝ) ≠ 0 := by positivity
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [lav, ih, sum_const, card_univ, Fintype.card_fin, Nat.card_Icc, nsmul_eq_mul,
      Nat.add_sub_cancel]
    field_simp

lemma lav_append (v w : ℕ) (G : List (Fin n × ℕ) → ℝ) :
    lav n M (v + w) G = lav n M v (fun l => lav n M w (fun l' => G (l ++ l'))) := by
  induction v generalizing G with
  | zero => simp [lav]
  | succ v ih =>
    rw [Nat.succ_add]
    simp only [lav, ih, List.cons_append]

open Classical in
/-- The values of the walkers are averages over runs. -/
lemma val_eq_lav {S : Type*} (hop : (Fin n → ℕ) → Fin n → S → S) (ψ : S → ℝ) (w : ℕ)
    (c : Fin n → ℕ) (s : S) :
    val M hop ψ w c s = lav n M w (fun l => if Good c l then ψ (go hop c s l) else 0) := by
  induction w generalizing c s with
  | zero =>
    simp only [val, lav, go]
    by_cases h : Injective c
    · have h' : Good c [] := h
      rw [if_pos h, if_pos h']
    · have h' : ¬ Good c [] := h
      rw [if_neg h, if_neg h']
  | succ w ih =>
    unfold val lav
    split_ifs with h
    · simp only [ih, Good, h, true_and, go]
    · simp only [Good, h, false_and, ite_false]
      have h0 : lav n M w (fun _ => (0 : ℝ)) = 0 := by
        have := lav_const_mul (n := n) (M := M) w 0 (fun _ => 0)
        simpa using this
      simp [h0]

lemma full_update (i : Fin n) : update (full n M) i (Icc 1 M) = full n M := by
  ext k : 1
  by_cases hk : k = i
  · subst hk; simp [full]
  · simp [hk, full]

lemma mem_full {c : Fin n → ℕ} : c ∈ Fintype.piFinset (full n M) ↔ ∀ k, c k ∈ Icc 1 M := by
  rw [Fintype.mem_piFinset]; rfl

/-- One update does not change the distribution. -/
lemma refresh (hM : 0 < M) (i : Fin n) (F : (Fin n → ℕ) → ℝ) :
    cav (full n M) (fun c => (∑ u ∈ Icc 1 M, F (update c i u)) / M) = cav (full n M) F := by
  have h := cav_update (B := Icc 1 M) (full_ne hM i) F
  rw [full_update] at h
  simpa using h

/-- Updates do not change the distribution. -/
lemma stat (hn : 0 < n) (hM : 0 < M) (v : ℕ) (F : (Fin n → ℕ) → ℝ) :
    cav (full n M) (fun c => lav n M v (fun l => F (run c l))) = cav (full n M) F := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [lav, run]
    have h1 : ∀ i : Fin n, cav (full n M) (fun c => (∑ u ∈ Icc 1 M,
        lav n M v (fun l => F (run (update c i u) l))) / M) = cav (full n M) F := fun i =>
      (refresh hM i (fun c => lav n M v (fun l => F (run c l)))).trans ih
    have h2 : ∀ c : Fin n → ℕ, (∑ i, (∑ u ∈ Icc 1 M,
        lav n M v (fun l => F (run (update c i u) l))) / M) / (n : ℝ) =
        (1 / n) * ∑ i, (∑ u ∈ Icc 1 M, lav n M v (fun l => F (run (update c i u) l))) / M :=
      fun c => by ring
    simp only [h2]
    rw [cav_const_mul, cav_sum, sum_congr rfl fun i _ => h1 i, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

open Classical in
/-- The average over the first keys and `w` updates; runs with two equal keys count zero. -/
noncomputable def EE (n M w : ℕ) (F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ) : ℝ :=
  cav (full n M) (fun c => lav n M w (fun l => if Good c l then F c l else 0))

lemma EE_mono {w : ℕ} {F G : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ}
    (h : ∀ c l, (∀ k, c k ∈ Icc 1 M) → l.length = w → Fits M l → Good c l → F c l ≤ G c l) :
    EE n M w F ≤ EE n M w G := by
  refine cav_mono fun c hc => lav_mono fun l h1 h2 => ?_
  split_ifs with h3
  · exact h c l (mem_full.1 hc) h1 h2 h3
  · exact le_rfl

lemma EE_add (w : ℕ) (F G : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ) :
    EE n M w (fun c l => F c l + G c l) = EE n M w F + EE n M w G := by
  unfold EE
  rw [← cav_add]
  congr 1; ext c
  rw [← lav_add]
  congr 1; ext l
  split_ifs <;> simp

lemma EE_const_mul (w : ℕ) (a : ℝ) (F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ) :
    EE n M w (fun c l => a * F c l) = a * EE n M w F := by
  unfold EE
  rw [← cav_const_mul]
  congr 1; ext c
  rw [← lav_const_mul]
  congr 1; ext l
  split_ifs <;> simp

lemma EE_sum {ι : Type*} (w : ℕ) (s : Finset ι) (F : ι → (Fin n → ℕ) → List (Fin n × ℕ) → ℝ) :
    EE n M w (fun c l => ∑ a ∈ s, F a c l) = ∑ a ∈ s, EE n M w (F a) := by
  unfold EE
  rw [← cav_sum]
  congr 1; ext c
  rw [← lav_sum]
  congr 1; ext l
  split_ifs <;> simp

lemma EE_const_le (hn : 0 < n) (hM : 0 < M) (w : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    EE n M w (fun _ _ => a) ≤ a := by
  calc _ ≤ cav (full n M) (fun _ => a) := by
        refine cav_mono fun c _ => ?_
        refine le_trans (lav_mono (H := fun _ => a) fun l _ _ => ?_) (lav_const hn hM w a).le
        split_ifs <;> simp [ha]
    _ = a := cav_const (full_ne hM) a

lemma EE_nonneg {w : ℕ} {F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ}
    (h : ∀ c l, (∀ k, c k ∈ Icc 1 M) → l.length = w → Fits M l → Good c l → 0 ≤ F c l) :
    0 ≤ EE n M w F := by
  have h1 := EE_mono (F := fun _ _ => 0) h
  have h2 := EE_const_mul (n := n) (M := M) w 0 (fun _ _ => 0)
  simp only [zero_mul] at h2
  rwa [h2] at h1

/-- Only the last `w` updates matter for what is seen in that window. -/
lemma EE_window (hn : 0 < n) (hM : 0 < M) (v w : ℕ) {F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ}
    (hF : ∀ c l, 0 ≤ F c l) :
    EE n M (v + w) (fun c l => F (run c (l.take v)) (l.drop v)) ≤ EE n M w F := by
  classical
  unfold EE
  refine le_trans (cav_mono fun c _ => ?_)
    (stat hn hM v (fun c => lav n M w (fun l => if Good c l then F c l else 0))).le
  rw [lav_append]
  refine lav_mono fun l hl _ => lav_mono fun l' _ _ => ?_
  have e1 : (l ++ l').take v = l := by rw [← hl]; exact List.take_left
  have e2 : (l ++ l').drop v = l' := by rw [← hl]; exact List.drop_left
  beta_reduce
  rw [e1, e2]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (good_append.1 h1).2 h2
  · exact hF _ _
  · exact le_rfl

end HD
