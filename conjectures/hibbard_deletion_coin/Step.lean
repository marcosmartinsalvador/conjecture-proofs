import conjectures.hibbard_deletion_coin.Hop
import conjectures.hibbard_deletion_coin.Way

/-! One update with walkers: a random slot is picked, its walkers hop to the next key on the side
that the coin shows, and the slot gets a fresh key. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A walker: where it is, where it was stopped (or is, if it was not), and if it still goes. -/
structure Walker where
  loc : ℤ
  rest : ℤ
  live : Bool

/-- The walker moves by `d`; it is stopped by the first place that is `out`. -/
def Walker.go (out : ℤ → Bool) (w : Walker) (d : ℤ) : Walker :=
  ⟨w.loc + d, if w.live then w.loc + d else w.rest, w.live && !out (w.loc + d)⟩

/-- All walkers in slot `j` move by `d`. -/
def mv (out : ℤ → Bool) (j : Fin n) (d : ℤ) (s : ι → Walker) : ι → Walker :=
  fun a => if slot n (s a).loc = j then (s a).go out d else s a

/-- The distance from the key of slot `j` to the next key on the side `b`. -/
def next (c : Fin n → Fin M) (j : Fin n) (b : Bool) : ℕ :=
  dist c (pos j (c j)) (sg b) (n * M) 1

/-- The average of `F` after one update. -/
noncomputable def Q (out : Way) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    (c : Fin n → Fin M) (s : ι → Walker) : ℝ :=
  (∑ j, ∑ b : Bool, out.wt b * ((∑ v, F (update c j v) (mv out j (sg b * next c j b) s)) / M)) / n

/-- The slots with walkers. -/
def slots (n : ℕ) [NeZero n] (s : ι → Walker) : Finset (Fin n) :=
  univ.image fun a => slot n (s a).loc

/-- The sets are not empty, and the keys under the walkers are known. -/
structure Ok (A : Fin n → Finset (Fin M)) (s : ι → Walker) : Prop where
  ne : ∀ i, (A i).Nonempty
  occ : ∀ a, A (slot n (s a).loc) = {lev n M (s a).loc}

open Classical in
/-- One update, for functions of what is known. -/
noncomputable def T (out : Way) (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) : ℝ :=
  (∑ j, if h : ∃ a, slot n (s a).loc = j then
      ∑ b, out.wt b * hopE (s h.choose).loc b A
        fun A' z => B (update A' j univ) (mv out j (sg b * z) s)
    else B (update A j univ) s) / n

omit [Fintype ι] in
lemma mv_eq_self (out : ℤ → Bool) {j : Fin n} {s : ι → Walker}
    (h : ¬ ∃ a, slot n (s a).loc = j) (d : ℤ) : mv out j d s = s := by
  funext a
  have : slot n (s a).loc ≠ j := fun h' => h ⟨a, h'⟩
  simp [mv, this]

lemma dist_congr (c : Fin n → Fin M) {p q : ℤ} (e : ℤ) (h1 : slot n p = slot n q)
    (h2 : lev n M p = lev n M q) (k : ℕ) : ∀ z, dist c p e k z = dist c q e k z := by
  obtain ⟨t, ht⟩ := dvd_of_slot_lev h1 h2
  have hp : p = q + n * M * t := by linarith
  subst hp
  induction k with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    have e1 : q + n * M * t + e * z = q + e * z + n * M * t := by ring
    rw [dist, dist, ih, e1, slot_add_mul, lev_add_mul]

omit [NeZero n] in
/-- Refilling a slot with a fresh key. -/
lemma cav_fresh {A : Fin n → Finset (Fin M)} {i : Fin n} (hi : (A i).Nonempty)
    (G : (Fin n → Fin M) → ℝ) :
    cav A (fun c => (∑ v, G (update c i v)) / M) = cav (update A i univ) G := by
  have h := cav_update hi (univ_nonempty (α := Fin M)) G
  rwa [card_univ, Fintype.card_fin] at h

lemma cav_div (A : Fin n → Finset (Fin M)) (G : (Fin n → Fin M) → ℝ) (a : ℝ) :
    cav A (fun c => G c / a) = cav A G / a := by
  simp only [div_eq_inv_mul]; exact cav_const_mul A _ G

lemma cav_hop (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M))
    (G : (Fin n → Fin M) → ℕ → ℝ) :
    cav A (fun c => G c (dist c p (sg b) (n * M) 1)) =
      hopE p b A (fun A' z => cav A' (fun c => G c z)) := cav_dist _ _ _ _ _ _

/-- The average over the unknown keys goes along with an update. -/
lemma cav_Q (hn : 2 ≤ n) (out : Way) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    cav A (fun c => Q out F c s) = T out (fun A s => cav A fun c => F c s) A s := by
  unfold Q T
  rw [cav_div, cav_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [cav_sum]
  split_ifs with hj
  · refine sum_congr rfl fun b _ => ?_
    rw [cav_const_mul]
    congr 1
    have h1 := hj.choose_spec
    have h2 := h.occ hj.choose
    set x := (s hj.choose).loc with hx
    rw [← hopE_congr hn h.ne h2 fun A' z hl => cav_fresh (hl.ne j)
      fun c => F c (mv out j (sg b * z) s), ← cav_hop]
    refine cav_congr fun c hc => ?_
    have h4 : c j = lev n M x := by
      have := hc (slot n x)
      rw [h2, mem_singleton, h1] at this
      exact this
    have h5 : next c j b = dist c x (sg b) (n * M) 1 := by
      unfold next
      exact dist_congr c _ (by rw [slot_pos, h1]) (by rw [lev_pos, h4]) _ _
    rw [h5]
  · have h1 : ∀ b : Bool, cav A (fun c =>
        (∑ v, F (update c j v) (mv out j (sg b * next c j b) s)) / M) =
        cav (update A j univ) (fun c => F c s) := by
      intro b
      rw [← cav_fresh (h.ne j)]
      refine cav_congr fun c _ => ?_
      rw [mv_eq_self out hj]
    simp only [cav_const_mul, h1, Way.sum_const]

omit [Fintype ι] in
/-- What is known after an update of a slot with no walker is fine. -/
lemma Ok.fresh {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {j : Fin n}
    (hj : ¬ ∃ a, slot n (s a).loc = j) : Ok (update A j univ) s := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · by_cases hi : i = j
    · subst hi; simp
    · simpa [hi] using h.ne i
  · have : slot n (s a).loc ≠ j := fun h' => hj ⟨a, h'⟩
    rw [update_of_ne this]; exact h.occ a

omit [Fintype ι] in
lemma loc_eq {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {a a' : ι}
    (haa : slot n (s a').loc = slot n (s a).loc) :
    ∃ t : ℤ, (s a').loc = (s a).loc + n * M * t := by
  have h1 := h.occ a'
  rw [haa, h.occ a, singleton_inj] at h1
  obtain ⟨t, ht⟩ := dvd_of_slot_lev haa h1.symm
  exact ⟨t, by linarith⟩

omit [Fintype ι] in
/-- What is known after a hop is fine. -/
lemma Ok.hop {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (out : ℤ → Bool)
    {a : ι} {b : Bool} {A' : Fin n → Finset (Fin M)} {z : ℕ}
    (hl : Leaf (s a).loc b A A' z) :
    Ok (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s) := by
  refine ⟨fun i => ?_, fun a' => ?_⟩
  · by_cases hi : i = slot n (s a).loc
    · subst hi; simp
    · simpa [hi] using hl.ne i
  · unfold mv
    split_ifs with h1
    · obtain ⟨t, ht⟩ := loc_eq h h1
      have e : ((s a').go out (sg b * z)).loc = (s a).loc + sg b * z + n * M * t := by
        simp only [Walker.go]; rw [ht]; ring
      rw [e, slot_add_mul, lev_add_mul, update_of_ne hl.own]
      exact hl.land
    · rw [update_of_ne h1]
      exact sub_singleton (hl.sub _) (h.occ a') (hl.ne _)

/-- What is known about the slots with no walker. -/
noncomputable def DD (A : Fin n → Finset (Fin M)) (s : ι → Walker) : ℝ := D (slots n s) A

lemma mem_slots {s : ι → Walker} {j : Fin n} : j ∈ slots n s ↔ ∃ a, slot n (s a).loc = j := by
  simp [slots]

lemma DD_nonneg (A : Fin n → Finset (Fin M)) (s : ι → Walker) : 0 ≤ DD A s := D_nonneg _ _

lemma DD_fresh {A : Fin n → Finset (Fin M)} {s : ι → Walker} {j : Fin n}
    (hj : j ∉ slots n s) : DD (update A j univ) s = DD A s - cj A j := D_univ A hj

lemma DD_hop {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (out : ℤ → Bool)
    {a : ι} {b : Bool} {A' : Fin n → Finset (Fin M)} {z : ℕ} (hl : Leaf (s a).loc b A A' z) :
    DD (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s) ≤
      D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' := by
  set j := slot n (s a).loc with hj
  have h1 : DD (update A' j univ) (mv out j (sg b * z) s) =
      ∑ i ∈ (slots n (mv out j (sg b * z) s))ᶜ.erase j, cj A' i := by
    unfold DD D
    by_cases hm : j ∈ (slots n (mv out j (sg b * z) s))ᶜ
    · rw [← add_sum_erase _ _ hm, cj_univ, zero_add]
      exact sum_congr rfl fun k hk => cj_update_ne A' _ (ne_of_mem_erase hk)
    · rw [erase_eq_of_notMem hm]
      exact sum_congr rfl fun k hk => cj_update_ne A' _ fun h' => hm (h' ▸ hk)
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => cj_nonneg A' i
  intro i hi
  rw [mem_erase, mem_compl] at hi
  rw [mem_compl, mem_insert, not_or]
  obtain ⟨h2, h3⟩ := hi
  constructor
  · rintro rfl
    apply h3
    rw [mem_slots]
    refine ⟨a, ?_⟩
    simp [mv, Walker.go, ← hj]
  · intro h4
    apply h3
    rw [mem_slots] at h4 ⊢
    obtain ⟨a', ha'⟩ := h4
    refine ⟨a', ?_⟩
    have : slot n (s a').loc ≠ j := by rw [ha']; exact h2
    simp only [mv, if_neg this]
    exact ha'

lemma card_slots_le (s : ι → Walker) : (slots n s).card ≤ Fintype.card ι := card_image_le

/-! ### Working with `T` -/

/-- The average over the two hops of the walker `a`. -/
noncomputable def hop2 (out : Way) (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) (a : ι) : ℝ :=
  ∑ b, out.wt b * hopE (s a).loc b A fun A' z =>
    B (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s)

lemma T_le (out : Way) {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} {u : Fin n → ℝ} {v : ℝ}
    (h1 : ∀ j ∉ slots n s, B (update A j univ) s ≤ u j) (h2 : ∀ a, hop2 out B A s a ≤ v) :
    T out B A s ≤ (∑ j ∈ (slots n s)ᶜ, u j + (slots n s).card * v) / n := by
  unfold T
  gcongr
  rw [← sum_compl_add_sum (slots n s), ← nsmul_eq_mul, ← sum_const]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
  · rw [mem_compl] at hj
    rw [dif_neg (fun h => hj (mem_slots.2 h))]
    exact h1 j hj
  · rw [dif_pos (mem_slots.1 hj)]
    have h3 := (mem_slots.1 hj).choose_spec
    have h4 := h2 (mem_slots.1 hj).choose
    unfold hop2 at h4
    rw [h3] at h4
    exact h4

/-- One update, when no two walkers share a slot. -/
lemma T_eq (out : Way) (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) {s : ι → Walker}
    (hs : Injective fun a => slot n (s a).loc) :
    T out B A s = (∑ j ∈ (slots n s)ᶜ, B (update A j univ) s + ∑ a, hop2 out B A s a) / n := by
  unfold T
  congr 1
  rw [← sum_compl_add_sum (slots n s)]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_compl] at hj
    rw [dif_neg (fun h => hj (mem_slots.2 h))]
  · rw [slots, sum_image (fun a _ a' _ h => hs h)]
    refine sum_congr rfl fun a _ => ?_
    have h : ∃ a', slot n (s a').loc = slot n (s a).loc := ⟨a, rfl⟩
    rw [dif_pos h]
    have h3 : h.choose = a := hs h.choose_spec
    unfold hop2
    rw [h3]

lemma T_add (out : Way) (B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    T out (fun A s => B A s + B' A s) A s = T out B A s + T out B' A s := by
  unfold T
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [hopE_add, mul_add, sum_add_distrib]
  · rfl

lemma T_mul (out : Way) (r : ℝ) (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    T out (fun A s => r * B A s) A s = r * T out B A s := by
  unfold T
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [hopE_mul, mul_sum, mul_left_comm]
  · rfl

lemma T_const (out : Way) (r : ℝ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    T out (fun _ _ => r) A s = r := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero n).ne'
  unfold T
  simp only [hopE_const, dite_eq_ite, Way.sum_const, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ite_self]
  field_simp

/-- To compare two averages after an update, compare them wherever the update can lead. -/
lemma T_mono (hn : 2 ≤ n) (out : Way)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s) (hB : ∀ A' s', Ok A' s' → B A' s' ≤ B' A' s') :
    T out B A s ≤ T out B' A s := by
  unfold T
  gcongr with j _
  split_ifs with hj
  · refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (out.wt_nonneg b)
    have h1 := hj.choose_spec
    refine hopE_mono hn h.ne (h.occ _) fun A' z hl => hB _ _ ?_
    have := h.hop out hl
    rwa [h1] at this
  · exact hB _ _ (h.fresh hj)

/-- The average of `F` over the unknown keys and over `w` updates. -/
noncomputable def E (out : Way) (w : ℕ) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) : ℝ := cav A fun c => (itr Q out w F) c s

lemma E_zero (out : Way) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    E out 0 F A s = cav A fun c => F c s := rfl

lemma E_succ (hn : 2 ≤ n) (out : Way) (w : ℕ) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) :
    E out (w + 1) F A s = T out (E out.sw w F) A s := by
  unfold E
  simp only [itr_succ]
  exact cav_Q hn out _ h

lemma E_add_time (out : Way) (m w : ℕ) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    E out (m + w) F A s = E out m (itr Q (out.at m) w F) A s := by
  unfold E; simp only [itr_add]

lemma Q_add (out : Way) (F G : (Fin n → Fin M) → (ι → Walker) → ℝ) :
    Q out (fun c s => F c s + G c s) = fun c s => Q out F c s + Q out G c s := by
  funext c s
  simp only [Q, sum_add_distrib, add_div, mul_add]

lemma Q_mul (out : Way) (r : ℝ) (F : (Fin n → Fin M) → (ι → Walker) → ℝ) :
    Q out (fun c s => r * F c s) = fun c s => r * Q out F c s := by
  funext c s
  simp only [Q, ← mul_sum, mul_div_assoc, mul_left_comm _ r]

lemma Q_const (out : Way) (r : ℝ) :
    Q (n := n) (M := M) (ι := ι) out (fun _ _ => r) = fun _ _ => r := by
  funext c s
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero n).ne'
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero M).ne'
  simp only [Q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ r hM,
    Way.sum_const, mul_div_cancel_left₀ r hn]

lemma Q_iter_add (out : Way) (w : ℕ) (F G : (Fin n → Fin M) → (ι → Walker) → ℝ) :
    itr Q out w (fun c s => F c s + G c s) =
      fun c s => (itr Q out w F) c s + (itr Q out w G) c s := by
  induction w generalizing F G with
  | zero => rfl
  | succ w ih => rw [itr_last, Q_add, ih]; simp only [itr_last]

lemma Q_iter_mul (out : Way) (w : ℕ) (r : ℝ) (F : (Fin n → Fin M) → (ι → Walker) → ℝ) :
    itr Q out w (fun c s => r * F c s) = fun c s => r * (itr Q out w F) c s := by
  induction w generalizing F with
  | zero => rfl
  | succ w ih => rw [itr_last, Q_mul, ih]; simp only [itr_last]

lemma Q_iter_const (out : Way) (w : ℕ) (r : ℝ) :
    itr (Q (n := n) (M := M) (ι := ι)) out (w) (fun _ _ => r) = fun _ _ => r := by
  induction w with
  | zero => rfl
  | succ w ih => rw [itr_last, Q_const, ih]

lemma E_add (out : Way) (w : ℕ) (F G : (Fin n → Fin M) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    E out w (fun c s => F c s + G c s) A s = E out w F A s + E out w G A s := by
  unfold E; rw [Q_iter_add, cav_add]

lemma E_mul (out : Way) (w : ℕ) (r : ℝ) (F : (Fin n → Fin M) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    E out w (fun c s => r * F c s) A s = r * E out w F A s := by
  unfold E; rw [Q_iter_mul, cav_const_mul]

lemma E_const (out : Way) (w : ℕ) (r : ℝ) {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (s : ι → Walker) : E out w (fun _ _ => r) A s = r := by
  unfold E; rw [Q_iter_const, cav_const hA]

/-- Walkers do not notice each other: a function of some of them can forget the rest. -/
lemma Q_comp (out : Way) (F : (Fin n → Fin M) → (κ → Walker) → ℝ) (g : κ → ι) :
    Q out (fun c (s : ι → Walker) => F c (s ∘ g)) = fun c s => Q out F c (s ∘ g) := by
  funext c s
  rfl

lemma Q_iter_comp (out : Way) (w : ℕ) (F : (Fin n → Fin M) → (κ → Walker) → ℝ)
    (g : κ → ι) :
    itr Q out w (fun c (s : ι → Walker) => F c (s ∘ g)) =
      fun c s => (itr Q out w F) c (s ∘ g) := by
  induction w generalizing F with
  | zero => rfl
  | succ w ih => rw [itr_last, Q_comp, ih]; simp only [itr_last]

lemma E_comp (out : Way) (w : ℕ) (F : (Fin n → Fin M) → (κ → Walker) → ℝ) (g : κ → ι)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    E out w (fun c (s : ι → Walker) => F c (s ∘ g)) A s = E out w F A (s ∘ g) := by
  unfold E; rw [Q_iter_comp]

omit [Fintype ι] [Fintype κ] in
lemma Ok.comp {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (g : κ → ι) :
    Ok A (s ∘ g) := ⟨h.ne, fun a => h.occ (g a)⟩

/-- Pointwise comparison of averages, for configurations that fit the walkers. -/
lemma Q_iter_mono (out : Way) (w : ℕ) {F G : (Fin n → Fin M) → (ι → Walker) → ℝ}
    (h : ∀ c s, F c s ≤ G c s) (c : Fin n → Fin M) (s : ι → Walker) :
    (itr Q out w F) c s ≤ (itr Q out w G) c s := by
  induction w generalizing F G with
  | zero => exact h c s
  | succ w ih =>
    rw [itr_last, itr_last]
    refine ih fun c s => ?_
    unfold Q
    refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left ?_ (Way.wt_nonneg _ b)) (Nat.cast_nonneg n)
    gcongr
    exact h _ _

lemma E_mono (out : Way) (w : ℕ) {F G : (Fin n → Fin M) → (ι → Walker) → ℝ}
    (h : ∀ c s, F c s ≤ G c s) (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    E out w F A s ≤ E out w G A s := cav_mono fun c _ => Q_iter_mono out w h c s

/-- A bound that is kept by one update is kept by all. -/
lemma E_le_of_step (hn : 2 ≤ n) (out : Way) {F : (Fin n → Fin M) → (ι → Walker) → ℝ}
    {B : ℕ → (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (h0 : ∀ A s, Ok A s → cav A (fun c => F c s) ≤ B 0 A s)
    (hs : ∀ (o : Way) w A s, Ok A s → T o (B w) A s ≤ B (w + 1) A s) (w : ℕ) :
    ∀ A s, Ok A s → E out w F A s ≤ B w A s := by
  induction w generalizing out with
  | zero => exact h0
  | succ w ih =>
    intro A s h
    rw [E_succ hn out w F h]
    exact (T_mono hn out h (ih _)).trans (hs _ w A s h)

end Coin
