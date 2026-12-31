import conjectures.robot_wall_lower_bound.Swap

/-! The multi-scale walk, and the information lemma: the robot is on the bad side with
chance nearly 1/4 at least, in every slot. -/

namespace WallLower

open Finset

noncomputable section

/-- clear the lowest 1-bit -/
def rho (t : ℕ) : ℕ := t - 2 ^ multiplicity 2 t

lemma rho_lt {t : ℕ} (ht : 0 < t) : rho t < t :=
  Nat.sub_lt ht (by positivity)

lemma pow_val_dvd (t : ℕ) : 2 ^ multiplicity 2 t ∣ t := pow_multiplicity_dvd 2 t

lemma pow_val_le {t : ℕ} (ht : 0 < t) : 2 ^ multiplicity 2 t ≤ t :=
  Nat.le_of_dvd ht (pow_val_dvd t)

/-- the multi-scale walk: `W 0 = x 0`, `W t = W (rho t) + x t` -/
def mwalk {G : Type*} [Add G] (x : ℕ → G) (t : ℕ) : G :=
  if h : t = 0 then x 0 else mwalk x (rho t) + x t
termination_by t
decreasing_by exact rho_lt (Nat.pos_of_ne_zero h)

lemma mwalk_zero {G : Type*} [Add G] (x : ℕ → G) : mwalk x 0 = x 0 := by
  rw [mwalk, dif_pos rfl]

lemma mwalk_pos {G : Type*} [Add G] (x : ℕ → G) {t : ℕ} (h : t ≠ 0) :
    mwalk x t = mwalk x (rho t) + x t := by
  rw [mwalk, dif_neg h]

lemma mwalk_congr {G : Type*} [Add G] {x y : ℕ → G} (t : ℕ) (h : ∀ j ≤ t, x j = y j) :
    mwalk x t = mwalk y t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h0 : t = 0
    · subst h0; rw [mwalk_zero, mwalk_zero]; exact h 0 le_rfl
    · have := rho_lt (Nat.pos_of_ne_zero h0)
      rw [mwalk_pos _ h0, mwalk_pos _ h0, ih _ this fun j hj => h j (by omega), h t le_rfl]

/-- the step that the walk must take to be shifted by `e` -/
def dd {G : Type*} [AddCommGroup G] (e : ℕ → G) (t : ℕ) : G :=
  if t = 0 then e 0 else e t - e (rho t)

lemma mwalk_shift {G : Type*} [AddCommGroup G] (x e : ℕ → G) (t : ℕ) :
    mwalk (fun j => x j + dd e j) t = mwalk x t + e t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h0 : t = 0
    · subst h0; simp [mwalk_zero, dd]
    · rw [mwalk_pos _ h0, mwalk_pos _ h0, ih _ (rho_lt (Nat.pos_of_ne_zero h0))]
      simp only [dd, if_neg h0]; abel

section Count

/-- `t` is determined by a point of `[rho t, t)` and its lowest bit -/
lemma eq_of_mem_rho {t t' j : ℕ} (ht : 0 < t) (ht' : 0 < t')
    (hv : multiplicity 2 t = multiplicity 2 t')
    (h1 : rho t ≤ j) (h2 : j < t) (h1' : rho t' ≤ j) (h2' : j < t') : t = t' := by
  obtain ⟨a, ha⟩ : 2 ^ multiplicity 2 t ∣ t := pow_val_dvd _
  obtain ⟨b, hb⟩ : 2 ^ multiplicity 2 t' ∣ t' := pow_val_dvd _
  unfold rho at h1 h1'
  rw [← hv] at hb h1'
  set q := 2 ^ multiplicity 2 t with hq
  have hq0 : 0 < q := by positivity
  have e1 : q * a ≤ j + q := by omega
  have e2 : q * b ≤ j + q := by omega
  have f1 : j < q * a := by omega
  have f2 : j < q * b := by omega
  have g1 : a < b + 1 := by
    by_contra h
    have : q * (b + 1) ≤ q * a := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at this; omega
  have g2 : b < a + 1 := by
    by_contra h
    have : q * (a + 1) ≤ q * b := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at this; omega
  have : a = b := by omega
  rw [ha, hb, this]

lemma exists_change {s : ℕ → Bool} {a b : ℕ} (hab : a ≤ b) (h : s b ≠ s a) :
    ∃ j, a ≤ j ∧ j < b ∧ s j ≠ s (j + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl h
  | succ n hn ih =>
    by_cases h1 : s n = s (n + 1)
    · obtain ⟨j, h2, h3, h4⟩ := ih (by rwa [h1])
      exact ⟨j, h2, by omega, h4⟩
    · exact ⟨n, hn, by omega, h1⟩

/-- each change of side is seen by at most `k` steps of the walk -/
lemma card_rho_le (s : ℕ → Bool) (k : ℕ) :
    #{t ∈ range (2 ^ k) | t ≠ 0 ∧ s t ≠ s (rho t)}
      ≤ k * #{j ∈ range (2 ^ k) | j + 1 < 2 ^ k ∧ s j ≠ s (j + 1)} := by
  classical
  have hch : ∀ t : ℕ, t ≠ 0 → s t ≠ s (rho t) → ∃ j, rho t ≤ j ∧ j < t ∧ s j ≠ s (j + 1) :=
    fun t h0 h => exists_change (rho_lt (Nat.pos_of_ne_zero h0)).le h
  choose! f hf using hch
  have : #{t ∈ range (2 ^ k) | t ≠ 0 ∧ s t ≠ s (rho t)}
      ≤ #(range k ×ˢ {j ∈ range (2 ^ k) | j + 1 < 2 ^ k ∧ s j ≠ s (j + 1)}) := by
    refine card_le_card_of_injOn (fun t => (multiplicity 2 t, f t)) ?_ ?_
    · intro t ht
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ht
      obtain ⟨h1, h2, h3⟩ := ht
      obtain ⟨g1, g2, g3⟩ := hf t h2 h3
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_filter]
      refine ⟨?_, by omega, by omega, g3⟩
      by_contra h
      have h4 : 2 ^ k ≤ 2 ^ multiplicity 2 t := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := pow_val_le (Nat.pos_of_ne_zero h2)
      omega
    · intro t ht t' ht' h
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ht ht'
      simp only [Prod.mk.injEq] at h
      obtain ⟨g1, g2, g3⟩ := hf t ht.2.1 ht.2.2
      obtain ⟨g1', g2', g3'⟩ := hf t' ht'.2.1 ht'.2.2
      rw [h.2] at g1 g2
      exact eq_of_mem_rho (Nat.pos_of_ne_zero ht.2.1) (Nat.pos_of_ne_zero ht'.2.1) h.1 g1 g2
        g1' g2'
  rwa [card_product, card_range] at this

end Count

section View

variable {T : ℕ} {G : Type*} [Fintype G] [AddCommGroupWithOne G]

/-- the coordinates: steps of the walk, and one noise for each slot and side -/
abbrev Ix (T : ℕ) := Fin T ⊕ (Fin T × Bool)

/-- a function on `Fin T`, continued by 0 -/
def ext0 (x : Fin T → G) (t : ℕ) : G := if h : t < T then x ⟨t, h⟩ else 0

/-- the number that decides whether side `σ` of slot `t` is on, if `b` is the bad side -/
def lev (w : ℕ → G) (b : Bool) (x : Ix T → G) (t : Fin T) (σ : Bool) : G :=
  x (.inr (t, σ)) + (mwalk (ext0 fun i => x (.inl i)) t + w t + if σ = b then 1 else 0)

/-- what the robot does, as a function of the pattern it would see: the side on which it opens
each slot first, and whether it opens the other side as well -/
structure Rob (T : ℕ) (R : Type*) where
  sd : (Fin T → Bool → R) → Fin T → Bool
  op : (Fin T → Bool → R) → Fin T → Bool
  causal : ∀ β β' t, (∀ t' < t, β t' = β' t') → sd β t = sd β' t
  view : ∀ β β', (∀ t, β t (sd β t) = β' t (sd β t)) →
    (∀ t, op β t = true → β t (!sd β t) = β' t (!sd β t)) → sd β' = sd β ∧ op β' = op β

variable {R : Type*} (H : Fin T → Bool → G → R) (r : Rob T R) (w : ℕ → G)

/-- the pattern of the slots -/
def pat (b : Bool) (x : Ix T → G) (t : Fin T) (σ : Bool) : R := H t σ (lev w b x t σ)

/-- +1 on the bad side, -1 on the good side -/
def sg (b : Bool) (s : Fin T → Bool) (t : Fin T) : G := if s t = b then 1 else -1

lemma sg_not (b : Bool) (s : Fin T → Bool) (t : Fin T) : (sg (!b) s t : G) = - sg b s t := by
  unfold sg
  cases h : s t <;> cases b <;> simp

/-- the shifts of the swap -/
def shf (b : Bool) (x : Ix T → G) : Ix T → G
  | .inl t => dd (ext0 (sg (G := G) b (r.sd (pat H w b x)))) t
  | .inr (t, σ) =>
      if σ = (!r.sd (pat H w b x) t) ∧ r.op (pat H w b x) t = true
        then -(sg (G := G) b (r.sd (pat H w b x)) t + sg b (r.sd (pat H w b x)) t) else 0

lemma ext0_coe (x : Fin T → G) (t : Fin T) : ext0 x t = x t := by simp [ext0]

lemma lev_shf (b : Bool) (x : Ix T → G) (t : Fin T) (σ : Bool) :
    lev w (!b) (x + shf H r w b x) t σ = lev w b x t σ + (shf H r w b x (.inr (t, σ))
      + sg b (r.sd (pat H w b x)) t + (if σ = !b then 1 else 0) - (if σ = b then 1 else 0)) := by
  unfold lev
  have : (ext0 fun i => (x + shf H r w b x) (.inl i))
      = fun j => if j < T then
          (ext0 fun i => x (.inl i)) j + dd (ext0 (sg (G := G) b (r.sd (pat H w b x)))) j else 0 := by
    funext j
    unfold ext0
    by_cases h : j < T
    · rw [dif_pos h, if_pos h, dif_pos h]; rfl
    · simp [h]
  have h2 : mwalk (ext0 fun i => (x + shf H r w b x) (.inl i)) t
      = mwalk (ext0 fun i => x (.inl i)) t + sg b (r.sd (pat H w b x)) t := by
    rw [this, ← ext0_coe (sg b (r.sd (pat H w b x))) t, ← mwalk_shift]
    refine mwalk_congr _ fun j hj => ?_
    rw [if_pos (lt_of_le_of_lt hj t.2)]
  rw [h2, Pi.add_apply]; abel

lemma lev_first (b : Bool) (x : Ix T → G) (t : Fin T) :
    lev w (!b) (x + shf H r w b x) t (r.sd (pat H w b x) t)
      = lev w b x t (r.sd (pat H w b x) t) := by
  rw [lev_shf]
  simp only [shf, sg]
  cases h : r.sd (pat H w b x) t <;> cases b <;> simp

lemma lev_second (b : Bool) (x : Ix T → G) (t : Fin T) (h : r.op (pat H w b x) t = true) :
    lev w (!b) (x + shf H r w b x) t (!r.sd (pat H w b x) t)
      = lev w b x t (!r.sd (pat H w b x) t) := by
  rw [lev_shf]
  simp only [shf, sg, h]
  cases h : r.sd (pat H w b x) t <;> cases b <;> simp <;> ring_nf

lemma view_swap (b : Bool) (x : Ix T → G) :
    r.sd (pat H w (!b) (x + shf H r w b x)) = r.sd (pat H w b x) ∧
    r.op (pat H w (!b) (x + shf H r w b x)) = r.op (pat H w b x) := by
  refine r.view _ _ (fun t => ?_) (fun t ht => ?_)
  · exact congrArg (H t _) (lev_first H r w b x t).symm
  · exact congrArg (H t _) (lev_second H r w b x t ht).symm

lemma shf_swap (b : Bool) (x : Ix T → G) :
    shf H r w (!b) (x + shf H r w b x) = - shf H r w b x := by
  obtain ⟨h1, h2⟩ := view_swap H r w b x
  funext c
  rcases c with t | ⟨t, σ⟩
  · simp only [shf, h1, Pi.neg_apply]
    have : (ext0 (sg (G := G) (!b) (r.sd (pat H w b x)))) = - ext0 (sg b (r.sd (pat H w b x))) := by
      funext j; unfold ext0
      by_cases h : j < T <;> simp [h, sg_not]
    rw [this]; unfold dd
    split_ifs <;> simp <;> abel
  · simp only [shf, h1, h2, Pi.neg_apply, sg_not]
    split_ifs <;> simp

/-- the sides, continued to all numbers -/
def sdN (s : Fin T → Bool) (j : ℕ) : Bool := if h : j < T then s ⟨j, h⟩ else false

/-- the coordinates whose shift is not 0 -/
def nzs (b : Bool) (x : Ix T → G) : Ix T → Prop
  | .inl t => (t : ℕ) = 0 ∨ sdN (r.sd (pat H w b x)) t ≠ sdN (r.sd (pat H w b x)) (rho t)
  | .inr (t, σ) => σ = (!r.sd (pat H w b x) t) ∧ r.op (pat H w b x) t = true

lemma shf_zero (b : Bool) (x : Ix T → G) (c : Ix T) (h : ¬ nzs H r w b x c) :
    shf H r w b x c = 0 := by
  rcases c with t | ⟨t, σ⟩
  · simp only [nzs, not_or, not_not] at h
    have h2 := rho_lt (Nat.pos_of_ne_zero h.1)
    have h3 : rho t < T := h2.trans t.2
    have h4 := h.2
    simp only [shf, dd, if_neg h.1]
    simp only [sdN, t.2, h3, dif_pos] at h4
    simp only [ext0, t.2, h3, dif_pos, sg, h4, sub_self]
  · simp only [shf]; exact if_neg h

/-- the values that a shift can take -/
lemma shf_mem (b : Bool) (x : Ix T → G) (c : Ix T) :
    shf H r w b x c ∈ ({0, 1, -1, 1 + 1, -(1 + 1)} : Set G) := by
  have hs : ∀ (b : Bool) (s : Fin T → Bool) t, (sg b s t : G) = 1 ∨ (sg b s t : G) = -1 := by
    intro b s t; unfold sg; split_ifs <;> simp
  rcases c with t | ⟨t, σ⟩
  · simp only [shf, dd]
    split_ifs with h0
    · have h1 : 0 < T := by have := t.2; omega
      simp only [ext0, h1, dif_pos]
      rcases hs b (r.sd (pat H w b x)) ⟨0, h1⟩ with h | h <;> rw [h] <;> simp
    · have h3 : rho t < T := (rho_lt (Nat.pos_of_ne_zero h0)).trans t.2
      simp only [ext0, t.2, h3, dif_pos]
      rcases hs b (r.sd (pat H w b x)) ⟨t, t.2⟩ with h | h <;>
      rcases hs b (r.sd (pat H w b x)) ⟨rho t, h3⟩ with h' | h' <;> rw [h, h']
      · simp
      · right; right; right; left; abel
      · right; right; right; right; simp only [Set.mem_singleton_iff]; abel
      · simp
  · simp only [shf]
    split_ifs
    · rcases hs b (r.sd (pat H w b x)) t with h | h <;> rw [h]
      · right; right; right; right; simp only [Set.mem_singleton_iff]
      · right; right; right; left; abel
    · simp

/-- no shift depends on its own coordinate -/
lemma shf_own (b : Bool) (x : Ix T → G) (c : Ix T) (v : G) :
    shf H r w b (Function.update x c v) c = shf H r w b x c := by
  rcases c with t | ⟨t, σ⟩
  · have key : ∀ i : Fin T, i ≤ t →
        r.sd (pat H w b (Function.update x (.inl t) v)) i = r.sd (pat H w b x) i := by
      intro i hi
      refine r.causal _ _ i fun t' ht' => ?_
      funext σ
      unfold pat lev
      congr 2
      congr 2
      refine mwalk_congr _ fun j hj => ?_
      unfold ext0
      split_ifs with h
      · refine Function.update_of_ne ?_ _ _
        intro h5
        simp only [Sum.inl.injEq] at h5
        have h6 : j = t := congrArg Fin.val h5
        have h7 : (t' : ℕ) < i := ht'
        have h8 : (i : ℕ) ≤ t := hi
        omega
      · rfl
    simp only [shf, dd]
    have e : ∀ j ≤ (t : ℕ), ext0 (sg (G := G) b (r.sd (pat H w b (Function.update x (.inl t) v)))) j
        = ext0 (sg b (r.sd (pat H w b x))) j := by
      intro j hj
      unfold ext0
      split_ifs with h
      · unfold sg; rw [key ⟨j, h⟩ hj]
      · rfl
    split_ifs with h0
    · exact e 0 (Nat.zero_le _)
    · rw [e t le_rfl, e _ (rho_lt (Nat.pos_of_ne_zero h0)).le]
  · set x' := Function.update x (.inr (t, σ)) v with hx'
    have hne : ∀ t' σ', (t', σ') ≠ (t, σ) → pat H w b x' t' σ' = pat H w b x t' σ' := by
      intro t' σ' h
      unfold pat lev
      congr 2
      · rw [hx', Function.update_of_ne]; simpa using h
    have hs : r.sd (pat H w b x') t = r.sd (pat H w b x) t := by
      refine r.causal _ _ t fun t' ht' => ?_
      funext σ'
      exact hne t' σ' (by intro h; rw [Prod.mk.injEq] at h; exact absurd h.1 ht'.ne)
    -- if the coordinate is not opened in one of them, both are the same
    have hv : ∀ y y' : Ix T → G, (∀ t' σ', (t', σ') ≠ (t, σ) → pat H w b y t' σ' = pat H w b y' t' σ') →
        ¬ (σ = (!r.sd (pat H w b y) t) ∧ r.op (pat H w b y) t = true) →
        σ ≠ r.sd (pat H w b y) t →
        r.op (pat H w b y') = r.op (pat H w b y) := by
      intro y y' h1 h2 h3
      refine (r.view _ _ (fun t' => h1 _ _ ?_) (fun t' ht' => h1 _ _ ?_)).2
      · intro h; rw [Prod.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; exact h3 h.symm
      · intro h; rw [Prod.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; exact h2 ⟨h.symm, ht'⟩
    have hiff : (σ = (!r.sd (pat H w b x') t) ∧ r.op (pat H w b x') t = true)
        ↔ (σ = (!r.sd (pat H w b x) t) ∧ r.op (pat H w b x) t = true) := by
      rw [hs]
      by_cases h3 : σ = r.sd (pat H w b x) t
      · have : σ ≠ (!r.sd (pat H w b x) t) := by rw [h3]; cases r.sd (pat H w b x) t <;> simp
        simp [this]
      · constructor
        · intro h
          by_contra h2
          have := hv x x' (fun t' σ' h => (hne t' σ' h).symm) h2 h3
          exact h2 ⟨h.1, by rw [← this]; exact h.2⟩
        · intro h
          by_contra h2
          have := hv x' x hne (by rw [hs]; exact h2) (by rw [hs]; exact h3)
          exact h2 ⟨h.1, by rw [← this]; exact h.2⟩
    simp only [shf]
    simp only [hiff]
    unfold sg
    rw [hs]

/-- number of changes of side between neighbouring slots -/
def chg (s : Fin T → Bool) : ℕ := #{j ∈ range T | j + 1 < T ∧ sdN s j ≠ sdN s (j + 1)}

/-- number of slots with both sides opened -/
def opn (o : Fin T → Bool) : ℕ := #{t | o t = true}

lemma card_nzs (k : ℕ) (hT : T = 2 ^ k) (b : Bool) (x : Ix T → G)
    [∀ c, Decidable (nzs H r w b x c)] {K : ℝ} (hK : 0 ≤ K) :
    (∑ c, if nzs H r w b x c then K else 0)
      ≤ K * (1 + k * chg (r.sd (pat H w b x)) + opn (r.op (pat H w b x))) := by
  classical
  rw [Fintype.sum_sum_type]
  have h1 : (∑ t : Fin T, if nzs H r w b x (.inl t) then K else 0)
      ≤ K * (1 + k * chg (r.sd (pat H w b x))) := by
    have e : (∑ t : Fin T, if nzs H r w b x (.inl t) then K else 0)
        = ∑ t ∈ range T, if (t = 0 ∨ sdN (r.sd (pat H w b x)) t ≠ sdN (r.sd (pat H w b x)) (rho t))
          then K else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => if (t = 0 ∨ sdN (r.sd (pat H w b x)) t
        ≠ sdN (r.sd (pat H w b x)) (rho t)) then K else 0)]
      refine sum_congr rfl fun t _ => ?_
      exact if_congr Iff.rfl rfl rfl
    rw [e, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have h2 : {t ∈ range T | t = 0 ∨ sdN (r.sd (pat H w b x)) t ≠ sdN (r.sd (pat H w b x)) (rho t)}
        ⊆ {0} ∪ {t ∈ range T | t ≠ 0 ∧ sdN (r.sd (pat H w b x)) t ≠ sdN (r.sd (pat H w b x)) (rho t)} := by
      intro t ht
      simp only [mem_filter, mem_union, mem_singleton] at ht ⊢
      by_cases h0 : t = 0
      · exact Or.inl h0
      · exact Or.inr ⟨ht.1, h0, ht.2.resolve_left h0⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 := card_rho_le (sdN (r.sd (pat H w b x))) k
    rw [← hT] at h4
    have h5 := h3.trans (Nat.add_le_add_left h4 _)
    rw [card_singleton] at h5
    have h6 : ((1 + k * chg (r.sd (pat H w b x)) : ℕ) : ℝ) = 1 + k * chg (r.sd (pat H w b x)) := by
      push_cast; ring
    rw [← h6]
    exact_mod_cast h5
  have h2 : (∑ p : Fin T × Bool, if nzs H r w b x (.inr p) then K else 0)
      ≤ K * opn (r.op (pat H w b x)) := by
    rw [Fintype.sum_prod_type]
    have : ∀ t : Fin T, (∑ σ, if nzs H r w b x (.inr (t, σ)) then K else 0)
        = if r.op (pat H w b x) t = true then K else 0 := by
      intro t
      rw [Fintype.sum_bool]
      have e : ∀ σ, (if nzs H r w b x (.inr (t, σ)) then K else 0)
          = if σ = (!r.sd (pat H w b x) t) ∧ r.op (pat H w b x) t = true then K else 0 :=
        fun σ => if_congr Iff.rfl rfl rfl
      rw [e, e]
      generalize r.sd (pat H w b x) t = u
      generalize r.op (pat H w b x) t = v
      cases u <;> cases v <;> simp
    simp_rw [this]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  linarith

/-- **Information lemma.** In every slot the robot is on the bad side with chance at least 1/4,
up to a loss for each change of side and for each slot with both sides opened. -/
theorem info_bound (k : ℕ) (hT : T = 2 ^ k) {P : Ix T → G → ℝ}
    (hP : ∀ c v, 0 < P c v) (h1 : ∀ c, ∑ v, P c v = 1) {K : ℝ}
    (hK : ∀ c, ∀ d ∈ ({0, 1, -1, 1 + 1, -(1 + 1)} : Set G),
      ∑ v, P c v * (Real.log (P c v) - Real.log (P c (v + d))) ≤ K) (hK0 : 0 ≤ K) (t : Fin T) :
    1 / 4 - 3 / 2 * (∑ b, ∑ x, wt P x / 2 *
        (K * (1 + k * chg (r.sd (pat H w b x)) + opn (r.op (pat H w b x)))))
      ≤ ∑ b, ∑ x, wt P x / 2 * (if r.sd (pat H w b x) t = b then 1 else 0) := by
  classical
  have := swap_bound (P := P) hP h1 (shf H r w) (shf_own H r w) (shf_swap H r w)
    (fun b x => r.sd (pat H w b x) t = b)
    (fun b x => by
      rw [(view_swap H r w b x).1]
      cases r.sd (pat H w b x) t <;> cases b <;> simp)
    (fun _ => K) (fun _ => hK0) (nzs H r w) (shf_zero H r w)
    (fun b x c => hK c _ (shf_mem H r w b x c))
  refine le_trans ?_ this
  have h2 : ∑ b, ∑ x, wt P x / 2 * (∑ c, if nzs H r w b x c then K else 0)
      ≤ ∑ b, ∑ x, wt P x / 2 *
        (K * (1 + k * chg (r.sd (pat H w b x)) + opn (r.op (pat H w b x)))) :=
    sum_le_sum fun b _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (card_nzs H r w k hT b x hK0) (div_nonneg (wt_pos hP x).le (by norm_num))
  linarith

end View

end

end WallLower
