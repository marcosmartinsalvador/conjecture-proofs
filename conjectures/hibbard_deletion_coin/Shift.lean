import conjectures.hibbard_deletion_coin.Mean

/-! The mirror image at any place: among fresh keys, the later distance from the start has the same
law from every start, with the sides exchanged. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The mirror image of a slot. -/
def rm (m : ℤ) (j : Fin n) : Fin n := slot n (m - (j : ℕ))

/-- The mirror image of a configuration at the place `x`. -/
def rl (m : ℤ) (c : Fin n → Fin M) : Fin n → Fin M :=
  fun i => lev n M (m - pos (rm m i) (c (rm m i)))

lemma rs_slot' (m q : ℤ) : rm m (slot n q) = slot n (m - q) := by
  unfold rm
  rw [slot_eq_iff]
  have h : slot n (((slot n q : Fin n) : ℕ) : ℤ) = slot n q := slot_self _
  rw [slot_eq_iff] at h
  have e : m - ((slot n q : ℕ) : ℤ) - (m - q) = -(((slot n q : ℕ) : ℤ) - q) := by ring
  rw [e]; exact (dvd_neg).2 h

lemma rs_rs' (m : ℤ) (j : Fin n) : rm m (rm m j) = j := by
  conv_lhs => rw [← slot_self j, rs_slot', rs_slot']
  rw [show m - (m - ((j : ℕ) : ℤ)) = (j : ℕ) by ring, slot_self]

lemma rs_bij' (m : ℤ) : Bijective (rm m : Fin n → Fin n) :=
  ⟨fun a b h => by rw [← rs_rs' m a, h, rs_rs'], fun a => ⟨rm m a, rs_rs' m a⟩⟩

/-- The mirror image has a key at `m - q` if there was one at `q`. -/
lemma refl_iff' (m : ℤ) (c : Fin n → Fin M) (q : ℤ) :
    rl m c (slot n (m - q)) = lev n M (m - q) ↔ c (slot n q) = lev n M q := by
  have e : rm m (slot n (m - q)) = slot n q := by
    rw [rs_slot']; congr 1; ring
  unfold rl
  rw [e]
  constructor
  · intro h
    have h1 : slot n (m - pos (slot n q) (c (slot n q))) = slot n (m - q) := by
      rw [← rs_slot', ← rs_slot', slot_pos]
    have h2 := dvd_of_slot_lev h1 h
    have h3 : (n * M : ℤ) ∣ q - pos (slot n q) (c (slot n q)) := by
      have e2 : q - pos (slot n q) (c (slot n q)) =
        m - pos (slot n q) (c (slot n q)) - (m - q) := by ring
      rw [e2]; exact h2
    have h4 := lev_eq_of_dvd h3
    rw [lev_pos] at h4
    exact h4.symm
  · intro h
    rw [h]
    refine lev_eq_of_dvd ?_
    have e2 : m - pos (slot n q) (lev n M q) - (m - q) =
      -(pos (slot n q) (lev n M q) - q) := by ring
    rw [e2]; exact (dvd_neg).2 (pos_slot_lev q)

lemma dist_refl' (m : ℤ) (c : Fin n → Fin M) (p e : ℤ) (k : ℕ) :
    ∀ z, dist (rl m c) (m - p) (-e) k z = dist c p e k z := by
  induction k with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    have e1 : m - p + -e * z = m - (p + e * z) := by ring
    rw [dist, dist, ih, e1]
    simp only [refl_iff']

lemma next_refl' (m : ℤ) (c : Fin n → Fin M) (j : Fin n) (b : Bool) :
    next (rl m c) (rm m j) (!b) = next c j b := by
  unfold next
  rw [← dist_refl' m c (pos j (c j)) (sg b), sg_not]
  refine dist_congr _ _ ?_ ?_ _ _
  · rw [slot_pos, ← rs_slot', slot_pos]
  · rw [lev_pos]; unfold rl; rw [rs_rs']

lemma refl_refl' (m : ℤ) (c : Fin n → Fin M) : rl m (rl m c) = c := by
  funext i
  have h := (refl_iff' m (rl m c) (m - pos i (c i))).2 ((refl_iff' m c (pos i (c i))).2
    (by rw [slot_pos, lev_pos]))
  have e : m - (m - pos i (c i)) = pos i (c i) := by ring
  rw [e, slot_pos, lev_pos] at h
  exact h

lemma refl_update' (m : ℤ) (c : Fin n → Fin M) (j : Fin n) (v : Fin M) :
    rl m (update c j v) = update (rl m c) (rm m j) (lev n M (m - pos j v)) := by
  funext i
  by_cases hi : i = rm m j
  · subst hi; unfold rl; rw [rs_rs']; simp
  · have : rm m i ≠ j := fun h => hi (by rw [← h, rs_rs'])
    rw [update_of_ne hi]
    unfold rl
    rw [update_of_ne this]

lemma lev_refl_bij' (m : ℤ) (j : Fin n) :
    Bijective fun v : Fin M => lev n M (m - pos j v) := by
  rw [← Finite.injective_iff_bijective]
  intro v v' h
  have h1 : slot n (m - pos j v) = slot n (m - pos j v') := by
    rw [← rs_slot', ← rs_slot', slot_pos, slot_pos]
  have h2 := dvd_of_slot_lev h1 h
  have h3 : (n * M : ℤ) ∣ pos j v' - pos j v := by
    have e : pos j v' - pos j v = m - pos j v - (m - pos j v') := by ring
    rw [e]; exact h2
  have h4 := lev_eq_of_dvd h3
  rw [lev_pos, lev_pos] at h4
  exact h4.symm

lemma Q1_refl' (out : Way) (m : ℤ) (f : (Fin n → Fin M) → ℤ → ℝ) :
    Q1 out (fun c y => f (rl m c) (m - y)) =
      fun c y => Q1 out.sw f (rl m c) (m - y) := by
  funext c y
  unfold Q1
  congr 1
  rw [← (rs_bij' m).sum_comp]
  refine sum_congr rfl fun j _ => ?_
  have hb : ∀ g : Bool → ℝ, ∑ b, g b = ∑ b, g (!b) := by
    intro g; simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]; ring
  rw [hb]
  refine sum_congr rfl fun b _ => ?_
  rw [← Way.wt_sw]
  congr 2
  refine Eq.trans ?_ ((lev_refl_bij' (n := n) (M := M) m (rm m j)).sum_comp _)
  refine sum_congr rfl fun v _ => ?_
  have h1 : next c (rm m j) (!b) = next (rl m c) j b := by
    rw [← next_refl' m, rs_rs', Bool.not_not]
  dsimp only
  rw [refl_update', rs_rs', h1]
  congr 1
  have h2 : slot n y = rm m j ↔ slot n (m - y) = j := by
    rw [← rs_slot']
    constructor
    · intro h; rw [h, rs_rs']
    · intro h; rw [← h, rs_rs']
  simp only [h2, sg_not]
  split_ifs <;> ring

lemma Q1_iter_refl' (out : Way) (m : ℤ) (w : ℕ) (f : (Fin n → Fin M) → ℤ → ℝ) :
    itr Q1 out w (fun c y => f (rl m c) (m - y)) =
      fun c y => (itr Q1 out.sw w f) (rl m c) (m - y) := by
  induction w generalizing out with
  | zero => rfl
  | succ w ih => rw [itr_succ, ih, Q1_refl']; simp only [itr_succ]

lemma cav_full_refl' (m x : ℤ) (G : (Fin n → Fin M) → ℝ) :
    cav (full x) (fun c => G (rl m c)) = cav (full (m - x)) G := by
  have hc : ∀ x : ℤ, ∏ i, ((full (n := n) (M := M) x i).card : ℝ) =
      ∏ i : Fin n, if i = slot n x then (1 : ℝ) else M := by
    intro x
    refine prod_congr rfl fun i _ => ?_
    unfold full
    by_cases hi : i = slot n x
    · subst hi; simp
    · simp [hi]
  have hm : ∀ (x : ℤ) (c : Fin n → Fin M), c ∈ Fintype.piFinset (full (n := n) (M := M) x) →
      rl m c ∈ Fintype.piFinset (full (n := n) (M := M) (m - x)) := by
    intro x c hc
    rw [Fintype.mem_piFinset, mem_full] at hc ⊢
    exact (refl_iff' m c x).2 hc
  unfold cav
  congr 1
  · refine sum_nbij' (rl m) (rl m) (hm x) ?_ (fun c _ => refl_refl' m c) (fun c _ => refl_refl' m c)
      fun c _ => rfl
    intro c hc
    have := hm (m - x) c hc
    rwa [show m - (m - x) = x by ring] at this
  · rw [hc, hc]
    simp only [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    rw [filter_ne' univ (slot n x), filter_ne' univ (slot n (m - x)), card_erase_of_mem (mem_univ _),
      card_erase_of_mem (mem_univ _)]

/-- Among fresh keys, the mirror image exchanges the sides. -/
lemma Fx_full (f : ℤ → ℝ) (o : Way) (r : ℕ) (m x : ℤ) :
    Fx f o.sw r (full (n := n) (M := M) (m - x)) (m - x) =
      Fx (fun y => f (m - y)) o r (full (n := n) (M := M) x) x := by
  have h1 : ∀ (g : ℤ → ℝ) (o : Way), itr Q o r (fun (_ : Fin n → Fin M) (s : Unit → Walker) =>
      g (s ()).loc) = fun c s => (itr Q1 o r fun _ y => g y) c (s ()).loc :=
    fun g o => Q_iter_eq_Q1 o r fun _ y => g y
  unfold Fx E
  rw [h1 f, h1 fun y => f (m - y)]
  change cav (full (m - x)) (fun c => (itr Q1 o.sw r fun _ y => f y) c (m - x)) =
    cav (full x) fun c => (itr Q1 o r fun _ y => f (m - y)) c x
  rw [← cav_full_refl' m x]
  congr 1
  funext c
  exact (congrFun (congrFun (Q1_iter_refl' o m r fun _ y => f y) c) x).symm

/-- The variance after `r` updates among fresh keys. -/
noncomputable def Pv (n M : ℕ) [NeZero n] [NeZero M] (o : Way) (r : ℕ) : ℝ :=
  Vx o r (full (n := n) (M := M) 0) 0

lemma Vx_refl (o : Way) (r : ℕ) (m x : ℤ) :
    Vx o.sw r (full (n := n) (M := M) (m - x)) (m - x) = Vx o r (full (n := n) (M := M) x) x := by
  have h1 : Nx o.sw r (full (n := n) (M := M) (m - x)) (m - x) =
      m / M - Nx o r (full (n := n) (M := M) x) x := by
    unfold Nx
    rw [Fx_full, show (fun y : ℤ => (((m - y : ℤ) : ℝ)) / M) =
      fun y : ℤ => (m / M : ℝ) + (fun y : ℤ => (-1 : ℝ) * ((y : ℝ) / M)) y by
        funext y; push_cast; ring, Fx_add (fun _ => (m / M : ℝ)), Fx_const _ o r (full_ne x), Fx_mul]
    ring
  unfold Vx Sx
  rw [h1, Fx_full]
  congr 1
  funext y
  push_cast
  ring

/-- Among fresh keys, the variance is the same from every place. -/
lemma Vx_full (o : Way) (r : ℕ) (x : ℤ) : Vx o r (full (n := n) (M := M) x) x = Pv n M o r := by
  have h1 := Vx_refl (n := n) (M := M) o r x x
  have h2 := Vx_refl (n := n) (M := M) o r 0 0
  rw [sub_self] at h1 h2
  unfold Pv
  rw [← h1, ← h2]

lemma Pv_sw (o : Way) (r : ℕ) : Pv n M o.sw r = Pv n M o r := by
  have h2 := Vx_refl (n := n) (M := M) o r 0 0
  rw [sub_self] at h2
  exact h2

lemma Pv_nonneg (o : Way) (r : ℕ) : 0 ≤ Pv n M o r := Vx_nonneg o r (full_ne 0) 0

end Coin
