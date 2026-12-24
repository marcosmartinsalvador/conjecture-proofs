import conjectures.hibbard_deletion_coin.Step

/-! The mirror image: it exchanges the two sides, and so the chance `p` with `1 - p`. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The place of the single walker, in units of the mean distance of the keys. -/
noncomputable def locF (_ : Fin n → Fin M) (s : Unit → Walker) : ℝ := ((s ()).loc : ℝ) / M

/-- One update, for one walker that is never stopped. -/
noncomputable def Q1 (o : Way) (f : (Fin n → Fin M) → ℤ → ℝ) (c : Fin n → Fin M) (y : ℤ) : ℝ :=
  (∑ j, ∑ b : Bool, o.wt b * ((∑ v, f (update c j v)
    (if slot n y = j then y + sg b * next c j b else y)) / M)) / n

lemma Q_eq_Q1 (out : Way) (f : (Fin n → Fin M) → ℤ → ℝ) :
    Q out (fun c (s : Unit → Walker) => f c (s ()).loc) = fun c s => Q1 out f c (s ()).loc := by
  funext c s
  unfold Q Q1
  congr 1
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun b _ => ?_
  congr 2
  refine sum_congr rfl fun v _ => ?_
  congr 1
  unfold mv
  split_ifs <;> rfl

lemma Q_iter_eq_Q1 (out : Way) (w : ℕ) (f : (Fin n → Fin M) → ℤ → ℝ) :
    itr Q out w (fun c (s : Unit → Walker) => f c (s ()).loc) =
      fun c s => (itr Q1 out w f) c (s ()).loc := by
  induction w generalizing f with
  | zero => rfl
  | succ w ih => rw [itr_last, Q_eq_Q1, ih]; simp only [itr_last]

/-- The mirror image of a slot. -/
def rs (x : ℤ) (j : Fin n) : Fin n := slot n (2 * x - (j : ℕ))

/-- The mirror image of a configuration at the place `x`. -/
def refl (x : ℤ) (c : Fin n → Fin M) : Fin n → Fin M :=
  fun i => lev n M (2 * x - pos (rs x i) (c (rs x i)))

lemma slot_eq_iff {q r : ℤ} : slot n q = slot n r ↔ (n : ℤ) ∣ q - r := by
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← slot_val, ← slot_val]
  constructor
  · intro h; rw [h]
  · intro h; exact Fin.ext (by exact_mod_cast h)

lemma lev_eq_of_dvd {q r : ℤ} (h : (n * M : ℤ) ∣ q - r) : lev n M q = lev n M r := by
  obtain ⟨t, ht⟩ := h
  have : q = r + n * M * t := by linarith
  rw [this, lev_add_mul]

lemma pos_slot_lev (q : ℤ) : (n * M : ℤ) ∣ pos (slot n q) (lev n M q) - q :=
  dvd_of_slot_lev (slot_pos _ _) (lev_pos _ _)

lemma slot_self (j : Fin n) : slot n ((j : ℕ) : ℤ) = j := by
  apply Fin.ext
  have h : ((slot n ((j : ℕ) : ℤ) : ℕ) : ℤ) = (j : ℕ) := by
    rw [slot_val]; exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)
  exact_mod_cast h

lemma rs_slot (x q : ℤ) : rs x (slot n q) = slot n (2 * x - q) := by
  unfold rs
  rw [slot_eq_iff]
  have h : slot n (((slot n q : Fin n) : ℕ) : ℤ) = slot n q := slot_self _
  rw [slot_eq_iff] at h
  have e : 2 * x - ((slot n q : ℕ) : ℤ) - (2 * x - q) = -(((slot n q : ℕ) : ℤ) - q) := by ring
  rw [e]; exact (dvd_neg).2 h

lemma rs_rs (x : ℤ) (j : Fin n) : rs x (rs x j) = j := by
  conv_lhs => rw [← slot_self j, rs_slot, rs_slot]
  rw [show 2 * x - (2 * x - ((j : ℕ) : ℤ)) = (j : ℕ) by ring, slot_self]

lemma rs_bij (x : ℤ) : Bijective (rs x : Fin n → Fin n) :=
  ⟨fun a b h => by rw [← rs_rs x a, h, rs_rs], fun a => ⟨rs x a, rs_rs x a⟩⟩

/-- The mirror image has a key at `2 * x - q` if there was one at `q`. -/
lemma refl_iff (x : ℤ) (c : Fin n → Fin M) (q : ℤ) :
    refl x c (slot n (2 * x - q)) = lev n M (2 * x - q) ↔ c (slot n q) = lev n M q := by
  have e : rs x (slot n (2 * x - q)) = slot n q := by
    rw [rs_slot]; congr 1; ring
  unfold refl
  rw [e]
  constructor
  · intro h
    have h1 : slot n (2 * x - pos (slot n q) (c (slot n q))) = slot n (2 * x - q) := by
      rw [← rs_slot, ← rs_slot, slot_pos]
    have h2 := dvd_of_slot_lev h1 h
    have h3 : (n * M : ℤ) ∣ q - pos (slot n q) (c (slot n q)) := by
      have e2 : q - pos (slot n q) (c (slot n q)) =
        2 * x - pos (slot n q) (c (slot n q)) - (2 * x - q) := by ring
      rw [e2]; exact h2
    have h4 := lev_eq_of_dvd h3
    rw [lev_pos] at h4
    exact h4.symm
  · intro h
    rw [h]
    refine lev_eq_of_dvd ?_
    have e2 : 2 * x - pos (slot n q) (lev n M q) - (2 * x - q) =
      -(pos (slot n q) (lev n M q) - q) := by ring
    rw [e2]; exact (dvd_neg).2 (pos_slot_lev q)

lemma dist_refl (x : ℤ) (c : Fin n → Fin M) (p e : ℤ) (k : ℕ) :
    ∀ z, dist (refl x c) (2 * x - p) (-e) k z = dist c p e k z := by
  induction k with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    have e1 : 2 * x - p + -e * z = 2 * x - (p + e * z) := by ring
    rw [dist, dist, ih, e1]
    simp only [refl_iff]

lemma next_refl (x : ℤ) (c : Fin n → Fin M) (j : Fin n) (b : Bool) :
    next (refl x c) (rs x j) (!b) = next c j b := by
  unfold next
  rw [← dist_refl x c (pos j (c j)) (sg b), sg_not]
  refine dist_congr _ _ ?_ ?_ _ _
  · rw [slot_pos, ← rs_slot, slot_pos]
  · rw [lev_pos]; unfold refl; rw [rs_rs]

lemma refl_refl (x : ℤ) (c : Fin n → Fin M) : refl x (refl x c) = c := by
  funext i
  have h := (refl_iff x (refl x c) (2 * x - pos i (c i))).2 ((refl_iff x c (pos i (c i))).2
    (by rw [slot_pos, lev_pos]))
  have e : 2 * x - (2 * x - pos i (c i)) = pos i (c i) := by ring
  rw [e, slot_pos, lev_pos] at h
  exact h

lemma refl_update (x : ℤ) (c : Fin n → Fin M) (j : Fin n) (v : Fin M) :
    refl x (update c j v) = update (refl x c) (rs x j) (lev n M (2 * x - pos j v)) := by
  funext i
  by_cases hi : i = rs x j
  · subst hi; unfold refl; rw [rs_rs]; simp
  · have : rs x i ≠ j := fun h => hi (by rw [← h, rs_rs])
    rw [update_of_ne hi]
    unfold refl
    rw [update_of_ne this]

lemma lev_refl_bij (x : ℤ) (j : Fin n) :
    Bijective fun v : Fin M => lev n M (2 * x - pos j v) := by
  rw [← Finite.injective_iff_bijective]
  intro v v' h
  have h1 : slot n (2 * x - pos j v) = slot n (2 * x - pos j v') := by
    rw [← rs_slot, ← rs_slot, slot_pos, slot_pos]
  have h2 := dvd_of_slot_lev h1 h
  have h3 : (n * M : ℤ) ∣ pos j v' - pos j v := by
    have e : pos j v' - pos j v = 2 * x - pos j v - (2 * x - pos j v') := by ring
    rw [e]; exact h2
  have h4 := lev_eq_of_dvd h3
  rw [lev_pos, lev_pos] at h4
  exact h4.symm

lemma Q1_refl (out : Way) (x : ℤ) (f : (Fin n → Fin M) → ℤ → ℝ) :
    Q1 out (fun c y => f (refl x c) (2 * x - y)) =
      fun c y => Q1 out.sw f (refl x c) (2 * x - y) := by
  funext c y
  unfold Q1
  congr 1
  rw [← (rs_bij x).sum_comp]
  refine sum_congr rfl fun j _ => ?_
  have hb : ∀ g : Bool → ℝ, ∑ b, g b = ∑ b, g (!b) := by
    intro g; simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]; ring
  rw [hb]
  refine sum_congr rfl fun b _ => ?_
  rw [← Way.wt_sw]
  congr 2
  refine Eq.trans ?_ ((lev_refl_bij (n := n) (M := M) x (rs x j)).sum_comp _)
  refine sum_congr rfl fun v _ => ?_
  have h1 : next c (rs x j) (!b) = next (refl x c) j b := by
    rw [← next_refl x, rs_rs, Bool.not_not]
  dsimp only
  rw [refl_update, rs_rs, h1]
  congr 1
  have h2 : slot n y = rs x j ↔ slot n (2 * x - y) = j := by
    rw [← rs_slot]
    constructor
    · intro h; rw [h, rs_rs]
    · intro h; rw [← h, rs_rs]
  simp only [h2, sg_not]
  split_ifs <;> ring

lemma Q1_iter_refl (out : Way) (x : ℤ) (w : ℕ) (f : (Fin n → Fin M) → ℤ → ℝ) :
    itr Q1 out w (fun c y => f (refl x c) (2 * x - y)) =
      fun c y => (itr Q1 out.sw w f) (refl x c) (2 * x - y) := by
  induction w generalizing out with
  | zero => rfl
  | succ w ih => rw [itr_succ, ih, Q1_refl]; simp only [itr_succ]

/-- All slots are fresh, but for the slot of the walker. -/
def full (x : ℤ) : Fin n → Finset (Fin M) := update (fun _ => univ) (slot n x) {lev n M x}

lemma mem_full {x : ℤ} {c : Fin n → Fin M} :
    (∀ i, c i ∈ full x i) ↔ c (slot n x) = lev n M x := by
  unfold full
  constructor
  · intro h; simpa using h (slot n x)
  · intro h i
    by_cases hi : i = slot n x
    · subst hi; simpa using h
    · simp [hi]

lemma cav_full_refl (x : ℤ) (G : (Fin n → Fin M) → ℝ) :
    cav (full x) (fun c => G (refl x c)) = cav (full x) G := by
  unfold cav
  congr 1
  have hm : ∀ c : Fin n → Fin M, c ∈ Fintype.piFinset (full (n := n) (M := M) x) →
      refl x c ∈ Fintype.piFinset (full (n := n) (M := M) x) := by
    intro c hc
    rw [Fintype.mem_piFinset, mem_full] at hc ⊢
    have := (refl_iff x c x).2 hc
    rwa [show 2 * x - x = x by ring] at this
  exact sum_nbij' (refl x) (refl x) hm hm (fun c _ => refl_refl x c) (fun c _ => refl_refl x c)
    fun c _ => rfl

lemma full_ne (x : ℤ) (i : Fin n) : (full (n := n) (M := M) x i).Nonempty := by
  unfold full
  by_cases hi : i = slot n x
  · subst hi; simp
  · simp [hi]

/-- Among fresh keys, the drift changes its sign when the sides are exchanged. -/
lemma E_full (hn : 2 ≤ n) (out : Way) (w : ℕ) (s : Unit → Walker) :
    E out w (locF (n := n) (M := M)) (full (s ()).loc) s +
      E out.sw w (locF (n := n) (M := M)) (full (s ()).loc) s = 2 * (((s ()).loc : ℝ) / M) := by
  set x := (s ()).loc with hx
  set f : (Fin n → Fin M) → ℤ → ℝ := fun _ y => (y : ℝ) / M with hf
  have h1 : ∀ out : Way, itr Q out w (locF (n := n) (M := M)) =
      fun c s => (itr Q1 out w f) c (s ()).loc := fun out => Q_iter_eq_Q1 out w f
  have h2 : ∀ c, (itr Q1 out.sw w f) (refl x c) x = 2 * x / M - (itr Q1 out w f) c x := by
    intro c
    have h3 := congrFun (congrFun (Q1_iter_refl out x w f) c) x
    rw [show 2 * x - x = x by ring] at h3
    rw [← h3]
    have h4 : (fun (c : Fin n → Fin M) (y : ℤ) => f (refl x c) (2 * x - y)) =
        fun c y => (fun _ _ => (2 * x / M : ℝ)) c y + (fun c y => (-1 : ℝ) * f c y) c y := by
      funext c y; simp only [hf]; push_cast; ring
    have h5 := congrFun (congrFun (Q_iter_add (n := n) (M := M) (ι := Unit) out w
      (fun _ _ => (2 * x / M : ℝ)) (fun c s => (-1 : ℝ) * f c (s ()).loc)) c) s
    rw [Q_iter_const, Q_iter_mul, Q_iter_eq_Q1 out w f,
      Q_iter_eq_Q1 out w (fun c y => (2 * x / M : ℝ) + (-1 : ℝ) * f c y)] at h5
    rw [h4, ← hx] at *
    simp only at h5 ⊢
    rw [h5]; ring
  unfold E
  rw [h1, h1]
  simp only [← hx]
  have h6 := cav_full_refl x (fun c => (itr Q1 out.sw w f) c x)
  simp only [h2] at h6
  rw [cav_sub, cav_const (full_ne x), mul_div_assoc] at h6
  linarith

end Coin
