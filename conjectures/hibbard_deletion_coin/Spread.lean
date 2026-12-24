import conjectures.hibbard_deletion_coin.Apart

/-! The hop of a walker moves its mean final place: the mean final distance of its two
neighbours is not too small. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The two walkers that start on the two neighbours of `x`. -/
def fork (out : Way) (x : Walker) (z2 z1 : ℕ) : Fin 2 → Walker :=
  ![x.go out (sg false * z2), x.go out (sg true * z1)]

lemma Q_gap (out : Way) (r : ℕ) (c : Fin n → Fin M) (s : Fin 2 → Walker) :
    (itr Q out r gapF) c s =
      (itr Q out r locF) c (fun _ : Unit => s 1) - (itr Q out r locF) c (fun _ : Unit => s 0) := by
  have h : (gapF : (Fin n → Fin M) → (Fin 2 → Walker) → ℝ) =
      fun c s => (fun c (s : Fin 2 → Walker) => locF c (s ∘ fun _ => 1)) c s +
        (fun c s => (-1 : ℝ) * (fun c (s : Fin 2 → Walker) => locF c (s ∘ fun _ => 0)) c s) c s := by
    funext c s; unfold gapF locF; simp; ring
  rw [h, Q_iter_add, Q_iter_mul, Q_iter_comp, Q_iter_comp]
  simp only [neg_mul, one_mul, sub_eq_add_neg]
  rfl

/-- The mean final distance after a hop of the walker `a` to the side `b` and `r` more updates. -/
noncomputable def aft (out : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker)
    (a : Fin 2) (b : Bool) : ℝ :=
  hopE (s a).loc b A fun A' z => E out r gapF
    (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s)

lemma aft_eq (hn : 2 ≤ n) (out : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) (a : Fin 2) (b : Bool) :
    aft out r A s a b = cav A fun c => (∑ v, (itr Q out r gapF)
      (update c (slot n (s a).loc) v)
      (mv out (slot n (s a).loc) (sg b * dist c (s a).loc (sg b) (n * M) 1) s)) / M := by
  rw [cav_hop (s a).loc b A (fun c z => (∑ v, (itr Q out r gapF)
      (update c (slot n (s a).loc) v) (mv out (slot n (s a).loc) (sg b * (z : ℕ)) s)) / M)]
  exact hopE_congr hn h.ne (h.occ a) fun A' z hl => (cav_fresh (hl.ne _) _).symm

/-- A walker goes to both sides: the difference is the distance of its two neighbours. -/
lemma aft_sub (hn : 2 ≤ n) (out : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) (hs : Unmet n s) (e : Bool) :
    aft out r A s (ow e) e - aft out r A s (ow e) (!e) =
      hopE (s (ow e)).loc true A fun A1 z1 => hopE (s (ow e)).loc false A1 fun A2 z2 =>
        E out r gapF (update A2 (slot n (s (ow e)).loc) univ)
          (fork out (s (ow e)) z2 z1) := by
  set x := (s (ow e)).loc with hx
  set j := slot n x with hj
  have h1 : aft out r A s (ow e) e - aft out r A s (ow e) (!e) = cav A fun c =>
      (∑ v, (itr Q out r gapF) (update c j v)
        (fork out (s (ow e)) (dist c x (sg false) (n * M) 1) (dist c x (sg true) (n * M) 1))) /
          M := by
    rw [aft_eq hn out r h, aft_eq hn out r h, ← cav_sub]
    refine cav_congr fun c _ => ?_
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [Q_gap, Q_gap, Q_gap]
    cases e
    · simp only [ow, Bool.false_eq_true, if_false] at hx hj ⊢
      have e1 : ∀ d, mv out (slot n (s 0).loc) d s 1 = s 1 := fun d => mv_loc_ne out d hs.symm
      have e2 : ∀ d, mv out (slot n (s 0).loc) d s 0 = (s 0).go out d := fun d => by simp [mv]
      simp only [e1, e2, fork, Matrix.cons_val_zero, Matrix.cons_val_one, hj, hx, Bool.not_false]
      ring
    · simp only [ow, if_true] at hx hj ⊢
      have e1 : ∀ d, mv out (slot n (s 1).loc) d s 0 = s 0 := fun d => mv_loc_ne out d hs
      have e2 : ∀ d, mv out (slot n (s 1).loc) d s 1 = (s 1).go out d := fun d => by simp [mv]
      simp only [e1, e2, fork, Matrix.cons_val_zero, Matrix.cons_val_one, hj, hx, Bool.not_true]
      ring
  rw [h1]
  refine (cav_hop x true A (fun c z1 => (∑ v, (itr Q out r gapF) (update c j v)
        (fork out (s (ow e)) (dist c x (sg false) (n * M) 1) z1)) / M)).trans ?_
  refine hopE_congr hn h.ne (h.occ (ow e)) fun A1 z1 hl1 => ?_
  refine (cav_hop x false A1 (fun c z2 => (∑ v, (itr Q out r gapF) (update c j v)
        (fork out (s (ow e)) z2 z1)) / M)).trans ?_
  refine hopE_congr hn hl1.ne ?_ fun A2 z2 hl2 =>
    cav_fresh (hl2.ne j) fun c => (itr Q out r gapF) c (fork out (s (ow e)) z2 z1)
  exact sub_singleton (hl1.sub _) (h.occ (ow e)) (hl1.ne _)

/-- The two neighbours are two different keys. -/
lemma fork_ok (hn : 3 ≤ n) (out : Way) {A A1 A2 : Fin n → Finset (Fin M)} {x : Walker}
    {z1 z2 : ℕ} (hl1 : Leaf x.loc true A A1 z1) (hl2 : Leaf x.loc false A1 A2 z2) :
    Pair (update A2 (slot n x.loc) univ) (fork out x z2 z1) ∧ Unmet n (fork out x z2 z1) := by
  have e0 : (fork out x z2 z1 0).loc = x.loc + sg false * z2 := rfl
  have e1 : (fork out x z2 z1 1).loc = x.loc + sg true * z1 := rfl
  have h1 : A2 (slot n (x.loc + sg true * z1)) = {lev n M (x.loc + sg true * z1)} :=
    sub_singleton (hl2.sub _) hl1.land (hl2.ne _)
  refine ⟨⟨⟨fun i => ?_, fun a => ?_⟩, ?_⟩, ?_⟩
  · by_cases hi : i = slot n x.loc
    · subst hi; simp
    · simpa [hi] using hl2.ne i
  · fin_cases a
    · change update A2 _ _ (slot n (x.loc + sg false * z2)) = {lev n M (x.loc + sg false * z2)}
      rw [update_of_ne hl2.own, hl2.land]
    · change update A2 _ _ (slot n (x.loc + sg true * z1)) = {lev n M (x.loc + sg true * z1)}
      rw [update_of_ne hl1.own, h1]
  · rw [e0, e1]; simp only [sg]; simp
  · unfold Unmet
    rw [e0, e1]
    intro hc
    have h2 := hl2.land
    rw [hc, h1, singleton_inj] at h2
    have h3 := dvd_of_slot_lev hc.symm h2
    have h4 : (n * M : ℤ) ∣ (z1 : ℤ) + z2 := by
      have e : x.loc + sg true * z1 - (x.loc + sg false * z2) = (z1 : ℤ) + z2 := by
        simp only [sg]; simp
      rwa [e] at h3
    have l1 := hl1.lt
    have l2 := hl2.lt
    have o1 := hl1.one
    have o2 := hl2.one
    have h5 : z1 + z2 = n * M := by
      have h6 : n * M ∣ z1 + z2 := by exact_mod_cast h4
      obtain ⟨t, ht⟩ := h6
      have : t = 1 := by
        rcases t with _ | _ | t
        · simp at ht; omega
        · rfl
        · exfalso
          have : n * M * (t + 2) = n * M * t + 2 * (n * M) := by ring
          have h7 : z1 + z2 = n * M * (t + 2) := ht
          have h8 : 0 ≤ n * M * t := Nat.zero_le _
          omega
      rw [ht, this, mul_one]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ ({slot n x.loc, slot n (x.loc + sg true * z1)} :
        Finset (Fin n)) := by
      by_contra hcon
      push Not at hcon
      have h6 := card_le_card (fun i _ => hcon i : (univ : Finset (Fin n)) ⊆ _)
      rw [card_univ, Fintype.card_fin] at h6
      have := card_le_two (a := slot n x.loc) (b := slot n (x.loc + sg true * z1))
      omega
    rw [mem_insert, mem_singleton, not_or] at hi
    obtain ⟨a, ha⟩ := hl2.ne i
    obtain ⟨y, y1, y2, y3, y4⟩ := exists_step x.loc true i a fun h => hi.1 h.1
    rcases lt_trichotomy y z1 with hy | hy | hy
    · have := hl1.swept y y1 hy
      rw [y3, y4] at this
      exact this (hl2.sub _ ha)
    · subst hy; exact hi.2 y3.symm
    · have h7 := hl2.swept (n * M - y) (by omega) (by omega)
      have h8 : x.loc + sg false * ((n * M - y : ℕ) : ℤ) =
          x.loc + sg true * y + n * M * (-1) := by
        rw [Nat.cast_sub y2.le]; simp only [sg]; push_cast; simp; ring
      rw [h8, slot_add_mul, lev_add_mul, y3, y4] at h7
      exact h7 ha

/-- How much a hop moves the mean final distance. -/
noncomputable def c2 : ℝ := c1 * Real.exp (-40) / 2

lemma c2_pos : 0 < c2 := by unfold c2; have := c1_pos; positivity

lemma exp_tangent (a v u : ℝ) : Real.exp (-(a * v)) * (1 - a * (u - v)) ≤ Real.exp (-(a * u)) := by
  have e : -(a * u) = -(a * v) + -(a * (u - v)) := by ring
  rw [e, Real.exp_add]
  have := Real.add_one_le_exp (-(a * (u - v)))
  have h2 := Real.exp_pos (-(a * v))
  nlinarith

lemma spread (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : Way) {r : ℕ}
    (hr : (1 - 2 / (n : ℝ)) ^ r ≤ c2) {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (h : Ok A s) (hs : Unmet n s) (hD : DD A s ≤ 4) (e : Bool) :
    c2 ≤ aft out r A s (ow e) e - aft out r A s (ow e) (!e) := by
  have hn2 : 2 ≤ n := by omega
  have hc1 := c1_pos
  rw [aft_sub hn2 out r h hs e]
  set x := (s (ow e)).loc with hx
  set S := slots n s with hS
  set v := D S A + 2 + 4 with hv
  have hE := Real.exp_pos (-(4 * v))
  set C := c1 * Real.exp (-(4 * v)) with hC
  have hC0 : 0 < C := by positivity
  have hown1 : ∀ A1 z1, Leaf x true A A1 z1 → A1 (slot n x) = {lev n M x} :=
    fun A1 z1 hl1 => sub_singleton (hl1.sub _) (h.occ (ow e)) (hl1.ne _)
  have hin : ∀ A1 z1, Leaf x true A A1 z1 →
      (C * (1 + 4 * v - 16) - c2) + (-(4 * C)) *
        (0 + 1 * (D (insert (slot n (x + sg true * z1)) S) A1 + 1)) ≤
      hopE x false A1 fun A2 z2 =>
        E out r gapF (update A2 (slot n x) univ) (fork out (s (ow e)) z2 z1) := by
    intro A1 z1 hl1
    set S1 := insert (slot n (x + sg true * z1)) S with hS1
    have h2 := hopE_lin (α := 0) (β := 1) zero_le_one x false S1 A1
    have h3 : hopE x false A1 (fun A2 z2 => (C * (1 + 4 * v - 16) - c2) + (-(4 * C)) *
        (0 + 1 * D (insert (slot n (x + sg false * z2)) S1) A2)) ≤
        hopE x false A1 fun A2 z2 =>
          E out r gapF (update A2 (slot n x) univ) (fork out (s (ow e)) z2 z1) := by
      refine hopE_mono hn2 hl1.ne (hown1 A1 z1 hl1) fun A2 z2 hl2 => ?_
      obtain ⟨h4, h5⟩ := fork_ok (by omega) out hl1 hl2
      have h6 := apart hn hnM out r _ _ h4 h5
      have hjS : slot n x ∈ insert (slot n (x + sg false * z2)) S1 :=
        mem_insert_of_mem (mem_insert_of_mem (mem_slots.2 ⟨ow e, rfl⟩))
      have h7 := D_le_add (insert (slot n (x + sg false * z2)) S1)
        (slots n (fork out (s (ow e)) z2 z1)) (update A2 (slot n x) univ)
      rw [D_update_mem _ _ hjS] at h7
      set t := D (insert (slot n (x + sg false * z2)) S1) A2
      have h8 : ((insert (slot n (x + sg false * z2)) S1).card : ℝ) ≤ 4 := by
        have a1 := card_insert_le (slot n (x + sg false * z2)) S1
        have a2 : S1.card ≤ S.card + 1 := card_insert_le _ _
        have a3 : S.card ≤ Fintype.card (Fin 2) := card_slots_le (n := n) s
        simp only [Fintype.card_fin] at a3
        have : (insert (slot n (x + sg false * z2)) S1).card ≤ 4 := by omega
        exact_mod_cast this
      have h9 : DD (update A2 (slot n x) univ) (fork out (s (ow e)) z2 z1) ≤ t + 4 := by
        unfold DD; linarith
      have h10 : Real.exp (-(4 * (t + 4))) ≤ Real.exp (-(4 * DD (update A2 (slot n x) univ)
        (fork out (s (ow e)) z2 z1))) := by gcongr
      have h11 := exp_tangent 4 v (t + 4)
      have h12 := mul_le_mul_of_nonneg_left (h11.trans h10) hc1.le
      have h13 : c1 * (Real.exp (-(4 * v)) * (1 - 4 * (t + 4 - v))) =
          C * (1 + 4 * v - 16) + (-(4 * C)) * (0 + 1 * t) := by rw [hC]; ring
      rw [h13] at h12
      linarith
    refine le_trans ?_ h3
    rw [hopE_add, hopE_const, hopE_mul]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * C)
    linarith
  refine le_trans ?_ (hopE_mono hn2 h.ne (h.occ (ow e)) hin)
  have h2 := hopE_lin (α := 1) (β := 1) zero_le_one x true S A
  have e1 : (fun (A1 : Fin n → Finset (Fin M)) (z1 : ℕ) => (C * (1 + 4 * v - 16) - c2) + (-(4 * C)) *
      (0 + 1 * (D (insert (slot n (x + sg true * z1)) S) A1 + 1))) =
      fun A1 z1 => (fun (_ : Fin n → Finset (Fin M)) (_ : ℕ) => C * (1 + 4 * v - 16) - c2) A1 z1 + (fun A1 z1 => (-(4 * C)) *
        (fun A1 z1 => (1 + 1 * D (insert (slot n (x + sg true * z1)) S) A1)) A1 z1) A1 z1 := by
    funext A1 z1; ring
  rw [e1, hopE_add, hopE_const, hopE_mul]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * C)
  have h4 : 2 * c2 ≤ C := by
    unfold c2
    rw [hC]
    have h5 : Real.exp (-40) ≤ Real.exp (-(4 * v)) := by
      have : D S A ≤ 4 := hD
      gcongr; linarith
    have := mul_le_mul_of_nonneg_left h5 hc1.le
    linarith
  have h5 : C * (1 + 4 * v - 16) - c2 + -(4 * C) * (1 + 1 * (D S A + 1)) = C - c2 := by
    rw [hv]; ring
  linarith

end Coin
