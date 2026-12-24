import conjectures.hibbard_deletion_coin.Order

/-! Walkers in the grid and the places of the ages. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

lemma dist_spec (c : Fin n → Fin M) (p e : ℤ) (k : ℕ) : ∀ z : ℕ,
    z ≤ dist c p e k z ∧
    (∀ y : ℕ, z ≤ y → y < dist c p e k z → c (slot n (p + e * y)) ≠ lev n M (p + e * y)) ∧
    (dist c p e k z < z + k → c (slot n (p + e * dist c p e k z)) =
      lev n M (p + e * dist c p e k z)) ∧ dist c p e k z ≤ z + k := by
  induction k with
  | zero => intro z; exact ⟨le_rfl, fun y h1 h2 => absurd h2 (by simp only [dist]; omega),
      fun h => absurd h (by simp only [dist]; omega), le_rfl⟩
  | succ k ih =>
    intro z
    rw [dist]
    split_ifs with h
    · exact ⟨le_rfl, fun y h1 h2 => absurd h2 (by omega), fun _ => h, by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih (z + 1)
      refine ⟨by omega, fun y hy hy' => ?_, fun h' => h3 (by omega), by omega⟩
      rcases hy.eq_or_lt with rfl | hy
      · exact h
      · exact h2 y hy hy'

/-- The first key after `p` on the side `b`. -/
lemma dist_first (hn : 2 ≤ n) (c : Fin n → Fin M) (p : ℤ) (b : Bool) :
    let d := dist c p (sg b) (n * M) 1
    1 ≤ d ∧ d < n * M ∧ c (slot n (p + sg b * d)) = lev n M (p + sg b * d) ∧
      ∀ y : ℕ, 1 ≤ y → y < d → c (slot n (p + sg b * y)) ≠ lev n M (p + sg b * y) := by
  intro d
  obtain ⟨h1, h2, h3, h4⟩ := dist_spec c p (sg b) (n * M) 1
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ slot n p := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne _
  obtain ⟨y, y1, y2, y3, y4⟩ := exists_step p b i (c i) (fun h => hi h.1)
  have h5 : d ≤ y := by
    by_contra h
    exact h2 y y1 (by omega) (by rw [y3, y4])
  exact ⟨h1, by omega, h3 (by omega), h2⟩

lemma ky_cast (c : Fin n → Fin M) (j : Fin n) : ((ky c j : ℕ) : ℤ) = pos j (c j) := by
  unfold ky pos; push_cast; ring

/-- A place in the range that holds a key is the place of the key in its slot. -/
lemma eq_ky {c : Fin n → Fin M} {q : ℤ} (h0 : 0 ≤ q) (h1 : q < n * M)
    (h : c (slot n q) = lev n M q) : q = ky c (slot n q) := by
  have h2 := pos_slot_lev (n := n) (M := M) q
  rw [ky_cast, h]
  have h3 := pos_nonneg (slot n q) (lev n M q)
  have h4 := pos_lt (slot n q) (lev n M q)
  obtain ⟨t, ht⟩ := h2
  have hN := nM_pos (n := n) (M := M)
  have : t = 0 := by
    rcases lt_trichotomy t 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [this] at ht; linarith

lemma ky_lt (c : Fin n → Fin M) (j : Fin n) : ((ky c j : ℕ) : ℤ) < n * M := by
  rw [ky_cast]; exact pos_lt _ _

lemma slot_ky (c : Fin n → Fin M) (j : Fin n) : slot n ((ky c j : ℕ) : ℤ) = j := by
  rw [ky_cast, slot_pos]

lemma lev_ky (c : Fin n → Fin M) (j : Fin n) : lev n M ((ky c j : ℕ) : ℤ) = c j := by
  rw [ky_cast, lev_pos]

/-- Where the age of the key in slot `j` goes. -/
def hopTo (c : Fin n → Fin M) (j : Fin n) (e : Bool) : ℤ := pos j (c j) + sg e * next c j e

lemma hopTo_spec (hn : 2 ≤ n) (c : Fin n → Fin M) (j : Fin n) (e : Bool) :
    c (slot n (hopTo c j e)) = lev n M (hopTo c j e) ∧ slot n (hopTo c j e) ≠ j := by
  obtain ⟨h1, h2, h3, h4⟩ := dist_first hn c (pos j (c j)) e
  refine ⟨h3, fun h => ?_⟩
  have h5 : lev n M (hopTo c j e) = c j := by
    have h3' : c (slot n (hopTo c j e)) = lev n M (hopTo c j e) := h3
    rw [h] at h3'; exact h3'.symm
  have h6 := dvd_of_slot_lev (n := n) (M := M) (q := hopTo c j e) (r := pos j (c j))
    (by rw [h, slot_pos]) (by rw [h5, lev_pos])
  unfold hopTo at h6
  rw [add_sub_cancel_left] at h6
  have h7 := Nat.le_of_dvd (by unfold next; omega) (dvd_step h6)
  unfold next at h7; omega

/-- The next key, in the grid. -/
lemma nb_iff (hn : 2 ≤ n) (c : Fin n → Fin M) (j u : Fin n) (e : Bool) :
    IsNb e (ky c) j u ↔ 0 ≤ hopTo c j e ∧ hopTo c j e < n * M ∧ slot n (hopTo c j e) = u := by
  obtain ⟨h1, h2, h3, h4⟩ := dist_first hn c (pos j (c j)) e
  change 1 ≤ next c j e at h1
  change next c j e < n * M at h2
  change ∀ y : ℕ, 1 ≤ y → y < next c j e → _ at h4
  have hkey : ∀ (x : Fin n) (y : ℕ), pos j (c j) + sg e * y = ky c x → 1 ≤ y → next c j e ≤ y := by
    intro x y hy hy1
    by_contra h
    refine h4 y hy1 (by omega) ?_
    rw [hy, slot_ky, lev_ky]
  have hj := ky_cast c j
  have hfwd : 0 ≤ hopTo c j e → hopTo c j e < n * M →
      IsNb e (ky c) j (slot n (hopTo c j e)) := by
    intro g0 g1
    have g2 := eq_ky g0 g1 (hopTo_spec hn c j e).1
    unfold IsNb
    cases e
    · simp only [Bool.false_eq_true, ite_false]
      have e1 : hopTo c j false = pos j (c j) - next c j false := by simp [hopTo, sg]; ring
      refine ⟨by omega, fun x hx => ?_⟩
      have := hkey x (ky c j - ky c x) (by simp only [sg]; push_cast [hx.le]; simp; omega)
        (by omega)
      omega
    · simp only [ite_true]
      have e1 : hopTo c j true = pos j (c j) + next c j true := by simp [hopTo, sg]
      refine ⟨by omega, fun x hx => ?_⟩
      have := hkey x (ky c x - ky c j) (by simp only [sg]; push_cast [hx.le]; simp; omega)
        (by omega)
      omega
  constructor
  · intro h
    have hr : 0 ≤ hopTo c j e ∧ hopTo c j e < n * M := by
      have hu := ky_lt c u
      have hj' := ky_lt c j
      unfold IsNb at h
      cases e
      · simp only [Bool.false_eq_true, ite_false] at h
        have e1 : hopTo c j false = pos j (c j) - next c j false := by simp [hopTo, sg]; ring
        have := hkey u (ky c j - ky c u) (by simp only [sg]; push_cast [h.1.le]; simp; omega)
          (by omega)
        constructor <;> omega
      · simp only [ite_true] at h
        have e1 : hopTo c j true = pos j (c j) + next c j true := by simp [hopTo, sg]
        have := hkey u (ky c u - ky c j) (by simp only [sg]; push_cast [h.1.le]; simp; omega)
          (by omega)
        constructor <;> omega
    refine ⟨hr.1, hr.2, ?_⟩
    have h5 := hfwd hr.1 hr.2
    apply ky_inj c
    unfold IsNb at h h5
    cases e
    · simp only [Bool.false_eq_true, ite_false] at h h5
      exact le_antisymm (h.2 _ h5.1) (h5.2 _ h.1)
    · simp only [ite_true] at h h5
      exact le_antisymm (h5.2 _ h.1) (h.2 _ h5.1)
  · rintro ⟨g0, g1, rfl⟩
    exact hfwd g0 g1

/-- Walkers end when they leave the range. -/
def outR (n M : ℕ) (q : ℤ) : Bool := decide (q < 0 ∨ (n * M : ℤ) ≤ q)

omit [NeZero n] [NeZero M] in
lemma outR_iff (q : ℤ) : outR n M q = false ↔ 0 ≤ q ∧ q < n * M := by
  unfold outR; rw [decide_eq_false_iff_not]; omega

/-- The walkers `s` are the ages `A`. -/
structure Track {κ : Type*} (c : Fin n → Fin M) (A : κ → Fin n → Prop) (s : κ → Walker) : Prop where
  here : ∀ a u, A a u ↔ (s a).live = true ∧ (s a).loc = ky c u
  some : ∀ a, (s a).live = true → ∃ u, (s a).loc = ky c u

/-- Ages in general. -/
def tstep' {κ : Type*} (c : Fin n → ℕ) (A : κ → Fin n → Prop) (j : Fin n) (e : Bool) (a : κ)
    (u : Fin n) : Prop := u ≠ j ∧ (A a u ∨ A a j ∧ IsNb e c j u)

lemma Track.step {κ : Type*} (hn : 2 ≤ n) {c : Fin n → Fin M} {A : κ → Fin n → Prop}
    {s : κ → Walker} (h : Track c A s) (j : Fin n) (e : Bool) (v : Fin M) :
    Track (update c j v) (tstep' (ky c) A j e)
      (mv (outR n M) j (sg e * next c j e) s) := by
  have hky : ∀ u, u ≠ j → ky (update c j v) u = ky c u := by
    intro u hu; unfold ky; rw [update_of_ne hu]
  have hkj : ∀ q : ℤ, slot n q ≠ j → q ≠ ky (update c j v) j := by
    rintro q hq rfl; exact hq (slot_ky _ _)
  obtain ⟨g1, g2⟩ := hopTo_spec hn c j e
  have key : ∀ a, ((mv (outR n M) j (sg e * next c j e) s a).live = true →
      ∃ u, (mv (outR n M) j (sg e * next c j e) s a).loc = ky (update c j v) u) ∧
      ∀ u, tstep' (ky c) A j e a u ↔ (mv (outR n M) j (sg e * next c j e) s a).live = true ∧
        (mv (outR n M) j (sg e * next c j e) s a).loc = ky (update c j v) u := by
    intro a
    by_cases hl : (s a).live = true
    · obtain ⟨x, hx⟩ := h.some a hl
      have hsl : slot n (s a).loc = x := by rw [hx, slot_ky]
      by_cases hxj : x = j
      · subst hxj
        have e1 : mv (outR n M) x (sg e * next c x e) s a =
            (s a).go (outR n M) (sg e * next c x e) := by unfold mv; rw [ite_eq_left hsl]
        have e2 : (s a).loc + sg e * next c x e = hopTo c x e := by
          rw [hx, ky_cast]; rfl
        rw [e1]
        unfold Walker.go
        simp only [e2, hl, Bool.true_and, Bool.not_eq_true', outR_iff]
        have e3 : 0 ≤ hopTo c x e ∧ hopTo c x e < n * M → hopTo c x e =
            ky (update c x v) (slot n (hopTo c x e)) := fun hr => by
          rw [hky _ g2]; exact eq_ky hr.1 hr.2 g1
        refine ⟨fun hr => ⟨_, e3 hr⟩, fun u => ?_⟩
        unfold tstep'
        rw [h.here, h.here, nb_iff hn]
        simp only [hl, true_and, hx, Nat.cast_inj]
        constructor
        · rintro ⟨hu, h1 | ⟨h1, h2, h3⟩⟩
          · exact absurd (ky_inj c h1).symm hu
          · refine ⟨⟨h1, h2⟩, ?_⟩
            rw [← h3]; exact e3 ⟨h1, h2⟩
        · rintro ⟨hr, h1⟩
          have hu : u ≠ x := by rintro rfl; exact hkj _ g2 h1
          have h2 : slot n (hopTo c x e) = u := by rw [h1, slot_ky]
          exact ⟨hu, Or.inr ⟨hr.1, hr.2, h2⟩⟩
      · have e1 : mv (outR n M) j (sg e * next c j e) s a = s a := by
          unfold mv; rw [ite_eq_right (by rw [hsl]; exact hxj)]
        rw [e1]
        refine ⟨fun _ => ⟨x, by rw [hx, hky x hxj]⟩, fun u => ?_⟩
        unfold tstep'
        rw [h.here, h.here]
        simp only [hl, true_and, hx, Nat.cast_inj]
        constructor
        · rintro ⟨hu, h1 | ⟨h1, _⟩⟩
          · rw [hky u hu]; exact h1
          · exact absurd (ky_inj c h1) hxj
        · intro h1
          have hu : u ≠ j := by
            rintro rfl
            exact hkj (ky c x : ℤ) (by rw [slot_ky]; exact hxj) (by exact_mod_cast h1)
          rw [hky u hu] at h1
          exact ⟨hu, Or.inl h1⟩
    · have hl' : (mv (outR n M) j (sg e * next c j e) s a).live = false := by
        unfold mv Walker.go
        have : (s a).live = false := by simpa using hl
        split_ifs <;> simp [this]
      refine ⟨fun h1 => absurd h1 (by rw [hl']; simp), fun u => ?_⟩
      unfold tstep'
      rw [h.here, h.here, hl']
      simp [hl]
  exact ⟨fun a => (key a).2, fun a => (key a).1⟩

lemma Track.run (hn : 2 ≤ n) (l : List (Fin n × Bool × Fin M)) :
    ∀ {c : Fin n → Fin M} {A : Fin n → Fin n → Prop} {s : Fin n → Walker}, Track c A s →
      Track (crun c l) (trun (ky c) A (l.map gk)) (wrun (outR n M) c s l) := by
  induction l with
  | nil => intro c A s h; exact h
  | cons p l ih =>
    intro c A s h
    have h1 := ih (h.step hn p.1 p.2.1 p.2.2)
    rw [ky_update] at h1
    exact h1

/-- The walkers that start at the keys. -/
def fam (c : Fin n → Fin M) (a : Fin n) : Walker := mk (outR n M) (pos a (c a))

lemma track_start (c : Fin n → Fin M) : Track c (fun a u => a = u) (fam c) := by
  have h1 : ∀ a, (fam c a).live = true := by
    intro a
    unfold fam mk
    simp only [Bool.not_eq_true']
    rw [outR_iff]
    exact ⟨pos_nonneg _ _, pos_lt _ _⟩
  refine ⟨fun a u => ?_, fun a _ => ⟨a, (ky_cast c a).symm⟩⟩
  rw [h1]
  change _ ↔ true = true ∧ pos a (c a) = ky c u
  rw [← ky_cast, Nat.cast_inj, (ky_inj c).eq_iff]
  simp

/-- A walker that ended rests outside the range. -/
def Gone (n M : ℕ) (s : Unit → Walker) : Prop :=
  ((s ()).live = true → (s ()).rest = (s ()).loc) ∧
    ((s ()).live = false → outR n M (s ()).rest = true)

lemma Gone.run (l : List (Fin n × Bool × Fin M)) : ∀ (c : Fin n → Fin M) (s : Unit → Walker),
    Gone n M s → Gone n M (wrun (outR n M) c s l) := by
  induction l with
  | nil => intro c s h; exact h
  | cons p l ih =>
    intro c s h
    refine ih _ _ ?_
    obtain ⟨h1, h2⟩ := h
    unfold mv
    unfold Gone
    beta_reduce
    split_ifs with hs
    · unfold Walker.go
      by_cases hl : (s ()).live = true
      · simp only [hl, Bool.true_and, ite_true, Bool.not_eq_true', Bool.not_eq_false']
        exact ⟨fun _ => trivial, fun h => h⟩
      · have hl' : (s ()).live = false := by simpa using hl
        simp only [hl', Bool.false_and, Bool.false_eq_true, ite_false, false_imp_iff, true_and,
          forall_const]
        exact h2 hl'
    · exact ⟨h1, h2⟩

lemma gone_mk (q : ℤ) : Gone n M (fun _ => mk (outR n M) q) := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  unfold mk at h ⊢
  simpa using h

/-! ### Ages between two others -/

/-- An age between two others that are there is there too. -/
lemma trun_between (c0 : Fin n → ℕ) (l : List (Fin n × Bool × ℕ)) :
    ∀ (c : Fin n → ℕ) (A : Fin n → Fin n → Prop), Good c l →
      (∀ a a' u u', A a u → A a' u' → c0 a < c0 a' → c u ≤ c u') →
      (∀ a u u', A a u → A a u' → u = u') →
      (∀ a x a' u u', A a u → A a' u' → c0 a < c0 x → c0 x < c0 a' → ∃ y, A x y) →
      ∀ a x a' u u', trun c A l a u → trun c A l a' u' → c0 a < c0 x → c0 x < c0 a' →
        ∃ y, trun c A l x y := by
  classical
  induction l with
  | nil => intro c A _ _ _ h; exact h
  | cons p l ih =>
    intro c A hg h1 h2 h3
    have hm := trun_mono c0 [p] c A ⟨hg.1, hg.2.inj⟩ h1 h2
    refine ih _ _ hg.2 hm.1 hm.2 ?_
    obtain ⟨j, e, v⟩ := p
    have hinj : Injective c := hg.1
    rintro a x a' u u' ⟨hu, h⟩ ⟨hu', h'⟩ hax hxa
    obtain ⟨g, hg1⟩ : ∃ y, A a y := by rcases h with h | h; exacts [⟨_, h⟩, ⟨_, h.1⟩]
    obtain ⟨g', hg1'⟩ : ∃ y, A a' y := by rcases h' with h | h; exacts [⟨_, h⟩, ⟨_, h.1⟩]
    obtain ⟨y, hy⟩ := h3 a x a' g g' hg1 hg1' hax hxa
    by_cases hyj : y = j
    · subst hyj
      suffices hnb : ∃ z, IsNb e c y z by
        obtain ⟨z, hz⟩ := hnb
        refine ⟨z, ?_, Or.inr ⟨hy, hz⟩⟩
        rintro rfl
        unfold IsNb at hz
        cases e
        · simp only [Bool.false_eq_true, ite_false] at hz; omega
        · simp only [ite_true] at hz; omega
      cases e
      · -- a key below
        have hz : ∃ z, c z < c y := by
          rcases h with h | ⟨_, hb⟩
          · have := h1 a x u y h hy hax
            exact ⟨u, lt_of_le_of_ne this fun h' => hu (hinj h')⟩
          · unfold IsNb at hb
            simp only [Bool.false_eq_true, ite_false] at hb
            exact ⟨u, hb.1⟩
        obtain ⟨z, hz1, hz2⟩ := exists_max_image (univ.filter fun z => c z < c y) c
          (by obtain ⟨z, hz⟩ := hz; exact ⟨z, by simpa using hz⟩)
        rw [mem_filter] at hz1
        refine ⟨z, ?_⟩
        unfold IsNb
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨hz1.2, fun w hw => hz2 w (by simpa using hw)⟩
      · have hz : ∃ z, c y < c z := by
          rcases h' with h | ⟨_, hb⟩
          · have := h1 x a' y u' hy h hxa
            exact ⟨u', lt_of_le_of_ne this fun h' => hu' (hinj h').symm⟩
          · unfold IsNb at hb
            simp only [ite_true] at hb
            exact ⟨u', hb.1⟩
        obtain ⟨z, hz1, hz2⟩ := exists_min_image (univ.filter fun z => c y < c z) c
          (by obtain ⟨z, hz⟩ := hz; exact ⟨z, by simpa using hz⟩)
        rw [mem_filter] at hz1
        refine ⟨z, ?_⟩
        unfold IsNb
        simp only [ite_true]
        exact ⟨hz1.2, fun w hw => hz2 w (by simpa using hw)⟩
    · exact ⟨y, hyj, Or.inl hy⟩

end Coin
