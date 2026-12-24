import conjectures.hibbard_deletion_coin.Rule

/-! Where the walkers can be after one update of the textbook rule, and what is known then. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- All ways in which a walker can go. -/
lemma stt_cases (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool) (j : Fin n) (b : Bool)
    (zp zm zv : ℕ) (s : ι → Walker) (i : ι) :
    (slot n (s i).loc ≠ j ∧ stt tr out u v e j b zp zm zv s i = s i) ∨
    (slot n (s i).loc = j ∧ stt tr out u v e j b zp zm zv s i = (s i).go out (sg e * zp)) ∨
    (slot n (s i).loc = j ∧ stt tr out u v e j b zp zm zv s i = (s i).go out (sg (!e) * zm)) ∨
    (tr = true ∧ i = v ∧ i ≠ u ∧ slot n (s u).loc = j ∧ (s u).loc + sg e * zp = (s v).loc ∧
      stt tr out u v e j b zp zm zv s i = (s i).go out (sg e * zv)) := by
  have hf : (slot n (s i).loc ≠ j ∧ mvf out e j b zp zm s i = s i) ∨
      (slot n (s i).loc = j ∧ mvf out e j b zp zm s i = (s i).go out (sg e * zp)) ∨
      (slot n (s i).loc = j ∧ mvf out e j b zp zm s i = (s i).go out (sg (!e) * zm)) := by
    unfold mvf mv
    by_cases hi : slot n (s i).loc = j
    · cases b
      · right; right; simp [hi, sg_not]
      · right; left; simp [hi]
    · left; simp [hi]
  have hf' : ∀ q : Prop, (slot n (s i).loc ≠ j ∧ mvf out e j b zp zm s i = s i) ∨
      (slot n (s i).loc = j ∧ mvf out e j b zp zm s i = (s i).go out (sg e * zp)) ∨
      (slot n (s i).loc = j ∧ mvf out e j b zp zm s i = (s i).go out (sg (!e) * zm)) ∨ q := by
    intro q
    rcases hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  unfold stt
  by_cases hc : tr = true ∧ isC u v e j b zp zm s
  · rw [if_pos hc]
    by_cases hu : i = u
    · subst hu
      simp only [if_true]
      by_cases hi : slot n (s i).loc = j
      · right; left; exact ⟨hi, if_pos hi⟩
      · left; exact ⟨hi, if_neg hi⟩
    · simp only [if_neg hu]
      by_cases hv : i = v
      · subst hv
        simp only [if_true]
        by_cases h1 : slot n (s u).loc = j ∧ (s u).loc + sg e * zp = (s i).loc
        · right; right; right
          refine ⟨hc.1, trivial, hu, h1.1, h1.2, ?_⟩
          rw [if_pos h1]
        · right; left
          rcases hc.2 with h2 | h2
          · exact absurd h2 h1
          · refine ⟨h2.1, ?_⟩
            rw [if_neg h1]
      · simp only [if_neg hv]
        exact hf' _
  · rw [if_neg hc]
    exact hf' _

/-- The slots of the old walkers and of the three keys that were found. -/
def S3 (s : ι → Walker) (x y : ℤ) (e : Bool) (zp zm zv : ℕ) : Finset (Fin n) :=
  insert (slot n (y + sg e * zv)) (insert (slot n (x + sg (!e) * zm))
    (insert (slot n (x + sg e * zp)) (slots n s)))

/-- What is known about the slots outside `S3`. -/
noncomputable def D3 (A3 : Fin n → Finset (Fin M)) (s : ι → Walker) (x y : ℤ) (e : Bool)
    (zp zm zv : ℕ) : ℝ := D (S3 s x y e zp zm zv) A3

lemma D3_nonneg (A3 : Fin n → Finset (Fin M)) (s : ι → Walker) (x y : ℤ) (e : Bool)
    (zp zm zv : ℕ) : 0 ≤ D3 A3 s x y e zp zm zv := D_nonneg _ _

lemma slots_sub_S3 (s : ι → Walker) (x y : ℤ) (e : Bool) (zp zm zv : ℕ) :
    slots n s ⊆ S3 s x y e zp zm zv :=
  (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))

lemma card_S3 (s : ι → Walker) (x y : ℤ) (e : Bool) (zp zm zv : ℕ) :
    (S3 (n := n) s x y e zp zm zv).card ≤ Fintype.card ι + 3 := by
  unfold S3
  have h1 := card_slots_le (n := n) s
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ h1)))))

omit [Fintype ι] [DecidableEq ι] in
lemma slot_lift {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {a a' : ι}
    (haa : slot n (s a').loc = slot n (s a).loc) (d : ℤ) :
    slot n ((s a').loc + d) = slot n ((s a).loc + d) ∧
      lev n M ((s a').loc + d) = lev n M ((s a).loc + d) := by
  obtain ⟨t, ht⟩ := loc_eq h haa
  have e : (s a').loc + d = (s a).loc + d + n * M * t := by rw [ht]; ring
  rw [e]
  exact ⟨slot_add_mul _ _, lev_add_mul _ _⟩

lemma slots_stt_sub {A A3 : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (tr : Bool)
    (out : ℤ → Bool) (u v a : ι) (e b : Bool) (zp zm zv : ℕ) :
    slots n (stt tr out u v e (slot n (s a).loc) b zp zm zv s) ⊆
      S3 s (s a).loc (s v).loc e zp zm zv := by
  intro i hi
  rw [mem_slots] at hi
  obtain ⟨k, hk⟩ := hi
  subst hk
  unfold S3
  rcases stt_cases tr out u v e (slot n (s a).loc) b zp zm zv s k with
    ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, _, _, _, h2⟩
  · rw [h2]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_slots.2 ⟨k, rfl⟩)))
  · rw [h2]
    simp only [Walker.go]
    rw [(slot_lift h h1 _).1]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  · rw [h2]
    simp only [Walker.go]
    rw [(slot_lift h h1 _).1]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · rw [h2, h1]
    exact mem_insert_self _ _

/-- A slot with a walker, other than the updated one, has one after the update. -/
lemma slots_stt_keep (tr : Bool) (out : ℤ → Bool) {u v : ι} (e : Bool) {j i : Fin n} (b : Bool)
    (zp zm zv : ℕ) {s : ι → Walker} (hi : i ∈ slots n s) (hij : i ≠ j) :
    i ∈ slots n (stt tr out u v e j b zp zm zv s) := by
  rw [mem_slots] at hi ⊢
  obtain ⟨k, hk⟩ := hi
  rcases stt_cases tr out u v e j b zp zm zv s k with
    ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1, h3, h4, h5, h2⟩
  · exact ⟨k, by rw [h2]; exact hk⟩
  · exact absurd (hk.symm.trans h1) hij
  · exact absurd (hk.symm.trans h1) hij
  · refine ⟨u, ?_⟩
    have hc : tr = true ∧ isC u v e j b zp zm s := ⟨h0, Or.inl ⟨h4, h5⟩⟩
    unfold stt
    rw [if_pos hc]
    simp only [if_true, if_pos h4, Walker.go]
    rw [h5, ← h1]; exact hk

/-- What is known after an update, seen from the walkers' new places. -/
lemma DD_stt {A A3 : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (tr : Bool)
    (out : ℤ → Bool) (u v a : ι) (e b : Bool) (zp zm zv : ℕ) :
    D3 A3 s (s a).loc (s v).loc e zp zm zv ≤ DD (update A3 (slot n (s a).loc) univ)
      (stt tr out u v e (slot n (s a).loc) b zp zm zv s) ∧
    DD (update A3 (slot n (s a).loc) univ) (stt tr out u v e (slot n (s a).loc) b zp zm zv s) ≤
      D3 A3 s (s a).loc (s v).loc e zp zm zv + 3 := by
  set j := slot n (s a).loc with hj
  set s' := stt tr out u v e j b zp zm zv s with hs'
  have hsub : slots n s' ⊆ S3 s (s a).loc (s v).loc e zp zm zv :=
    slots_stt_sub (A3 := A3) h tr out u v a e b zp zm zv
  have hjS : j ∈ S3 s (s a).loc (s v).loc e zp zm zv :=
    slots_sub_S3 _ _ _ _ _ _ _ (mem_slots.2 ⟨a, rfl⟩)
  have e1 : D3 A3 s (s a).loc (s v).loc e zp zm zv =
      ∑ i ∈ (S3 s (s a).loc (s v).loc e zp zm zv)ᶜ, cj (update A3 j univ) i := by
    unfold D3 D
    refine sum_congr rfl fun i hi => (cj_update_ne A3 _ ?_).symm
    rintro rfl
    exact (mem_compl.1 hi) hjS
  constructor
  · rw [e1]
    unfold DD D
    exact sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 hsub)
      fun i _ _ => cj_nonneg _ i
  · rw [e1]
    unfold DD D
    have h2 : (slots n s')ᶜ ⊆ (S3 s (s a).loc (s v).loc e zp zm zv)ᶜ ∪
        ({j} ∪ {slot n ((s v).loc + sg e * zv), slot n ((s a).loc + sg (!e) * zm),
          slot n ((s a).loc + sg e * zp)}) := by
      intro i hi
      rw [mem_compl] at hi
      by_cases h3 : i ∈ S3 s (s a).loc (s v).loc e zp zm zv
      · refine mem_union_right _ ?_
        unfold S3 at h3
        rw [mem_insert, mem_insert, mem_insert] at h3
        rcases h3 with h3 | h3 | h3 | h3
        · simp [h3]
        · simp [h3]
        · simp [h3]
        · by_cases h4 : i = j
          · simp [h4]
          · exact absurd (slots_stt_keep tr out e b zp zm zv h3 h4) hi
      · exact mem_union_left _ (mem_compl.2 h3)
    refine (sum_le_sum_of_subset_of_nonneg h2 fun i _ _ => cj_nonneg _ i).trans ?_
    have hun : ∀ P R : Finset (Fin n), ∑ i ∈ P ∪ R, cj (update A3 j univ) i ≤
        ∑ i ∈ P, cj (update A3 j univ) i + ∑ i ∈ R, cj (update A3 j univ) i := by
      intro P R
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => cj_nonneg _ i)
    refine (hun _ _).trans ?_
    refine add_le_add_right ?_ _
    refine (hun _ _).trans ?_
    rw [sum_singleton, cj_univ, zero_add]
    refine (sum_le_card_nsmul _ _ 1 fun i _ => cj_le_one _ i).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_three

omit [NeZero n] in
lemma D_mono_sub {A A' : Fin n → Finset (Fin M)} (h : ∀ i, A' i ⊆ A i) (S : Finset (Fin n)) :
    D S A ≤ D S A' := by
  refine sum_le_sum fun i _ => ?_
  unfold cj
  have h1 : ((A' i).card : ℝ) ≤ (A i).card := by exact_mod_cast card_le_card (h i)
  have h2 := M_pos' (M := M)
  gcongr

/-- The three ways are bounded by what is known after them. -/
lemma L3.len {A A3 : Fin n → Finset (Fin M)} {s : ι → Walker} {x y : ℤ} {e : Bool}
    {zp zm zv : ℕ} (hl : L3 x y e A A3 zp zm zv) (hnM : n ≤ M)
    (hι : 2 * (Fintype.card ι + 3) ≤ n) :
    (zp : ℝ) / M ≤ 1 + 2 * D3 A3 s x y e zp zm zv ∧
    (zm : ℝ) / M ≤ 1 + 2 * D3 A3 s x y e zp zm zv ∧
    (zv : ℝ) / M ≤ 1 + 2 * D3 A3 s x y e zp zm zv := by
  obtain ⟨A1, A2, l1, l2, l3⟩ := hl
  have hS : 2 * (S3 (n := n) s x y e zp zm zv).card ≤ n := by
    have := card_S3 (n := n) s x y e zp zm zv
    omega
  have h1 := l1.dist_le hnM hS
  have h2 := l2.dist_le hnM hS
  have h3 := l3.dist_le hnM hS
  have h4 := D_mono_sub l3.sub (S3 (n := n) s x y e zp zm zv)
  have h5 := D_mono_sub l2.sub (S3 (n := n) s x y e zp zm zv)
  unfold D3
  refine ⟨?_, ?_, h3⟩ <;> linarith

omit [DecidableEq ι] in
/-- The three searches cost a constant factor. -/
lemma rv_exp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hn : 2 ≤ n) {s : ι → Walker} {x y : ℤ}
    {e : Bool} {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    (hx : A (slot n x) = {lev n M x}) :
    rv x y e A (fun A3 zp zm zv => Real.exp (θ * D3 A3 s x y e zp zm zv)) ≤
      8 * Real.exp (θ * DD A s) := by
  unfold rv D3 S3
  calc _ ≤ hopE x e A fun A1 zp => hopE x (!e) A1 fun A2 zm => 2 * Real.exp (θ *
        D (insert (slot n (x + sg (!e) * zm)) (insert (slot n (x + sg e * zp)) (slots n s))) A2) := by
        refine hopE_mono hn hA hx fun A1 zp l1 => hopE_mono hn l1.ne (l1.occ hx) fun A2 zm l2 => ?_
        exact hopE_exp h0 h1 _ _ _ _
    _ ≤ hopE x e A fun A1 zp => 4 * Real.exp (θ * D (insert (slot n (x + sg e * zp)) (slots n s)) A1) := by
        refine hopE_mono hn hA hx fun A1 zp l1 => ?_
        rw [hopE_mul]
        have := hopE_exp h0 h1 x (!e) (insert (slot n (x + sg e * zp)) (slots n s)) A1
        linarith
    _ ≤ _ := by
        rw [hopE_mul]
        have := hopE_exp h0 h1 x e (slots n s) A
        unfold DD
        linarith

omit [Fintype ι] [DecidableEq ι] in
/-- With three keys or more, the next key of `v` after a contact is not the one of `u`. -/
lemma next_ne (hn : 3 ≤ n) {A A3 : Fin n → Finset (Fin M)} {x y : ℤ} {e : Bool} {zp zm zv : ℕ}
    (hl : L3 x y e A A3 zp zm zv) (hx : A (slot n x) = {lev n M x})
    (hxy : x + sg e * zp = y) : slot n (y + sg e * zv) ≠ slot n x := by
  obtain ⟨A1, A2, l1, l2, l3⟩ := hl
  intro h1
  have h2 := l3.occ (l2.occ (l1.occ hx))
  have h3 : lev n M (y + sg e * zv) = lev n M x := by
    have := l3.land
    rw [h1, h2, singleton_inj] at this
    exact this.symm
  have h4 := dvd_of_slot_lev h1 h3
  have h5 : y + sg e * zv - x = sg e * ((zp + zv : ℕ) : ℤ) := by rw [← hxy]; push_cast; ring
  rw [h5] at h4
  have h6 := Nat.le_of_dvd (by have := l1.one; omega) (dvd_step h4)
  have hy : slot n y ≠ slot n x := by rw [← hxy]; exact l1.own
  obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin n, i ≠ slot n x ∧ i ≠ slot n y := by
    have hc : ({slot n x, slot n y} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt card_le_two (by omega)
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card (s := {slot n x, slot n y})
      (t := (univ : Finset (Fin n))) (by rwa [card_univ])
    rw [mem_insert, mem_singleton, not_or] at hi
    exact ⟨i, hi⟩
  obtain ⟨a, ha⟩ := l3.ne i
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_step x e i a fun h => hi1 h.1
  rcases lt_trichotomy r zp with h | h | h
  · have := l1.swept r r1 h
    rw [r3, r4] at this
    exact this (l2.sub _ (l3.sub _ ha))
  · subst h
    rw [hxy] at r3
    exact hi2 r3.symm
  · have := l3.swept (r - zp) (by omega) (by omega)
    have h7 : y + sg e * ((r - zp : ℕ) : ℤ) = x + sg e * r := by
      rw [← hxy, Nat.cast_sub h.le]; ring
    rw [h7, r3, r4] at this
    exact this ha

omit [Fintype ι] in
/-- What is known after an update is fine. -/
lemma Ok.stt (hn : 3 ≤ n) {A A3 : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s)
    (tr : Bool) (out : ℤ → Bool) {u v a : ι} {e : Bool} (b : Bool) {zp zm zv : ℕ}
    (hl : L3 (s a).loc (s v).loc e A A3 zp zm zv) :
    Ok (update A3 (slot n (s a).loc) univ)
      (Coin.stt tr out u v e (slot n (s a).loc) b zp zm zv s) := by
  have hl' := hl
  obtain ⟨A1, A2, l1, l2, l3⟩ := hl'
  refine ⟨fun i => ?_, fun k => ?_⟩
  · by_cases hi : i = slot n (s a).loc
    · subst hi; simp
    · simpa [hi] using l3.ne i
  · rcases stt_cases tr out u v e (slot n (s a).loc) b zp zm zv s k with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, _, h4, h5, h2⟩
    · rw [h2, update_of_ne h1]
      exact l3.occ (l2.occ (l1.occ (h.occ k)))
    · rw [h2]
      simp only [Walker.go]
      rw [(slot_lift h h1 _).1, (slot_lift h h1 _).2, update_of_ne l1.own]
      exact l3.occ (l2.occ l1.land)
    · rw [h2]
      simp only [Walker.go]
      rw [(slot_lift h h1 _).1, (slot_lift h h1 _).2, update_of_ne l2.own]
      exact l3.occ l2.land
    · rw [h2]
      simp only [Walker.go]
      subst h1
      have h6 := (slot_lift h h4 (sg e * zp)).1
      have h7 : slot n ((s k).loc + sg e * zv) ≠ slot n (s a).loc := by
        obtain ⟨t, ht⟩ := loc_eq h h4
        have h8 : (s a).loc + sg e * zp = (s k).loc + n * M * (-t) := by
          rw [← h5, ht]; ring
        have hl2 : L3 (s a).loc ((s k).loc + n * M * (-t)) e A A3 zp zm zv := by
          refine ⟨A1, A2, l1, l2, ?_⟩
          have e1 : ∀ d : ℤ, slot n ((s k).loc + n * M * (-t) + d) = slot n ((s k).loc + d) := by
            intro d
            have : (s k).loc + n * M * (-t) + d = (s k).loc + d + n * M * (-t) := by ring
            rw [this, slot_add_mul]
          have e2 : ∀ d : ℤ, lev n M ((s k).loc + n * M * (-t) + d) = lev n M ((s k).loc + d) := by
            intro d
            have : (s k).loc + n * M * (-t) + d = (s k).loc + d + n * M * (-t) := by ring
            rw [this, lev_add_mul]
          exact ⟨l3.one, l3.lt, l3.sub, l3.ne, by rw [e1, slot_add_mul]; exact l3.own,
            by rw [e1, e2]; exact l3.land, by rw [e1, e2]; exact l3.mem,
            fun y y1 y2 => by rw [e1, e2]; exact l3.swept y y1 y2⟩
        have h9 := next_ne hn hl2 (h.occ a) h8
        have h10 : (s k).loc + n * M * (-t) + sg e * zv =
          (s k).loc + sg e * zv + n * M * (-t) := by ring
        rwa [h10, slot_add_mul] at h9
      rw [update_of_ne h7]
      exact l3.land

omit [Fintype ι] in
lemma Wf.stt {s : ι → Walker} (h : Wf s) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (j : Fin n) (b : Bool) (zp zm zv : ℕ) : Wf (Coin.stt tr out u v e j b zp zm zv s) := by
  intro k
  have hg : ∀ d, ((s k).go out d).live = true → ((s k).go out d).rest = ((s k).go out d).loc := by
    intro d h1
    simp only [Walker.go, Bool.and_eq_true] at h1 ⊢
    simp [h1.1]
  rcases stt_cases tr out u v e j b zp zm zv s k with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, _, h4, h5, h2⟩
  · rw [h2]; exact h k
  · rw [h2]; exact hg _
  · rw [h2]; exact hg _
  · rw [h2]; exact hg _

end Coin
