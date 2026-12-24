import conjectures.hibbard_deletion.Start

/-! Two walkers, one above the other: what one update does to them. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-- Two walkers hop, each on its own key. -/
def hop2 (M : ℕ) (c : Fin n → ℕ) (i : Fin n) (s : ℕ × ℕ) : ℕ × ℕ :=
  (hop1 M c i s.1, hop1 M c i s.2)

/-- What may be known when the walkers sit on `x < y`, in the slots `j` and `k`. -/
structure Pair (M : ℕ) (A : Fin n → Finset ℕ) (j k : Fin n) (x y : ℕ) : Prop where
  jk : j ≠ k
  lt : x < y
  sj : A j = {x}
  sk : A k = {y}
  sub : ∀ l, A l ⊆ Icc 1 M
  up : ∀ l, l ≠ j → l ≠ k → Ioc y M ⊆ A l
  ne : ∀ l, (A l).Nonempty

namespace Pair

variable {A : Fin n → Finset ℕ} {j k : Fin n} {x y : ℕ}

lemma hy (h : Pair M A j k x y) : y ≤ M := (mem_Icc.1 (h.sub k (by rw [h.sk]; simp))).2

lemma hx (h : Pair M A j k x y) : 1 ≤ x := (mem_Icc.1 (h.sub j (by rw [h.sj]; simp))).1

lemma pos (h : Pair M A j k x y) : 0 < M := by have := h.hy; have := h.lt; omega

lemma ne_x (h : Pair M A j k x y) {l : Fin n} {z : ℕ} (hz : z ∈ A l) (hzx : z ≠ x) : l ≠ j := by
  rintro rfl
  rw [h.sj, mem_singleton] at hz
  exact hzx hz

lemma ne_y (h : Pair M A j k x y) {l : Fin n} {z : ℕ} (hz : z ∈ A l) (hzy : z ≠ y) : l ≠ k := by
  rintro rfl
  rw [h.sk, mem_singleton] at hz
  exact hzy hz

lemma refill (h : Pair M A j k x y) {i : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    Pair M (update A i (Icc 1 M)) j k x y where
  jk := h.jk
  lt := h.lt
  sj := by rw [update_of_ne hij.symm, h.sj]
  sk := by rw [update_of_ne hik.symm, h.sk]
  sub l := by
    by_cases hl : l = i
    · subst hl; simp
    · simpa [hl] using h.sub l
  up l hj hk := by
    by_cases hl : l = i
    · subst hl
      simp only [update_self]
      exact fun z hz => by simp only [mem_Ioc, mem_Icc] at hz ⊢; omega
    · simpa [hl] using h.up l hj hk
  ne l := by
    by_cases hl : l = i
    · subst hl; simpa using Nat.succ_le_of_lt h.pos
    · simpa [hl] using h.ne l

lemma hopX (h : Pair M A j k x y) {l : Fin n} {z : ℕ} (hxz : x < z) (hzy : z < y)
    (hl : z ∈ A l) (hne : ∀ l', (hopped A x z l l').Nonempty) :
    Pair M (update (hopped A x z l) j (Icc 1 M)) l k z y := by
  have hlj := h.ne_x hl hxz.ne'
  have hlk := h.ne_y hl hzy.ne
  refine ⟨hlk, hzy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [update_of_ne hlj]; simp [hopped]
  · rw [update_of_ne h.jk.symm, hopped, update_of_ne hlk.symm, h.sk]
    ext a; simp only [mem_sdiff, mem_singleton, mem_Ioc]; omega
  · intro a
    by_cases haj : a = j
    · subst haj; simp
    · by_cases hal : a = l
      · subst hal
        rw [update_of_ne haj]
        simp only [hopped, update_self, singleton_subset_iff]
        exact h.sub _ hl
      · simp only [hopped, ne_eq, haj, not_false_eq_true, update_of_ne, hal]
        exact sdiff_subset.trans (h.sub a)
  · intro a hal hak b hb
    rw [mem_Ioc] at hb
    by_cases haj : a = j
    · subst haj; simp only [update_self, mem_Icc]; omega
    · simp only [hopped, ne_eq, haj, not_false_eq_true, update_of_ne, hal, mem_sdiff, mem_Ioc]
      exact ⟨h.up a haj hak (by rw [mem_Ioc]; omega), by omega⟩
  · intro a
    by_cases haj : a = j
    · subst haj; simpa using Nat.succ_le_of_lt h.pos
    · simpa [haj] using hne a

lemma hopY (h : Pair M A j k x y) {l : Fin n} {z : ℕ} (hyz : y < z)
    (hl : z ∈ A l) (hne : ∀ l', (hopped A y z l l').Nonempty) :
    Pair M (update (hopped A y z l) k (Icc 1 M)) j l x z := by
  have hxy := h.lt
  have hlj := h.ne_x hl (by omega)
  have hlk := h.ne_y hl hyz.ne'
  refine ⟨hlj.symm, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [update_of_ne h.jk, hopped, update_of_ne hlj.symm, h.sj]
    ext a; simp only [mem_sdiff, mem_singleton, mem_Ioc]; omega
  · rw [update_of_ne hlk]; simp [hopped]
  · intro a
    by_cases hak : a = k
    · subst hak; simp
    · by_cases hal : a = l
      · subst hal
        rw [update_of_ne hak]
        simp only [hopped, update_self, singleton_subset_iff]
        exact h.sub _ hl
      · simp only [hopped, ne_eq, hak, not_false_eq_true, update_of_ne, hal]
        exact sdiff_subset.trans (h.sub a)
  · intro a haj hal b hb
    rw [mem_Ioc] at hb
    by_cases hak : a = k
    · subst hak; simp only [update_self, mem_Icc]; omega
    · simp only [hopped, ne_eq, hak, not_false_eq_true, update_of_ne, hal, mem_sdiff, mem_Ioc]
      exact ⟨h.up a haj hak (by rw [mem_Ioc]; omega), by omega⟩
  · intro a
    by_cases hak : a = k
    · subst hak; simpa using Nat.succ_le_of_lt h.pos
    · simpa [hak] using hne a

end Pair

/-- The two walkers are still apart, and the upper one has not passed `B`. -/
def apart (B : ℕ) (s : ℕ × ℕ) : ℝ := if s.1 ≠ s.2 ∧ s.2 ≤ B then 1 else 0

lemma apart_nonneg (B : ℕ) (s : ℕ × ℕ) : 0 ≤ apart B s := by unfold apart; split_ifs <;> simp

lemma apart_le (B : ℕ) (s : ℕ × ℕ) : apart B s ≤ 1 := by unfold apart; split_ifs <;> simp

/-- Once the walkers have met, or the upper one has passed `B`, that stays so. -/
lemma val_apart {B : ℕ} (w : ℕ) {c : Fin n → ℕ} (hc : ∀ k, c k ∈ Icc 1 M)
    {s : ℕ × ℕ} (hs : s.1 = s.2 ∨ B < s.2) : val M (hop2 M) (apart B) w c s = 0 := by
  refine le_antisymm (val_le_of_closed le_rfl (fun s => s.1 = s.2 ∨ B < s.2) ?_ ?_ w c hc s hs)
    (val_nonneg (apart_nonneg B) w c s)
  · intro s hs
    unfold apart
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases hs with h | h
    · exact h1 h
    · omega
  · intro c i s hc hs
    rcases hs with h | h
    · left; simp [hop2, h]
    · right
      simp only [hop2, hop1]
      split_ifs with h1
      · have h2 := (mem_Icc.1 (hc i)).2
        have := self_lt_nxt (M := M) (c := c) (x := s.2) (by omega)
        omega
      · exact h

/-- One update, seen by the two walkers. -/
lemma step2 {A : Fin n → Finset ℕ} {j k : Fin n} {x y B : ℕ} (h : Pair M A j k x y) (hB : B ≤ M)
    {FX FY : ℕ → ℝ} {w : ℕ}
    (hX : ∀ D l z, x < z → z < y → Pair M D l k z y →
      cav D (fun c => val M (hop2 M) (apart B) w c (z, y)) ≤ FX z)
    (hX0 : ∀ z, 0 ≤ FX z)
    (hY : ∀ D l z, y < z → Pair M D j l x z →
      cav D (fun c => val M (hop2 M) (apart B) w c (x, z)) ≤ FY z)
    (hY0 : ∀ z, 0 ≤ FY z) :
    cav A (fun c => val M (hop2 M) (apart B) (w + 1) c (x, y)) ≤
      (∑ i ∈ (univ.erase j).erase k,
          cav (update A i (Icc 1 M)) (fun c => val M (hop2 M) (apart B) w c (x, y)) +
        cav A (fun c => FY (nxt M c y)) + cav A (fun c => FX (nxt M c x))) / n := by
  classical
  have hM := h.pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn' : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hxy := h.lt
  have hyM := h.hy
  set V : (Fin n → ℕ) → ℕ × ℕ → ℝ := fun c s => val M (hop2 M) (apart B) w c s with hV
  have hV0 : ∀ c s, 0 ≤ V c s := fun c s => val_nonneg (apart_nonneg B) w c s
  set GX : ℕ → (Fin n → ℕ) → ℝ := fun z c =>
    if Injective c then (∑ u ∈ Icc 1 M, V (update c j u) (z, y)) / M else 0 with hGX
  set GY : ℕ → (Fin n → ℕ) → ℝ := fun z c =>
    if Injective c then (∑ u ∈ Icc 1 M, V (update c k u) (x, z)) / M else 0 with hGY
  have hG0 : ∀ i s c, 0 ≤ (∑ u ∈ Icc 1 M, V (update c i u) s) / (M : ℝ) :=
    fun i s c => div_nonneg (sum_nonneg fun u _ => hV0 _ _) hM'.le
  have hkj : k ∈ univ.erase j := mem_erase.2 ⟨h.jk.symm, mem_univ k⟩
  have h1 : ∀ c ∈ Fintype.piFinset A, val M (hop2 M) (apart B) (w + 1) c (x, y) ≤
      (1 / (n : ℝ)) * (∑ i ∈ (univ.erase j).erase k, (∑ u ∈ Icc 1 M, V (update c i u) (x, y)) / M +
        GY (nxt M c y) c + GX (nxt M c x) c) := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    have hcj : c j = x := by simpa [h.sj] using hc j
    have hck : c k = y := by simpa [h.sk] using hc k
    unfold val
    split_ifs with hinj
    · rw [div_eq_mul_one_div, mul_comm]
      gcongr
      rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ _ hkj]
      refine add_le_add (add_le_add (sum_le_sum fun i hi => ?_) ?_) ?_
      · have hik := ne_of_mem_erase hi
        have hij := ne_of_mem_erase (mem_of_mem_erase hi)
        have h2 : c i ≠ x := fun h2 => hij (hinj (h2.trans hcj.symm))
        have h3 : c i ≠ y := fun h2 => hik (hinj (h2.trans hck.symm))
        simp only [hop2, hop1, h2, h3, ite_false, hV]
        exact le_rfl
      · have h2 : y ≠ x := hxy.ne'
        simp only [hGY, hinj, ite_true, hop2, hop1, hck, h2, ite_false, hV]
        exact le_rfl
      · have h2 : x ≠ y := hxy.ne
        simp only [hGX, hinj, ite_true, hop2, hop1, hcj, h2, ite_false, hV]
        exact le_rfl
    · have h3 : 0 ≤ GX (nxt M c x) c := by simp only [hGX]; split_ifs; simp
      have h5 : 0 ≤ GY (nxt M c y) c := by simp only [hGY]; split_ifs; simp
      have h4 : 0 ≤ ∑ i ∈ (univ.erase j).erase k, (∑ u ∈ Icc 1 M, V (update c i u) (x, y)) / M :=
        sum_nonneg fun i _ => hG0 _ _ _
      positivity
  refine (cav_mono h1).trans ?_
  rw [cav_const_mul, cav_add, cav_add, cav_sum, one_div, inv_mul_eq_div]
  have hcard : (((Icc 1 M).card : ℕ) : ℝ) = M := by simp
  gcongr ?_ / _
  refine add_le_add (add_le_add (sum_le_sum fun i _ => ?_) ?_) ?_
  · have := cav_update (B := Icc 1 M) (h.ne i) (fun c => V c (x, y))
    rw [hcard] at this
    rw [this]
  · refine cav_hop ?_ ?_ ?_ (fun z _ _ => hY0 z) hyM
    · intro z l hyz _ hl
      by_cases hne : ∀ l', (hopped A y z l l').Nonempty
      · have h2 := cav_update (B := Icc 1 M) (hne k) (fun c => V c (x, z))
        rw [hcard] at h2
        refine le_trans (cav_mono fun c _ => ?_) (h2.trans_le
          (hY _ l z hyz (h.hopY hyz hl hne)))
        simp only [hGY]
        split_ifs
        · exact le_rfl
        · exact hG0 _ _ _
      · push Not at hne
        obtain ⟨l', hl'⟩ := hne
        rw [cav_of_empty hl']
        exact hY0 z
    · intro c hc _
      refine le_trans (le_of_eq ?_) (hY0 _)
      simp only [hGY]
      split_ifs
      · rw [sum_eq_zero, zero_div]
        intro u hu
        refine val_apart w ?_ (Or.inr (by simp only; omega))
        intro a
        rw [Fintype.mem_piFinset] at hc
        by_cases ha : a = k
        · subst ha; simpa using hu
        · simpa [ha] using h.sub a (hc a)
      · rfl
    · intro z c hc
      simp [hGY, hc]
  · refine cav_hop ?_ ?_ ?_ (fun z _ _ => hX0 z) (by omega)
    · intro z l hxz _ hl
      by_cases hne : ∀ l', (hopped A x z l l').Nonempty
      · rcases lt_trichotomy z y with hzy | hzy | hzy
        · have h2 := cav_update (B := Icc 1 M) (hne j) (fun c => V c (z, y))
          rw [hcard] at h2
          refine le_trans (cav_mono fun c _ => ?_) (h2.trans_le
            (hX _ l z hxz hzy (h.hopX hxz hzy hl hne)))
          simp only [hGX]
          split_ifs
          · exact le_rfl
          · exact hG0 _ _ _
        · subst hzy
          refine le_trans (cav_mono (H := fun _ => 0) fun c hc => le_of_eq ?_) ?_
          · simp only [hGX]
            split_ifs
            · rw [sum_eq_zero, zero_div]
              intro u hu
              refine val_apart w ?_ (Or.inl rfl)
              intro a
              rw [Fintype.mem_piFinset] at hc
              by_cases ha : a = j
              · subst ha; simpa using hu
              · rw [update_of_ne ha]
                have h3 := hc a
                by_cases hal : a = l
                · subst hal
                  simp only [hopped, update_self, mem_singleton] at h3
                  rw [h3]; exact h.sub _ hl
                · simp only [hopped, ne_eq, hal, not_false_eq_true, update_of_ne, mem_sdiff] at h3
                  exact h.sub a h3.1
            · rfl
          · rw [cav_const hne]; exact hX0 z
        · exfalso
          have hlk := h.ne_y hl hzy.ne'
          have h3 := hne k
          simp only [hopped, ne_eq, hlk.symm, not_false_eq_true, update_of_ne, h.sk] at h3
          obtain ⟨a, ha⟩ := h3
          simp only [mem_sdiff, mem_singleton, mem_Ioc] at ha
          omega
      · push Not at hne
        obtain ⟨l', hl'⟩ := hne
        rw [cav_of_empty hl']
        exact hX0 z
    · intro c hc hnx
      exfalso
      rw [Fintype.mem_piFinset] at hc
      have hck : c k = y := by simpa [h.sk] using hc k
      have := nxt_le_key (M := M) (c := c) (x := x) (k := k) (by omega)
      omega
    · intro z c hc
      simp [hGX, hc]

end HD
