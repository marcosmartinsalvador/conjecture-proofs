import conjectures.simple_symmetric_venn.Diagram

/-! From a list of swaps of neighbours to a sweep. -/

namespace SymmVenn

section Path
variable {α : Type*} [DecidableEq α]

/-- One swap of neighbours, which makes the set `c` a beginning of the order. -/
def Step (l l' : List α) (c : Finset α) : Prop :=
  ∃ X a b Z, l = X ++ a :: b :: Z ∧ l' = X ++ b :: a :: Z ∧ c = insert b X.toFinset

/-- A list of swaps, with the sets it creates. -/
inductive Path : List α → List α → List (Finset α) → Prop
  | nil (l) : Path l l []
  | cons {l l' l'' c A} : Step l l' c → Path l' l'' A → Path l l'' (c :: A)

lemma Path.append {l l' l'' : List α} {A B} (h : Path l l' A) (h' : Path l' l'' B) : Path l l'' (A ++ B) := by
  induction h with
  | nil => exact h'
  | cons s _ ih => exact .cons s (ih h')

lemma Path.single {l l' : List α} {c} (h : Step l l' c) : Path l l' [c] := .cons h (.nil _)

lemma Step.map {β : Type*} [DecidableEq β] (f : α → β) {l l' : List α} {c} (h : Step l l' c) :
    Step (l.map f) (l'.map f) (c.image f) := by
  obtain ⟨X, a, b, Z, rfl, rfl, rfl⟩ := h
  refine ⟨X.map f, f a, f b, Z.map f, by simp, by simp, ?_⟩
  ext x; simp

lemma Path.map {β : Type*} [DecidableEq β] (f : α → β) {l l' : List α} {A} (h : Path l l' A) :
    Path (l.map f) (l'.map f) (A.map (Finset.image f)) := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (s.map f) ih

lemma Path.exists_fun {l l' : List α} {A} (h : Path l l' A) :
    ∃ f : ℕ → List α, f 0 = l ∧ f A.length = l' ∧ ∀ i (hi : i < A.length), Step (f i) (f (i + 1)) A[i] := by
  induction h with
  | nil l => exact ⟨fun _ => l, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | @cons l l' l'' c A s _ ih =>
    obtain ⟨f, h0, h1, h2⟩ := ih
    refine ⟨fun i => Nat.casesOn i l f, rfl, h1, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [h0] using s
    | succ i => simpa using h2 i (by simpa using hi)

/-- `S` is a beginning of the order `l`. -/
def Low (l : List α) (S : Finset α) : Prop := ∀ a ∈ S, ∀ b ∉ S, l.idxOf a < l.idxOf b

variable {l l' : List α} {c S : Finset α}

lemma Step.perm (h : Step l l' c) : l'.Perm l := by
  obtain ⟨X, a, b, Z, rfl, rfl, rfl⟩ := h
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

/-- What a swap does to the places. -/
lemma Step.idx (h : Step l l' c) (hl : l.Nodup) : ∃ a b, a ≠ b ∧ l.idxOf b = l.idxOf a + 1 ∧
    l'.idxOf a = l.idxOf b ∧ l'.idxOf b = l.idxOf a ∧ (∀ x, x ≠ a → x ≠ b → l'.idxOf x = l.idxOf x) ∧
    b ∈ c ∧ a ∉ c ∧ ∀ x ∈ l, x ∈ c ↔ (x = b ∨ l.idxOf x < l.idxOf a) := by
  obtain ⟨X, a, b, Z, rfl, rfl, rfl⟩ := h
  rw [List.nodup_append] at hl
  obtain ⟨h1, h2, h3⟩ := hl
  have hab : a ≠ b := by rintro rfl; simp at h2
  have haX : a ∉ X := fun h => h3 a h a (by simp) rfl
  have hbX : b ∉ X := fun h => h3 b h b (by simp) rfl
  have e1 : (X ++ a :: b :: Z).idxOf a = X.length := by
    rw [List.idxOf_append_of_notMem haX]; simp
  have e2 : (X ++ a :: b :: Z).idxOf b = X.length + 1 := by
    rw [List.idxOf_append_of_notMem hbX, List.idxOf_cons_ne _ hab]; simp
  have e3 : (X ++ b :: a :: Z).idxOf b = X.length := by
    rw [List.idxOf_append_of_notMem hbX]; simp
  have e4 : (X ++ b :: a :: Z).idxOf a = X.length + 1 := by
    rw [List.idxOf_append_of_notMem haX, List.idxOf_cons_ne _ hab.symm]; simp
  refine ⟨a, b, hab, by rw [e1, e2], by rw [e4, e2], by rw [e3, e1], ?_, by simp, by simp [hab, haX], ?_⟩
  · intro x hxa hxb
    by_cases hx : x ∈ X
    · rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hx]
    · rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hx, List.idxOf_cons_ne _ hxa.symm,
        List.idxOf_cons_ne _ hxb.symm, List.idxOf_cons_ne _ hxb.symm, List.idxOf_cons_ne _ hxa.symm]
  · intro x _
    rw [e1]
    by_cases hx : x ∈ X
    · rw [List.idxOf_append_of_mem hx]
      simp [hx, List.idxOf_lt_length_of_mem hx]
    · rw [List.idxOf_append_of_notMem hx]
      simp [hx]

lemma Step.created (h : Step l l' c) (hl : l.Nodup) (hm : ∀ x, x ∈ l) :
    (Low l' S ∧ ¬ Low l S) ↔ c = S := by
  obtain ⟨a, b, hab, h1, h2, h3, h4, h5, h6, h7⟩ := h.idx hl
  have hinj : ∀ x y, l.idxOf x = l.idxOf y → x = y := fun x y e => (List.idxOf_inj (hm x)).1 e
  constructor
  · rintro ⟨H1, H2⟩
    -- `b` is in `S` and `a` is not
    have key : b ∈ S ∧ a ∉ S := by
      by_contra hk
      apply H2
      intro x hx y hy
      have := H1 x hx y hy
      have hxy : x ≠ y := by rintro rfl; exact hy hx
      by_cases hxa : x = a
      · subst hxa
        by_cases hyb : y = b
        · subst hyb; omega
        · have hyx := hxy.symm
          rw [h2, h4 y hyx hyb] at this; omega
      · by_cases hxb : x = b
        · subst hxb
          have hya : y ≠ a := by rintro rfl; exact hk ⟨hx, hy⟩
          rw [h3, h4 y hya hxy.symm] at this
          have : l.idxOf y ≠ l.idxOf x := fun e => hxy.symm (hinj _ _ e)
          omega
        · rw [h4 x hxa hxb] at this
          by_cases hya : y = a
          · subst hya
            have : l.idxOf x ≠ l.idxOf b := fun e => hxb (hinj _ _ e)
            have : l.idxOf x ≠ l.idxOf y := fun e => hxy (hinj _ _ e)
            omega
          · by_cases hyb : y = b
            · subst hyb; omega
            · rwa [h4 y hya hyb] at this
    ext x
    rw [h7 x (hm x)]
    constructor
    · rintro (rfl | hx)
      · exact key.1
      · by_contra hxS
        have := H1 b key.1 x hxS
        have hxa : x ≠ a := by rintro rfl; exact lt_irrefl _ hx
        have hxb : x ≠ b := by rintro rfl; omega
        rw [h3, h4 x hxa hxb] at this; omega
    · intro hx
      by_cases hxb : x = b
      · exact Or.inl hxb
      · right
        have hxa : x ≠ a := by rintro rfl; exact key.2 hx
        have := H1 x hx a key.2
        rw [h2, h4 x hxa hxb] at this
        have : l.idxOf x ≠ l.idxOf a := fun e => hxa (hinj _ _ e)
        omega
  · rintro rfl
    refine ⟨?_, fun H => ?_⟩
    · intro x hx y hy
      rw [h7 x (hm x)] at hx
      rw [h7 y (hm y)] at hy
      push Not at hy
      obtain ⟨hyb, hy⟩ := hy
      by_cases hya : y = a
      · subst hya
        rcases hx with rfl | hx
        · rw [h2, h3]; omega
        · have hxa : x ≠ y := by rintro rfl; exact lt_irrefl _ hx
          have hxb : x ≠ b := by rintro rfl; omega
          rw [h2, h4 x hxa hxb]; omega
      · rw [h4 y hya hyb]
        have : l.idxOf y ≠ l.idxOf a := fun e => hya (hinj _ _ e)
        rcases hx with rfl | hx
        · rw [h3]; omega
        · have hxa : x ≠ a := by rintro rfl; exact lt_irrefl _ hx
          have hxb : x ≠ b := by rintro rfl; omega
          rw [h4 x hxa hxb]; omega
    · have := H b h5 a h6
      omega

lemma low_map {β : Type*} [DecidableEq β] (e : α ≃ β) (l : List α) (S : Finset α) :
    Low (l.map e) (S.image e) ↔ Low l S := by
  have key : ∀ x, (l.map e).idxOf (e x) = l.idxOf x := by
    intro x
    induction l with
    | nil => simp
    | cons y l ih =>
      by_cases h : y = x
      · subst h; simp
      · rw [List.map_cons, List.idxOf_cons_ne _ (e.injective.ne h), List.idxOf_cons_ne _ h, ih]
  unfold Low
  constructor
  · intro H a ha b hb
    have := H (e a) (Finset.mem_image_of_mem _ ha) (e b) (by simpa using hb)
    rwa [key, key] at this
  · intro H a ha b hb
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [key, key]
    exact H a ha' b (by simpa using hb)

end Path

/-- `S` shifted by `j`. -/
def shift {n : ℕ} (j : ZMod n) (S : Finset (ZMod n)) : Finset (ZMod n) := S.image (Equiv.addRight j)

lemma mem_shift {n : ℕ} {j x : ZMod n} {S : Finset (ZMod n)} : x ∈ shift j S ↔ x - j ∈ S := by
  unfold shift
  simp only [Finset.mem_image, Equiv.coe_addRight]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x - j, h, by simp⟩

lemma shift_shift {n : ℕ} (i j : ZMod n) (S : Finset (ZMod n)) : shift i (shift j S) = shift (j + i) S := by
  ext x; rw [mem_shift, mem_shift, mem_shift]; congr! 1; ring

lemma shift_zero {n : ℕ} (S : Finset (ZMod n)) : shift 0 S = S := by
  ext x; rw [mem_shift]; simp

/-- **A closed walk that creates every set once gives a sweep.** -/
theorem sweep_of_path {n : ℕ} [NeZero n] {l : List (ZMod n)} {c : ZMod n} {A : List (Finset (ZMod n))}
    (hl : l.Nodup) (hm : ∀ x, x ∈ l) (hc : IsUnit c) (hp : Path l (l.map (Equiv.addRight c)) A)
    (hA : A.Nodup) (hA' : A ≠ [])
    (hS : ∀ S : Finset (ZMod n), S.Nonempty → S ≠ Finset.univ → ∃! j, shift j S ∈ A) :
    Nonempty (Sweep n A.length) := by
  obtain ⟨f, f0, f1, f2⟩ := hp.exists_fun
  have hmpos : 0 < A.length := List.length_pos_iff.2 hA'
  obtain ⟨m, hmm⟩ : ∃ m, A.length = m := ⟨_, rfl⟩
  rw [hmm] at f1 hmpos ⊢
  replace f2 : ∀ i (hi : i < m), Step (f i) (f (i + 1)) (A[i]'(by omega)) := fun i hi => f2 i (by omega)
  have hm0 : (0:ℤ) < m := by exact_mod_cast hmpos
  have hn0 : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  -- the orders in between
  have fperm : ∀ i ≤ m, (f i).Perm l := by
    intro i
    induction i with
    | zero => intro _; rw [f0]
    | succ i ih => intro hi; exact (f2 i (by omega)).perm.trans (ih (by omega))
  -- the order at time `t`
  let L : ℤ → List (ZMod n) := fun t => (f (t % m).toNat).map (Equiv.addRight (((t / m : ℤ) : ZMod n) * c))
  have hu : ∀ t : ℤ, (t % m).toNat < m := fun t => by have := Int.emod_lt_of_pos t hm0; omega
  have Lnodup : ∀ t, (L t).Nodup := fun t =>
    (((fperm _ (hu t).le).nodup_iff).2 hl).map (Equiv.injective _)
  have Lmem : ∀ t x, x ∈ L t := by
    intro t x
    refine List.mem_map.2 ⟨x - ((t / m : ℤ) : ZMod n) * c, ((fperm _ (hu t).le).mem_iff).2 (hm _), by simp⟩
  have Lstep : ∀ t, Step (L t) (L (t + 1)) (shift (((t / m : ℤ) : ZMod n) * c) (A[(t % m).toNat]'(by rw [hmm]; exact hu t))) := by
    intro t
    have h1 := (f2 (t % m).toNat (hu t)).map (Equiv.addRight (((t / m : ℤ) : ZMod n) * c))
    have h2 : L (t + 1) = (f ((t % m).toNat + 1)).map (Equiv.addRight (((t / m : ℤ) : ZMod n) * c)) := by
      have e0 := Int.emod_add_mul_ediv t m
      have e1 := Int.emod_nonneg t hm0.ne'
      by_cases h3 : t % m + 1 = m
      · have e2 : (t + 1) / m = t / m + 1 := by
          rw [Int.ediv_eq_iff_of_pos hm0]
          constructor <;> nlinarith
        have e3 : (t + 1) % m = 0 := by
          have := Int.emod_add_mul_ediv (t + 1) m
          rw [e2] at this; nlinarith
        have e4 : (t % m).toNat + 1 = m := by omega
        change (f ((t + 1) % m).toNat).map (Equiv.addRight ((((t + 1) / m : ℤ) : ZMod n) * c)) = _
        rw [e2, e3, e4, f1, Int.toNat_zero, f0, List.map_map]
        congr 1
        ext x
        simp only [Equiv.coe_addRight, Function.comp]
        push_cast; ring
      · have h4 := Int.emod_lt_of_pos t hm0
        have e2 : (t + 1) / m = t / m := by
          rw [Int.ediv_eq_iff_of_pos hm0]
          constructor
          · nlinarith
          · have : t % m + 1 < m := by omega
            nlinarith
        have e3 : (t + 1) % m = t % m + 1 := by
          have := Int.emod_add_mul_ediv (t + 1) m
          rw [e2] at this; linarith
        change (f ((t + 1) % m).toNat).map (Equiv.addRight ((((t + 1) / m : ℤ) : ZMod n) * c)) = _
        rw [e2, e3]
        congr 2
        omega
    rw [h2]
    exact h1
  have Lsym : ∀ t, L (t + m) = (L t).map (Equiv.addRight c) := by
    intro t
    change (f ((t + m) % m).toNat).map (Equiv.addRight ((((t + m) / m : ℤ) : ZMod n) * c)) =
      ((f (t % m).toNat).map (Equiv.addRight (((t / m : ℤ) : ZMod n) * c))).map _
    have e1 : (t + m) / m = t / m + 1 := by
      have := Int.add_mul_ediv_right t 1 hm0.ne'
      rwa [one_mul] at this
    rw [Int.add_emod_right, e1, List.map_map]
    congr 1
    ext x
    simp only [Equiv.coe_addRight, Function.comp]
    push_cast; ring
  have idx_map : ∀ (e : ZMod n ≃ ZMod n) (l : List (ZMod n)) x, (l.map e).idxOf (e x) = l.idxOf x := by
    intro e l x
    induction l with
    | nil => simp
    | cons y l ih =>
      by_cases h : y = x
      · subst h; simp
      · rw [List.map_cons, List.idxOf_cons_ne _ (e.injective.ne h), List.idxOf_cons_ne _ h, ih]
  have Lper : ∀ t (k : ℤ), L (t + k * (n * m : ℕ)) = L t := by
    intro t k
    have h1 : t + k * (n * m : ℕ) = t + (k * n) * m := by push_cast; ring
    change (f ((t + k * (n * m : ℕ)) % m).toNat).map (Equiv.addRight ((((t + k * (n * m : ℕ)) / m : ℤ) : ZMod n) * c)) = _
    rw [h1, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hm0.ne']
    change _ = (f (t % m).toNat).map (Equiv.addRight (((t / m : ℤ) : ZMod n) * c))
    congr 2
    push_cast
    simp
  -- when a given set is created
  have cre : ∀ S : Finset (ZMod n), S.Nonempty → S ≠ Finset.univ → ∃ t0 : ℤ,
      ∀ t, (Low (L (t + 1)) S ∧ ¬ Low (L t) S) ↔ ∃ k : ℤ, t = t0 + k * (n * m : ℕ) := by
    intro S h1 h2
    obtain ⟨j, hj, huniq⟩ := hS S h1 h2
    obtain ⟨u, hu', hju⟩ := List.getElem_of_mem hj
    obtain ⟨d, hd⟩ := hc
    obtain ⟨q, hq⟩ := ZMod.intCast_surjective (-j * ((d⁻¹ : (ZMod n)ˣ) : ZMod n))
    have hqc : (q : ZMod n) * c = -j := by rw [hq, ← hd]; simp
    have hum : (u:ℤ) < m := by rw [← hmm]; exact_mod_cast hu'
    refine ⟨q * m + u, fun t => ?_⟩
    rw [(Lstep t).created (Lnodup t) (Lmem t)]
    have e0 := Int.emod_add_mul_ediv t m
    have e1 := Int.emod_nonneg t hm0.ne'
    constructor
    · intro h
      have h3 : shift (-(((t / m : ℤ) : ZMod n) * c)) S ∈ A := by
        rw [← h, shift_shift, add_neg_cancel, shift_zero]
        exact List.getElem_mem _
      have h4 := huniq _ h3
      have h5 : A[(t % m).toNat]'(by rw [hmm]; exact hu t) = A[u] := by
        rw [hju, ← h4, ← h, shift_shift, add_neg_cancel, shift_zero]
      have h6 := (List.Nodup.getElem_inj_iff hA).1 h5
      have h7 : (((t / m : ℤ) : ZMod n)) = q := by
        have : ((t / m : ℤ) : ZMod n) * c = q * c := by rw [hqc, ← h4, neg_neg]
        rw [← hd] at this
        exact (Units.mul_left_inj d).1 this
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h7.symm
      refine ⟨k, ?_⟩
      have h8 : t % m = u := by omega
      push_cast
      rw [← e0, h8]
      have : t / m = q + n * k := by linarith
      rw [this]; ring
    · rintro ⟨k, rfl⟩
      have h3 : q * m + u + k * (n * m : ℕ) = u + (q + k * n) * m := by push_cast; ring
      have h4 : (q * m + u + k * (n * m : ℕ)) % m = u := by
        rw [h3, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hum]
      have h5 : (q * m + u + k * (n * m : ℕ)) / m = q + k * n := by
        rw [h3, Int.add_mul_ediv_right _ _ hm0.ne', Int.ediv_eq_zero_of_lt (by positivity) hum, zero_add]
      have h6 : ((q * m + u + k * (n * m : ℕ)) % m).toNat = u := by rw [h4]; simp
      have h7 : A[((q * m + u + k * (n * m : ℕ)) % m).toNat]'(by rw [hmm]; exact hu _) = A[u] := by
        congr 1
      rw [h7, h5, hju, shift_shift]
      have : j + ((q + k * n : ℤ) : ZMod n) * c = 0 := by
        push_cast
        rw [ZMod.natCast_self, mul_zero, add_zero, hqc, add_neg_cancel]
      rw [this, shift_zero]
  have hN : (0:ℤ) < (n * m : ℕ) := by push_cast; positivity
  -- the times when a given set is a beginning
  have low : ∀ S : Finset (ZMod n), S.Nonempty → S ≠ Finset.univ → ∃ a b : ℤ, a ≤ b ∧ b + 1 < a + (n * m : ℕ) ∧
      ∀ t, Low (L t) S ↔ ∃ k : ℤ, a + k * (n * m : ℕ) ≤ t ∧ t ≤ b + k * (n * m : ℕ) := by
    intro S h1 h2
    obtain ⟨t0, ht0⟩ := cre S h1 h2
    generalize hNN : ((n * m : ℕ) : ℤ) = N at *
    obtain ⟨P1, P0⟩ := (ht0 t0).2 ⟨0, by ring⟩
    have P0' : ¬ Low (L (t0 + N)) S := by
      have := Lper t0 1
      rw [one_mul] at this; rwa [this]
    obtain ⟨u, ⟨hu1, hu2⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun t => t0 + 1 ≤ t ∧ ¬ Low (L t) S)
      ⟨t0 + 1, fun z hz => hz.1⟩ ⟨t0 + N, by omega, P0'⟩
    have hu3 : u ≠ t0 + 1 := by rintro rfl; exact hu2 P1
    have hu4 : u ≤ t0 + N := hmin _ ⟨by omega, P0'⟩
    refine ⟨t0 + 1, u - 1, by omega, by omega, fun t => ⟨fun ht => ?_, ?_⟩⟩
    · -- a second creation would be needed
      refine ⟨(t - (t0 + 1)) / N, ?_, ?_⟩
      · have := Int.ediv_mul_le (t - (t0 + 1)) hN.ne'
        omega
      · by_contra hcon
        push Not at hcon
        have k1 := Int.ediv_mul_le (t - (t0 + 1)) hN.ne'
        have k2 := Int.lt_ediv_add_one_mul_self (t - (t0 + 1)) hN
        generalize (t - (t0 + 1)) / N = k at *
        have h3 := Lper (t - k * N) k
        rw [sub_add_cancel] at h3
        rw [h3] at ht
        obtain ⟨z, ⟨hz1, hz2⟩, hzmin⟩ := Int.exists_least_of_bdd (P := fun z => u ≤ z ∧ Low (L z) S)
          ⟨u, fun z hz => hz.1⟩ ⟨t - k * N, by omega, ht⟩
        have hz3 : z ≠ u := by rintro rfl; exact hu2 hz2
        have hz4 : z ≤ t - k * N := hzmin _ ⟨by omega, ht⟩
        have hz5 : ¬ Low (L (z - 1)) S := fun h => by have := hzmin _ ⟨by omega, h⟩; omega
        obtain ⟨k', hk'⟩ := (ht0 (z - 1)).1 ⟨by rwa [sub_add_cancel], hz5⟩
        have k3 : (k + 1) * N = k * N + N := by ring
        have h5 : 0 < k' * N := by omega
        have h6 : k' * N < 1 * N := by omega
        have h7 : 0 < k' := by
          by_contra h; push Not at h
          have := mul_nonpos_of_nonpos_of_nonneg h hN.le; omega
        have h8 := lt_of_mul_lt_mul_right h6 hN.le
        omega
    · rintro ⟨k, k1, k2⟩
      by_contra hcon
      have h3 := Lper (t - k * N) k
      rw [sub_add_cancel] at h3
      rw [h3] at hcon
      have := hmin _ ⟨by omega, hcon⟩
      omega
  have hcbij : Function.Bijective fun i : ZMod n => i * c := by
    obtain ⟨d, rfl⟩ := hc
    exact ⟨fun x y h => (Units.mul_left_inj d).1 h, fun x => ⟨x * ((d⁻¹ : (ZMod n)ˣ) : ZMod n), by simp⟩⟩
  refine ⟨⟨fun t i => ((L t).idxOf (i * c) : ℤ), fun t i => by positivity, ?_, ?_, ?_, ?_⟩⟩
  · intro t i j h
    have h' : (L t).idxOf (i * c) = (L t).idxOf (j * c) := by simpa using h
    exact hcbij.1 ((List.idxOf_inj (Lmem _ _)).1 h')
  · intro t
    obtain ⟨a, b, hab, h1, h2, h3, h4, -⟩ := (Lstep t).idx (Lnodup t)
    obtain ⟨a, rfl⟩ := hcbij.2 a
    obtain ⟨b, rfl⟩ := hcbij.2 b
    refine ⟨a, b, fun h => hab (by rw [h]), ?_, ?_, ?_, ?_⟩
    · simp only at h1; simp only [h1]; push_cast; ring
    · simp only at h2; simp only [h2]
    · simp only at h3; simp only [h3]
    · intro x hxa hxb
      simp only [h4 (x * c) (fun h => hxa (hcbij.1 h)) (fun h => hxb (hcbij.1 h))]
  · intro t i
    rw [Lsym]
    have := idx_map (Equiv.addRight c) (L t) (i * c)
    rw [← this]
    congr 2
    simp only [Equiv.coe_addRight]; ring
  · intro S h1 h2
    classical
    have hS1 : (Finset.univ.filter fun x => ∀ i ∈ S, x ≠ i * c).Nonempty := by
      obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem S).1 h2
      refine ⟨i * c, by simpa using fun j hj h => hi (by rwa [hcbij.1 h])⟩
    have hS2 : (Finset.univ.filter fun x => ∀ i ∈ S, x ≠ i * c) ≠ Finset.univ := by
      obtain ⟨i, hi⟩ := h1
      intro h
      have := h.ge (Finset.mem_univ (i * c))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this i hi rfl
    obtain ⟨a, b, hab, hb, H⟩ := low _ hS1 hS2
    refine ⟨a, b, hab, hb, fun t => ?_⟩
    rw [← H]
    constructor
    · intro h x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      push Not at hy
      obtain ⟨i, hi, rfl⟩ := hy
      obtain ⟨j, rfl⟩ := hcbij.2 x
      have := h i hi j (fun hj => hx j hj rfl)
      exact_mod_cast this
    · intro h i hi j hj
      have := h (j * c) (by simpa using fun k hk h => hj (by rwa [hcbij.1 h])) (i * c)
        (by simpa using ⟨i, hi, rfl⟩)
      exact_mod_cast this

end SymmVenn
