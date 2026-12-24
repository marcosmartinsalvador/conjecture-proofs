import conjectures.berge_fulkerson_surfaces.SoundB

/-!
The checker of `Check.lean` is right, part three: the blocks of the table, and the types that extend to the patch.
-/

namespace BFS

open Finset

variable {V : Type} {n k : ℕ} {F : Frame n k} {G : Cubic V}

theorem mk_of (x : ℕ) (h : Nat.beq (Nat.land x mk6) mk6 = true) : Mk x := by
  intro c
  have h := Nat.eq_of_beq_eq_true h
  have h1 : mk6.testBit (10 * c.val + 9) = true := by revert c; decide
  have := congrArg (fun t => t.testBit (10 * c.val + 9)) h
  change (x &&& mk6).testBit _ = _ at this
  rw [Nat.testBit_and, h1, Bool.and_true] at this
  exact this

/-- The places of the switches, for `k` ends. -/
def Dm (k d : ℕ) : Prop := ∀ q, d.testBit q = true ↔ ∃ z < 3, ∃ e < k, q = 20 * z + e

theorem dm_of (k d : ℕ) (h0 : d < 2 ^ 60) (h : ∀ q < 60, d.testBit q = true ↔ ∃ z < 3, ∃ e < k, q = 20 * z + e) (hk : k ≤ 9) : Dm k d := by
  intro q
  by_cases hq : q < 60
  · exact h q hq
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨z, h1, e, h2, h3⟩; omega

/-- What the table of a patch has to satisfy. -/
structure Fit (F : Frame n k) (C : Prm) : Prop where
  le : k ≤ 9
  sym : ∀ a, SymOK F (C.am a)
  dm : Dm k C.dm

theorem swi_start {E : F.P.Emb G} {M : Dart V → Fin 6 → Bool} {π : Fin 3 → Fin k → Fin k} (hk : k ≤ 9) (T d : ℕ) (hd : Dm k d) (hT : HasTy E M T)
    (hπ : ∀ z e, Kem M z (E.d (F.en e)) → Kem M z (E.d (F.en (π z e))) ∧ π z e ≠ e ∧ π z (π z e) = e) :
    Swi E M π (Nat.land (Nat.xor T (Nat.shiftRight T 10)) d) := by
  have key : ∀ (z : Fin 3) (e : Fin k), (Nat.land (Nat.xor T (Nat.shiftRight T 10)) d).testBit (20 * z.val + e.val) = true ↔ Kem M z (E.d (F.en e)) := by
    intro z e
    change (((T ^^^ (T >>> 10)) &&& d)).testBit _ = true ↔ _
    have h1 : d.testBit (20 * z.val + e.val) = true := (hd _).2 ⟨z.val, z.isLt, e.val, e.isLt, rfl⟩
    rw [Nat.testBit_and, h1, Bool.and_true, Nat.testBit_xor, Nat.testBit_shiftRight]
    unfold Kem
    rw [hT.2, hT.2]
    have e1 : 10 * (fst2 z).val + e.val = 20 * z.val + e.val := by simp only [fst2]; omega
    have e2 : 10 * (snd2 z).val + e.val = 10 + (20 * z.val + e.val) := by simp only [snd2]; omega
    rw [e1, e2]
    cases T.testBit (20 * z.val + e.val) <;> cases T.testBit (10 + (20 * z.val + e.val)) <;> simp
  constructor
  · intro q hq
    have h1 : d.testBit q = true := by
      change (((T ^^^ (T >>> 10)) &&& d)).testBit _ = true at hq
      rw [Nat.testBit_and, Bool.and_eq_true] at hq; exact hq.2
    obtain ⟨z, hz, e, he, rfl⟩ := (hd q).1 h1
    exact ⟨⟨z, hz⟩, ⟨e, he⟩, rfl, (key ⟨z, hz⟩ ⟨e, he⟩).1 hq⟩
  · intro z e h
    rw [Bool.eq_iff_iff, key, key]
    exact ⟨fun _ => h, fun _ => (hπ z e h).1⟩

theorem ty_sound [Finite V] {C : Prm} (hF : Fit F C) (B ws i s : ℕ) (c : ℕ → Bool) (hB : ∀ j < B, Good F G (tab C.t j)) (h : ty C B ws i s c = true) :
    Good F G (tab C.t i) ∧ ∃ s', c s' = true := by
  unfold ty at h
  rw [fr_eq, an_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨mk_of _ h1, ?_⟩, tree_cont _ _ _ _ _ _ _ _ h2⟩
  intro E M hM hT
  obtain ⟨π, hπ, hS⟩ := switch E M hM
  refine tree_sound hF.le hπ _ _ _ G.BF ?_ _ _ _ _ _ h2 (by simp) (swi_start hF.le _ _ hF.dm hT hπ)
  intro m r h3 h4
  obtain ⟨M', h5, h6⟩ := reach hF.le _ hT hS m h4
  exact hit_sound hF.le C hF.sym B _ r hB h3 E M' h5 h6

theorem tys_sound [Finite V] {C : Prm} (hF : Fit F C) (B ws : ℕ) (hB : ∀ j < B, Good F G (tab C.t j)) : ∀ m i s c, tys C B ws m i s c = true →
    (∀ j < m, Good F G (tab C.t (i + j))) ∧ ∃ s', c s' = true := by
  intro m
  induction m with
  | zero => intro i s c h; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), _, h⟩
  | succ m ih =>
    intro i s c h
    obtain ⟨h1, s', h2⟩ := ty_sound hF B ws i s _ hB h
    obtain ⟨h3, h4⟩ := ih _ _ _ h2
    refine ⟨fun j hj => ?_, h4⟩
    cases j with
    | zero => exact h1
    | succ j => have := h3 j (by omega); rwa [Nat.succ_add_eq_add_succ] at this

theorem run_sound [Finite V] {C : Prm} (hF : Fit F C) (hi : ℕ) : ∀ (l : List ℕ) (i : ℕ), run C hi l i = true →
    (∀ j < i, Good F G (tab C.t j)) → ∀ j < hi, Good F G (tab C.t j) := by
  intro l
  induction l with
  | nil => intro i h hB; rw [← Nat.eq_of_beq_eq_true h]; exact hB
  | cons s l ih =>
    intro i h hB
    obtain ⟨h1, s', h2⟩ := tys_sound hF i _ hB _ _ _ _ h
    rw [fr_eq] at h2
    refine ih _ h2 ?_
    intro j hj
    by_cases h3 : j < i
    · exact hB j h3
    · have h4 : j < i + Nat.mod s 32 := hj
      have := h1 (j - i) (by omega)
      rwa [show i + (j - i) = j by omega] at this

/-! ### Types that extend to the patch

`pos p i` is the bit of the dart `(p,i)` in an entry of the list: `e` for the end `e`, `10 + 3 t` for the inner edge `t`. -/

/-- the edges of an entry `w` meet each vertex once, and the entry has only the bits that it should have -/
structure PMat (pos : Fin n → Fin 3 → ℕ) (m w : ℕ) : Prop where
  one : ∀ p, ∃ i, ∀ j, w.testBit (pos p j) = true ↔ j = i
  dig : w >>> 10 = ∑ t ∈ range m, (if w.testBit (10 + 3 * t) then 1 else 0) * 8 ^ t

theorem digits (m : ℕ) : ∀ (a b : ℕ → ℕ), (∀ t < m, a t < 8) → (∀ t < m, b t < 8) → ∑ t ∈ range m, a t * 8 ^ t = ∑ t ∈ range m, b t * 8 ^ t →
    ∀ t < m, a t = b t := by
  induction m with
  | zero => intro a b _ _ _ t ht; exact absurd ht (Nat.not_lt_zero t)
  | succ m ih =>
    intro a b ha hb h
    have e : ∀ f : ℕ → ℕ, ∑ t ∈ range (m + 1), f t * 8 ^ t = 8 * (∑ t ∈ range m, f (t + 1) * 8 ^ t) + f 0 := by
      intro f
      rw [sum_range_succ', mul_sum]
      congr 1
      · refine sum_congr rfl fun t _ => ?_
        rw [pow_succ]; ring
      · simp
    rw [e, e] at h
    have h0 := ha 0 (Nat.succ_pos m); have h1 := hb 0 (Nat.succ_pos m)
    have h2 := ih (fun t => a (t + 1)) (fun t => b (t + 1)) (fun t ht => ha _ (Nat.succ_lt_succ ht)) (fun t ht => hb _ (Nat.succ_lt_succ ht)) (by omega)
    intro t ht
    cases t with
    | zero => omega
    | succ t => exact h2 t (Nat.lt_of_succ_lt_succ ht)

/-- What the list of sets of edges of a patch has to satisfy. -/
structure Lst (F : Frame n k) (C : Prm) (pos : Fin n → Fin 3 → ℕ) (m : ℕ) : Prop where
  le : k ≤ 9
  en : ∀ e, pos (F.en e).1 (F.en e).2 = e.val
  inn : ∀ p i, F.P.pm p i ≠ none → ∃ t < m, pos p i = 10 + 3 * t
  mate : ∀ p i q j, F.P.pm p i = some (q, j) → pos p i = pos q j
  mat : ∀ j < 256, (pmw C j).testBit 9 = true → PMat pos m (pmw C j)
  tw : C.tw = ∑ t ∈ range m, 2 * 8 ^ t

theorem exw_spec (C : Prm) : ∀ m x s a d, exw C m x s a d = true → ∃ f : ℕ → ℕ, (∀ i < m, f i < 256 ∧ (x >>> (10 * i)) % 0x400 = pmw C (f i) % 0x400) ∧
    x >>> (10 * m) = 0 ∧ a + ∑ i ∈ range m, (pmw C (f i)) >>> 10 = C.tw := by
  intro m
  induction m with
  | zero =>
    intro x s a d h
    change an _ _ = true at h
    rw [an_true] at h
    exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i), by simpa using Nat.eq_of_beq_eq_true h.1, by simpa using Nat.eq_of_beq_eq_true h.2⟩
  | succ m ih =>
    intro x s a d h
    change fr (Nat.mod s 256) (fun j => an (Nat.beq (Nat.mod x 0x400) (pmc C j)) (exw C m (Nat.div x 0x400) (Nat.div s 256) (Nat.add a (pmx C j)) 0)) = true at h
    rw [fr_eq, an_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨f, f1, f2, f3⟩ := ih _ _ _ _ h2
    have hsh : ∀ i, (x / 0x400) >>> (10 * i) = x >>> (10 * (i + 1)) := by
      intro i
      rw [show (x / 0x400) = x >>> 10 by rw [Nat.shiftRight_eq_div_pow], ← Nat.shiftRight_add]; congr 1; ring
    refine ⟨fun i => Nat.casesOn i (s % 256) f, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨Nat.mod_lt _ (by norm_num), by rw [Nat.mul_zero, Nat.shiftRight_zero]; exact Nat.eq_of_beq_eq_true h1⟩
      | succ i =>
        have := f1 i (Nat.lt_of_succ_lt_succ hi)
        refine ⟨this.1, ?_⟩
        rw [← hsh]; exact this.2
    · rw [← hsh]; exact f2
    · rw [sum_range_succ', ← f3]
      change a + (∑ i ∈ range m, pmw C (f i) >>> 10 + pmw C (s % 256) >>> 10) = a + pmw C (s % 256) >>> 10 + ∑ i ∈ range m, pmw C (f i) >>> 10
      omega

theorem ext_sound {C : Prm} {pos : Fin n → Fin 3 → ℕ} {m : ℕ} (hL : Lst F C pos m) (x s : ℕ) (hx : Mk x) (h : exw C 6 x s 0 0 = true) : Win F G x := by
  classical
  obtain ⟨f, f1, -, f3⟩ := exw_spec C 6 x s 0 0 h
  rw [zero_add] at f3
  -- the ends
  have g1 : ∀ c : Fin 6, ∀ e < 10, (pmw C (f c.val)).testBit e = x.testBit (10 * c.val + e) := by
    intro c e he
    have h1 := congrArg (fun t => t.testBit e) (f1 c.val c.isLt).2
    have e2 : (0x400 : ℕ) = 2 ^ 10 := by norm_num
    simp only [e2, Nat.testBit_mod_two_pow, he, decide_true, Bool.true_and, Nat.testBit_shiftRight] at h1
    exact h1.symm
  have g2 : ∀ c : Fin 6, PMat pos m (pmw C (f c.val)) := by
    intro c
    refine hL.mat _ (f1 c.val c.isLt).1 ?_
    rw [g1 c 9 (by norm_num)]; exact hx c
  -- each inner edge is used twice
  have g3 : ∀ t < m, (univ.filter fun c : Fin 6 => (pmw C (f c.val)).testBit (10 + 3 * t) = true).card = 2 := by
    intro t ht
    have h1 : ∑ i ∈ range 6, (pmw C (f i)) >>> 10 = ∑ t ∈ range m, (∑ i ∈ range 6, if (pmw C (f i)).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by
      rw [show (∑ i ∈ range 6, (pmw C (f i)) >>> 10) = ∑ i ∈ range 6, ∑ t ∈ range m, (if (pmw C (f i)).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t from
        sum_congr rfl fun i hi => (g2 ⟨i, mem_range.1 hi⟩).dig, sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_mul]
    rw [f3, hL.tw] at h1
    have h2 := digits m (fun _ => 2) _ (fun _ _ => by norm_num) (fun t _ => by
      calc _ ≤ ∑ i ∈ range 6, 1 := sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ < 8 := by simp) h1 t ht
    rw [card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if (pmw C (f i)).testBit (10 + 3 * t) then 1 else 0) 6] at *
    exact h2.symm
  intro E M hM hT
  -- the labelling
  let L : Dart V → Finset (Fin 6) := fun d => univ.filter fun c =>
    if h : E.Inner d then (pmw C (f c.val)).testBit (pos h.choose.1 h.choose.2) = true else M d c = true
  have hLp : ∀ (p : Fin n) (i : Fin 3) (c : Fin 6), c ∈ L (E.d (p, i)) ↔ (pmw C (f c.val)).testBit (pos p i) = true := by
    intro p i c
    simp only [L, mem_filter, mem_univ, true_and]
    by_cases h : E.Inner (E.d (p, i))
    · rw [dite_eq_left h, ← E.d_inj h.choose_spec.1]
    · rw [dite_eq_right h]
      have h1 : F.P.pm p i = none := by
        by_contra h2; exact h ⟨(p, i), rfl, h2⟩
      obtain ⟨e, he⟩ := (F.out _ _).1 h1
      have h3 := hL.en e
      rw [he] at h3
      simp only at h3
      rw [← he, hT.2, h3, g1 c e.val (by have := e.isLt; have := hL.le; omega)]
  have hLo : ∀ d, ¬ E.Inner d → ∀ c, c ∈ L d ↔ M d c = true := by
    intro d h c
    simp only [L, mem_filter, mem_univ, true_and]
    rw [dite_eq_right h]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro d
    ext c
    by_cases h : E.Inner d
    · obtain ⟨⟨p, i⟩, h1, h2⟩ := h
      obtain ⟨⟨q, j⟩, hq⟩ := Option.ne_none_iff_exists'.1 h2
      simp only at hq
      have h3 : G.mate d = E.d (q, j) := by rw [h1]; exact E.edge p i q j hq
      rw [h3, h1, hLp, hLp, hL.mate p i q j hq]
    · rw [hLo _ h, hLo _ (fun h' => h ((inner_mate_iff E d).1 h')), hM.mate d h]
  · intro d
    by_cases h : E.Inner d
    · obtain ⟨⟨p, i⟩, h1, h2⟩ := h
      obtain ⟨t, ht, h3⟩ := hL.inn p i h2
      rw [← g3 t ht, h1]
      congr 1
      ext c
      rw [hLp, h3]; simp
    · rw [← hM.card d h]
      congr 1
      ext c
      rw [hLo d h]; simp
  · intro v i j hij
    rw [Finset.disjoint_left]
    intro c hc hc'
    by_cases hv : v ∈ Set.range E.f
    · obtain ⟨p, rfl⟩ := hv
      have e1 : ∀ i, (E.f p, i) = E.d (p, (E.g p).symm i) := by intro i; simp [Patch.Emb.d]
      rw [e1, hLp] at hc hc'
      obtain ⟨i0, h0⟩ := (g2 c).one p
      exact hij ((E.g p).symm.injective (((h0 _).1 hc).trans ((h0 _).1 hc').symm))
    · have hn : ∀ i, ¬ E.Inner (v, i) := by
        rintro i ⟨x, h1, -⟩
        exact hv ⟨x.1, (congrArg Prod.fst h1).symm⟩
      rw [hLo _ (hn _)] at hc hc'
      obtain ⟨i0, h0⟩ := hM.vtx v hv c
      exact hij (((h0 _).1 hc).trans ((h0 _).1 hc').symm)

theorem exs_sound {C : Prm} {pos : Fin n → Fin 3 → ℕ} {m : ℕ} (hL : Lst F C pos m) : ∀ a i s, exs C a i s = true →
    ∀ j < a, Good F G (tab C.t (i + j)) := by
  intro a
  induction a with
  | zero => intro i s _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ a ih =>
    intro i s h j hj
    change fr (tab C.t i) (fun x => an (Nat.beq (Nat.land x mk6) mk6) (an (exw C 6 x (Nat.mod s 0x1000000000000) 0 0)
      (exs C a (Nat.succ i) (Nat.shiftRight s 48)))) = true at h
    rw [fr_eq, an_true, an_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases j with
    | zero => exact ⟨mk_of _ h1, ext_sound hL _ _ (mk_of _ h1) h2⟩
    | succ j => have := ih _ _ h3 j (by omega); rwa [Nat.succ_add_eq_add_succ] at this

theorem exr_sound {C : Prm} {pos : Fin n → Fin 3 → ℕ} {m : ℕ} (hL : Lst F C pos m) (hi : ℕ) : ∀ (l : List ℕ) (i : ℕ), exr C hi l i = true →
    (∀ j < i, Good F G (tab C.t j)) → ∀ j < hi, Good F G (tab C.t j) := by
  intro l
  induction l with
  | nil => intro i h hB j hj; exact hB j (lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h))
  | cons s l ih =>
    intro i h hB
    change an (exs C 16 i s) (fr (Nat.add i 16) (exr C hi l)) = true at h
    rw [an_true, fr_eq] at h
    refine ih _ h.2 ?_
    intro j hj
    by_cases h3 : j < i
    · exact hB j h3
    · have h4 : j < i + 16 := hj
      have := exs_sound (G := G) hL _ _ _ h.1 (j - i) (by omega)
      rwa [show i + (j - i) = j by omega] at this

end BFS
