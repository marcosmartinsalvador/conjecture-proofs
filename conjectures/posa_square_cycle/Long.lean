import conjectures.posa_square_cycle.Join

/-!
**Theorem B.** In a graph on `3k` points with least degree at least `2k`, one square cycle on more
than `2k` points gives a square cycle on all points, if the conjecture holds for fewer points.
Also: the sizes that are not divisible by 3 follow from the size before.
-/

namespace Posa

open Finset Classical

/-- the conjecture for `n` points, with cycles as functions -/
def Span (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
  (∀ v, 2 * n ≤ 3 * #{y | G.Adj v y}) → ∃ g, CycF G n g

theorem max_ex {P : ℕ → Prop} (h : ∃ n, P n) {b : ℕ} (hb : ∀ n, P n → n ≤ b) :
    ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
  obtain ⟨n, hn⟩ := h
  refine ⟨Nat.findGreatest P b, Nat.findGreatest_spec (hb n hn) hn, fun m hm => ?_⟩
  exact Nat.le_findGreatest (hb m hm) hm

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

theorem SqCyc.le_card {l : List V} (h : SqCyc G l) : l.length ≤ Fintype.card V := by
  rw [← List.toFinset_card_of_nodup h.nodup]; exact card_le_univ _

theorem CycF.surj (hC : CycF G c f) (h : Fintype.card V = c) (v : V) : ∃ t, f t = v := by
  have h1 := (hC.toList 0).nodup
  have h2 : (seg f 0 c).toFinset = univ := by
    apply eq_univ_of_card
    rw [List.toFinset_card_of_nodup h1]; simp [h]
  have h3 : v ∈ (seg f 0 c).toFinset := by rw [h2]; exact mem_univ v
  obtain ⟨t, -, -, ht⟩ := mem_seg.1 (List.mem_toFinset.1 h3)
  exact ⟨t, ht⟩

/-- an optimal square cycle, at least as long as a given one -/
theorem exists_opt {l : List V} (h : SqCyc G l) : ∃ c f, Opt G c f ∧ l.length ≤ c := by
  obtain ⟨c, ⟨l', hl', rfl⟩, hmax⟩ := max_ex (P := fun n => ∃ l, SqCyc G l ∧ l.length = n)
    ⟨_, l, h, rfl⟩ (b := Fintype.card V) (by rintro _ ⟨l, hl, rfl⟩; exact hl.le_card)
  set c := l'.length
  have hch : ∀ m g, chords G c m g ≤ c := fun m g => by
    unfold chords
    calc _ ≤ ∑ _t ∈ range c, 1 := sum_le_sum fun t _ => by split_ifs <;> omega
      _ = c := by simp
  obtain ⟨g, hg, -⟩ := hl'.toFun
  obtain ⟨n, ⟨f, hf, rfl⟩, hn⟩ := max_ex
    (P := fun n => ∃ f, CycF G c f ∧ chords G c 3 f * (c + 1) + chords G c 4 f = n)
    ⟨_, g, hg, rfl⟩ (b := c * (c + 1) + c) (by
      rintro _ ⟨f, -, rfl⟩
      have := Nat.mul_le_mul_right (c + 1) (hch 3 f)
      have := hch 4 f
      omega)
  refine ⟨c, f, ⟨hf, fun l hl => hmax _ ⟨l, hl, rfl⟩, fun g hg => ?_⟩, hmax _ ⟨l, h, rfl⟩⟩
  have h1 := hn _ ⟨g, hg, rfl⟩
  have h2 := hch 4 f
  have h3 := hch 4 g
  constructor
  · by_contra hcon
    have := Nat.mul_le_mul_right (c + 1) (show chords G c 3 f + 1 ≤ chords G c 3 g by omega)
    rw [add_mul] at this
    omega
  · intro e; rw [e] at h1; omega

end

/-- `S` with one more point, joined to all others -/
def cone {V : Type} (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Option S) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
  symm := ⟨fun a b h => by cases a <;> cases b <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun a h => by cases a <;> simp_all⟩

/-- **Square paths through dense sets**, from the conjecture for fewer points. -/
theorem path_of_span {V : Type} [Fintype V] {G : SimpleGraph V} (S : Finset V) (h2 : 2 ≤ #S)
    (IH : Span (#S + 1)) (hS : ∀ s ∈ S, 3 * mu G S s + 2 ≤ #S) :
    ∃ l : List V, SqP G l ∧ l.Nodup ∧ ∀ v, v ∈ l ↔ v ∈ S := by
  have hcard : Fintype.card (Option S) = #S + 1 := by simp
  obtain ⟨g, hg⟩ := IH (Option S) (cone G S) hcard (by
    intro v
    rw [card_filter, Fintype.sum_option]
    cases v with
    | none => simp [cone]; omega
    | some s =>
      have h1 := hS s.1 s.2
      have h3 := Ctx.mu_split (G := G) s.2
      have h4 : ∑ y : S, (if (cone G S).Adj (some s) (some y) then 1 else 0)
          = #{y ∈ S | G.Adj s.1 y} := by
        rw [card_filter, ← sum_coe_sort S]; rfl
      rw [h4]
      simp [cone]
      omega)
  obtain ⟨t, ht⟩ := hg.surj hcard none
  obtain ⟨s₀, hs₀⟩ := card_pos.1 (show 0 < #S by omega)
  set p : ℕ → V := fun i => match g (t + 1 + i) with
    | none => s₀
    | some s => s.1 with hp
  have hsome : ∀ i < #S, ∃ s : S, g (t + 1 + i) = some s ∧ p i = s.1 := by
    intro i hi
    have h1 : g (t + 1 + i) ≠ none := by
      rw [← ht]; exact (hg.inj _ _ (by omega) (by omega)).symm
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h1
    exact ⟨s, hs, by simp only [hp, hs]⟩
  have adj : ∀ i j, i < #S → j < #S → (cone G S).Adj (g (t + 1 + i)) (g (t + 1 + j)) →
      G.Adj (p i) (p j) := by
    intro i j hi hj h
    obtain ⟨s, e1, e2⟩ := hsome i hi
    obtain ⟨s', e3, e4⟩ := hsome j hj
    rw [e1, e3] at h
    rw [e2, e4]; exact h
  refine ⟨seg p 0 #S, ?_, ?_, ?_⟩
  · have key : ∀ m s, s + m ≤ #S → SqP G (seg p s m) := by
      intro m
      induction m with
      | zero => intro s _; simp [seg]
      | succ m ih =>
        intro s hs
        have := ih (s + 1) (by omega)
        rw [seg_succ]
        cases m with
        | zero => simp [seg]
        | succ m =>
          rw [seg_succ] at this ⊢
          cases m with
          | zero => simpa [seg] using adj s (s + 1) (by omega) (by omega) (hg.adj1 _)
          | succ m =>
            rw [seg_succ] at this ⊢
            exact ⟨adj _ _ (by omega) (by omega) (hg.adj1 _),
              adj _ _ (by omega) (by omega) (hg.adj2 _), this⟩
    exact key _ _ (by omega)
  · rw [seg]
    refine List.Nodup.map_on ?_ (List.nodup_range' (step := 1))
    intro i hi j hj hij
    simp only [List.mem_range'_1] at hi hj
    obtain ⟨s, e1, e2⟩ := hsome i (by omega)
    obtain ⟨s', e3, e4⟩ := hsome j (by omega)
    have : g (t + 1 + i) = g (t + 1 + j) := by
      rw [e1, e3, Subtype.ext (e2.symm.trans (hij.trans e4))]
    rcases lt_trichotomy i j with h | h | h
    · exact absurd this (hg.inj _ _ (by omega) (by omega))
    · exact h
    · exact absurd this.symm (hg.inj _ _ (by omega) (by omega))
  · intro v
    rw [mem_seg]
    constructor
    · rintro ⟨i, -, hi, rfl⟩
      obtain ⟨s, -, e2⟩ := hsome i (by omega)
      rw [e2]; exact s.2
    · intro hv
      obtain ⟨r, hr⟩ := hg.surj hcard (some ⟨v, hv⟩)
      -- the place of `v` after `t`
      have h1 : (r + (#S + 1) * (t + 1) - (t + 1)) % (#S + 1) < #S + 1 := Nat.mod_lt _ (by omega)
      set i := (r + (#S + 1) * (t + 1) - (t + 1)) % (#S + 1) with hi
      have h3 : (t + 1) ≤ (#S + 1) * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h4 : g (t + 1 + i) = some ⟨v, hv⟩ := by
        rw [← hr, ← hg.mod (t + 1 + i), ← hg.mod r, hi, Nat.add_mod_mod]
        congr 1
        rw [show t + 1 + (r + (#S + 1) * (t + 1) - (t + 1)) = r + (#S + 1) * (t + 1) by omega,
          Nat.add_mul_mod_self_left]
      have h5 : i < #S := by
        by_contra hcon
        have : t + 1 + i = t + (#S + 1) := by omega
        rw [this, hg.per, ht] at h4
        exact absurd h4 (by simp)
      exact ⟨i, by omega, by omega, by simp only [hp, h4]⟩

/-- the points left out by a square cycle -/
theorem card_out {V : Type*} [Fintype V] {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}
    (hC : CycF G c f) : c + #(univ.filter fun v => ∀ t, f t ≠ v) = Fintype.card V := by
  have h1 : (seg f 0 c).toFinset = univ.filter fun v => ¬ ∀ t, f t ≠ v := by
    ext v
    simp only [List.mem_toFinset, mem_seg, mem_filter, mem_univ, true_and, not_forall, not_not]
    have h3 := hC.three
    constructor
    · rintro ⟨t, -, -, h⟩; exact ⟨t, h⟩
    · rintro ⟨t, h⟩; exact ⟨t % c, by omega, by simpa using Nat.mod_lt t (by omega), by rw [hC.mod, h]⟩
  have h2 : #(seg f 0 c).toFinset = c := by
    rw [List.toFinset_card_of_nodup (hC.toList 0).nodup]; simp
  rw [h1] at h2
  rw [← card_univ, ← card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => ∀ t, f t ≠ v)]
  omega

/-- **Theorem B.** -/
theorem full_of_long {k : ℕ} (IH : ∀ m, 3 ≤ m → m < 3 * k → Span m) {V : Type} [Fintype V]
    (G : SimpleGraph V) (hV : Fintype.card V = 3 * k) (hmin : ∀ v, 2 * k ≤ #{y | G.Adj v y})
    {l : List V} (hl : SqCyc G l) (hlong : 2 * k < l.length) : ∃ g, CycF G (3 * k) g := by
  obtain ⟨c, f, hO, hlc⟩ := exists_opt hl
  have hcard := card_out hO.toCycF
  rw [hV] at hcard
  set H := univ.filter fun v => ∀ t, f t ≠ v with hH
  by_cases h0 : #H = 0
  · rw [h0, add_zero] at hcard
    exact ⟨f, hcard ▸ hO.toCycF⟩
  · refine (Ctx.false (G := G) (k := k) (c := c) (f := f) (H := H)
      ⟨hO, fun v => by simp [hH], hcard, by omega, by omega, hV, hmin, fun S h2 h3 hS => ?_⟩).elim
    exact path_of_span S h2 (IH _ (by omega) h3) hS

/-- **Sizes not divisible by 3** follow from the size before. -/
theorem span_step {n : ℕ} (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n + 1) (IH : Span n) : Span (n + 1) := by
  intro V _ G hV hmin
  have hdeg : ∀ v, 2 * n + 3 ≤ 3 * #{y | G.Adj v y} := fun v => by have := hmin v; omega
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- the graph without `x`
  obtain ⟨g, hg⟩ := IH {v : V // v ≠ x} (G.comap Subtype.val) (by
    rw [Fintype.card_subtype_compl, hV]; simp) (by
    intro v
    have h1 := hdeg v.1
    have h2 : #{y | G.Adj v.1 y} ≤ #{y : {v : V // v ≠ x} | (G.comap Subtype.val).Adj v y} + 1 := by
      have : ({y | G.Adj v.1 y} : Finset V) ⊆ insert x
          (({y : {v : V // v ≠ x} | (G.comap Subtype.val).Adj v y} : Finset _).image Subtype.val) := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        by_cases hyx : y = x
        · exact mem_insert.2 (Or.inl hyx)
        · exact mem_insert_of_mem (mem_image.2 ⟨⟨y, hyx⟩, by simpa using hy, rfl⟩)
      exact (card_le_card this).trans ((card_insert_le _ _).trans (by
        have := card_image_le (s := ({y : {v : V // v ≠ x} | (G.comap Subtype.val).Adj v y} : Finset _))
          (f := Subtype.val)
        omega))
    have h4 : 2 * n ≤ 3 * #{y : {v : V // v ≠ x} | (G.comap Subtype.val).Adj v y} := by omega
    convert h4)
  have hC : CycF G n (fun t => (g t).1) := ⟨hg.three, fun t => by simp only [hg.per],
    fun s t h1 h2 h => hg.inj s t h1 h2 (Subtype.ext h), fun t => hg.adj1 t, fun t => hg.adj2 t⟩
  obtain ⟨c, f, hO, hlc⟩ := exists_opt (hC.toList 0)
  rw [seg_length] at hlc
  have hcard := card_out hO.toCycF
  rw [hV] at hcard
  set H := univ.filter fun v => ∀ t, f t ≠ v with hH
  by_cases h0 : #H = 0
  · rw [h0, add_zero] at hcard
    exact ⟨f, hcard ▸ hO.toCycF⟩
  · exfalso
    obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #H by omega)
    have hy' : ∀ t, f t ≠ y := (mem_filter.1 hy).2
    have hb := hO.bound hy'
    have hd := hdeg y
    -- all neighbours of `y` are on the cycle
    have : #{v | G.Adj y v} ≤ deg G c f y := by
      have h1 : ({v | G.Adj y v} : Finset V) ⊆ ((range c).filter fun t => G.Adj y (f t)).image f := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        have hvH : v ∉ H := fun hvH => by
          have h2 := card_le_one.1 (show #H ≤ 1 by omega) v hvH y hy
          subst h2; exact G.loopless.irrefl _ hv
        simp only [hH, mem_filter, mem_univ, true_and, not_forall, not_not] at hvH
        obtain ⟨t, rfl⟩ := hvH
        have h3 := hO.three
        exact mem_image.2 ⟨t % c, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), by
          rw [hO.mod]; exact hv⟩, hO.mod t⟩
      refine (card_le_card h1).trans (card_image_le.trans ?_)
      rw [card_filter, deg]
      exact le_of_eq (sum_congr rfl fun t _ => rfl)
    omega

/-- **What is left of the conjecture**: in a graph on `3k` points with least degree at least `2k`
there is a square cycle on more than `2k` points, if the conjecture holds for fewer points. -/
theorem claim_of_long
    (A : ∀ k, 2 ≤ k → (∀ m, 3 ≤ m → m < 3 * k → Span m) → ∀ (V : Type) [Fintype V]
      (G : SimpleGraph V), Fintype.card V = 3 * k → (∀ v, 2 * k ≤ #{y | G.Adj v y}) →
      ∃ l, SqCyc G l ∧ 2 * k < l.length) : Claim := by
  have all : ∀ n, 3 ≤ n → Span n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h3 : 3 ∣ n
      · obtain ⟨k, rfl⟩ := h3
        intro V _ G hV hmin
        have hmin' : ∀ v, 2 * k ≤ #{y | G.Adj v y} := fun v => by have := hmin v; omega
        by_cases hk : 2 ≤ k
        · obtain ⟨l, hl, hlong⟩ := A k hk (fun m h1 h2 => ih m h2 h1) V G hV hmin'
          exact full_of_long (fun m h1 h2 => ih m h2 h1) G hV hmin' hl hlong
        · -- three points
          obtain rfl : k = 1 := by omega
          have hK : ∀ u v, u ≠ v → G.Adj u v := by
            intro u v huv
            by_contra hcon
            have h1 : ({y | G.Adj u y} : Finset V) ⊆ univ \ {u, v} := by
              intro y hy
              simp only [mem_filter, mem_univ, true_and] at hy
              simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
              exact ⟨fun h => G.loopless.irrefl _ (h ▸ hy), fun h => hcon (h ▸ hy)⟩
            have h2 := card_le_card h1
            have h4 := hmin' u
            have h5 := card_sdiff_add_card_eq_card (subset_univ ({u, v} : Finset V))
            rw [card_pair huv, card_univ, hV] at h5
            omega
          obtain ⟨a, b, d, hab, had, hbd, -⟩ := card_eq_three.1 (card_univ.trans hV)
          have : SqCyc G [a, b, d] := ⟨by simp [hab, had, hbd], by simp, by
            simp [hK _ _ hab, hK _ _ had, hK _ _ hbd, hK _ _ hab.symm, hK _ _ had.symm,
              hK _ _ hbd.symm]⟩
          obtain ⟨g, hg, -⟩ := this.toFun
          exact ⟨g, hg⟩
      · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have : 3 ≤ n := by
          by_contra h
          exact h3 ⟨1, by omega⟩
        exact span_step this h3 (ih n (by omega) this)
  intro V _ _ G _ h3 hdeg
  obtain ⟨g, hg⟩ := all _ h3 V G rfl (fun v => by
    have := hdeg v
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at this
    convert this)
  exact (hg.toList 0).contains (by simp)

end Posa
