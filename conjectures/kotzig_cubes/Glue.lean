import conjectures.kotzig_cubes.Label
import conjectures.kotzig_cubes.Hole
import conjectures.kotzig_cubes.Three

/-! Joining the pieces: a complete graph on `X` and on any number of copies of `Y`. -/

namespace Kotzig

/-- The complete graph on `X ⊕ Y` without the edges inside `X`. -/
def holed (X Y : Type) : SimpleGraph (X ⊕ Y) where
  Adj a b := a ≠ b ∧ (a.isRight ∨ b.isRight)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The piece in which an edge lies. -/
def piece {X Y : Type} {n : ℕ} : X ⊕ (Fin n × Y) → X ⊕ (Fin n × Y) → Option (Sym2 (Fin n))
  | .inl _, .inl _ => none
  | .inl _, .inr p => some s(p.1, p.1)
  | .inr p, .inl _ => some s(p.1, p.1)
  | .inr p, .inr q => some s(p.1, q.1)

theorem piece_comm {X Y : Type} {n : ℕ} (a b : X ⊕ (Fin n × Y)) : piece a b = piece b a := by
  rcases a with a | a <;> rcases b with b | b <;> simp [piece, Sym2.eq_swap]

theorem glue {d : ℕ} {X Y : Type} (hX : Dec d (⊤ : SimpleGraph X)) (hXY : Dec d (holed X Y))
    (hYY : Dec d (completeBipartiteGraph Y Y)) (n : ℕ) :
    Dec d (⊤ : SimpleGraph (X ⊕ (Fin n × Y))) := by
  let H : Option (Sym2 (Fin n)) → SimpleGraph (X ⊕ (Fin n × Y)) := fun s =>
    { Adj := fun a b => a ≠ b ∧ piece a b = s
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [piece_comm]; exact h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  refine Dec.union H ?_ (fun s a b h => h.1) (fun a b h => ⟨piece a b, ⟨h, rfl⟩, fun s h' => h'.2.symm⟩)
  rintro (_ | s)
  · refine (hX.map ⟨Sum.inl, Sum.inl_injective⟩).congr fun a b => ?_
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact ⟨fun h => hxy (Sum.inl.inj h), rfl⟩
    · rintro ⟨h1, h2⟩
      rcases a with a | a <;> rcases b with b | b <;> simp [piece] at h2
      exact ⟨a, b, fun h => h1 (by rw [h]), rfl, rfl⟩
  · induction s using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst hij
        have hf : Function.Injective (Sum.map id (Prod.mk i) : X ⊕ Y → X ⊕ (Fin n × Y)) :=
          Function.Injective.sumMap Function.injective_id (Prod.mk_right_injective i)
        refine (hXY.map ⟨_, hf⟩).congr fun a b => ?_
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          refine ⟨fun h => hxy.1 (hf h), ?_⟩
          have := hxy.2
          rcases x with x | x <;> rcases y with y | y <;> simp at this <;> rfl
        · rintro ⟨h1, h2⟩
          rcases a with a | ⟨k, a⟩ <;> rcases b with b | ⟨l, b⟩ <;> simp [piece] at h2
          · subst h2; exact ⟨.inl a, .inr b, ⟨by simp, by simp⟩, rfl, rfl⟩
          · subst h2; exact ⟨.inr a, .inl b, ⟨by simp, by simp⟩, rfl, rfl⟩
          · obtain ⟨rfl, rfl⟩ := h2
            exact ⟨.inr a, .inr b, ⟨fun h => h1 (by rw [Sum.inr.inj h]), by simp⟩, rfl, rfl⟩
      · have hf : Function.Injective (Sum.elim (fun y => Sum.inr (i, y)) (fun y => Sum.inr (j, y)) :
            Y ⊕ Y → X ⊕ (Fin n × Y)) := by
          rintro (x | x) (y | y) h <;> simp [hij, Ne.symm hij] at h <;> rw [h]
        refine (hYY.map ⟨_, hf⟩).congr fun a b => ?_
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          refine ⟨fun h => hxy.ne (hf h), ?_⟩
          rcases x with x | x <;> rcases y with y | y <;> simp at hxy
          · rfl
          · simp [piece, Sym2.eq_swap]
        · rintro ⟨h1, h2⟩
          rcases a with a | ⟨k, a⟩ <;> rcases b with b | ⟨l, b⟩ <;> simp [piece] at h2
          · rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
            · exact absurd (h.symm.trans h') hij
            · exact absurd (h'.symm.trans h) hij
          · rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
            · exact absurd (h.symm.trans h') hij
            · exact absurd (h'.symm.trans h) hij
          · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨.inl a, .inr b, by simp, rfl, rfl⟩
            · exact ⟨.inr a, .inl b, by simp, rfl, rfl⟩

theorem Dec.top_card {d : ℕ} {V V' : Type} [Fintype V] [Fintype V'] (h : Dec d (⊤ : SimpleGraph V))
    (hc : Fintype.card V = Fintype.card V') : Dec d (⊤ : SimpleGraph V') :=
  h.top (Fintype.equivOfCardEq hc)

theorem Dec.bip {d : ℕ} {A Y : Type} (h : Dec d (completeBipartiteGraph A A)) (f : A ≃ Y) :
    Dec d (completeBipartiteGraph Y Y) := by
  refine (h.map (Equiv.sumCongr f f).toEmbedding).congr fun a b => ?_
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    rcases x with x | x <;> rcases y with y | y <;> simp at hxy ⊢
  · intro hab
    refine ⟨(Equiv.sumCongr f f).symm a, (Equiv.sumCongr f f).symm b, ?_, by simp, by simp⟩
    rcases a with a | a <;> rcases b with b | b <;> simp at hab ⊢

/-- Dimension 1: every edge is a cube. -/
theorem dec_one (n : ℕ) : Dec 1 (⊤ : SimpleGraph (Fin n)) := by
  let φ : {p : Fin n × Fin n // p.1 < p.2} → W 1 → Fin n := fun p x =>
    if x 0 = 0 then p.1.1 else p.1.2
  have h01 : ∀ x : W 1, (x 0 = 0 ∧ (x + e 0 : W 1) 0 = 1) ∨ (x 0 = 1 ∧ (x + e 0 : W 1) 0 = 0) := by decide
  have hw : ∀ x y : W 1, x 0 = y 0 → x = y := by decide
  have h0 : ∀ p x, x 0 = 0 → φ p x = p.1.1 := fun p x h => by simp [φ, h]
  have h1 : ∀ p x, x 0 = 1 → φ p x = p.1.2 := fun p x h => by simp [φ, h]
  refine ⟨_, φ, ?_, ?_, ?_⟩
  · intro p x y h
    have hp := p.2.ne
    apply hw
    rcases zmod2 (x 0) with a | a <;> rcases zmod2 (y 0) with b | b
    · rw [a, b]
    · rw [h0 p x a, h1 p y b] at h; exact absurd h hp
    · rw [h1 p x a, h0 p y b] at h; exact absurd h.symm hp
    · rw [a, b]
  · intro p x i
    have hp := p.2.ne
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [SimpleGraph.top_adj]
    rcases h01 x with ⟨a, b⟩ | ⟨a, b⟩
    · rw [h0 p x a, h1 p _ b]; exact hp
    · rw [h1 p x a, h0 p _ b]; exact hp.symm
  · intro u v huv
    rw [SimpleGraph.top_adj] at huv
    have key : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, (∃ x i, φ p x = u ∧ φ p (x + e i) = v) ↔
        (p.1.1 = u ∧ p.1.2 = v) ∨ (p.1.1 = v ∧ p.1.2 = u) := by
      intro p
      constructor
      · rintro ⟨x, i, hx, hy⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rcases h01 x with ⟨a, b⟩ | ⟨a, b⟩
        · rw [h0 p x a] at hx; rw [h1 p _ b] at hy; exact Or.inl ⟨hx, hy⟩
        · rw [h1 p x a] at hx; rw [h0 p _ b] at hy; exact Or.inr ⟨hy, hx⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact ⟨fun _ => 0, 0, (h0 p (fun _ => 0) rfl).trans a, (h1 p _ (by decide)).trans b⟩
        · exact ⟨fun _ => 1, 0, (h1 p (fun _ => 1) rfl).trans b, (h0 p _ (by decide)).trans a⟩
    simp only [key]
    rcases lt_or_gt_of_ne huv with h | h
    · refine ⟨⟨(u, v), h⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨⟨a, b⟩, hab⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact absurd h (lt_asymm hab)
    · refine ⟨⟨(v, u), h⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨⟨a, b⟩, hab⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h (lt_asymm hab)
      · rfl

theorem card_low {d t : ℕ} [NeZero d] (ht : t ≤ d) :
    Fintype.card {x : ZMod d // x.val < t} = t := by
  rw [Fintype.card_subtype, Finset.card_filter]
  exact sum_tau ht

/-- `n` even, `d` odd and at least 5. -/
theorem dec_even {d r t : ℕ} (h : Par d r t) (h5 : 5 ≤ d) (m : ℕ) :
    Dec d (⊤ : SimpleGraph (Fin (2 ^ d * (t + d * m)))) := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero t := ⟨h.t0.ne'⟩
  have hX : Dec d (⊤ : SimpleGraph (W d × {x : ZMod d // x.val < t})) :=
    (dec_base h).top_card (by
      rw [Fintype.card_prod, Fintype.card_prod, card_low h.td.le, ZMod.card])
  have hXY : Dec d (holed (W d × {x : ZMod d // x.val < t}) (W d × ZMod d)) := by
    let E := Equiv.prodSumDistrib (W d) {x : ZMod d // x.val < t} (ZMod d)
    refine ((dec_hole h h5).map E.toEmbedding).congr fun a b => ?_
    rw [SimpleGraph.map_adj]
    have hE : ∀ x, (E x).isRight = x.2.isRight := by rintro ⟨x, y | y⟩ <;> rfl
    constructor
    · rintro ⟨x, y, ⟨h1, h2, -⟩, rfl, rfl⟩
      refine ⟨fun h => h1 (E.injective h), ?_⟩
      have := h2.1
      simp only [Equiv.toEmbedding_apply, hE]
      exact this
    · rintro ⟨h1, h2⟩
      have h3 : (E.symm a).2.isRight ∨ (E.symm b).2.isRight := by
        rw [← hE, ← hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h2
      have h4 : (E.symm a).2 = (E.symm b).2 → (E.symm a).1 + (E.symm b).1 ≠ 0 := by
        intro h5 h6
        have := eq_add_iff.1 h6
        rw [add_zero] at this
        exact h1 (E.symm.injective (Prod.ext this.symm h5))
      exact ⟨E.symm a, E.symm b, ⟨fun h => h1 (E.symm.injective h), ⟨h3, h4⟩,
        ⟨h3.symm, fun h => h4 h.symm⟩⟩, by simp, by simp⟩
  have hYY : Dec d (completeBipartiteGraph (W d × ZMod d) (W d × ZMod d)) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have : NeZero (2 * ((k + 1) * 2 ^ k)) := ⟨by positivity⟩
    refine (dec_bip k).bip (Fintype.equivOfCardEq ?_)
    rw [ZMod.card, Fintype.card_prod, ZMod.card]
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_succ]; ring
  refine (glue hX hXY hYY m).top_card ?_
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_low h.td.le,
    ZMod.card]
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- `n` even and `d = 3`. -/
theorem dec_even3 (m : ℕ) : Dec 3 (⊤ : SimpleGraph (Fin (2 ^ 3 * (2 + 3 * m)))) := by
  have h : Par 3 2 2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  have hX : Dec 3 (⊤ : SimpleGraph (Fin 16)) := (dec_base h).top_card (by
    rw [Fintype.card_prod, ZMod.card]; simp)
  have hXY : Dec 3 (holed (Fin 16) (Fin 24)) := by
    let E : Fin 16 ⊕ Fin 24 ≃ Fin 40 := finSumFinEquiv
    have hE : ∀ a, 16 ≤ (E a).val ↔ a.isRight := by
      rintro (a | a)
      · simp [E, finSumFinEquiv]
      · simp [E, finSumFinEquiv]
    refine (dec_hole3.map E.symm.toEmbedding).congr fun a b => ?_
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, ⟨h1, h2⟩, rfl, rfl⟩
      refine ⟨fun h => h1 (E.symm.injective h), ?_⟩
      rw [Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, ← hE, ← hE, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨E a, E b, ⟨fun h => h1 (E.injective h), ?_⟩, by simp, by simp⟩
      rw [hE, hE]; exact h2
  have hYY : Dec 3 (completeBipartiteGraph (Fin 24) (Fin 24)) :=
    (dec_bip 2).bip (ZMod.finEquiv 24).toEquiv.symm
  refine (glue hX hXY hYY m).top_card ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Kotzig
