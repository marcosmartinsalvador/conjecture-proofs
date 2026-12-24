import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import conjectures.kotzig_cubes.Statement

/-! Families of cubes given by maps, how to glue them, and the two divisibility conditions. -/

namespace Kotzig

/-- Words over the field with two elements. -/
abbrev W (d : ℕ) := Fin d → ZMod 2

/-- The `i`-th unit word. -/
abbrev e {d : ℕ} (i : Fin d) : W d := Pi.single i 1

theorem add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, zero_smul]
  simpa [add_smul] using h

theorem add_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x y : E) :
    x + y + y = x := by rw [add_assoc, add_self, add_zero]

theorem eq_add_iff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {x y z : E} :
    x + y = z ↔ y = x + z := by
  constructor
  · rintro rfl; rw [← add_assoc, add_self, zero_add]
  · rintro rfl; rw [← add_assoc, add_self, zero_add]

/-- The edges of `G` are split into copies of the `d`-cube, each given by a map. -/
def Dec (d : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type) (φ : ι → W d → V), (∀ j, Function.Injective (φ j)) ∧
    (∀ j x i, G.Adj (φ j x) (φ j (x + e i))) ∧
    ∀ u v, G.Adj u v → ∃! j, ∃ x i, φ j x = u ∧ φ j (x + e i) = v

theorem Dec.union {d : ℕ} {V J : Type} {G : SimpleGraph V} (H : J → SimpleGraph V)
    (h : ∀ j, Dec d (H j)) (hle : ∀ j u v, (H j).Adj u v → G.Adj u v)
    (hu : ∀ u v, G.Adj u v → ∃! j, (H j).Adj u v) : Dec d G := by
  choose ι φ h1 h2 h3 using h
  refine ⟨Σ j, ι j, fun p => φ p.1 p.2, fun p => h1 _ _, fun p x i => hle _ _ _ (h2 _ _ _ _), ?_⟩
  intro u v huv
  obtain ⟨j, hj, hj'⟩ := hu u v huv
  obtain ⟨k, hk, hk'⟩ := h3 j u v hj
  refine ⟨⟨j, k⟩, hk, ?_⟩
  rintro ⟨j2, k2⟩ ⟨x, i, hx, hy⟩
  have : j2 = j := hj' j2 (by
    have := h2 j2 k2 x i
    simp only at hx hy
    rwa [hx, hy] at this)
  subst this
  have : k2 = k := hk' k2 ⟨x, i, hx, hy⟩
  rw [this]

theorem Dec.map {d : ℕ} {V V' : Type} {G : SimpleGraph V} (h : Dec d G) (f : V ↪ V') :
    Dec d (G.map f) := by
  obtain ⟨ι, φ, h1, h2, h3⟩ := h
  refine ⟨ι, fun j x => f (φ j x), fun j => f.injective.comp (h1 j), fun j x i => ?_, ?_⟩
  · rw [SimpleGraph.map_adj]; exact ⟨_, _, h2 j x i, rfl, rfl⟩
  · intro u v huv
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    simpa using h3 a b hab

theorem Dec.congr {d : ℕ} {V : Type} {G H : SimpleGraph V} (h : Dec d G)
    (hGH : ∀ u v, G.Adj u v ↔ H.Adj u v) : Dec d H := by
  have : G = H := by ext u v; exact hGH u v
  exact this ▸ h

theorem Dec.top {d : ℕ} {V V' : Type} (h : Dec d (⊤ : SimpleGraph V)) (f : V ≃ V') :
    Dec d (⊤ : SimpleGraph V') := by
  refine (h.map f.toEmbedding).congr fun u v => ?_
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    simpa using hab
  · intro huv
    exact ⟨f.symm u, f.symm v, by simpa using huv, by simp, by simp⟩

/-- A family that covers every edge and has the right number of cubes covers it once. -/
theorem Dec.of_count {d : ℕ} {V ι : Type} [Finite V] [Finite ι] {G : SimpleGraph V}
    (φ : ι → W d → V) (h1 : ∀ j, Function.Injective (φ j))
    (h2 : ∀ j x i, G.Adj (φ j x) (φ j (x + e i)))
    (h3 : ∀ u v, G.Adj u v → ∃ j x i, φ j x = u ∧ φ j (x + e i) = v)
    (hc : Nat.card (ι × W d × Fin d) ≤ Nat.card {p : V × V // G.Adj p.1 p.2}) : Dec d G := by
  refine ⟨ι, φ, h1, h2, ?_⟩
  let T : ι × W d × Fin d → {p : V × V // G.Adj p.1 p.2} :=
    fun p => ⟨(φ p.1 p.2.1, φ p.1 (p.2.1 + e p.2.2)), h2 _ _ _⟩
  have hs : Function.Surjective T := by
    rintro ⟨⟨u, v⟩, huv⟩
    obtain ⟨j, x, i, rfl, rfl⟩ := h3 u v huv
    exact ⟨(j, x, i), rfl⟩
  have hb : Function.Bijective T := by
    have := Fintype.ofFinite (ι × W d × Fin d)
    have := Fintype.ofFinite {p : V × V // G.Adj p.1 p.2}
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hs, le_antisymm ?_ (Fintype.card_le_of_surjective T hs)⟩
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  intro u v huv
  obtain ⟨j, x, i, hx, hy⟩ := h3 u v huv
  refine ⟨j, ⟨x, i, hx, hy⟩, ?_⟩
  rintro j' ⟨x', i', hx', hy'⟩
  have : T (j', x', i') = T (j, x, i) := by
    apply Subtype.ext
    simp only [T, hx, hy, hx', hy']
  exact congrArg Prod.fst (hb.1 this)

/-! ### The two divisibility conditions -/

theorem add_e_ne {d : ℕ} (x : W d) (i : Fin d) : x + e i ≠ x := by
  intro h
  have := congrFun h i
  simp at this

theorem add_e_inj {d : ℕ} (x : W d) {i j : Fin d} (h : x + e i = x + e j) : i = j := by
  have := congrFun (add_left_cancel h) i
  by_contra hij
  simp [e, Pi.single_apply, hij] at this

theorem Dec.dvd_edges {d n : ℕ} (h : Dec d (⊤ : SimpleGraph (Fin n))) :
    d * 2 ^ d ∣ n * (n - 1) := by
  obtain ⟨ι, φ, h1, h2, h3⟩ := h
  let T : ι × W d × Fin d → {p : Fin n × Fin n // p.1 ≠ p.2} :=
    fun p => ⟨(φ p.1 p.2.1, φ p.1 (p.2.1 + e p.2.2)), h2 _ _ _⟩
  have hb : Function.Bijective T := by
    constructor
    · rintro ⟨j, x, i⟩ ⟨j', x', i'⟩ hT
      have h4 := congrArg Subtype.val hT
      simp only [T, Prod.mk.injEq] at h4
      obtain ⟨k, hk, hk'⟩ := h3 _ _ (h2 j x i)
      have e1 := hk' j ⟨x, i, rfl, rfl⟩
      have e2 := hk' j' ⟨x', i', h4.1.symm, h4.2.symm⟩
      subst e1; subst e2
      have e3 := h1 _ h4.1
      subst e3
      have e4 := add_e_inj _ (h1 _ h4.2)
      rw [e4]
    · rintro ⟨⟨u, v⟩, huv⟩
      obtain ⟨j, ⟨x, i, hx, hy⟩, -⟩ := h3 u v huv
      exact ⟨(j, x, i), Subtype.ext (Prod.ext hx hy)⟩
  have hc := Nat.card_congr (Equiv.ofBijective T hb)
  have h5 : Nat.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := Finset.offDiag_card (Finset.univ : Finset (Fin n))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub, mul_one, ← this]
    congr 1
    ext p; simp [Finset.mem_offDiag]
  rw [h5, Nat.card_prod, Nat.card_prod] at hc
  rw [← hc]
  refine ⟨Nat.card ι, ?_⟩
  simp [Nat.card_eq_fintype_card (α := W d), Nat.card_eq_fintype_card (α := Fin d)]
  ring

theorem Dec.dvd_degree {d n : ℕ} (hn : 1 ≤ n) (h : Dec d (⊤ : SimpleGraph (Fin n))) :
    d ∣ n - 1 := by
  obtain ⟨ι, φ, h1, h2, h3⟩ := h
  let u : Fin n := ⟨0, hn⟩
  let J := {p : ι × W d // φ p.1 p.2 = u}
  let T : J × Fin d → {v : Fin n // v ≠ u} :=
    fun p => ⟨φ p.1.1.1 (p.1.1.2 + e p.2), by
      have := h2 p.1.1.1 p.1.1.2 p.2
      rw [p.1.2] at this
      exact (SimpleGraph.Adj.ne this).symm⟩
  have hb : Function.Bijective T := by
    constructor
    · rintro ⟨⟨⟨j, x⟩, hx⟩, i⟩ ⟨⟨⟨j', x'⟩, hx'⟩, i'⟩ hT
      have h4 := congrArg Subtype.val hT
      simp only [T] at h4 hx hx'
      obtain ⟨k, hk, hk'⟩ := h3 _ _ (h2 j x i)
      have e1 := hk' j ⟨x, i, rfl, rfl⟩
      have e2 := hk' j' ⟨x', i', hx'.trans hx.symm, h4.symm⟩
      subst e1; subst e2
      have e3 := h1 _ (hx.trans hx'.symm)
      subst e3
      have e4 := add_e_inj _ (h1 _ h4)
      rw [e4]
    · rintro ⟨v, hv⟩
      obtain ⟨j, ⟨x, i, hx, hy⟩, -⟩ := h3 u v (Ne.symm hv)
      exact ⟨(⟨(j, x), hx⟩, i), Subtype.ext hy⟩
  have hc := Nat.card_congr (Equiv.ofBijective T hb)
  have h5 : Nat.card {v : Fin n // v ≠ u} = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  rw [h5, Nat.card_prod] at hc
  rw [← hc]
  exact ⟨Nat.card J, by simp [mul_comm]⟩

theorem Dec.le_card {d n : ℕ} (hn : 2 ≤ n) (h : Dec d (⊤ : SimpleGraph (Fin n))) :
    2 ^ d ≤ n := by
  obtain ⟨ι, φ, h1, h2, h3⟩ := h
  obtain ⟨j, -⟩ := h3 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  simpa using Fintype.card_le_of_injective _ (h1 j)

/-! ### From maps to subgraphs and back -/

/-- Bits as elements of the field with two elements. -/
def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z = 1
  left_inv := by decide
  right_inv := by decide

theorem cube_adj {d : ℕ} (x y : Fin d → Bool) :
    (cube d).Adj x y ↔ ∃ i, (fun k => bit (y k)) = (fun k => bit (x k)) + e i := by
  change hammingDist x y = 1 ↔ _
  rw [hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun k => ?_⟩
    have hk := Finset.ext_iff.1 hi k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk
    by_cases hki : k = i
    · subst hki
      have h1 : x k ≠ y k := hk.2 rfl
      simp only [Pi.add_apply, e, Pi.single_eq_same]
      revert h1
      cases x k <;> cases y k <;> decide
    · have h1 : x k = y k := by by_contra h; exact hki (hk.1 h)
      simp [e, hki, h1]
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hk := congrFun hi k
    simp only [Pi.add_apply] at hk
    by_cases hki : k = i
    · subst hki
      simp only [e, Pi.single_eq_same] at hk
      simp only [ne_eq, iff_true]
      intro h
      rw [h] at hk
      simp at hk
    · simp only [e, ne_eq, hki, not_false_eq_true, Pi.single_eq_of_ne, add_zero] at hk
      simp only [hki, iff_false, ne_eq, not_not]
      exact (bit.injective hk).symm

/-- The change of alphabet on words. -/
def word (d : ℕ) : (Fin d → Bool) ≃ W d := Equiv.piCongrRight fun _ => bit

theorem cubesSplit_iff {d n : ℕ} (hd : 1 ≤ d) :
    CubesSplit d n ↔ Dec d (⊤ : SimpleGraph (Fin n)) := by
  have hadj : ∀ x y, (cube d).Adj x y ↔ ∃ i, word d y = word d x + e i := cube_adj
  constructor
  · rintro ⟨C, hC, hu⟩
    have f : ∀ H : C, H.1.coe ≃g cube d := fun H => (hC H.1 H.2).some
    refine ⟨C, fun H x => ((f H).symm ((word d).symm x)).1, ?_, ?_, ?_⟩
    · intro H x y hxy
      exact (word d).symm.injective ((f H).symm.injective (Subtype.ext hxy))
    · intro H x i
      have h1 : (cube d).Adj ((word d).symm x) ((word d).symm (x + e i)) := by
        rw [hadj]; exact ⟨i, by simp⟩
      have h2 := (f H).symm.map_rel_iff.2 h1
      exact H.1.adj_sub h2
    · have key : ∀ (H : C) (u v : Fin n), H.1.Adj u v ↔
          ∃ x i, ((f H).symm ((word d).symm x)).1 = u ∧
            ((f H).symm ((word d).symm (x + e i))).1 = v := by
        intro H u v
        constructor
        · intro huv
          let a : H.1.verts := ⟨u, H.1.edge_vert huv⟩
          let b : H.1.verts := ⟨v, H.1.edge_vert huv.symm⟩
          have h1 : H.1.coe.Adj a b := huv
          have h2 := (f H).map_rel_iff.2 h1
          rw [hadj] at h2
          obtain ⟨i, hi⟩ := h2
          refine ⟨word d (f H a), i, by simp [a], ?_⟩
          rw [← hi]; simp [b]
        · rintro ⟨x, i, rfl, rfl⟩
          have h1 : (cube d).Adj ((word d).symm x) ((word d).symm (x + e i)) := by
            rw [hadj]; exact ⟨i, by simp⟩
          exact (f H).symm.map_rel_iff.2 h1
      intro u v huv
      obtain ⟨H, ⟨hH, hH2⟩, hH3⟩ := hu s(u, v) huv
      refine ⟨⟨H, hH⟩, (key ⟨H, hH⟩ u v).1 hH2, ?_⟩
      rintro ⟨H', hH'⟩ h'
      exact Subtype.ext (hH3 H' ⟨hH', (key ⟨H', hH'⟩ u v).2 h'⟩)
  · rintro ⟨ι, φ, h1, h2, h3⟩
    let S : ι → (⊤ : SimpleGraph (Fin n)).Subgraph := fun j =>
      { verts := Set.range (φ j)
        Adj := fun u v => ∃ x i, φ j x = u ∧ φ j (x + e i) = v
        adj_sub := by rintro u v ⟨x, i, rfl, rfl⟩; exact h2 j x i
        edge_vert := by rintro u v ⟨x, i, rfl, rfl⟩; exact ⟨x, rfl⟩
        symm := ⟨by
          rintro u v ⟨x, i, rfl, rfl⟩
          exact ⟨x + e i, i, rfl, by rw [add_add_self]⟩⟩ }
    refine ⟨Set.range S, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      let E : (Fin d → Bool) ≃ (S j).verts :=
        (word d).trans (Equiv.ofInjective (φ j) (h1 j))
      refine ⟨RelIso.symm ⟨E, ?_⟩⟩
      intro x y
      rw [hadj]
      change (∃ x' i, φ j x' = φ j (word d x) ∧ φ j (x' + e i) = φ j (word d y)) ↔ _
      constructor
      · rintro ⟨x', i, hx, hy⟩
        have := h1 j hx; subst this
        exact ⟨i, (h1 j hy).symm⟩
      · rintro ⟨i, hi⟩
        exact ⟨word d x, i, rfl, by rw [hi]⟩
    · intro s
      induction s using Sym2.ind with
      | _ u v =>
        intro huv
        obtain ⟨j, hj, hj'⟩ := h3 u v huv
        refine ⟨S j, ⟨⟨j, rfl⟩, hj⟩, ?_⟩
        rintro _ ⟨⟨k, rfl⟩, hk⟩
        rw [hj' k hk]

end Kotzig
