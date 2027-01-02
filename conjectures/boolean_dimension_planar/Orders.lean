import conjectures.boolean_dimension_planar.Copies

/-!
From comparisons to linear orders, and the theorem.
-/

namespace BDP

open Classical

universe u

variable {α : Type u} {m n : ℕ} {R S : α → α → Prop}

/-- for different elements `R` is a Boolean function of `n` comparisons `g i x < g i y` -/
def Tst (n : ℕ) (R : α → α → Prop) : Prop :=
  ∃ (g : Fin n → α → ℤ) (Φ : (Fin n → Prop) → Prop), ∀ x y, x ≠ y → (R x y ↔ Φ fun i => g i x < g i y)

theorem Tst.congr (h : Tst n R) (e : ∀ x y, x ≠ y → (S x y ↔ R x y)) : Tst n S := by
  obtain ⟨g, Φ, h⟩ := h
  exact ⟨g, Φ, fun x y q => (e x y q).trans (h x y q)⟩

theorem Tst.of (g : α → ℤ) : Tst 1 (fun x y => g x < g y) :=
  ⟨fun _ => g, fun p => p 0, fun _ _ _ => Iff.rfl⟩

theorem Tst.not (h : Tst n R) : Tst n (fun x y => ¬ R x y) := by
  obtain ⟨g, Φ, h⟩ := h
  exact ⟨g, fun p => ¬ Φ p, fun x y q => not_congr (h x y q)⟩

theorem Tst.swap (h : Tst n R) : Tst n (fun x y => R y x) := by
  obtain ⟨g, Φ, h⟩ := h
  refine ⟨fun i x => - g i x, Φ, fun x y q => (h y x q.symm).trans ?_⟩
  have : (fun i => g i y < g i x) = fun i => - g i x < - g i y := by
    funext i; exact propext (by omega)
  exact iff_of_eq (congrArg Φ this)

theorem Tst.bin (op : Prop → Prop → Prop) (h : Tst m R) (k : Tst n S) :
    Tst (m + n) (fun x y => op (R x y) (S x y)) := by
  obtain ⟨g, Φ, h⟩ := h
  obtain ⟨g', Ψ, k⟩ := k
  refine ⟨Fin.append g g', fun p => op (Φ fun i => p (Fin.castAdd n i)) (Ψ fun i => p (Fin.natAdd m i)),
    fun x y q => ?_⟩
  simp only [Fin.append_left, Fin.append_right]
  rw [h x y q, k x y q]

/-- two disjoint roles: a comparison of `a x` with `b y` is a comparison of one function -/
theorem Cost.tst {p : α → Prop} {R : {x // p x} → {y // ¬ p y} → Prop} (h : Cost n R) :
    ∃ S : α → α → Prop, Tst n S ∧ ∀ x y, S x.1 y.1 ↔ R x y := by
  obtain ⟨Φ, a, b, h⟩ := h
  let g : Fin n → α → ℤ := fun i x => if q : p x then 2 * a i ⟨x, q⟩ + 1 else 2 * b i ⟨x, q⟩
  refine ⟨fun x y => Φ fun i => g i x < g i y, ⟨g, Φ, fun _ _ _ => Iff.rfl⟩, fun x y => ?_⟩
  rw [h x y]
  have : (fun i => g i x.1 < g i y.1) = fun i => a i x < b i y := by
    funext i
    have h1 : g i x.1 = 2 * a i x + 1 := dite_eq_left x.2
    have h2 : g i y.1 = 2 * b i y := dite_eq_right y.2
    rw [h1, h2]; exact propext (by omega)
  exact iff_of_eq (congrArg Φ this)

/-- two linear orders for every comparison -/
theorem Tst.orders [Finite α] (h : Tst n R) : ∃ (L : Fin (n + n) → LinearOrder α) (Φ : (Fin (n + n) → Prop) → Prop),
    ∀ x y : α, x ≠ y → (R x y ↔ Φ fun i => (L i).lt x y) := by
  haveI := Fintype.ofFinite α
  obtain ⟨g, Φ, h⟩ := h
  let e : α → ℤ := fun x => ((Fintype.equivFin α x : ℕ) : ℤ)
  have he : ∀ x y, e x = e y → x = y := fun x y q =>
    (Fintype.equivFin α).injective (Fin.ext (Int.ofNat_inj.1 q))
  have i1 : ∀ i, Function.Injective fun x => toLex (g i x, e x) := fun i x y q =>
    he x y (Prod.ext_iff.1 (toLex.injective q)).2
  have i2 : ∀ i, Function.Injective fun x => toLex (g i x, - e x) := fun i x y q =>
    he x y (neg_injective (Prod.ext_iff.1 (toLex.injective q)).2)
  let L1 : Fin n → LinearOrder α := fun i => LinearOrder.lift' (fun x => toLex (g i x, e x)) (i1 i)
  let L2 : Fin n → LinearOrder α := fun i => LinearOrder.lift' (fun x => toLex (g i x, - e x)) (i2 i)
  refine ⟨Fin.append L1 L2, fun p => Φ fun i => p (Fin.castAdd n i) ∧ p (Fin.natAdd n i), fun x y hne => ?_⟩
  rw [h x y hne]
  have hne' : e x ≠ e y := fun q => hne (he x y q)
  have : (fun i => g i x < g i y) = fun i => (Fin.append L1 L2 (Fin.castAdd n i)).lt x y ∧
      (Fin.append L1 L2 (Fin.natAdd n i)).lt x y := by
    funext i
    rw [Fin.append_left, Fin.append_right]
    have h1 : (L1 i).lt x y ↔ g i x < g i y ∨ g i x = g i y ∧ e x < e y := Prod.Lex.toLex_lt_toLex
    have h2 : (L2 i).lt x y ↔ g i x < g i y ∨ g i x = g i y ∧ - e x < - e y := Prod.Lex.toLex_lt_toLex
    rw [h1, h2]; exact propext (by omega)
  exact iff_of_eq (congrArg Φ this)

/-- the number of comparisons for one direction between layers -/
def nc : ℕ := 1 + 1 + 954

def nt : ℕ := 1 + (nc + nc) + (1 + 1 + (1 + 1 + (1 + 1 + 20 + (1 + 1 + 20))))

/-- **The theorem** for a plane map of the cover graph, with comparisons -/
theorem map_tst {α : Type u} [Fintype α] [PartialOrder α] (P0 : PMap α)
    (hP0 : P0.adj = fun a b : α => a ⋖ b ∨ b ⋖ a) : Tst nt (fun x y : α => x < y) := by
  obtain ⟨rt, lam, r1, H⟩ := exists_lam α
  have hrt : ∀ u v, P0.adj u v → rt u = rt v := by
    intro u v q; rw [hP0] at q
    rcases q with q | q
    · exact r1 _ _ q.le
    · exact (r1 _ _ q.le).symm
  have irr : ∀ v, ¬ P0.adj v v := by
    intro v q; rw [hP0] at q
    rcases q with q | q <;> exact lt_irrefl _ q.lt
  have D : Dig (P0.hub irr rt hrt) (GE rt lam) none := H.dig (by
    rintro (_ | u) (_ | v) q
    · exact q.elim
    · exact q
    · exact q.elim
    · show P0.adj u v
      rw [hP0]
      rcases q.2 with ⟨-, q⟩ | ⟨-, q⟩
      · exact Or.inr q
      · exact Or.inl q)
  -- one direction between layers
  have cr : ∀ {X Y : Type u} (a : X → α) (b : Y → α), Cost nc (fun (x : X) (y : Y) => lam (a x) = lam (b y) + 1 ∧
      ∃ t, Cn (GE rt lam) (Bf lam (lam (a x))) (some (a x)) t ∧ Reach (GE rt lam) t (some (b y))) :=
    fun a b => H.cost irr hrt D (fun u v q => by
      rw [hP0]
      rcases q.2 with ⟨-, q⟩ | ⟨-, q⟩
      · exact Or.inr q
      · exact Or.inl q) a b
  obtain ⟨S, s1, s2⟩ := ((cr (fun x : {x // Even (lam x)} => x.1) (fun y : {y // ¬ Even (lam y)} => y.1)).or
    (cr (fun y : {y // ¬ Even (lam y)} => y.1) (fun x : {x // Even (lam x)} => x.1)).swap).tst
  obtain ⟨f, hf⟩ := one_source _ D
  have R : Tst 20 (fun x y : α => Reach (GE rt lam) (some x) (some y)) :=
    ⟨fun i x => f i (some x), Phi, fun x y hne => by
      refine (hf (some x) (some y) (fun q => hne (by simpa using q))).trans ?_
      simp only [Nat.cast_lt]⟩
  let e : α → ℤ := fun x => ((Fintype.equivFin α x : ℕ) : ℤ)
  have he : ∀ x y, e x = e y → x = y := fun x y q =>
    (Fintype.equivFin α).injective (Fin.ext (Int.ofNat_inj.1 q))
  let p : α → ℤ := fun x => if Even (lam x) then 0 else 1
  let e' : α → ℤ := fun x => if Even (lam x) then e x else - e x
  let l : α → ℤ := fun x => lam x
  have ev : Tst (1 + 1) (fun x y => e x < e y ↔ e' x < e' y) := (Tst.of e).bin Iff (Tst.of e')
  refine (((Tst.of p).bin And s1).bin Or (((Tst.of p).not.bin And (Tst.of p).swap.not).bin And
    (((Tst.of l).not.bin And (Tst.of l).swap.not).bin And
      ((ev.bin And R.swap).bin Or (ev.not.bin And R))))).congr fun x y hne => ?_
  have hlt : x < y ↔ x ≤ y := ⟨le_of_lt, fun q => lt_of_le_of_ne q hne⟩
  rw [hlt]
  have hxy : e x ≠ e y := fun q => hne (he x y q)
  by_cases hx : Even (lam x) <;> by_cases hy : Even (lam y)
  · have px : p x = 0 := ite_eq_left hx
    have py : p y = 0 := ite_eq_left hy
    have ex : e' x = e x := ite_eq_left hx
    have ey : e' y = e y := ite_eq_left hy
    beta_reduce
    rw [px, py, ex, ey]
    by_cases q : lam x = lam y
    · rw [H.same q]
      have q' : l x = l y := congrArg Nat.cast q
      simp [hx, q']
    · refine iff_of_false (fun h => q ?_) (fun h => ?_)
      · have a1 := H.nx _ _ h
        have a2 := H.dn _ _ h hy
        rcases Nat.lt_or_ge (lam x) (lam y) with b | b
        · have : lam y = lam x + 1 := by omega
          rw [this, Nat.even_add_one] at hy; exact absurd hx hy
        · omega
      · have : (l x : ℤ) ≠ l y := fun w => q (Int.ofNat_inj.1 w)
        rcases h with h | ⟨-, ⟨h1, h2⟩, -⟩
        · exact absurd h.1 (by omega)
        · omega
  · have px : p x = 0 := ite_eq_left hx
    have py : p y = 1 := ite_eq_right hy
    beta_reduce
    rw [px, py]
    have h1 := s2 ⟨x, hx⟩ ⟨y, hy⟩
    simp only [] at h1
    rw [h1]
    by_cases q : lam x = lam y + 1
    · rw [← H.cross1 q hx]
      have : ¬ lam y = lam x + 1 := by omega
      refine ⟨fun h => Or.inl ⟨by omega, Or.inl ⟨q, h⟩⟩, fun h => ?_⟩
      rcases h with ⟨-, h | h⟩ | ⟨h, -⟩
      · exact h.2
      · exact absurd h.1 this
      · omega
    · by_cases q' : lam y = lam x + 1
      · rw [← H.cross2 q' hx]
        refine ⟨fun h => Or.inl ⟨by omega, Or.inr ⟨q', h⟩⟩, fun h => ?_⟩
        rcases h with ⟨-, h | h⟩ | ⟨h, -⟩
        · exact absurd h.1 q
        · exact h.2
        · omega
      · refine iff_of_false (fun h => ?_) (fun h => ?_)
        · have a1 := H.nx _ _ h
          have : lam x = lam y := by omega
          rw [this] at hx; exact hy hx
        · rcases h with ⟨-, h | h⟩ | ⟨h, -⟩
          · exact q h.1
          · exact q' h.1
          · omega
  · have px : p x = 1 := ite_eq_right hx
    have py : p y = 0 := ite_eq_left hy
    beta_reduce
    rw [px, py]
    refine iff_of_false (fun h => ?_) (fun h => ?_)
    · have a1 := H.dn _ _ h hy
      have a2 := H.up _ _ h hx
      have : lam x = lam y := by omega
      rw [this] at hx; exact hx hy
    · rcases h with h | h
      · exact absurd h.1 (by omega)
      · exact absurd h.1.2 (by omega)
  · have px : p x = 1 := ite_eq_right hx
    have py : p y = 1 := ite_eq_right hy
    have ex : e' x = - e x := ite_eq_right hx
    have ey : e' y = - e y := ite_eq_right hy
    beta_reduce
    rw [px, py, ex, ey]
    have hev : ¬ (e x < e y ↔ - e x < - e y) := by omega
    by_cases q : lam x = lam y
    · rw [H.same q]
      have q' : l x = l y := congrArg Nat.cast q
      simp only [hev, hx, q']
      simp
    · refine iff_of_false (fun h => q ?_) (fun h => ?_)
      · have a1 := H.nx _ _ h
        have a2 := H.up _ _ h hx
        rcases Nat.lt_or_ge (lam y) (lam x) with b | b
        · have : lam x = lam y + 1 := by omega
          rw [this, Nat.even_add_one, not_not] at hx; exact absurd hx hy
        · omega
      · have : (l x : ℤ) ≠ l y := fun w => q (Int.ofNat_inj.1 w)
        rcases h with h | ⟨-, ⟨h1, h2⟩, -⟩
        · exact absurd h.1 (by omega)
        · omega

/-- **The theorem** for a straight drawing of the cover graph, with comparisons -/
theorem planar_tst {α : Type u} [Fintype α] [PartialOrder α] {φ : α → ℝ × ℝ}
    (inj : Function.Injective φ) (h : Straight (fun a b : α => a ⋖ b ∨ b ⋖ a) φ) :
    Tst nt (fun x y : α => x < y) := by
  obtain ⟨P0, hP0⟩ := exists_pmap (fun a b => Or.symm) (fun a q => by
    rcases q with q | q <;> exact lt_irrefl _ q.lt) inj h
  exact map_tst P0 hP0

end BDP
