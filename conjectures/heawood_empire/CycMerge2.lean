import conjectures.heawood_empire.CycMerge

/-!
# Glued borders: the countries that are left
-/

open Function

namespace HeawoodEmpire
namespace Cyc
open TubeTab
variable {n : ℕ} {S : Type} (E : Cyc n S)

theorem twoMm [NeZero n] [Fintype S] {m : ℕ} {K : Type} (k : S → K) (hk : ∀ s, k (E.nx s) = k s)
    (htw : ∀ s, E.tw s = false)
    (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (kap : S → Fin (m + 1)) (hv : ∀ s, kap (E.g s) = kap (E.nx s)) (hsur : Surjective kap)
    (hsep : ∀ G : S → Prop, (∀ s, G (E.g s) = G (E.nx s)) → ∀ s s', kap s = kap s' → G s = G s')
    {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (f : ι → ZMod n × S) (a b : κ → ZMod n × S)
    (s : κ → Fin 3) (w e : μ → ZMod n × S)
    (hf : Injective fun p : ι × Bool => E.tri k (if p.2 then E.rv (f p.1) else f p.1))
    (ht : Injective fun p : κ × Bool => E.tri k (if p.2 then b p.1 else a p.1))
    (hd : ∀ i j, E.tri k (f i) ≠ E.tri k (a j) ∧ E.tri k (f i) ≠ E.tri k (b j) ∧
      E.tri k (E.rv (f i)) ≠ E.tri k (a j) ∧ E.tri k (E.rv (f i)) ≠ E.tri k (b j))
    (hw : Injective fun p : μ × Fin 3 => E.tri k (![w p.1, E.rv (w p.1), e p.1] p.2))
    (hwf : ∀ i j l, E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (f j) ∧
      E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (E.rv (f j)))
    (hwt : ∀ i j l, E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (a j) ∧
      E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (b j))
    (hiw : Injective fun p : μ × Fin 4 => (![((e p.1).1, kap (e p.1).2), (E.tipA (w p.1), kap (E.nx (E.nx (w p.1).2))),
      ((e p.1).1 + E.c (e p.1).2, kap (E.g (e p.1).2)),
      (E.tipB (w p.1), kap (E.nx (E.nx (E.g (w p.1).2))))] p.2 : ZMod n × Fin (m + 1)))
    (h0 : ∀ i, (e i).1 = E.tipA (w i) ∧ (e i).1 + E.c (e i).2 = E.tipB (w i))
    (hcov : ∀ x, ∃ i, x = (e i).1 ∨ x = (e i).1 + E.c (e i).2)
    (src : ∀ i, E.MadeM f a b s w e (f i).1 ((f i).1 + E.c (f i).2))
    (srw : ∀ i, E.MadeM f a b s w e (w i).1 ((w i).1 + E.c (w i).2))
    (cov : ∀ x y, x ≠ y → (∃ s, E.c s = y - x) ∨ (∃ s, E.c s = x - y) ∨ E.MadeM f a b s w e x y) :
    Tq (n * Fintype.card S + 12 * Fintype.card κ) m n (n * (m + 1) - 2 * Fintype.card μ) := by
  classical
  let V := ZMod n × Fin (m + 1)
  let rem : μ × Bool → V := fun p => if p.2 then (E.tipB (w p.1), kap (E.nx (E.nx (E.g (w p.1).2))))
    else (E.tipA (w p.1), kap (E.nx (E.nx (w p.1).2)))
  let bas : μ × Bool → V := fun p => if p.2 then ((e p.1).1 + E.c (e p.1).2, kap (E.g (e p.1).2))
    else ((e p.1).1, kap (e p.1).2)
  have q1 : ∀ i j l l', (![((e i).1, kap (e i).2), (E.tipA (w i), kap (E.nx (E.nx (w i).2))),
      ((e i).1 + E.c (e i).2, kap (E.g (e i).2)),
      (E.tipB (w i), kap (E.nx (E.nx (E.g (w i).2))))] l : V) = ![((e j).1, kap (e j).2), (E.tipA (w j), kap (E.nx (E.nx (w j).2))),
      ((e j).1 + E.c (e j).2, kap (E.g (e j).2)),
      (E.tipB (w j), kap (E.nx (E.nx (E.g (w j).2))))] l' → i = j ∧ l = l' := fun i j l l' h => by
    have := @hiw (i, l) (j, l') h
    simpa using this
  have rinj : Injective rem := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    cases x <;> cases y
    · rw [(q1 i j 1 1 h).1]
    · exact absurd (q1 i j 1 3 h).2 (by decide)
    · exact absurd (q1 i j 3 1 h).2 (by decide)
    · rw [(q1 i j 3 3 h).1]
  have binj : Injective bas := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    cases x <;> cases y
    · rw [(q1 i j 0 0 h).1]
    · exact absurd (q1 i j 0 2 h).2 (by decide)
    · exact absurd (q1 i j 2 0 h).2 (by decide)
    · rw [(q1 i j 2 2 h).1]
  have br : ∀ p q, bas p ≠ rem q := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    cases x <;> cases y
    · exact absurd (q1 i j 0 1 h).2 (by decide)
    · exact absurd (q1 i j 0 3 h).2 (by decide)
    · exact absurd (q1 i j 2 1 h).2 (by decide)
    · exact absurd (q1 i j 2 3 h).2 (by decide)
  have b1 : ∀ p, (bas p).1 = (rem p).1 := by
    rintro ⟨i, x⟩
    cases x
    · exact (h0 i).1
    · exact (h0 i).2
  let L := {p : V // p ∉ Set.range rem}
  let π : V → L := fun p => if h : ∃ q, rem q = p then ⟨bas h.choose, fun ⟨q, hq⟩ => br _ _ hq.symm⟩ else ⟨p, h⟩
  have p1 : ∀ q, (π (rem q)).1 = bas q := fun q => by
    have h : ∃ q', rem q' = rem q := ⟨q, rfl⟩
    simp only [π, h, dite_true]
    rw [rinj h.choose_spec]
  have p2 : ∀ p, (∀ q, rem q ≠ p) → (π p).1 = p := fun p h => by
    simp only [π]; rw [dite_eq_right (by push Not; exact h)]
  have pb : ∀ q, (π (bas q)).1 = bas q := fun q => p2 _ fun q' h => br _ _ h.symm
  have hcard : Fintype.card L = n * (m + 1) - 2 * Fintype.card μ := by
    have h1 : Fintype.card L = Fintype.card V - Fintype.card (Set.range rem) := Fintype.card_compl_set (Set.range rem)
    rw [h1, Set.card_range_of_injective rinj]
    simp [V, ZMod.card, mul_comm]
  rw [← hcard]
  refine E.twoM (m := m) k hk htw hconn kap hv hsur hsep f a b s w e hf ht hd hw hwf hwt hiw π ?_ (fun l => l.1.1) ?_ ?_ ?_ ?_
    src srw cov
  · rintro ⟨p, hp⟩
    exact ⟨p, Subtype.ext (p2 p fun q hq => hp ⟨q, hq⟩)⟩
  · intro x
    by_cases h : ∃ q, rem q = x
    · obtain ⟨q, rfl⟩ := h
      rw [p1, b1]
    · rw [p2 x (by push Not at h; exact h)]
  · intro x
    obtain ⟨q, hq⟩ : ∃ q, (rem q).1 = x := by
      obtain ⟨i, h | h⟩ := hcov x
      · exact ⟨(i, false), by rw [h, (h0 i).1]; rfl⟩
      · exact ⟨(i, true), by rw [h, (h0 i).2]; rfl⟩
    let φ : {l : L // l.1.1 = x} → {c : Fin (m + 1) // c ≠ (rem q).2} := fun l => ⟨l.1.1.2, fun h =>
      l.1.2 ⟨q, (Prod.ext (l.2.trans hq.symm) h).symm⟩⟩
    have hφ : Injective φ := fun l l' h => Subtype.ext (Subtype.ext (Prod.ext (l.2.trans l'.2.symm) (congrArg Subtype.val h)))
    refine (Nat.card_le_card_of_injective φ hφ).trans ?_
    simp
  · intro i
    constructor
    · apply Subtype.ext
      exact (pb (i, false)).trans (p1 (i, false)).symm
    · apply Subtype.ext
      exact (pb (i, true)).trans (p1 (i, true)).symm
  · intro x y h
    have h := congrArg Subtype.val h
    by_cases hx : ∃ q, rem q = x <;> by_cases hy : ∃ q, rem q = y
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hy
      rw [p1, p1] at h
      rw [binj h]; exact .inl rfl
    · obtain ⟨⟨i, c⟩, rfl⟩ := hx
      rw [p1, p2 y (by push Not at hy; exact hy)] at h
      cases c
      · exact .inr ⟨i, .inr (.inl ⟨h.symm, rfl⟩)⟩
      · exact .inr ⟨i, .inr (.inr (.inr ⟨h.symm, rfl⟩))⟩
    · obtain ⟨⟨i, c⟩, rfl⟩ := hy
      rw [p1, p2 x (by push Not at hx; exact hx)] at h
      cases c
      · exact .inr ⟨i, .inl ⟨h, rfl⟩⟩
      · exact .inr ⟨i, .inr (.inr (.inl ⟨h, rfl⟩))⟩
    · rw [p2 x (by push Not at hx; exact hx), p2 y (by push Not at hy; exact hy)] at h
      exact .inl h

end Cyc
end HeawoodEmpire
