import Mathlib

/-! Section 1 of `PROOF.md`: oriented triangulated spheres and the counting of middle corners. -/

namespace PolyhedraGrid

open Finset Classical

/-- An oriented triangulated sphere on the finite set `V`: `T x y z` says that `x y z` is a triangle, seen
counterclockwise. -/
structure Sphere (V : Type) [Fintype V] where
  T : V → V → V → Prop
  cyc : ∀ {x y z}, T x y z → T y z x
  uniq : ∀ {x y z z'}, T x y z → T x y z' → z = z'
  irr : ∀ {x y z}, T x y z → x ≠ y
  back : ∀ {x y z}, T x y z → ∃ w, w ≠ z ∧ T y x w
  link : ∀ (x : V) (A : Set V), (∃ y z, y ∈ A ∧ T x y z) → (∀ y z, T x y z → y ∈ A → z ∈ A) →
    ∀ y z, T x y z → y ∈ A
  conn : ∀ A : Set V, A.Nonempty → (∀ x y z, T x y z → x ∈ A → y ∈ A) → ∀ x, x ∈ A
  count : Nat.card {t : V × V × V // T t.1 t.2.1 t.2.2} + 12 = 6 * Nat.card V

namespace Sphere

variable {V : Type} [Fintype V] (S : Sphere V)

/-- Neighbours. -/
def Adj (x y : V) : Prop := ∃ z, S.T x y z

variable {S}

theorem cyc' {x y z : V} (h : S.T x y z) : S.T z x y := S.cyc (S.cyc h)

theorem irr₂ {x y z : V} (h : S.T x y z) : y ≠ z := S.irr (S.cyc h)

theorem irr₃ {x y z : V} (h : S.T x y z) : z ≠ x := S.irr (cyc' h)

theorem uniq' {x y y' z : V} (h : S.T x y z) (h' : S.T x y' z) : y = y' :=
  S.uniq (cyc' h) (cyc' h')

theorem Adj.symm {x y : V} (h : S.Adj x y) : S.Adj y x := by
  obtain ⟨z, h⟩ := h; obtain ⟨w, -, h⟩ := S.back h; exact ⟨w, h⟩

theorem Adj.ne {x y : V} (h : S.Adj x y) : x ≠ y := by
  obtain ⟨z, h⟩ := h; exact S.irr h

theorem T.adj {x y z : V} (h : S.T x y z) : S.Adj x y := ⟨z, h⟩
theorem T.adj₂ {x y z : V} (h : S.T x y z) : S.Adj y z := ⟨x, S.cyc h⟩
theorem T.adj₃ {x y z : V} (h : S.T x y z) : S.Adj x z := Adj.symm ⟨y, cyc' h⟩

/-- the corner before `y` in the link of `x` -/
theorem Adj.pred {x y : V} (h : S.Adj x y) : ∃ w, S.T x w y := by
  obtain ⟨w, h⟩ := h.symm; exact ⟨w, S.cyc h⟩

variable (S)

/-- the pairs of consecutive link corners at `v`, the first lower and the second higher than `v` -/
noncomputable def s {α : Type*} [LinearOrder α] (r : V → α) (v : V) : ℕ :=
  #{p : V × V | S.T v p.1 p.2 ∧ r p.1 < r v ∧ r v < r p.2}

noncomputable def s' {α : Type*} [LinearOrder α] (r : V → α) (v : V) : ℕ :=
  #{p : V × V | S.T v p.1 p.2 ∧ r p.2 < r v ∧ r v < r p.1}

variable {S} {α : Type*} [LinearOrder α] {r : V → α}

theorem s_eq_s' (hr : Function.Injective r) (v : V) : S.s r v = S.s' r v := by
  have h1 : #{p : V × V | S.T v p.1 p.2 ∧ r p.1 < r v} = #{y | S.Adj v y ∧ r y < r v} := by
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨⟨_, hp.1⟩, hp.2⟩
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
      simp only [mem_filter, mem_univ, true_and] at hp hq h; subst h
      rw [S.uniq hp.1 hq.1]
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨⟨z, hz⟩, h⟩ := hy; exact ⟨(y, z), by simp [hz, h], rfl⟩
  have h2 : #{p : V × V | S.T v p.1 p.2 ∧ r p.2 < r v} = #{y | S.Adj v y ∧ r y < r v} := by
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨T.adj₃ hp.1, hp.2⟩
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
      simp only [mem_filter, mem_univ, true_and] at hp hq h; subst h
      rw [uniq' hp.1 hq.1]
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨h0, h⟩ := hy; obtain ⟨z, hz⟩ := h0.pred; exact ⟨(z, y), by simp [hz, h], rfl⟩
  have key : ∀ (f g : V × V → V), (∀ p, S.T v p.1 p.2 → g p ≠ v) →
      #{p : V × V | S.T v p.1 p.2 ∧ r (f p) < r v} =
      #{p : V × V | S.T v p.1 p.2 ∧ r (f p) < r v ∧ r v < r (g p)} +
      #{p : V × V | S.T v p.1 p.2 ∧ r (f p) < r v ∧ r (g p) < r v} := by
    intro f g hg
    rw [← card_union_of_disjoint]
    · congr 1; ext p; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨h, h'⟩
        rcases lt_or_gt_of_ne (hr.ne (hg p h)) with h3 | h3
        · exact Or.inr ⟨h, h', h3⟩
        · exact Or.inl ⟨h, h', h3⟩
      · rintro (⟨h, h', -⟩ | ⟨h, h', -⟩) <;> exact ⟨h, h'⟩
    · rw [disjoint_left]; intro p hp hq
      simp only [mem_filter, mem_univ, true_and] at hp hq
      exact lt_asymm hp.2.2 hq.2.2
  have k1 := key Prod.fst Prod.snd (fun p hp => irr₃ hp)
  have k2 := key Prod.snd Prod.fst (fun p hp => (S.irr hp).symm)
  have e : #{p : V × V | S.T v p.1 p.2 ∧ r p.1 < r v ∧ r p.2 < r v} =
      #{p : V × V | S.T v p.1 p.2 ∧ r p.2 < r v ∧ r p.1 < r v} := by
    congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; tauto
  unfold s s'
  omega

/-- (1.2): for every linear order the numbers `s v` add up to `n - 2`. -/
theorem sum_s (hr : Function.Injective r) : ∑ v, S.s r v + 2 = Fintype.card V := by
  let P : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2}
  have hP : #P + 12 = 6 * Fintype.card V := by
    have := S.count
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  let mid : V → V → V → Prop := fun x y z => (r y < r x ∧ r x < r z) ∨ (r z < r x ∧ r x < r y)
  let M0 : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2 ∧ mid t.1 t.2.1 t.2.2}
  let M1 : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2 ∧ mid t.2.1 t.2.2 t.1}
  let M2 : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2 ∧ mid t.2.2 t.1 t.2.1}
  have hM1 : #M1 = #M0 := by
    refine card_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_
    · intro t ht; simp only [M0, M1, mem_filter, mem_univ, true_and] at ht ⊢; exact ⟨S.cyc ht.1, ht.2⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; tauto
    · rintro ⟨a, b, c⟩ ht; simp only [M0, mem_filter, mem_univ, true_and] at ht
      exact ⟨(c, a, b), by simp only [M1, mem_filter, mem_univ, true_and]; exact ⟨cyc' ht.1, ht.2⟩, rfl⟩
  have hM2 : #M2 = #M0 := by
    refine card_bij (fun t _ => (t.2.2, t.1, t.2.1)) ?_ ?_ ?_
    · intro t ht; simp only [M0, M2, mem_filter, mem_univ, true_and] at ht ⊢; exact ⟨cyc' ht.1, ht.2⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; tauto
    · rintro ⟨a, b, c⟩ ht; simp only [M0, mem_filter, mem_univ, true_and] at ht
      exact ⟨(b, c, a), by simp only [M2, mem_filter, mem_univ, true_and]; exact ⟨S.cyc ht.1, ht.2⟩, rfl⟩
  have hsum : #P = #M0 + #M1 + #M2 := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1; ext ⟨a, b, c⟩
      simp only [P, M0, M1, M2, mid, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have h1 := hr.ne (S.irr h); have h2 := hr.ne (irr₂ h); have h3 := hr.ne (irr₃ h)
        rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
          rcases lt_or_gt_of_ne h3 with h3 | h3 <;> tauto
      · tauto
    · rw [disjoint_left]; rintro ⟨a, b, c⟩ h1 h2
      simp only [M0, M1, M2, mid, mem_filter, mem_univ, true_and, mem_union] at h1 h2
      rcases h1 with ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩ <;> rcases h2 with ⟨-, h2 | h2⟩ <;>
        (obtain ⟨_, _⟩ := h1; obtain ⟨_, _⟩ := h2; order)
    · rw [disjoint_left]; rintro ⟨a, b, c⟩ h1 h2
      simp only [M0, M1, mid, mem_filter, mem_univ, true_and] at h1 h2
      rcases h1 with ⟨-, h1 | h1⟩ <;> rcases h2 with ⟨-, h2 | h2⟩ <;>
        (obtain ⟨_, _⟩ := h1; obtain ⟨_, _⟩ := h2; order)
  have hM0 : #M0 = ∑ v, (S.s r v + S.s' r v) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    unfold s s'
    rw [← card_union_of_disjoint]
    · refine card_bij (fun t _ => t.2) ?_ ?_ ?_
      · rintro ⟨a, b, c⟩ ht
        simp only [M0, mid, mem_filter, mem_univ, true_and, mem_union] at ht ⊢
        obtain ⟨⟨h, h'⟩, rfl⟩ := ht; tauto
      · rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 h
        simp only [mem_filter] at h1 h2 h
        rw [Prod.mk.injEq]; exact ⟨h1.2.trans h2.2.symm, h⟩
      · rintro ⟨b, c⟩ h
        refine ⟨(v, b, c), ?_, rfl⟩
        simp only [M0, mid, mem_filter, mem_univ, true_and, mem_union] at h ⊢; tauto
    · rw [disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact lt_asymm h1.2.1 h2.2.2
  have : ∑ v, (S.s r v + S.s' r v) = 2 * ∑ v, S.s r v := by
    rw [mul_sum]; refine sum_congr rfl fun v _ => ?_; rw [← s_eq_s' hr v]; ring
  omega

/-- A corner with a lower and a higher neighbour is crossed. -/
theorem s_pos (hr : Function.Injective r) {v x y : V} (hx : S.Adj v x) (hxv : r x < r v)
    (hy : S.Adj v y) (hyv : r v < r y) : ∃ a b, S.T v a b ∧ r a < r v ∧ r v < r b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hx; obtain ⟨z', hz'⟩ := hy
  have := S.link v {y | r y < r v} ⟨x, z, hxv, hz⟩ (fun a b h ha =>
    lt_of_le_of_ne (hcon a b h ha) (hr.ne (irr₃ h))) y z' hz'
  exact lt_asymm hyv this

theorem one_le_s {v a b : V} (h : S.T v a b) (h1 : r a < r v) (h2 : r v < r b) : 1 ≤ S.s r v :=
  card_pos.2 ⟨(a, b), by simp [h, h1, h2]⟩

theorem s_eq_one_uniq {v a b a' b' : V} (h : S.s r v = 1) (h1 : S.T v a b ∧ r a < r v ∧ r v < r b)
    (h2 : S.T v a' b' ∧ r a' < r v ∧ r v < r b') : a = a' ∧ b = b' := by
  obtain ⟨p, hp⟩ := card_eq_one.1 h
  have e1 : (a, b) ∈ ({p} : Finset (V × V)) := hp ▸ (by simpa using h1)
  have e2 : (a', b') ∈ ({p} : Finset (V × V)) := hp ▸ (by simpa using h2)
  rw [mem_singleton] at e1 e2
  have := e1.trans e2.symm
  simpa using this

/-- If `s u = 1` then a lower neighbour `v` of `u` whose two link neighbours are higher is the only lower one. -/
theorem s_two (hr : Function.Injective r) {u v w w' x : V} (hs : S.s r u = 1) (h1 : S.T u v w)
    (h2 : S.T u w' v) (hv : r v < r u) (hw : r u < r w) (hw' : r u < r w') (hx : S.Adj u x)
    (hxu : r x < r u) : x = v := by
  by_contra hxv
  obtain ⟨z, hz⟩ := hx
  by_cases hcl : ∀ a b, S.T u a b → a ∈ {y | r y < r u ∧ y ≠ v} → b ∈ {y | r y < r u ∧ y ≠ v}
  · have := S.link u {y | r y < r u ∧ y ≠ v} ⟨x, z, ⟨hxu, hxv⟩, hz⟩ hcl w' v h2
    exact lt_asymm hw' this.1
  · push Not at hcl
    obtain ⟨a, b, hab, ⟨ha, hav⟩, hb⟩ := hcl
    have hbv : b ≠ v := by
      rintro rfl; rw [uniq' hab h2] at ha; exact lt_asymm hw' ha
    have hb' : r u < r b := by
      refine lt_of_le_of_ne (not_lt.1 fun h => hbv (by_contra fun h3 => hb ⟨h, h3⟩)) (hr.ne (irr₃ hab).symm)
    exact hav (s_eq_one_uniq hs ⟨hab, ha, hb'⟩ ⟨h1, hv, hw⟩).1

/-- If all inner corners have a lower and a higher neighbour, then `s = 1` at each of them, where the
outer corners are those of a triangle. -/
theorem s_eq_one_of_inner (hr : Function.Injective r) {a b c : V} (hT : S.T a b c)
    (h : ∀ v, v ≠ a → v ≠ b → v ≠ c → 1 ≤ S.s r v) : ∀ v, v ≠ a → v ≠ b → v ≠ c → S.s r v = 1 := by
  have hab := S.irr hT; have hbc := irr₂ hT; have hca := irr₃ hT
  have hsum := sum_s (S := S) hr
  -- the middle one of the three
  have hmid : 1 ≤ S.s r a + S.s r b + S.s r c := by
    have key : ∀ x y z, S.T x y z → (r y < r x ∧ r x < r z ∨ r z < r x ∧ r x < r y) → 1 ≤ S.s r x := by
      rintro x y z h (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact one_le_s h h1 h2
      · rw [s_eq_s' hr]; exact card_pos.2 ⟨(y, z), by simp [h, h1, h2]⟩
    have k1 := key a b c hT; have k2 := key b c a (S.cyc hT); have k3 := key c a b (cyc' hT)
    have h1 := hr.ne hab; have h2 := hr.ne hbc; have h3 := hr.ne hca
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne h3 with h3 | h3 <;> simp only [h1, h2, h3, true_and, true_or, or_true,
        forall_const] at k1 k2 k3 <;> first | omega | exact absurd (h1.trans h2) (lt_asymm h3)
  intro v hva hvb hvc
  let O : Finset V := {a, b, c}
  have hO : #O = 3 := by simp [O, hab, hbc, hca.symm]
  have h1 : ∑ v ∈ O, S.s r v = S.s r a + S.s r b + S.s r c := by
    simp only [O]; rw [sum_insert (by simp [hab, hca.symm]), sum_insert (by simp [hbc]), sum_singleton]; ring
  have h2 := sum_add_sum_compl O (S.s r)
  have hvO : v ∈ Oᶜ := by simp [O, hva, hvb, hvc]
  have h3 : ∀ w ∈ Oᶜ, 1 ≤ S.s r w := by
    intro w hw; simp only [O, mem_compl, mem_insert, mem_singleton, not_or] at hw
    exact h w hw.1 hw.2.1 hw.2.2
  have h4 := card_compl O
  have h5 : ∑ w ∈ Oᶜ.erase v, 1 ≤ ∑ w ∈ Oᶜ.erase v, S.s r w :=
    sum_le_sum fun w hw => h3 w (mem_of_mem_erase hw)
  have h6 := add_sum_erase Oᶜ (S.s r) hvO
  have h7 := card_erase_of_mem hvO
  have h8 := card_le_univ O
  have h9 := h3 v hvO
  simp only [sum_const, smul_eq_mul, mul_one] at h5
  have : 0 < #Oᶜ := card_pos.2 ⟨v, hvO⟩
  omega

end Sphere

end PolyhedraGrid
