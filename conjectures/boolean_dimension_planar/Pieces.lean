import conjectures.boolean_dimension_planar.Layer

/-!
PROOF.md, part B: the part W_3 of (B3), by the forest of pieces, and (B3) itself.
-/

namespace BDP

open Finset

universe u

variable {V : Type u} [Fintype V] {l m f : V → ℤ}

/-- `S` is connected: what holds for `r` and is passed on along edges inside `S` holds on `S`. -/
def Conn (l m f : V → ℤ) (S : V → Prop) (r : V) : Prop :=
  ∀ T : V → Prop, T r → (∀ a b, S a → S b → T a → Adj l m f a b → T b) → ∀ s, S s → T s

/-- (iii): no nonzero set of pieces is even in all classes. -/
theorem even_zero (F : Fam l m f) (S : V → Prop) (r : V) (hS : Conn l m f S r)
    {P Q : Type u} [DecidableEq P] [DecidableEq Q]
    (p : {z // z ∈ pts l m f S} → P) (q : {z // z ∈ pts l m f S} → Q)
    (h1 : ∀ x y, p x = p y → ∀ s, S s → m s ≤ x.1 → x.1 < f s → m s ≤ y.1 ∧ y.1 < f s)
    (h2 : ∀ x y, q x = q y → ∀ v, S v → l v ≤ x.1 → x.1 < m v → l v ≤ y.1 ∧ y.1 < m v)
    (h3 : ∀ x y, q x = q y → ∀ s v, S s → S v → E l m f s v → f s ≤ x.1 → x.1 < m v →
      f s ≤ y.1 ∧ y.1 < m v)
    (x : {z // z ∈ pts l m f S} → ZMod 2)
    (hp : ∀ a, ∑ b with p b = a, x b = 0) (hq : ∀ a, ∑ b with q b = a, x b = 0) :
    ∀ b, x b = 0 := by
  classical
  let N : ℤ → ZMod 2 := fun t => ∑ b with b.1 < t, x b
  have split : ∀ a b : ℤ, a ≤ b → N b = N a + ∑ c with (a ≤ c.1 ∧ c.1 < b), x c := by
    intro a b hab
    simp only [N]
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro c hc hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
      omega
  have n1 : ∀ s, S s → N (f s) = N (m s) := by
    intro s hs
    rw [split (m s) (f s) (F.mf s).le, sum_classes p x hp, add_zero]
    intro b b' hb hT
    exact h1 b b' hb s hs hT.1 hT.2
  have n2 : ∀ s, S s → N (m s) = N (l s) := by
    intro s hs
    rw [split (l s) (m s) (F.lm s).le, sum_classes q x hq, add_zero]
    intro b b' hb hT
    exact h2 b b' hb s hs hT.1 hT.2
  have n3 : ∀ s v, S s → S v → E l m f s v → N (m v) = N (f s) := by
    intro s v hs hv e
    rw [split (f s) (m v) e.2.2.le, sum_classes q x hq, add_zero]
    intro b b' hb hT
    exact h3 b b' hb s v hs hv e hT.1 hT.2
  have n4 : ∀ s, S s → N (m s) = N (m r) := by
    apply hS (fun v => N (m v) = N (m r)) rfl
    intro a b ha hb hT hab
    rcases hab with e | e
    · rw [n3 a b ha hb e, n1 a ha, hT]
    · rw [← n1 b hb, ← n3 b a hb ha e, hT]
  have n5 : ∀ z ∈ pts l m f S, N z = N (m r) := by
    intro z hz
    obtain ⟨s, hs, rfl | rfl | rfl⟩ := (mem_pts S z).1 hz
    · rw [← n2 s hs, n4 s hs]
    · exact n4 s hs
    · rw [n1 s hs, n4 s hs]
  have n6 : ∀ b : {z // z ∈ pts l m f S}, (∃ z ∈ pts l m f S, b.1 < z) → x b = 0 := by
    intro b hb
    let T := (pts l m f S).filter (b.1 < ·)
    have hT : T.Nonempty := by
      obtain ⟨z, hz, hbz⟩ := hb
      exact ⟨z, Finset.mem_filter.2 ⟨hz, hbz⟩⟩
    have t1 := Finset.mem_filter.1 (T.min'_mem hT)
    have t2 := split b.1 (T.min' hT) t1.2.le
    rw [n5 _ t1.1, n5 _ b.2] at t2
    have t3 : (univ.filter (fun c : {z // z ∈ pts l m f S} => b.1 ≤ c.1 ∧ c.1 < T.min' hT)) = {b} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h4, h5⟩
        by_contra h6
        have h7 : b.1 ≠ c.1 := fun h => h6 (Subtype.ext h.symm)
        have := T.min'_le c.1 (Finset.mem_filter.2 ⟨c.2, by omega⟩)
        omega
      · rintro rfl
        exact ⟨le_refl _, t1.2⟩
    rw [t3, Finset.sum_singleton] at t2
    exact left_eq_add.1 t2
  intro b
  by_cases hb : ∃ z ∈ pts l m f S, b.1 < z
  · exact n6 b hb
  · push Not at hb
    have h4 := hp (p b)
    rw [Finset.sum_eq_single b] at h4
    · exact h4
    · intro c _ hcb
      apply n6 c
      refine ⟨b.1, b.2, ?_⟩
      have h5 := hb c.1 c.2
      have h6 : c.1 ≠ b.1 := fun h => hcb (Subtype.ext h)
      omega
    · intro h5
      exact (h5 (by simp)).elim

/-- (i) -/
theorem arch (F : Fam l m f) (S : V → Prop) (r : V) (hS : Conn l m f S r) {w : V}
    (hw : ¬ S w) (hno : ∀ s, S s → ¬ Adj l m f w s) (hJ : HJ l m f S w) (hA : HA l m f S w) :
    ∃ q, S q ∧ l w < m q ∧ m q < m w ∧ f w < f q := by
  have mw := F.lm w; have fw := F.mf w
  have nn : ∀ s, S s → (¬ (m w < l s ∧ l s < f w ∧ f w < m s)) ∧
      ¬ (m s < l w ∧ l w < f s ∧ f s < m w) := by
    intro s hs
    have := hno s hs
    unfold Adj E at this
    tauto
  have ne : ∀ s, S s → (l s ≠ l w ∧ l s ≠ m w ∧ l s ≠ f w) ∧ (m s ≠ l w ∧ m s ≠ m w ∧ m s ≠ f w) ∧
      (f s ≠ l w ∧ f s ≠ m w ∧ f s ≠ f w) := fun s hs =>
    ⟨out_ne F hw ((mem_pts S _).2 ⟨s, hs, Or.inl rfl⟩),
      out_ne F hw ((mem_pts S _).2 ⟨s, hs, Or.inr (Or.inl rfl)⟩),
      out_ne F hw ((mem_pts S _).2 ⟨s, hs, Or.inr (Or.inr rfl)⟩)⟩
  have inside : ∃ s, S s ∧ l w < m s ∧ m s < m w := by
    obtain ⟨z, hz, h1, h2⟩ := hJ
    obtain ⟨s, hs, h⟩ := (mem_pts S z).1 hz
    have a1 := F.lm s; have a2 := F.mf s
    have a3 := F.J w s; have a4 := nn s hs; have a5 := ne s hs
    refine ⟨s, hs, ?_⟩
    rcases h with h | h | h
    · refine ⟨by omega, ?_⟩
      by_contra h3
      exact a3 (by omega) (by omega) (by omega)
    · omega
    · omega
  have outside : ∃ s, S s ∧ ¬ (l w < m s ∧ m s < m w) := by
    obtain ⟨z, hz, h1, h2⟩ := hA
    obtain ⟨s, hs, h⟩ := (mem_pts S z).1 hz
    have a1 := F.lm s; have a2 := F.mf s
    have a3 := F.A s w; have a4 := nn s hs; have a5 := ne s hs
    refine ⟨s, hs, ?_⟩
    rcases h with h | h | h
    · omega
    · omega
    · rintro ⟨h3, h4⟩
      exact a3 (by omega) (by omega) (by omega)
  have cross : ∃ s x, S s ∧ S x ∧ (l w < m s ∧ m s < m w) ∧ ¬ (l w < m x ∧ m x < m w) ∧
      Adj l m f s x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hsi⟩ := inside
    obtain ⟨x, hx, hxo⟩ := outside
    have sym : ∀ a b, Adj l m f a b → Adj l m f b a := fun a b h => h.symm
    by_cases hT : l w < m r ∧ m r < m w
    · exact hxo (hS (fun v => l w < m v ∧ m v < m w) hT (by
        intro a b ha hb hTa hab
        by_contra h
        exact hcon a b ha hb hTa (by push Not at h; exact h) hab) x hx)
    · exact (hS (fun v => ¬ (l w < m v ∧ m v < m w)) hT (by
        intro a b ha hb hTa hab h
        exact hcon b a hb ha h (by push Not at hTa; exact hTa) (sym a b hab)) s hs) hsi
  obtain ⟨s, x, hs, hx, hsi, hxo, hsx⟩ := cross
  have a1 := nn s hs; have a2 := ne s hs; have a3 := nn x hx; have a4 := ne x hx
  have b1 := F.lm s; have b2 := F.mf s; have b3 := F.lm x; have b4 := F.mf x
  have c1 := F.J w x; have c2 := F.A s w; have c3 := F.J w s
  have fs : m w < f s := by
    by_contra h
    rcases hsx with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact c1 (by omega) (by omega) (by omega)
    · have c4 := F.J s w
      have : ¬ l s < l w := fun h5 => c4 h5 (by omega) (by omega)
      omega
  refine ⟨s, hs, hsi.1, hsi.2, ?_⟩
  by_contra h
  exact c2 (by omega) (by omega) (by omega)

/-- W_3 -/
theorem w3 (F : Fam l m f) (S : V → Prop) (r : V) (hr : S r) (hS : Conn l m f S r) :
    ∃ c : V → ZMod 3, ∀ u w, ¬ S u → ¬ S w → (∀ s, S s → ¬ Adj l m f u s) →
      (∀ s, S s → ¬ Adj l m f w s) → HJ l m f S u → HA l m f S u → HJ l m f S w → HA l m f S w →
      E l m f u w → c u ≠ c w := by
  classical
  have hP : (pts l m f S).Nonempty := ⟨l r, (mem_pts S _).2 ⟨r, hr, Or.inl rfl⟩⟩
  have hpc : ∀ t : ℤ, ∃ z : {z // z ∈ pts l m f S}, t ∉ pts l m f S →
      ∀ a ∈ pts l m f S, ∀ b ∈ pts l m f S, a < b → ((a ≤ z.1 ∧ z.1 < b) ↔ (a < t ∧ t < b)) := by
    intro t
    by_cases ht : t ∈ pts l m f S
    · exact ⟨⟨t, ht⟩, fun h => absurd ht h⟩
    · obtain ⟨z, hz, h⟩ := piece _ hP t ht
      exact ⟨⟨z, hz⟩, fun _ => h⟩
  choose pc hpc using hpc
  let p : {z // z ∈ pts l m f S} → Set V := fun z => {s | S s ∧ m s ≤ z.1 ∧ z.1 < f s}
  let q : {z // z ∈ pts l m f S} → Set V × Set (V × V) := fun z =>
    ({v | S v ∧ l v ≤ z.1 ∧ z.1 < m v},
      {e | S e.1 ∧ S e.2 ∧ E l m f e.1 e.2 ∧ f e.1 ≤ z.1 ∧ z.1 < m e.2})
  obtain ⟨c, hc⟩ := forest_col p q (fun x hp hq => even_zero F S r hS p q
    (by
      intro x y hxy s hs h1 h2
      have : s ∈ p x := ⟨hs, h1, h2⟩
      rw [hxy] at this
      exact this.2)
    (by
      intro x y hxy v hv h1 h2
      have : v ∈ (q x).1 := ⟨hv, h1, h2⟩
      rw [hxy] at this
      exact this.2)
    (by
      intro x y hxy s v hs hv e h1 h2
      have : (s, v) ∈ (q x).2 := ⟨hs, hv, e, h1, h2⟩
      rw [hxy] at this
      exact this.2.2.2)
    x hp hq)
  refine ⟨fun v => c (pc (m v)), ?_⟩
  intro u w hu hw nu nw hJu hAu hJw hAw e
  have pl : ∀ s, S s → l s ∈ pts l m f S := fun s hs => (mem_pts S _).2 ⟨s, hs, Or.inl rfl⟩
  have pm : ∀ s, S s → m s ∈ pts l m f S :=
    fun s hs => (mem_pts S _).2 ⟨s, hs, Or.inr (Or.inl rfl)⟩
  have pf : ∀ s, S s → f s ∈ pts l m f S :=
    fun s hs => (mem_pts S _).2 ⟨s, hs, Or.inr (Or.inr rfl)⟩
  have o1 : m u ∉ pts l m f S := fun h => (out_ne F hu h).2.1 rfl
  have o2 : f u ∉ pts l m f S := fun h => (out_ne F hu h).2.2 rfl
  have o3 : m w ∉ pts l m f S := fun h => (out_ne F hw h).2.1 rfl
  have b1 := F.lm u; have b2 := F.mf u; have b3 := F.lm w; have b4 := F.mf w
  obtain ⟨e1, e2, e3⟩ := e
  apply hc (pc (m u)) (pc (f u)) (pc (m w))
  · ext s
    simp only [p, Set.mem_ofPred_eq]
    apply and_congr_right
    intro hs
    have a1 := F.mf s
    rw [hpc _ o1 _ (pm s hs) _ (pf s hs) a1, hpc _ o2 _ (pm s hs) _ (pf s hs) a1]
    have a2 := F.A s u; have a3 := F.A u s
    have a4 := out_ne F hu (pm s hs); have a5 := out_ne F hu (pf s hs)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      by_contra h3
      exact a2 h1 h2 (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by omega⟩
      by_contra h3
      exact a3 (by omega) h1 h2
  · apply Prod.ext
    · ext v
      simp only [q, Set.mem_ofPred_eq]
      apply and_congr_right
      intro hv
      have a1 := F.lm v
      rw [hpc _ o2 _ (pl v hv) _ (pm v hv) a1, hpc _ o3 _ (pl v hv) _ (pm v hv) a1]
      have a2 := F.J v w; have a3 := F.J w v; have a4 := nu v hv
      have a5 := out_ne F hw (pl v hv); have a6 := out_ne F hw (pm v hv)
      have a7 := out_ne F hu (pl v hv)
      unfold Adj E at a4
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        by_contra h3
        have h4 : l w < l v := by
          by_contra h5
          exact a2 (by omega) (by omega) (by omega)
        exact a4 (Or.inl ⟨by omega, h1, h2⟩)
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by omega⟩
        by_contra h3
        exact a3 (by omega) h1 h2
    · ext ⟨s, v⟩
      simp only [q, Set.mem_ofPred_eq]
      apply and_congr_right; intro hs
      apply and_congr_right; intro hv
      apply and_congr_right; intro esv
      have a1 := esv.2.2
      rw [hpc _ o2 _ (pf s hs) _ (pm v hv) a1, hpc _ o3 _ (pf s hs) _ (pm v hv) a1]
      have a2 := F.J v w; have a3 := F.J w v; have a4 := nu v hv; have a8 := nw s hs
      have a5 := out_ne F hw (pl v hv); have a6 := out_ne F hw (pm v hv)
      have a7 := out_ne F hu (pl v hv); have a9 := out_ne F hw (pf s hs)
      have a10 := out_ne F hu (pf s hs)
      obtain ⟨d1, d2, d3⟩ := esv
      unfold Adj E at a4 a8
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        by_contra h3
        have h4 : l w < l v := by
          by_contra h5
          exact a2 (by omega) (by omega) (by omega)
        exact a4 (Or.inl ⟨by omega, by omega, h2⟩)
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by omega⟩
        by_contra h3
        have h4 : l v < l w := by
          by_contra h5
          exact a3 (by omega) (by omega) (by omega)
        exact a8 (Or.inr ⟨by omega, by omega, h1⟩)
  · intro h
    obtain ⟨z, hz, h1, h2⟩ := hAu
    obtain ⟨y, hy, h3, h4⟩ := hJu
    have h5 := (hpc _ o1 y hy z hz (by omega)).2 ⟨h4, h1⟩
    rw [h] at h5
    have := (hpc _ o2 y hy z hz (by omega)).1 h5
    omega
  · intro h
    obtain ⟨s, hs, h1, h2, h3⟩ := arch F S r hS hw nw hJw hAw
    obtain ⟨z, hz, h4, h5⟩ := hAw
    have h6 : f u < m s := by
      by_contra h7
      have a1 := F.A u s
      have a2 := out_ne F hu (pm s hs)
      exact a1 (by omega) (by omega) (by omega)
    have h7 := (hpc _ o3 _ (pm s hs) z hz (by omega)).2 ⟨h2, h4⟩
    rw [← h] at h7
    have := (hpc _ o2 _ (pm s hs) z hz (by omega)).1 h7
    omega

/-- The 27 colours of one layer. -/
abbrev Col := ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ⊕ ((Fin 3 ⊕ Fin 3) ⊕ ZMod 3)

/-- (B3) -/
theorem c3 (F : Fam l m f) (S W : V → Prop) (r : V) (hr : S r) (hS : Conn l m f S r)
    (hWS : ∀ w, W w → ¬ S w) (hno : ∀ w, W w → ∀ s, S s → ¬ Adj l m f w s)
    (hp : ∀ w, W w → ∃ p, Adj l m f w p ∧ ∃ s, S s ∧ Adj l m f p s) :
    ∃ c : V → Col, ∀ u w, W u → W w → E l m f u w → c u ≠ c w := by
  classical
  obtain ⟨g1, h1⟩ := w1 F S
  obtain ⟨g2, h2⟩ := w2 F S
  obtain ⟨g3, h3⟩ := w3 F S r hr hS
  obtain ⟨g0, h0⟩ := w0 F S (fun w => W w ∧ ¬ HJ l m f S w ∧ ¬ HA l m f S w)
    (fun w hw => hWS w hw.1) (fun w hw => hw.2) (by
      intro w hw
      obtain ⟨p, h4, h5⟩ := hp w hw.1
      exact ⟨p, h4, fun h => hno w hw.1 p h h4, h5⟩)
  refine ⟨fun w => if HJ l m f S w then (if HA l m f S w then .inr (.inr (g3 w)) else
      .inr (.inl (.inl (g1 w)))) else (if HA l m f S w then .inr (.inl (.inr (g2 w))) else
      .inl (g0 w)), ?_⟩
  intro u w hu hw e
  have k0 := h0 u w; have k1 := h1 u w (hWS u hu) (hWS w hw)
  have k2 := h2 u w (hWS u hu) (hWS w hw)
  have k3 := h3 u w (hWS u hu) (hWS w hw) (hno u hu) (hno w hw)
  by_cases a1 : HJ l m f S u <;> by_cases a2 : HA l m f S u <;>
    by_cases a3 : HJ l m f S w <;> by_cases a4 : HA l m f S w <;>
    simp_all

end BDP
