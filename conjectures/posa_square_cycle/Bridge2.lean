import conjectures.posa_square_cycle.Bridge

/-!
**The joining fact** (`hj` of `Sys`): in at a place `e` that nearly all of `H` sees, out at such a place
`e' ≤ e + 8`, also with the centre moves
`c_{e-4} c_{e-3} c_{e-1} c_{e-2} c_e a y` and `y' a' c_{e'} c_{e'+2} c_{e'+1} c_{e'+3} c_{e'+4}`.
-/

namespace Posa

open Finset Classical

variable {V : Type} {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

/-- a move that keeps the places `A` in front and the places `B` behind -/
theorem Opt.gain (hC : Opt G c f) {t s : ℕ} (h1 : t + 2 ≤ s) (h2 : s ≤ t + c) (A B : List ℕ)
    {Q : List V} (hQ : Q.Nodup) (hQo : ∀ v ∈ Q, ∀ t, f t ≠ v) (hAB : (A ++ B).Nodup)
    (hr : ∀ i ∈ A ++ B, t + 2 ≤ i ∧ i < s)
    (hp : SqP G (f t :: f (t + 1) :: ((A.map f ++ Q ++ B.map f) ++ [f s, f (s + 1)]))) :
    A.length + B.length + Q.length + t + 2 ≤ s := by
  have ne : ∀ i ∈ A ++ B, ∀ j, i < j → j < i + c → f j ≠ f i := fun i _ j h3 h4 =>
    (hC.inj i j h3 h4).symm
  have pm : (A.map f ++ Q ++ B.map f).Perm ((A ++ B).map f ++ Q) := by
    rw [List.map_append, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have := hC.no_move h1 h2 (A.map f ++ Q ++ B.map f) ?_ ?_ hp
  · simp only [List.length_append, List.length_map] at this
    omega
  · rw [pm.nodup_iff]
    refine List.Nodup.append (List.Nodup.map_on ?_ hAB) hQ ?_
    · intro i hi j hj e
      have := hr i hi; have := hr j hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (hC.inj i j h (by omega))
      · exact h
      · exact absurd e.symm (hC.inj j i h (by omega))
    · intro v hv hv'
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact hQo _ hv' i rfl
  · intro v hv i hi1 hi2 e
    rw [pm.mem_iff, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      have := hr j hj
      exact ne j hj i (by omega) (by omega) e
    · exact hQo v hv i e

theorem way_in (hC : CycF G c f) (hc : 9 ≤ c) {e : ℕ} (he : 4 ≤ e) {a y : V}
    (ha : InP (Pl G f H) (Fu G c f) e a) (hy : y ∈ Pl G f H e) : ∃ (t : ℕ) (A : List ℕ), t + 2 + A.length = e + 1 ∧
    e ≤ t + 4 ∧ A.Nodup ∧ (∀ i ∈ A, t + 2 ≤ i ∧ i ≤ e) ∧ ∀ M, SqP G (a :: y :: M) →
    SqP G (f t :: f (t + 1) :: (A.map f ++ (a :: y :: M))) := by
  obtain ⟨a1, ha⟩ := ha
  have a1 := (mem_Pl.1 a1).2.symm
  have y1 := (mem_Pl.1 hy).2.symm
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
  rcases ha with a2 | ⟨a2, n⟩
  · have a2 := (mem_Pl.1 a2).2.symm
    rw [show e + 4 - 1 = e + 3 by omega] at a2
    exact ⟨e + 3, [], by simp, by omega, by simp, by simp, fun M hM =>
      ⟨hC.adj1 _, a2, a1, y1, hM⟩⟩
  · have a2 := (mem_Pl.1 a2).2.symm
    rw [show e + 4 - 2 = e + 2 by omega] at a2
    rw [show e + 4 - 1 = e + 3 by omega] at n
    have n1 : G.Adj (f e) (f (e + 3)) := by
      have := n.adj (i := c - 3) (by omega) (by omega)
      rw [show e + 3 + (c - 3) = e + c by omega, hC.per] at this
      exact this.symm
    refine ⟨e, [e + 3, e + 2, e + 4], by simp, by omega, by simp, by simp, fun M hM => ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact ⟨hC.adj1 e, n1, hC.adj2 (e + 1), hC.adj1 (e + 1), (hC.adj1 (e + 2)).symm,
      hC.adj1 (e + 3), hC.adj2 (e + 2), a2, a1, y1, hM⟩

theorem way_out (hC : CycF G c f) (hc : 9 ≤ c) {e : ℕ} {a y : V}
    (ha : OutP (Pl G f H) (Fu G c f) e a) (hy : y ∈ Pl G f H e) : ∃ (s : ℕ) (B : List ℕ), s = e + B.length ∧
    B.length ≤ 3 ∧ B.Nodup ∧ (∀ i ∈ B, e ≤ i ∧ i < s) ∧ ∀ M, SqP G (M ++ [y, a]) →
    SqP G ((M ++ [y, a]) ++ (B.map f ++ [f s, f (s + 1)])) := by
  obtain ⟨a1, ha⟩ := ha
  have a1 := (mem_Pl.1 a1).2
  have y1 := (mem_Pl.1 hy).2
  rcases ha with a2 | ⟨a2, n⟩
  · have a2 := (mem_Pl.1 a2).2
    refine ⟨e, [], by simp, by simp, by simp, by simp, fun M hM => ?_⟩
    have h1 : SqP G ((M ++ [y]) ++ [a, f e]) := by simpa using sqP_snoc hM y1 a1
    simpa using sqP_snoc h1 a2 (hC.adj1 e)
  · have a2 := (mem_Pl.1 a2).2
    refine ⟨e + 3, [e, e + 2, e + 1], by simp, by simp, by simp, by simp, fun M hM => ?_⟩
    have n1 : G.Adj (f (e + 1)) (f (e + 4)) := n.adj (i := 3) (by omega) (by omega)
    have h1 : SqP G ((M ++ [y]) ++ [a, f e]) := by simpa using sqP_snoc hM y1 a1
    have h2 : SqP G ((M ++ [y, a]) ++ [f e, f (e + 2)]) := by
      simpa using sqP_snoc h1 a2 (hC.adj2 e)
    have h3 : SqP G ((M ++ [y, a, f e]) ++ [f (e + 2), f (e + 1)]) := by
      simpa using sqP_snoc h2 (hC.adj1 e) (hC.adj1 (e + 1)).symm
    have h4 : SqP G ((M ++ [y, a, f e, f (e + 2)]) ++ [f (e + 1), f (e + 3)]) := by
      simpa using sqP_snoc h3 (hC.adj1 (e + 2)) (hC.adj2 (e + 1))
    simpa using sqP_snoc h4 n1 (hC.adj1 (e + 3))

namespace Side

variable [Fintype V]

/-- a way in and a way out at most 8 places later, with disjoint edges and a path of 8 points -/
theorem in_out (h : Side G k u c f H) (hc : 15 ≤ c) {e e' : ℕ} {a y a' y' : V} (h4 : 4 ≤ e)
    (h1 : e < e') (h2 : e' ≤ e + 8) (i1 : InP (Pl G f H) (Fu G c f) e a) (i2 : y ∈ Pl G f H e)
    (o1 : OutP (Pl G f H) (Fu G c f) e' a') (o2 : y' ∈ Pl G f H e') {P : List V}
    (hP : Path G f a y y' a' P) (hl : 8 ≤ P.length) : False := by
  have hC := h.opt.toCycF
  obtain ⟨t, A, t1, t2, t3, t4, t5⟩ := way_in hC (by omega) h4 i1 i2
  obtain ⟨s, B, s1, s2, s3, s4, s5⟩ := way_out hC (by omega) o1 o2
  obtain ⟨⟨M, m1⟩, ⟨M', m2⟩, m3, m4, m5⟩ := hP
  have q1 := s5 M' (m2 ▸ m5)
  rw [← m2, m1] at q1
  have q2 := t5 (M ++ (B.map f ++ [f s, f (s + 1)])) (by simpa using q1)
  have := h.opt.gain (t := t) (s := s) (by omega) (by omega) A B m3 m4 ?_ ?_ (by
    rw [m1]; simpa using q2)
  · omega
  · refine List.Nodup.append t3 s3 fun i hi hi' => ?_
    have := t4 i hi; have := s4 i hi'
    omega
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · have := t4 i hi; omega
    · have := s4 i hi; omega

theorem hj (h : Side G k u c f H) (hk : 10 ≤ k) : ∀ R ⊆ H, ∀ b,
    (∀ z ∈ H, z ∉ R → #(nonN G H z) ≤ b + 1) → 3 * b + 7 + #R ≤ #H →
    ∀ e e' a a', 2 ≤ e → e < e' → e' ≤ e + 8 → k ≤ #(Pl G f H e) + 1 → k ≤ #(Pl G f H e') + 1 →
    (a ∉ R ∧ a' ∉ R ∧ b + #R + 4 < k ∧ #R + 8 ≤ #H ∨
      23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4) →
    InP (Pl G f H) (Fu G c f) e a → OutP (Pl G f H) (Fu G c f) e' a' → a = a' := by
  intro R hR b hb hs e e' a a' h2 he1 he2 b1 b2 hsz ia oa
  by_contra haa
  have hC := h.opt.toCycF
  have cu := h.cu
  have up := h.upos
  have two := h.two_u
  have hH := h.cardH
  have ha := (mem_Pl.1 ia.1).1
  have ha' := (mem_Pl.1 oa.1).1
  have hm : ∀ z ∈ H, z ∉ R → mu G H z ≤ b := fun z hz hn => by
    have := hb z hz hn; rw [card_nonN hz] at this; omega
  have la := h.mu_le ha
  have la' := h.mu_le ha'
  -- the sizes, by the places of `a` and `a'`
  set W : Finset V := insert a (insert a' R) with hW
  have WR : R ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
  have WH : W ⊆ H := insert_subset ha (insert_subset ha' hR)
  have aW : a ∈ W := by simp [hW]
  have aW' : a' ∈ W := by simp [hW]
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ : mu G H a + #W + 2 < k ∧ mu G H a' + #W + 2 < k ∧
      3 * b + 5 + #W ≤ #H ∧ mu G H a + 2 * b + 2 + #W < #H ∧ mu G H a' + 2 * b + 2 + #W < #H ∧
      mu G H a + mu G H a' + 4 * b + 9 + 2 * #W ≤ 2 * #H ∧ #W + 6 ≤ #H := by
    by_cases r1 : a ∈ R
    · by_cases r2 : a' ∈ R
      · have : #W = #R := by rw [hW, insert_eq_of_mem r2, insert_eq_of_mem r1]
        have := hsz.resolve_left fun q => q.1 r1
        omega
      · have : #W = #R + 1 := by
          rw [hW, insert_eq_of_mem (mem_insert_of_mem r1), card_insert_of_notMem r2]
        have := hm a' ha' r2
        have := hsz.resolve_left fun q => q.1 r1
        omega
    · by_cases r2 : a' ∈ R
      · have : #W = #R + 1 := by rw [hW, insert_eq_of_mem r2, card_insert_of_notMem r1]
        have := hm a ha r1
        have := hsz.resolve_left fun q => q.2.1 r2
        omega
      · have cW : #W = #R + 2 := by
          rw [hW, card_insert_of_notMem (by simp [haa, r1]), card_insert_of_notMem r2]
        have := hm a' ha' r2
        have := hm a ha r1
        rcases hsz with ⟨-, -, z1, z2⟩ | ⟨z1, z2, z3⟩
        · omega
        · have : #R = 0 ∨ #R = 1 ∨ #R = 2 ∨ #R = 3 ∨ #R = 4 := by omega
          rcases this with e | e | e | e | e <;> rw [e] at z1 z2 hs cW <;> omega
  -- partners
  have par : ∀ (z : V) (E : ℕ) (Q : Finset V), z ∈ H → z ∈ Q → k ≤ #(Pl G f H E) + 1 →
      mu G H z + #Q + 1 < k → ∃ y ∈ Pl G f H E, G.Adj z y ∧ y ∉ Q := by
    intro z E Q hz hzQ hE hq
    have c1 := card_union_add_card_inter (nonN G H z) Q
    have c2 := card_pos.2 ⟨z, mem_inter.2 ⟨Sys.self_non (G := G) hz, hzQ⟩⟩
    rw [card_nonN hz] at c1
    exact Sys.exists_partner (filter_subset _ _) (by omega)
  obtain ⟨y, y1, g, yW⟩ := par a e W ha aW b1 (by omega)
  obtain ⟨y', y1', g', yW'⟩ := par a' e' (insert y W) ha' (mem_insert_of_mem aW') b2
    (by rw [card_insert_of_notMem yW]; omega)
  have hy := (mem_Pl.1 y1).1
  have hy' := (mem_Pl.1 y1').1
  have yy : y ≠ y' := by rintro rfl; exact yW' (mem_insert_self _ _)
  have yW2 : y' ∉ W := fun q => yW' (mem_insert_of_mem q)
  set Q : Finset V := insert y' (insert y W) with hQ
  have cQ : #Q = #W + 2 := by rw [hQ, card_insert_of_notMem yW', card_insert_of_notMem yW]
  have QH : Q ⊆ H := insert_subset hy' (insert_subset hy WH)
  have cS : #(H \ Q) + #Q = #H := card_sdiff_add_card_eq_card QH
  rw [cQ] at cS
  have mS : ∀ z ∈ H \ Q, mu G H z ≤ b := fun z hz => by
    rw [mem_sdiff] at hz
    exact hm z hz.1 fun q => hz.2 (mem_insert_of_mem (mem_insert_of_mem (WR q)))
  obtain ⟨P, hP, hl⟩ := h.path_pair (S := H \ Q) (b := b) (m := mu G H a) (m' := mu G H a')
    (e := 4) sdiff_subset ha hy ha' hy' g g'
    ⟨haa, fun q => yW2 (q ▸ aW), fun q => yW (q ▸ aW'), yy⟩ (by simp [hQ, aW]) (by simp [hQ])
    (by simp [hQ, aW']) (by simp [hQ]) mS le_rfl (hm y hy fun q => yW (WR q)) le_rfl
    (hm y' hy' fun q => yW2 (WR q)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- one round further, so that there is room before `e`
  have ps : ∀ t, Pl G f H (t + c) = Pl G f H t := fun t => by simp only [Pl, hC.per]
  have pf : ∀ t, Fu G c f (t + c) ↔ Fu G c f t := fun t => by
    unfold Fu nu
    have : ∀ s, f (t + c + s) = f (t + s) := fun s => by
      rw [show t + c + s = t + s + c by omega, hC.per]
    simp only [hC.per, this]
  refine h.in_out (e := e + c) (e' := e' + c) (by omega) (by omega) (by omega) (by omega)
    (a := a) (a' := a') ?_ (ps e ▸ y1) ?_ (ps e' ▸ y1') hP (by omega)
  · obtain ⟨i1, i2⟩ := ia
    refine ⟨ps e ▸ i1, ?_⟩
    rw [show e + c - 1 = e - 1 + c by omega, show e + c - 2 = e - 2 + c by omega, ps, ps, pf]
    exact i2
  · obtain ⟨i1, i2⟩ := oa
    refine ⟨ps e' ▸ i1, ?_⟩
    rw [show e' + c + 1 = e' + 1 + c by omega, show e' + c + 2 = e' + 2 + c by omega, ps, ps, pf]
    exact i2

/-- **The bridge.** What is left are the facts `f1` and `lk`, with `L`. -/
theorem sys (h : Side G k u c f H) (hk : 10 ≤ k) {L : ℕ} (hL : c ≤ 2 * L + 1)
    (f1 : ∀ x ∈ H, ∀ y ∈ H, ∀ x' ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x' y' → Apart x y x' y' →
      c + 2 ≤ deg G c f x + deg G c f y → c + 2 ≤ deg G c f x' + deg G c f y' →
      deg G c f x + deg G c f y = c + 2 ∧ deg G c f x' + deg G c f y' = c + 2 ∧
      ∃ o, At (Pl G f H) x y o ∧ At (Pl G f H) x' y' o)
    (lk : ∀ x ∈ H, ∀ y ∈ H, ∀ x' ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x' y' → Apart x y x' y' →
      #(nonN G H x) ≤ u → #(nonN G H x') ≤ u → ∀ t t', t + 2 ≤ t' → t' ≤ t + 1 + L →
      InE (Pl G f H) (Fu G c f) x y t → OutE (Pl G f H) (Fu G c f) x' y' t' → False) :
    Sys G H (Pl G f H) (Fu G c f) (deg G c f) c k u L where
  hc := h.cu
  hH := h.cardH
  one := h.upos
  gap := h.two_u
  hk := hk
  sub := fun _ => filter_subset _ _
  per := fun t => by simp only [Pl, h.opt.per]
  low := fun t => by have := h.nu_le t; omega
  full := fun t ht => by have := h.nu_le t; unfold Fu; omega
  four := fun t x x0 x1 x2 x3 => by
    have := row_four h.opt (h.out (mem_Pl.1 x0).1) t
    rw [row_one.2 (mem_Pl.1 x0).2, row_one.2 (mem_Pl.1 x1).2, row_one.2 (mem_Pl.1 x2).2,
      row_one.2 (mem_Pl.1 x3).2] at this
    omega
  hd := fun x hx => by
    rw [deg, card_filter]
    exact sum_congr rfl fun t _ => by simp [row, mem_Pl, hx]
  deg := fun x hx => by have := h.deg_ge hx; rw [card_nonN hx]; omega
  nar := fun x hx => h.opt.bound (h.out hx)
  f1 := f1
  hL := hL
  lk := lk
  hj := h.hj hk
  nb := h.nb
  nb2 := h.nb2

end Side

end Posa
