import conjectures.planar_layout_area.Mesh2

/-! Bounded load gives a layout. -/

namespace PlanarLayout.Mesh

open SimpleGraph

/-- An inner point of a path has two different neighbours on it. -/
theorem inner {α : Type*} {R : α → α → Prop} {l : List α} (hc : l.IsChain R) (hn : l.Nodup) {p : α} (hp : p ∈ l) (h1 : l.head? ≠ some p) (h2 : l.getLast? ≠ some p) :
    ∃ a b, [a, p, b] <:+: l ∧ R a p ∧ R p b ∧ a ≠ b := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hp
  rcases List.eq_nil_or_concat l1 with rfl | ⟨l1, a, rfl⟩
  · simp at h1
  rcases l2 with _ | ⟨b, l2⟩
  · simp at h2
  have e : l1.concat a ++ p :: b :: l2 = l1 ++ ([a, p, b] ++ l2) := by simp
  rw [e] at hc hn
  refine ⟨a, b, ⟨l1, l2, by simp⟩, ?_, ?_, ?_⟩
  · have := (List.isChain_append.1 (List.isChain_append.1 hc).2.1).1
    simp only [List.isChain_cons_cons] at this
    exact this.1
  · have := (List.isChain_append.1 (List.isChain_append.1 hc).2.1).1
    simp only [List.isChain_cons_cons] at this
    exact this.2.1
  · rintro rfl
    have := (List.nodup_append.1 (List.nodup_append.1 hn).2.1).1
    simp at this

/-- Number the elements of a small finite set. -/
theorem numbering {α : Type*} [DecidableEq α] (s : Finset α) {C : ℕ} (h : s.card ≤ C) :
    ∃ f : α → ℕ, (∀ a ∈ s, f a < C) ∧ ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := by
  refine ⟨fun a => s.toList.idxOf a, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · refine lt_of_lt_of_le (List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 ha)) ?_
    rw [Finset.length_toList]; exact h
  · exact (List.idxOf_inj (Finset.mem_toList.2 ha)).1 hab

variable {n : ℕ}

theorem gridStep_of_adj {E N : Type*} {D : Dat E N} {e : E} {p q : ℤ × ℤ} (h : (D.gr e).Adj p q) : GridStep p q := by
  unfold GridStep
  rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> omega

theorem own_box {E N : Type*} {D : Dat E N} {e : E} {X Y W H : ℤ} (hC : 1 ≤ D.C) (hb : ∀ x y, D.U e x y → 1 ≤ x ∧ x ≤ W ∧ 1 ≤ y ∧ y ≤ H) (h : D.Own e X Y) :
    1 ≤ X ∧ X + 1 ≤ D.s * (W + 1) ∧ 1 ≤ Y ∧ Y ≤ D.s * (H + 1) := by
  obtain ⟨x, y, t, r, rfl, rfl, a, b, c, d, h⟩ := h
  have hs := D.s_def
  have key : 1 ≤ x ∧ (x + 1 ≤ W ∨ (x ≤ W ∧ t < D.s - 1)) ∧ 1 ≤ y ∧ y ≤ H := by
    rcases h with ⟨u, -, h⟩ | ⟨u, -, h⟩ | ⟨v, rfl, rfl, -, h, h'⟩ | ⟨u, u1, h⟩ | ⟨u1, u, -, h⟩
    · have := hb _ _ u; omega
    · have := hb _ _ u; omega
    · have : D.U e (D.px v) (D.py v) := by
        rcases h' with h' | h'
        · exact D.right_U h'.2
        · exact D.left_U h'.2
      have := hb _ _ this; omega
    · have := hb _ _ u; have := hb _ _ u1; omega
    · have := hb _ _ u; omega
  obtain ⟨h1, h2, h3, h4⟩ := key
  have e1 : D.s * 1 ≤ D.s * x := mul_le_mul_of_nonneg_left h1 (by omega)
  have e2 : D.s * 1 ≤ D.s * y := mul_le_mul_of_nonneg_left h3 (by omega)
  have e3 : D.s * y ≤ D.s * H := mul_le_mul_of_nonneg_left h4 (by omega)
  have e4 : D.s * (H + 1) = D.s * H + D.s := by ring
  have e5 : D.s * (W + 1) = D.s * W + D.s := by ring
  refine ⟨by omega, ?_, by omega, by omega⟩
  rcases h2 with h2 | ⟨h2, h2'⟩
  · have : D.s * (x + 1) ≤ D.s * W := mul_le_mul_of_nonneg_left h2 (by omega)
    have : D.s * (x + 1) = D.s * x + D.s := by ring
    omega
  · have : D.s * x ≤ D.s * W := mul_le_mul_of_nonneg_left h2 (by omega)
    omega

theorem adj_box {E N : Type*} {D : Dat E N} {e : E} {p q : ℤ × ℤ} {W H : ℤ} (hC : 1 ≤ D.C) (hb : ∀ x y, D.U e x y → 1 ≤ x ∧ x ≤ W ∧ 1 ≤ y ∧ y ≤ H)
    (h : (D.gr e).Adj p q) : 1 ≤ p.1 ∧ p.1 ≤ D.s * (W + 1) ∧ 1 ≤ p.2 ∧ p.2 ≤ D.s * (H + 1) := by
  have hb' : ∀ x y, D.swap.U e x y → 1 ≤ x ∧ x ≤ H ∧ 1 ≤ y ∧ y ≤ W := fun x y h => by have := hb y x h; omega
  rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · have := own_box hC hb h3; omega
  · have := own_box (D := D.swap) hC hb' h3; rw [Dat.swap_s] at this; omega
  · have := own_box hC hb h3; omega
  · have := own_box (D := D.swap) hC hb' h3; rw [Dat.swap_s] at this; omega

theorem own_gap {E N : Type*} {D : Dat E N} {e : E} {X y : ℤ} (hC : 1 ≤ D.C) : ¬ D.Own e X (D.s * y + 3 * D.C) := by
  rintro ⟨x, y', t, r, -, hY, a, b, c, d, h⟩
  have hs := D.s_def
  obtain ⟨rfl, rfl⟩ := div_unique hY (by omega) (by omega) c d
  obtain ⟨z, hz⟩ : ∃ z, z = D.C * (x % 2) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = D.C * ((x + 1) % 2) := ⟨_, rfl⟩
  have hm : (z = 0 ∧ z' = D.C) ∨ (z = D.C ∧ z' = 0) := by
    rcases mod2 D.C x with h | h
    · left; rw [hz, hz']; exact h.2.2
    · right; rw [hz, hz']; exact h.2.2
  unfold Dat.Row at h
  rw [← hz, ← hz'] at h
  rcases h with ⟨u, h, -⟩ | ⟨u, h, -⟩ | ⟨v, hv, hw, h, -, hh⟩ | ⟨u, u1, h⟩ | ⟨u1, u, h, -⟩
  · have := D.idx_nonneg u; have := D.idx_lt u; omega
  · have := D.idx_nonneg u; have := D.idx_lt u; omega
  · have := D.k_nonneg v; have := D.k_lt v; omega
  · have := D.idx_nonneg u; have := D.idx_lt u; omega
  · have := D.idx_nonneg u1; have := D.idx_lt u1; omega

theorem adj_gap {E N : Type*} {D : Dat E N} {e : E} {x y : ℤ} {q : ℤ × ℤ} (hC : 1 ≤ D.C) :
    ¬ (D.gr e).Adj (D.s * x + 3 * D.C, D.s * y + 3 * D.C) q := by
  rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩))
  · exact own_gap hC h3
  · exact own_gap (D := D.swap) hC h3
  · simp only at h2; rw [← h2] at h3; exact own_gap hC h3
  · simp only at h1; rw [← h1] at h3; exact own_gap (D := D.swap) hC h3

theorem block_box {s x t W : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ W) (h3 : 0 ≤ t) (h4 : t < s) : 1 ≤ s * x + t ∧ s * x + t ≤ s * (W + 1) := by
  have e1 : s * 1 ≤ s * x := mul_le_mul_of_nonneg_left h1 (by omega)
  have e3 : s * x ≤ s * W := mul_le_mul_of_nonneg_left h2 (by omega)
  have e4 : s * (W + 1) = s * W + s := by ring
  omega

theorem layout_of_load (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 4) (C W H : ℕ) (hC : 1 ≤ C)
    (U : Sym2 (Fin n) → Set (ℤ × ℤ)) (pos : Fin n → ℤ × ℤ)
    (hbox : ∀ e ∈ G.edgeSet, ∀ p ∈ U e, 1 ≤ p.1 ∧ p.1 ≤ W ∧ 1 ≤ p.2 ∧ p.2 ≤ H)
    (hload : ∀ p, {e | e ∈ G.edgeSet ∧ p ∈ U e}.ncard ≤ C)
    (hreach : ∀ u v, G.Adj u v → Joined (U s(u, v)) (pos u) (pos v)) (hn : n ≤ W * H) :
    Nonempty (Layout G ((6 * C + 1) * (W + 1)) ((6 * C + 1) * (H + 1))) := by
  classical
  -- numbers of the edges in a cell
  have hidx : ∀ p : ℤ × ℤ, ∃ f : Sym2 (Fin n) → ℕ, (∀ e, e ∈ G.edgeSet ∧ p ∈ U e → f e < C) ∧
      ∀ e e', (e ∈ G.edgeSet ∧ p ∈ U e) → (e' ∈ G.edgeSet ∧ p ∈ U e') → f e = f e' → e = e' := by
    intro p
    have hfin : {e | e ∈ G.edgeSet ∧ p ∈ U e}.Finite := Set.toFinite _
    obtain ⟨f, h1, h2⟩ := numbering hfin.toFinset (C := C) (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hload p)
    exact ⟨f, fun e he => h1 e (hfin.mem_toFinset.2 he), fun e e' he he' => h2 e (hfin.mem_toFinset.2 he) e' (hfin.mem_toFinset.2 he')⟩
  choose idx idx_lt idx_inj using hidx
  -- an edge at each node that has one
  let N := {v : Fin n // ∃ w, G.Adj v w}
  choose mate hmate using fun v : N => v.2
  let one (v : N) : ℕ := 2 * idx (pos v) s(v.1, mate v) + if v.1 < mate v then 0 else 1
  -- arms
  have harm : ∀ v : Fin n, ∃ f : Fin n → ℕ, (∀ w, G.Adj v w → f w < 4) ∧ ∀ w w', G.Adj v w → G.Adj v w' → f w = f w' → w = w' := by
    intro v
    obtain ⟨f, h1, h2⟩ := numbering (G.neighborFinset v) (C := 4) (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
    exact ⟨f, fun w hw => h1 w ((G.mem_neighborFinset v w).2 hw), fun w w' hw hw' => h2 w ((G.mem_neighborFinset v w).2 hw) w' ((G.mem_neighborFinset v w').2 hw')⟩
  choose arm arm_lt arm_inj using harm
  let A (i : ℕ) (v : N) (e : Sym2 (Fin n)) : Prop := ∃ w, G.Adj v.1 w ∧ e = s(v.1, w) ∧ arm v.1 w = i
  have A_uniq : ∀ i v e e', A i v e → A i v e' → e = e' := by
    rintro i v e e' ⟨w, h1, rfl, h2⟩ ⟨w', h1', rfl, h2'⟩
    rw [arm_inj v.1 w w' h1 h1' (h2.trans h2'.symm)]
  have A_U : ∀ i v e, A i v e → e ∈ G.edgeSet ∧ (pos v.1) ∈ U e := by
    rintro i v e ⟨w, h1, rfl, h2⟩
    exact ⟨h1, (hreach _ _ h1).left_mem⟩
  let D : Dat (Sym2 (Fin n)) N :=
    { C := C
      U := fun e x y => e ∈ G.edgeSet ∧ (x, y) ∈ U e
      idx := fun x y e => idx (x, y) e
      idx_nonneg := fun _ => Int.natCast_nonneg _
      idx_lt := fun h => by exact_mod_cast idx_lt _ _ h
      idx_inj := fun h h' hh => idx_inj _ _ _ h h' (by exact_mod_cast hh)
      px := fun v => (pos v.1).1
      py := fun v => (pos v.1).2
      k := fun v => one v
      k_nonneg := fun v => Int.natCast_nonneg _
      k_lt := fun v => by
        have := idx_lt (pos v) s(v.1, mate v) ⟨hmate v, (hreach _ _ (hmate v)).left_mem⟩
        simp only [one]; split_ifs <;> push_cast <;> omega
      k_inj := by
        intro v w h1 h2 h3
        have hp : pos v.1 = pos w.1 := Prod.ext h1 h2
        have h3 : one v = one w := by exact_mod_cast h3
        simp only [one] at h3
        have a1 := hmate v
        have a2 := hmate w
        have e1 : idx (pos v) s(v.1, mate v) = idx (pos w) s(w.1, mate w) := by split_ifs at h3 <;> omega
        have e2 : s(v.1, mate v) = s(w.1, mate w) := by
          refine idx_inj (pos v) _ _ ⟨a1, (hreach _ _ a1).left_mem⟩ ⟨a2, ?_⟩ (by rw [e1, hp])
          rw [hp]; exact (hreach _ _ a2).left_mem
        rcases Sym2.eq_iff.1 e2 with ⟨h, -⟩ | ⟨h, h'⟩
        · exact Subtype.ext h
        · exfalso
          have hne : v.1 ≠ mate v := a1.ne
          rw [e1, ← h, h'] at h3
          have : ¬ (v.1 < w.1 ∧ w.1 < v.1) := by omega
          have : v.1 ≠ w.1 := by rw [← h']; exact hne
          split_ifs at h3 <;> omega
      right := A 0
      left := A 1
      up := A 2
      down := A 3
      right_uniq := fun {v e e'} => A_uniq 0 v e e'
      left_uniq := fun {v e e'} => A_uniq 1 v e e'
      up_uniq := fun {v e e'} => A_uniq 2 v e e'
      down_uniq := fun {v e e'} => A_uniq 3 v e e'
      right_U := fun {v e} => A_U 0 v e
      left_U := fun {v e} => A_U 1 v e
      up_U := fun {v e} => A_U 2 v e
      down_U := fun {v e} => A_U 3 v e }
  have hs : D.s = 6 * C + 1 := rfl
  -- a node reaches the hub of its edges
  have hhub : ∀ (v : N) (w : Fin n), G.Adj v.1 w → (D.gr s(v.1, w)).Reachable (D.nx v, D.ny v) (D.hub s(v.1, w) (pos v.1).1 (pos v.1).2) := by
    intro v w hw
    have h4 := arm_lt v.1 w hw
    have : arm v.1 w = 0 ∨ arm v.1 w = 1 ∨ arm v.1 w = 2 ∨ arm v.1 w = 3 := by omega
    rcases this with h | h | h | h
    · exact Dat.hub_right (D := D) (v := v) ⟨w, hw, rfl, h⟩
    · exact Dat.hub_left (D := D) (v := v) ⟨w, hw, rfl, h⟩
    · exact Dat.hub_up (D := D) (v := v) ⟨w, hw, rfl, h⟩
    · exact Dat.hub_down (D := D) (v := v) ⟨w, hw, rfl, h⟩
  have hroute : ∀ (v w : N), G.Adj v.1 w.1 → (D.gr s(v.1, w.1)).Reachable (D.nx v, D.ny v) (D.nx w, D.ny w) := by
    intro v w hw
    refine (hhub v w hw).trans (SimpleGraph.Reachable.trans (v := D.hub s(v.1, w.1) (pos w.1).1 (pos w.1).2) ?_ ?_)
    · exact Dat.hub_joined (D := D) ((hreach _ _ hw).mono fun p hp => ⟨hw, hp⟩)
    · have := hhub w v hw.symm
      rw [Sym2.eq_swap] at this
      exact this.symm
  -- the places of the nodes
  let place : Fin n → ℤ × ℤ := fun v =>
    if h : ∃ w, G.Adj v w then (D.nx ⟨v, h⟩, D.ny ⟨v, h⟩) else (D.s * (1 + (v.1 % W : ℕ)) + 3 * C, D.s * (1 + (v.1 / W : ℕ)) + 3 * C)
  have place_N : ∀ v : N, place v.1 = (D.nx v, D.ny v) := fun v => dite_eq_left v.2
  have hk : ∀ v : N, 0 ≤ D.k v ∧ D.k v < 2 * C := fun v => ⟨D.k_nonneg v, D.k_lt v⟩
  have hk' : ∀ v : N, 0 ≤ D.C + D.k v ∧ D.C + D.k v < D.s := fun v => by
    have := hk v
    rw [show D.C = (C : ℤ) from rfl]; omega
  have hnode : ∀ (v : N) (w : Fin n), place w = (D.nx v, D.ny v) → w = v.1 := by
    intro v w h
    by_cases hw : ∃ x, G.Adj w x
    · rw [place_N ⟨w, hw⟩, Prod.mk.injEq] at h
      have k1 := hk v
      have k2 := hk ⟨w, hw⟩
      obtain ⟨h1, h2⟩ := h
      obtain ⟨a1, b1⟩ := div_unique h1 (by simp only [D]; omega) (by simp only [D] at *; omega) (by simp only [D]; omega) (by simp only [D] at *; omega)
      obtain ⟨a2, b2⟩ := div_unique h2 (by simp only [D]; omega) (by simp only [D] at *; omega) (by simp only [D]; omega) (by simp only [D] at *; omega)
      exact congrArg Subtype.val (D.k_inj a1 a2 (by omega))
    · simp only [place, dite_eq_right hw, Prod.mk.injEq] at h
      have k1 := hk v
      obtain ⟨a1, b1⟩ := div_unique h.1 (by omega) (by omega) (by simp only [D]; omega) (by simp only [D] at *; omega)
      simp only [D] at b1 k1
      omega
  -- the wires
  have hwire : ∀ e : Sym2 (Fin n), ∃ l : List (ℤ × ℤ), e ∈ G.edgeSet →
      ∃ v w : N, e = s(v.1, w.1) ∧ l.IsChain (D.gr e).Adj ∧ l.Nodup ∧ l.head? = some (D.nx v, D.ny v) ∧ l.getLast? = some (D.nx w, D.ny w) := by
    intro e
    by_cases he : e ∈ G.edgeSet
    · induction e with
      | _ v w =>
        have hvw : G.Adj v w := he
        obtain ⟨p, hp⟩ := (hroute ⟨v, w, hvw⟩ ⟨w, v, hvw.symm⟩ hvw).exists_isPath
        refine ⟨p.support, fun _ => ⟨⟨v, w, hvw⟩, ⟨w, v, hvw.symm⟩, rfl, p.isChain_adj_support, hp.support_nodup, ?_, ?_⟩⟩
        · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
        · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
    · exact ⟨[], fun h => absurd h he⟩
  choose wire hwire using hwire
  have hb : ∀ e x y, D.U e x y → 1 ≤ x ∧ x ≤ (W : ℤ) ∧ 1 ≤ y ∧ y ≤ (H : ℤ) := fun e x y h => hbox e h.1 _ h.2
  have hDC : 1 ≤ D.C := by simp only [D]; exact_mod_cast hC
  -- every point of a wire is a node of this edge or an inner point
  have hpt : ∀ e ∈ G.edgeSet, ∀ p ∈ wire e, (∃ v : N, v.1 ∈ e ∧ p = (D.nx v, D.ny v)) ∨
      ∃ a b, [a, p, b] <:+: wire e ∧ (D.gr e).Adj a p ∧ (D.gr e).Adj p b ∧ a ≠ b := by
    intro e he p hp
    obtain ⟨v, w, h1, h2, h3, h4, h5⟩ := hwire e he
    by_cases hv : p = (D.nx v, D.ny v)
    · exact Or.inl ⟨v, by rw [h1]; exact Sym2.mem_mk_left _ _, hv⟩
    by_cases hw : p = (D.nx w, D.ny w)
    · exact Or.inl ⟨w, by rw [h1]; exact Sym2.mem_mk_right _ _, hw⟩
    right
    refine inner h2 h3 hp ?_ ?_
    · rw [h4]; intro h; exact hv (Option.some.inj h).symm
    · rw [h5]; intro h; exact hw (Option.some.inj h).symm
  have hadj : ∀ e ∈ G.edgeSet, ∀ p ∈ wire e, ∃ q, (D.gr e).Adj p q := by
    intro e he p hp
    rcases hpt e he p hp with ⟨v, hv, rfl⟩ | ⟨a, b, -, -, h, -⟩
    · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
      have hw : G.Adj v.1 w := he
      have hr := hroute v ⟨w, v.1, hw.symm⟩ hw
      obtain ⟨q⟩ := hr
      have hne : (D.nx v, D.ny v) ≠ (D.nx ⟨w, v.1, hw.symm⟩, D.ny ⟨w, v.1, hw.symm⟩) := by
        intro h
        exact hw.ne (hnode ⟨w, v.1, hw.symm⟩ v.1 (by rw [place_N]; exact h))
      obtain ⟨x, h, -, -⟩ := q.exists_eq_cons_of_ne hne
      exact ⟨_, h⟩
    · exact ⟨b, h⟩
  have hat : ∀ e ∈ G.edgeSet, ∀ v : N, (D.nx v, D.ny v) ∈ wire e → v.1 ∈ e := by
    intro e he v hv
    obtain ⟨q, hq⟩ := hadj e he _ hv
    rcases Dat.at_node hq with h | h | h | h <;> obtain ⟨w, -, rfl, -⟩ := h <;> exact Sym2.mem_mk_left _ _
  refine ⟨{ node := place, wire := wire, node_injective := ?_, node_mem := ?_, wire_mem := ?_, wire_chain := ?_, wire_ends := ?_, wire_node := ?_, wire_cross := ?_ }⟩
  · intro v w hvw
    by_cases hv : ∃ x, G.Adj v x
    · exact (hnode ⟨v, hv⟩ w (by rw [← hvw]; exact place_N ⟨v, hv⟩)).symm
    by_cases hw : ∃ x, G.Adj w x
    · exact hnode ⟨w, hw⟩ v (by rw [hvw]; exact place_N ⟨w, hw⟩)
    simp only [place, dite_eq_right hv, dite_eq_right hw, Prod.mk.injEq] at hvw
    obtain ⟨a1, -⟩ := div_unique hvw.1 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨a2, -⟩ := div_unique hvw.2 (by omega) (by omega) (by omega) (by omega)
    have a1 : v.1 % W = w.1 % W := by omega
    have a2 : v.1 / W = w.1 / W := by omega
    have b1 := Nat.div_add_mod v.1 W
    have b2 := Nat.div_add_mod w.1 W
    rw [a1, a2, b2] at b1
    exact Fin.ext b1.symm
  · intro v
    push_cast
    have e1 : ((6 * C + 1 : ℤ)) = D.s := hs.symm
    rw [e1]
    by_cases hv : ∃ x, G.Adj v x
    · have k1 := hk ⟨v, hv⟩
      obtain ⟨x, hx⟩ := hv
      have h2 := hbox _ hx _ (hreach _ _ hx).left_mem
      rw [place_N ⟨v, x, hx⟩]
      have h3 := block_box (s := D.s) (t := D.C + D.k ⟨v, x, hx⟩) h2.1 h2.2.1 (hk' _).1 (hk' _).2
      have h4 := block_box (s := D.s) (t := D.C + D.k ⟨v, x, hx⟩) h2.2.2.1 h2.2.2.2 (hk' _).1 (hk' _).2
      exact ⟨h3.1, h3.2, h4.1, h4.2⟩
    · simp only [place, dite_eq_right hv]
      have hW : 0 < W := by
        rcases Nat.eq_zero_or_pos W with h | h
        · subst h; have := v.2; omega
        · exact h
      have h1 : v.1 % W < W := Nat.mod_lt _ hW
      have h2 : v.1 / W < H := Nat.div_lt_of_lt_mul (lt_of_lt_of_le v.2 hn)
      generalize v.1 % W = a at h1 ⊢
      generalize v.1 / W = b at h2 ⊢
      have h3 := block_box (s := D.s) (t := 3 * C) (x := 1 + (a : ℕ)) (W := W) (by omega) (by omega) (by omega) (by omega)
      have h4 := block_box (s := D.s) (t := 3 * C) (x := 1 + (b : ℕ)) (W := H) (by omega) (by omega) (by omega) (by omega)
      exact ⟨h3.1, h3.2, h4.1, h4.2⟩
  · intro e he p hp
    obtain ⟨q, hq⟩ := hadj e he p hp
    have := adj_box hDC (hb e) hq
    rw [hs] at this
    push_cast
    exact this
  · intro e he
    obtain ⟨v, w, h1, h2, h3, h4, h5⟩ := hwire e he
    exact ⟨h2.imp fun a b h => gridStep_of_adj h, h3⟩
  · intro e he
    obtain ⟨v, w, h1, h2, h3, h4, h5⟩ := hwire e he
    exact ⟨v.1, w.1, h1, by rw [h4, place_N], by rw [h5, place_N]⟩
  · intro e he v hv
    rcases hpt e he _ hv with ⟨v', hv', h⟩ | ⟨a, b, -, -, h, -⟩
    · rw [hnode v' v h]; exact hv'
    · by_cases hv' : ∃ w, G.Adj v w
      · rw [place_N ⟨v, hv'⟩] at hv
        exact hat e he ⟨v, hv'⟩ hv
      · simp only [place, dite_eq_right hv'] at h
        exact absurd h (adj_gap (D := D) hDC)
  · intro e he f hf hef p hpe hpf
    by_cases hp : ∃ v : N, p = (D.nx v, D.ny v)
    · obtain ⟨v, rfl⟩ := hp
      exact Or.inl ⟨v.1, hat e he v hpe, hat f hf v hpf, (place_N v).symm⟩
    · right
      push Not at hp
      rcases hpt e he p hpe with ⟨v', -, h⟩ | ⟨a, b, i1, h1, h2, -⟩
      · exact absurd h (hp v')
      rcases hpt f hf p hpf with ⟨v', -, h⟩ | ⟨a', b', i2, h1', h2', -⟩
      · exact absurd h (hp v')
      rcases Dat.cross hef hp h1 h2 h1' h2' with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
      · exact ⟨true, ⟨a, b, i1, by simp [a1, a2]⟩, ⟨a', b', i2, by simp [a3, a4]⟩⟩
      · exact ⟨false, ⟨a, b, i1, by simp [a1, a2]⟩, ⟨a', b', i2, by simp [a3, a4]⟩⟩

end PlanarLayout.Mesh
