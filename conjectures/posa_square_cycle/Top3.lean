import conjectures.posa_square_cycle.Window

/-!
**`u ≥ 4` is impossible**: at most three heavy points; with the pairs of the light points in place, the
Main Lemma applies.
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

theorem Near.symm {t t' : ℕ} (h : Near c t t') : Near c t' t := by
  rcases h with h | h | h
  exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]

/-- with three heavy points, no other point has a pair -/
theorem tri_quiet (h : Sys G H S N d c k u L) (hu : 4 ≤ u) {p q v : V} (hp : p ∈ H) (hq : q ∈ H)
    (hv : v ∈ H) (hpq : p ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) (dp : u ≤ #(nonN G H p) + 1)
    (dq : u ≤ #(nonN G H q) + 1) (dv : u ≤ #(nonN G H v) + 1) :
    6 ≤ u ∧ ∀ z ∈ H, z ≠ p → z ≠ q → z ≠ v → #(nonN G H z) + 2 ≤ u ∧ #(pr S c z) = 0 := by
  have gpq := h.tops_apart hu hp hq hpq dp dq
  obtain ⟨g1, g2, cv, np, uni⟩ := h.tops_edge hu hp hq hv gpq hvp hvq dp dq dv
  obtain ⟨-, -, -, nq, -⟩ := h.tops_edge hu hq hp hv gpq.symm hvq hvp dq dp dv
  have pE : p ∉ (nonN G H v).erase v := fun hh => (mem_non.1 (mem_erase.1 hh).2).2 g1
  have cE : #((nonN G H v).erase v) + 1 = #(nonN G H v) :=
    card_erase_add_one (self_non hv)
  have cp : #(nonN G H p) + 1 = u := by rw [np, card_insert_of_notMem pE]; omega
  have hE : ∀ z ∈ (nonN G H v).erase v, z ∈ H ∧ z ≠ v ∧ v ∈ nonN G H z ∧ p ∈ nonN G H z ∧
      q ∈ nonN G H z ∧ #(nonN G H z) + 2 ≤ u := by
    intro z hz
    obtain ⟨zv, zn⟩ := mem_erase.1 hz
    have zH := (mem_non.1 zn).1
    refine ⟨zH, zv, symm_non hv zn, symm_non hp (np ▸ mem_insert_of_mem hz),
      symm_non hq (nq ▸ mem_insert_of_mem hz), ?_⟩
    by_contra hh
    exact (mem_non.1 zn).2 (h.tops_apart hu hv zH zv.symm dv (by omega))
  obtain ⟨e, he⟩ := card_pos.1 (show 0 < #((nonN G H v).erase v) by omega)
  have u6 : 6 ≤ u := by
    obtain ⟨eH, ev, e1, e2, e3, e4⟩ := hE e he
    have ep : e ≠ p := by rintro rfl; exact pE he
    have eq' : e ≠ q := by rintro rfl; exact (mem_non.1 (mem_erase.1 he).2).2 g2
    have : ({v, p, q, e} : Finset V) ⊆ nonN G H e := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨e1, e2, e3, self_non eH⟩
    have := card_le_card this
    rw [card_insert_of_notMem (by simp [hvp, hvq, ev.symm]),
      card_insert_of_notMem (by simp [hpq, ep.symm]), card_pair eq'.symm] at this
    omega
  refine ⟨u6, fun z hz zp zq zv => ?_⟩
  have light : #(nonN G H z) + 2 ≤ u := by
    by_cases hzE : z ∈ nonN G H v
    · exact (hE z (mem_erase.2 ⟨zv, hzE⟩)).2.2.2.2.2
    · have := uni z hz hzE zp zq
      omega
  refine ⟨light, ?_⟩
  by_contra hh
  obtain ⟨s, hs⟩ := card_pos.1 (Nat.pos_of_ne_zero hh)
  rw [pr, mem_filter] at hs
  have := h.pairs hp
  obtain ⟨t, t1, t2, hf⟩ := h.far_exists (x := p) (by omega) s
  have hf' : ¬ Near c t s := fun n => hf n.symm
  have fin : ∀ e ∈ (nonN G H v).erase v, e ≠ z → e ∈ S t → e ∈ S (t + 1) → False :=
    fun e he ez e1 e2 =>
      hf' (h.light_far (by omega) ez (hE e he).2.2.2.2.2 light e1 e2 hs.2.1 hs.2.2)
  by_cases hzE : z ∈ nonN G H v
  · have hzE' := mem_erase.2 ⟨zv, hzE⟩
    have pz := (hE z hzE').2.2.2.1
    have zp' : z ∈ nonN G H p := np ▸ mem_insert_of_mem hzE'
    obtain ⟨w, hw, -, -, -, A, B, hs', k1, k2⟩ := h.stuck_one (Ne.symm zp) (by omega) (by omega)
      hf' t1 t2 hs.2.1 hs.2.2 (by rw [union_eq_left.2 (singleton_subset_iff.2 pz)]; omega)
    have e : nonN G H p ∪ {z, w} = nonN G H p ∪ {w} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (h | rfl | rfl) <;> tauto
      · tauto
    rw [e] at k1 k2
    have k3 := card_union_le (nonN G H p) {w}
    rw [card_singleton] at k3
    obtain ⟨r1, r2⟩ := hs'.eq h (by omega) k1 k2
    obtain ⟨e', he', ne'⟩ := exists_mem_ne (show 1 < #((nonN G H v).erase v) by omega) z
    have : e' ∈ nonN G H p ∪ {w} := mem_union_left _ (np ▸ mem_insert_of_mem he')
    exact fin e' he' ne' (r1 ▸ this) (r2 ▸ this)
  · have dz := uni z hz hzE zp zq
    obtain ⟨A, B, hs', k1, k2⟩ := h.stuck_two (Ne.symm zp) (by omega) (by omega)
      hf' t1 t2 hs.2.1 hs.2.2 (fun w => (card_union_le _ _).trans_lt
        (by have := card_le_two (a := p) (b := w); omega))
    have k3 := card_union_le (nonN G H p) {z}
    rw [card_singleton] at k3
    obtain ⟨r1, r2⟩ := hs'.eq h (by omega) k1 k2
    have : e ∈ nonN G H p ∪ {z} := mem_union_left _ (np ▸ mem_insert_of_mem he)
    exact fin e he (by rintro rfl; exact hzE (mem_erase.1 he).2) (r1 ▸ this) (r2 ▸ this)

/-- the Main Lemma when all pairs outside `R` are at `z` and `z + 1` -/
theorem close' (h : Sys G H S N d c k u L) (hc17 : 17 ≤ c) {R : Finset V}
    (hO : ∀ t, ∃ x ∈ S t, x ∉ R)
    (hRH : R ⊆ H) {b : ℕ} (hb : ∀ z ∈ H, z ∉ R → #(nonN G H z) ≤ b + 1)
    (hs : 3 * b + 7 + #R ≤ #H ∧ 23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4)
    (z : ℕ)
    (hW : ∀ x ∈ H, x ∉ R → ∀ t, x ∈ S t → x ∈ S (t + 1) → t % c = z % c ∨ t % c = (z + 1) % c)
    (hB : ∀ t, (∀ x, x ∈ S t → x ∈ S (t + 1) → x ∈ R) → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1 ∨
      R.Nonempty ∧ #R + 2 ≤ u ∧ ∀ x ∈ R, x ∈ S t ∧ x ∈ S (t + 1)) : False := by
  have key : ∀ t, z + 2 ≤ t → t ≤ z + 2 + (c - 3) → ∀ x, x ∈ S t → x ∈ S (t + 1) → x ∈ R := by
    intro t h1 h2 x x1 x2
    by_contra hx
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    rcases hW x (h.sub _ x1) hx _ x1 x2 with e | e
    · have := Nat.ModEq.add_left_cancel' z (show z + (2 + i) ≡ z + 0 [MOD c] by
        rw [← add_assoc]; exact e)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
      omega
    · have := Nat.ModEq.add_left_cancel' (z + 1) (show z + 1 + (1 + i) ≡ z + 1 + 0 [MOD c] by
        rw [show z + 1 + (1 + i) = z + 2 + i by ring]; exact e)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
      omega
  exact h.main (Or.inl (by omega)) hO hRH hb hs key fun t h1 h2 => hB t (key t h1 h2)

theorem close (h : Sys G H S N d c k u L) (hc17 : 17 ≤ c) {R : Finset V} (cR : #R < u)
    (hRH : R ⊆ H) {b : ℕ} (hb : ∀ z ∈ H, z ∉ R → #(nonN G H z) ≤ b + 1)
    (hs : 3 * b + 7 + #R ≤ #H ∧ 23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4)
    (z : ℕ)
    (hW : ∀ x ∈ H, x ∉ R → ∀ t, x ∈ S t → x ∈ S (t + 1) → t % c = z % c ∨ t % c = (z + 1) % c)
    (hB : ∀ t, (∀ x, x ∈ S t → x ∈ S (t + 1) → x ∈ R) → k ≤ #(S t) + 1 ∨ k ≤ #(S (t + 1)) + 1 ∨
      R.Nonempty ∧ #R + 2 ≤ u ∧ ∀ x ∈ R, x ∈ S t ∧ x ∈ S (t + 1)) : False :=
  h.close' hc17 (fun t => exists_mem_notMem_of_card_lt_card (by have := h.low t; omega)) hRH hb hs z
    hW hB

/-- a neighbour in a place, outside a small set -/
theorem partner (h : Sys G H S N d c k u L) {j : ℕ} {x : V} {Q : Finset V}
    (hc : #(nonN G H x) + #Q < u) : ∃ y ∈ S j, G.Adj x y ∧ y ∉ Q :=
  exists_partner (h.sub j) (by have := h.low j; have := card_union_le (nonN G H x) Q; omega)

/-- the case in which every point has a partner outside `R` -/
theorem close_gen (h : Sys G H S N d c k u L) (hc17 : 17 ≤ c) {R : Finset V} (hR : R ⊆ H)
    (cR : #R < u) (z b l : ℕ) (l1 : l ≤ 1)
    (hW : ∀ x ∈ H, x ∉ R → ∀ t, x ∈ S t → x ∈ S (t + 1) → t % c = z % c ∨ t % c = (z + 1) % c)
    (hb : ∀ x ∈ H, x ∉ R → #(nonN G H x) ≤ b + 1 ∧ lm S c x ≤ l) 
    (hs : 3 * b + 7 + #R ≤ #H ∧ 23 + 12 * b + 6 * #R ≤ 4 * #H ∧ u + 3 * #R + 6 < 2 * k ∧ #R ≤ 4)
    (hP : ∀ j, ∀ x ∈ S j, x ∉ R → ∃ y ∈ S j, G.Adj x y ∧ y ∉ R)
    (hn : 2 * #R + 2 * l + (4 * b + 5 + #R - #H) < u + 2 ∨ R.Nonempty ∧ #R + 2 ≤ u ∧
      2 * #R + 2 * l + (4 * b + 5 + #R - #H) < u + 3) : False := by
  refine h.close hc17 cR hR (fun x h1 h2 => (hb x h1 h2).1) hs z hW fun t hX => ?_
  obtain ⟨x, x1, xR⟩ := exists_mem_notMem_of_card_lt_card (show #R < #(S t) by have := h.low t; omega)
  obtain ⟨x', x2, xR'⟩ := exists_mem_notMem_of_card_lt_card
    (show #R < #(S (t + 1)) by have := h.low (t + 1); omega)
  obtain ⟨y, y1, g, yR⟩ := hP t x x1 xR
  obtain ⟨y', y2, g', yR'⟩ := hP (t + 1) x' x2 xR'
  have sub : S t ∩ S (t + 1) ⊆ R := fun a ha => hX a (mem_inter.1 ha).1 (mem_inter.1 ha).2
  have cX := card_le_card sub
  rcases h.places hR (fun a h1 h2 => (hb a h1 h2).1) hs.1 hX (fun a h1 h2 => (hb a h1 h2).2) l1
    subset_rfl x1 y1 x2 y2 xR xR' g g' (by rintro rfl; exact yR (hX y y1 y2)) yR yR' with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · refine Or.inr (Or.inr ?_)
    rcases hn with hn | ⟨h1, h2, h3⟩
    · omega
    · have := eq_of_subset_of_card_le sub (by omega)
      exact ⟨h1, h2, fun a ha => by rwa [← this, mem_inter] at ha⟩

end Sys

end Posa
