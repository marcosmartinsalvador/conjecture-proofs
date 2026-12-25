import conjectures.posa_square_cycle.Ex

/-!
**Heavy points** (`u ≥ 4`): points with at least `u - 2` nonN-neighbours in `H`.
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

/-- a joined heavy pair and a third heavy point: a triangle, and all other points are joined to the
three, or to none of them -/
theorem tops_edge (h : Sys G H S N d c k u L) (hu : 4 ≤ u) {p q v : V} (hp : p ∈ H) (hq : q ∈ H)
    (hv : v ∈ H) (gpq : G.Adj p q) (hvp : v ≠ p) (hvq : v ≠ q) (dp : u ≤ #(nonN G H p) + 1)
    (dq : u ≤ #(nonN G H q) + 1) (dv : u ≤ #(nonN G H v) + 1) :
    G.Adj v p ∧ G.Adj v q ∧ #(nonN G H v) + 1 = u ∧
      (nonN G H p = insert p ((nonN G H v).erase v)) ∧
      ∀ x ∈ H, x ∉ nonN G H v → x ≠ p → x ≠ q → #(nonN G H x) = 1 := by
  have hc := h.hc
  have ep := h.deg p hp; have eq := h.deg q hq; have ev := h.deg v hv
  have hz : ∀ z ∈ H, G.Adj v z → z ≠ p → z ≠ q → #(nonN G H z) = 1 ∧ #(nonN G H v) + 1 = u := by
    intro z hz gz zp zq
    have ez := h.deg z hz
    have := card_pos.2 ⟨z, self_non (G := G) hz⟩
    by_contra hh
    have := (h.f1 p hp q hq v hv z hz gpq gz ⟨hvp.symm, zp.symm, hvq.symm, zq.symm⟩ (by omega)
      (by omega)).1
    omega
  obtain ⟨z, hzH, gz, nz⟩ := h.nbr hv {p, q} (card_le_two.trans (by omega))
  simp only [mem_insert, mem_singleton, not_or] at nz
  have cv := (hz z hzH gz nz.1 nz.2).2
  have uni : ∀ x ∈ H, x ∉ nonN G H v → x ≠ p → x ≠ q → #(nonN G H x) = 1 := fun x hx hn xp xq =>
    (hz x hx (by by_contra hh; exact hn (mem_non.2 ⟨hx, hh⟩)) xp xq).1
  -- a nonN-neighbour of a heavy point is not joined to `v`, or is the other end
  have sub : ∀ a ∈ H, a ≠ v → (∀ y ∈ H, G.Adj a y → True) → ∀ y ∈ nonN G H a, y ≠ a → y ≠ p → y ≠ q →
      y ∈ nonN G H v := by
    intro a ha hav _ y hy ya yp yq
    by_contra hh
    have h1 := uni y (mem_non.1 hy).1 hh yp yq
    have h2 : ({y, a} : Finset V) ⊆ nonN G H y := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨self_non (mem_non.1 hy).1, symm_non ha hy⟩
    have := card_le_card h2
    rw [card_pair ya, h1] at this
    omega
  have main : ∀ a b, a ∈ H → b ∈ H → G.Adj a b → v ≠ a → v ≠ b → u ≤ #(nonN G H a) + 1 →
      u ≤ #(nonN G H b) + 1 → (∀ y, y ≠ p → y ≠ q → y ≠ a ∧ y ≠ b) → (∀ y, y ≠ a → y ≠ b → y ≠ p ∧ y ≠ q) →
      G.Adj v a := by
    intro a b ha hb gab va vb da db t1 t2
    by_contra hva
    have m1 : a ∈ nonN G H v := mem_non.2 ⟨ha, hva⟩
    have s1 : nonN G H a ⊆ nonN G H v := by
      intro y hy
      by_cases ya : y = a
      · exact ya ▸ m1
      have yb : y ≠ b := fun e => (mem_non.1 hy).2 (e ▸ gab)
      exact sub a ha va.symm (fun _ _ _ => trivial) y hy ya (t2 y ya yb).1 (t2 y ya yb).2
    have e1 : nonN G H a = nonN G H v := eq_of_subset_of_card_le s1 (by omega)
    by_cases hvb : G.Adj v b
    · have s2 : nonN G H b ⊆ insert b (((nonN G H v).erase v).erase a) := by
        intro y hy
        rw [mem_insert]
        by_cases yb : y = b
        · exact Or.inl yb
        have ya : y ≠ a := fun e => (mem_non.1 hy).2 (e ▸ gab.symm)
        have yv : y ≠ v := fun e => (mem_non.1 hy).2 (e ▸ hvb.symm)
        exact Or.inr (mem_erase.2 ⟨ya, mem_erase.2 ⟨yv,
          sub b hb vb.symm (fun _ _ _ => trivial) y hy yb (t2 y ya yb).1 (t2 y ya yb).2⟩⟩)
      have := (card_le_card s2).trans (card_insert_le _ _)
      rw [card_erase_of_mem (mem_erase.2 ⟨va.symm, m1⟩), card_erase_of_mem (self_non hv)] at this
      omega
    · have : b ∈ nonN G H a := e1 ▸ mem_non.2 ⟨hb, hvb⟩
      exact (mem_non.1 this).2 gab
  have g1 := main p q hp hq gpq hvp hvq dp dq (fun y a b => ⟨a, b⟩) (fun y a b => ⟨a, b⟩)
  have g2 := main q p hq hp gpq.symm hvq hvp dq dp (fun y a b => ⟨b, a⟩) (fun y a b => ⟨b, a⟩)
  refine ⟨g1, g2, cv, ?_, uni⟩
  refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · rw [mem_insert, mem_erase]
    by_cases yp : y = p
    · exact Or.inl yp
    have yq : y ≠ q := fun e => (mem_non.1 hy).2 (e ▸ gpq)
    have yv : y ≠ v := fun e => (mem_non.1 hy).2 (e ▸ g1.symm)
    exact Or.inr ⟨yv, sub p hp hvp.symm (fun _ _ _ => trivial) y hy yp yp yq⟩
  · refine (card_insert_le _ _).trans ?_
    rw [card_erase_of_mem (self_non hv)]
    omega

/-- three pairs of one point do not lie next to one place -/
theorem near_two (h : Sys G H S N d c k u L) {x : V} {t t' s : ℕ} (x1 : x ∈ S t)
    (x2 : x ∈ S (t + 1)) (x3 : x ∈ S t') (x4 : x ∈ S (t' + 1)) (hf : ¬ Near c t t')
    (n1 : Near c t s) (n2 : Near c t' s) : False := by
  have key : ∀ t t', x ∈ S t → x ∈ S (t + 1) → x ∈ S t' → x ∈ S (t' + 1) → (t + 1) % c = s % c →
      (s + 1) % c = t' % c → False := by
    intro t t' x1 x2 x3 x4 e1 e2
    have e3 : (t + 2) % c = t' % c := by
      rw [← e2, ← Nat.mod_add_mod s, ← e1, Nat.mod_add_mod]
    obtain ⟨q1, q2⟩ := h.S_eq e3
    exact h.four t x x1 x2 (q1 ▸ x3) (q2 ▸ x4)
  rcases n1 with n1 | n1 | n1 <;> rcases n2 with n2 | n2 | n2
  · exact hf (Or.inl (n1.trans n2.symm))
  · exact hf (Or.inr (Or.inr (n2.trans n1.symm)))
  · exact hf (Or.inr (Or.inl (by rw [← n2, ← Nat.mod_add_mod t, n1, Nat.mod_add_mod])))
  · exact hf (Or.inr (Or.inl (n1.trans n2.symm)))
  · refine hf (Or.inl ?_)
    have : t + 1 ≡ t' + 1 [MOD c] := n1.trans n2.symm
    exact Nat.ModEq.add_right_cancel' 1 this
  · exact key t t' x1 x2 x3 x4 n1 n2
  · exact hf (Or.inr (Or.inr (by rw [← n1, ← Nat.mod_add_mod t', n2, Nat.mod_add_mod])))
  · exact key t' t x3 x4 x1 x2 n2 n1
  · exact hf (Or.inl (n1.symm.trans n2))

/-- if a light point has two far pairs, no other light point has a pair -/
theorem light_single (h : Sys G H S N d c k u L) (hu : 3 ≤ u) {w z : V} (hwz : w ≠ z)
    (dw : #(nonN G H w) + 2 ≤ u) (dz : #(nonN G H z) + 2 ≤ u) {t t' s : ℕ} (w1 : w ∈ S t)
    (w2 : w ∈ S (t + 1)) (w3 : w ∈ S t') (w4 : w ∈ S (t' + 1)) (hf : ¬ Near c t t')
    (z1 : z ∈ S s) (z2 : z ∈ S (s + 1)) : False :=
  h.near_two w1 w2 w3 w4 hf (h.light_far hu hwz dw dz w1 w2 z1 z2)
    (h.light_far hu hwz dw dz w3 w4 z1 z2)

/-- a point with three pairs has one far from any given place -/
theorem far_exists (h : Sys G H S N d c k u L) {x : V} (h3 : 3 ≤ #(pr S c x)) (t : ℕ) :
    ∃ t', x ∈ S t' ∧ x ∈ S (t' + 1) ∧ ¬ Near c t t' := by
  by_contra hh
  push Not at hh
  have hn : ∀ a ∈ pr S c x, a < c ∧ x ∈ S a ∧ x ∈ S (a + 1) ∧ Near c t a := fun a ha => by
    rw [pr, mem_filter, mem_range] at ha
    exact ⟨ha.1, ha.2.1, ha.2.2, hh a ha.2.1 ha.2.2⟩
  obtain ⟨a, ha, na⟩ := exists_mem_notMem_of_card_lt_card
    (show #({t % c, (t + 1) % c} : Finset ℕ) < #(pr S c x) from card_le_two.trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at na
  obtain ⟨a1, a2, a3, a4⟩ := hn a ha
  obtain ⟨b, hb, nb⟩ := exists_mem_notMem_of_card_lt_card
    (show #({t % c, a} : Finset ℕ) < #(pr S c x) from card_le_two.trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at nb
  obtain ⟨b1, b2, b3, b4⟩ := hn b hb
  unfold Near at a4 b4
  rw [Nat.mod_eq_of_lt a1] at a4
  rw [Nat.mod_eq_of_lt b1] at b4
  have a5 := (a4.resolve_left (Ne.symm na.1)).resolve_left (Ne.symm na.2)
  rcases b4.resolve_left (Ne.symm nb.1) with b5 | b5
  · have e1 := (h.S_eq a5).2
    have e2 : (t + 1) % c = b % c := by rw [b5, Nat.mod_eq_of_lt b1]
    have e3 := h.S_eq e2
    exact h.four a x a2 a3 (by rw [show a + 2 = a + 1 + 1 by omega, e1, e3.1]; exact b2)
      (by
        have : (a + 2) % c = (t + 1) % c := by
          rw [show a + 2 = a + 1 + 1 by omega, ← Nat.mod_add_mod, a5, Nat.mod_add_mod]
        rw [show a + 3 = a + 2 + 1 by omega, (h.S_eq this).2, e3.2]; exact b3)
  · have : a + 1 ≡ b + 1 [MOD c] := a5.trans b5.symm
    have := Nat.ModEq.add_right_cancel' 1 this
    rw [Nat.ModEq, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1] at this
    exact nb.2 this.symm

/-- a point with more than `u - 2` nonN-neighbours has only light nonN-neighbours -/
theorem big_apart (h : Sys G H S N d c k u L) (hu : 2 ≤ u) {s t : V} (hs : s ∈ H) (ht : t ∈ H)
    (hst : s ≠ t) (hbig : u ≤ #(nonN G H s)) (dt : u ≤ #(nonN G H t) + 1)
    (hle : #(nonN G H t) ≤ #(nonN G H s)) : G.Adj s t := by
  by_contra gst
  have hc := h.hc; have hH := h.hH; have hk := h.hk
  have es := h.deg s hs; have et := h.deg t ht
  have hts : t ∈ nonN G H s := mem_non.2 ⟨ht, gst⟩
  have hst' : s ∈ nonN G H t := symm_non hs hts
  have pos : ∀ z ∈ H, 0 < #(nonN G H z) := fun z hz => card_pos.2 ⟨z, self_non hz⟩
  have ps := h.pairs hs
  -- an exact edge at `t` for every neighbour of `s`
  have ex : ∀ z ∈ H, G.Adj s z → ∃ g ∈ H, G.Adj t g ∧ g ≠ z ∧ c + 2 ≤ d t + d g := by
    intro z hz gz
    by_cases h1 : u ≤ #(nonN G H t)
    · obtain ⟨g, hg, gg, ng⟩ := h.nbr ht {z} (by simp)
      rw [mem_singleton] at ng
      have := h.deg g hg; have := pos g hg
      exact ⟨g, hg, gg, ng, by omega⟩
    · obtain ⟨g, hg, ng⟩ := exists_mem_notMem_of_card_lt_card
        (show #(nonN G H t) < #(nonN G H s) by omega)
      have hgH := (mem_non.1 hg).1
      have gg : G.Adj t g := by by_contra hh; exact ng (mem_non.2 ⟨hgH, hh⟩)
      have h2 : ({g, s} : Finset V) ⊆ nonN G H g := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨self_non hgH, symm_non hs hg⟩
      have := card_le_card h2
      rw [card_pair (by rintro rfl; exact ng hst')] at this
      have := h.deg g hgH
      exact ⟨g, hgH, gg, fun e => (mem_non.1 hg).2 (e ▸ gz), by omega⟩
  have uni : ∀ z ∈ H, G.Adj s z → #(nonN G H z) = 1 ∧ #(nonN G H s) = u ∧ d s + d z = c + 2 := by
    intro z hz gz
    obtain ⟨g, hg, gg, ng, eg⟩ := ex z hz gz
    have := h.deg z hz; have := pos z hz
    have := (h.f1 s hs z hz t ht g hg gz gg ⟨hst, fun e => gst (e ▸ gg).symm,
      fun e => gst (e ▸ gz), ng.symm⟩ (by omega) eg).1
    omega
  obtain ⟨z0, hz0, gz0, -⟩ := h.nbr hs ∅ (by simp)
  obtain ⟨-, cs, e0⟩ := uni z0 hz0 gz0
  obtain ⟨o, hub⟩ := h.hub_of_two hs ht hst gst cs.le (by omega)
    (fun z hz gz => by have := uni z hz gz; omega) (fun v hv gv => by
      obtain ⟨g, hg, gg, ng, eg⟩ := ex v hv gv
      have := (h.f1 s hs v hv t ht g hg gv gg ⟨hst, fun e => gst (e ▸ gg).symm,
        fun e => gst (e ▸ gv), ng.symm⟩ (uni v hv gv).2.2.ge eg).2.1
      have := h.deg g hg
      exact ⟨g, hg, gg, ng, eg, by omega⟩)
  obtain ⟨r, hr, nr⟩ := exists_mem_notMem_of_card_lt_card
    (show #({o % c, (o + 1) % c} : Finset ℕ) < #(pr S c s) from card_le_two.trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at nr
  rw [pr, mem_filter, mem_range] at hr
  have hr' := Nat.mod_eq_of_lt hr.1
  obtain ⟨r1, r2⟩ := h.hub_pair hub cs.le hr.2.1 hr.2.2 (by rw [hr']; exact nr.1)
    (by rw [hr']; exact nr.2)
  refine h.extreme (by omega) hub (M := nonN G H s) (filter_subset _ _) cs (fun x hx => ?_)
    (fun y hy hyM => (uni y hy (by by_contra hh; exact hyM (mem_non.2 ⟨hy, hh⟩))).1)
  have hxH := (mem_non.1 hx).1
  have dx : #(nonN G H x) ≤ u := by
    by_cases xs : x = s
    · rw [xs, cs]
    by_contra hh
    obtain ⟨z, hz, gz, nz⟩ := h.nbr hxH {z0} (by simp)
    rw [mem_singleton] at nz
    have := h.deg z hz; have := pos z hz; have := h.deg x hxH
    have := (h.f1 x hxH z hz s hs z0 hz0 gz gz0 ⟨xs, fun e => (mem_non.1 hx).2 (e ▸ gz0),
      fun e => (mem_non.1 hx).2 (e ▸ gz).symm, nz⟩ (by omega) e0.ge).1
    omega
  have := h.hub_pair hub dx (r1 ▸ hx) (r2 ▸ hx) (by rw [hr']; exact nr.1)
    (by rw [hr']; exact nr.2)
  exact this.1.symm.trans r1

/-- **Two heavy points are always joined.** -/
theorem tops_apart (h : Sys G H S N d c k u L) (hu : 4 ≤ u) {s t : V} (hs : s ∈ H) (ht : t ∈ H)
    (hst : s ≠ t) (ds : u ≤ #(nonN G H s) + 1) (dt : u ≤ #(nonN G H t) + 1) : G.Adj s t := by
  wlog hle : #(nonN G H t) ≤ #(nonN G H s) generalizing s t
  · exact (this ht hs hst.symm dt ds (by omega)).symm
  by_contra gst
  have hc := h.hc; have hH := h.hH; have hk := h.hk
  have es := h.deg s hs; have et := h.deg t ht
  have hts : t ∈ nonN G H s := mem_non.2 ⟨ht, gst⟩
  have hst' : s ∈ nonN G H t := symm_non hs hts
  have pos : ∀ z ∈ H, 0 < #(nonN G H z) := fun z hz => card_pos.2 ⟨z, self_non hz⟩
  have ps := h.pairs hs
  by_cases hbig : u ≤ #(nonN G H s)
  · exact gst (h.big_apart (by omega) hs ht hst hbig dt hle)
  · -- both have exactly `u - 2` nonN-neighbours
    have cs : #(nonN G H s) + 1 = u := by omega
    have ct : #(nonN G H t) + 1 = u := by omega
    have pt := h.pairs ht
    have notop : ∀ w ∈ H, G.Adj s w → #(nonN G H w) + 2 ≤ u := by
      intro w hw gw
      by_contra hh
      exact gst (h.tops_edge hu hs hw ht gw hst.symm (fun e => gst (e ▸ gw)) ds (by omega) dt).1.symm
    have claim : ∀ r, s ∈ S r → s ∈ S (r + 1) → ∃ w ∈ H, G.Adj s w ∧
        S r = nonN G H s ∪ {w} ∧ S (r + 1) = nonN G H s ∪ {w} := by
      intro r s1 s2
      obtain ⟨r', t1, t2, hf⟩ := h.far_exists (x := t) (by omega) r
      obtain ⟨w, hw, -, -, -, A, B, hs', k1, k2⟩ := h.stuck_one hst (by omega) (by omega) hf s1 s2 t1
        t2 (by rw [union_eq_left.2 (singleton_subset_iff.2 hst')]; omega)
      have e : nonN G H s ∪ {t, w} = nonN G H s ∪ {w} := by
        ext v; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (h | rfl | rfl) <;> tauto
        · tauto
      rw [e] at k1 k2
      have k3 := card_union_le (nonN G H s) {w}
      rw [card_singleton] at k3
      obtain ⟨r1, r2⟩ := hs'.eq h (by omega) k1 k2
      refine ⟨w, hw, ?_, r1, r2⟩
      by_contra hh
      have := h.low r
      rw [r1, union_eq_left.2 (singleton_subset_iff.2 (mem_non.2 ⟨hw, hh⟩))] at this
      omega
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < #(pr S c s) by omega)
    rw [pr, mem_filter] at hr
    obtain ⟨r', hr1, hr2, hf⟩ := h.far_exists (x := s) (by omega) r
    obtain ⟨w, hw, gw, e1, e2⟩ := claim r hr.2.1 hr.2.2
    obtain ⟨w', hw', gw', e1', e2'⟩ := claim r' hr1 hr2
    have hww : w = w' := by
      by_contra hne
      exact hf (h.light_far (by omega) hne (notop w hw gw) (notop w' hw' gw') (by rw [e1]; simp)
        (by rw [e2]; simp) (by rw [e1']; simp) (by rw [e2']; simp))
    subst hww
    obtain ⟨z, hz, nz⟩ := exists_mem_notMem_of_card_lt_card
      (show #(nonN G H s ∪ {w}) < #H from (card_union_le _ _).trans_lt (by rw [card_singleton]; omega))
    simp only [mem_union, mem_singleton, not_or] at nz
    have gz : G.Adj s z := by by_contra hh; exact nz.1 (mem_non.2 ⟨hz, hh⟩)
    have quiet : ∀ q, z ∈ S q → z ∈ S (q + 1) → False := fun q z1 z2 =>
      h.light_single (by omega) (Ne.symm nz.2) (notop w hw gw) (notop z hz gz) (t := r) (t' := r')
        (by rw [e1]; simp) (by rw [e2]; simp) (by rw [e1']; simp) (by rw [e2']; simp) hf z1 z2
    have k1 : #(pr S c z) = 0 := by
      by_contra hh
      obtain ⟨q, hq⟩ := card_pos.1 (Nat.pos_of_ne_zero hh)
      rw [pr, mem_filter] at hq
      exact quiet q hq.2.1 hq.2.2
    have k2 : pr S c s ⊆ zz S c z := by
      intro q hq
      rw [pr, mem_filter] at hq
      obtain ⟨v, hv, gv, f1, f2⟩ := claim q hq.2.1 hq.2.2
      have : v = w := by
        by_contra hne
        exact h.light_single (by omega) (Ne.symm hne) (notop w hw gw) (notop v hv gv) (t := r)
          (t' := r') (by rw [e1]; simp) (by rw [e2]; simp) (by rw [e1']; simp) (by rw [e2']; simp)
          hf (s := q) (by rw [f1]; simp) (by rw [f2]; simp)
      subst this
      rw [zz, mem_filter, f1, f2]
      simp only [mem_union, mem_singleton, not_or]
      exact ⟨hq.1, nz, nz⟩
    have k3 := card_le_card k2
    have k4 := h.pairs hz
    have := pos z hz
    omega

end Sys

end Posa
