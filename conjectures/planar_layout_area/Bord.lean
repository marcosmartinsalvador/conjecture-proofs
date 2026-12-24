import conjectures.planar_layout_area.Cont

/-! Few wires on every contact give good borders of all squares. -/

noncomputable section

namespace PlanarLayout

open Classical Dq MeasureTheory

/-- disjoint intervals -/
theorem ivl_sum {ι : Type*} (I : Finset ι) (u v : ι → ℝ) {α β : ℝ} (h0 : ∀ i ∈ I, u i ≤ v i) (hab : α ≤ β) (h1 : ∀ i ∈ I, α ≤ u i ∧ v i ≤ β) (h2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) : ∑ i ∈ I, (v i - u i) ≤ β - α := by
  have e : volume (⋃ i ∈ I, Set.Ioo (u i) (v i)) = ∑ i ∈ I, volume (Set.Ioo (u i) (v i)) := measure_biUnion_finset (fun i hi j hj hij => h2 i hi j hj hij) fun i _ => measurableSet_Ioo
  have l : volume (⋃ i ∈ I, Set.Ioo (u i) (v i)) ≤ volume (Set.Ioo α β) := by
    refine measure_mono (Set.iUnion₂_subset fun i hi => Set.Ioo_subset_Ioo (h1 i hi).1 (h1 i hi).2)
  rw [e, Real.volume_Ioo, Finset.sum_congr rfl fun i _ => Real.volume_Ioo, ← ENNReal.ofReal_sum_of_nonneg fun i hi => sub_nonneg.2 (h0 i hi), ENNReal.ofReal_le_ofReal_iff (by linarith)] at l
  exact l

variable {l g : ℝ} {B : Finset Dq} {N : Type*} [Fintype N] {G : SimpleGraph N} {pl : N → Option (Tl l g B)} {Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop}

/-- the wires from `p` to `q` -/
def us (Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop) (p q : Option (Tl l g B)) : Finset (Sym2 N) := Finset.univ.filter fun e => Us e p q

/-- a number for every wire from `p` to `q` -/
def nbr (Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop) (p q : Option (Tl l g B)) : Sym2 N → ℕ := Classical.choose (numb (us Us p q))

theorem nbr_spec (p q : Option (Tl l g B)) : (∀ a ∈ us Us p q, nbr Us p q a < (us Us p q).card) ∧ ∀ a ∈ us Us p q, ∀ b ∈ us Us p q, nbr Us p q a = nbr Us p q b → a = b := Classical.choose_spec (numb (us Us p q))

/-- the marks -/
def pmk (Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop) (cm : Option (Tl l g B) → Option (Tl l g B) → Mark) (ε : Sym2 (Pc N (Option (Tl l g B)))) : Mark :=
  match (Quot.out ε).1, (Quot.out ε).2 with
  | .inr x, .inr y => { cm x.2 y.2 with n := nbr Us x.2 y.2 x.1 }
  | _, _ => cm none none

theorem pmk_eq (R : ∀ e p q, Us e p q → Us e q p) {cm : Option (Tl l g B) → Option (Tl l g B) → Mark} (hc : ∀ p q, cm p q = cm q p) (e : Sym2 N) (p q : Option (Tl l g B)) :
    pmk Us cm s(.inr (e, p), .inr (e, q)) = { cm p q with n := nbr Us p q e } := by
  have h : s((Quot.out s((.inr (e, p) : Pc N (Option (Tl l g B))), .inr (e, q))).1, (Quot.out s((.inr (e, p) : Pc N (Option (Tl l g B))), .inr (e, q))).2) = s((.inr (e, p) : Pc N (Option (Tl l g B))), .inr (e, q)) := Quot.out_eq _
  have hs : us Us p q = us Us q p := by
    ext e; simp only [us, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨R _ _ _, R _ _ _⟩
  have hn : nbr Us p q = nbr Us q p := by unfold nbr; congr 1; rw [hs]
  unfold pmk
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  simp only
  rw [hc q p, hn]

/-- the places in `Q` -/
def und [Fintype (Tl l g B)] (Q : Dq) : Finset (Option (Tl l g B)) := Finset.univ.filter fun p => ∃ W, p = some W ∧ Und l g B Q W

variable [Fintype (Tl l g B)]

theorem mem_und {Q : Dq} {W : Tl l g B} : some W ∈ und Q ↔ Und l g B Q W := by
  unfold und; rw [Finset.mem_filter]
  exact ⟨fun ⟨_, V, h, h'⟩ => by rwa [Option.some.inj h], fun h => ⟨Finset.mem_univ _, W, rfl, h⟩⟩

theorem none_und {Q : Dq} : (none : Option (Tl l g B)) ∉ und Q := by simp [und]

/-- the edges that leave a set of places -/
theorem cut_set (R : ∀ e p q, Us e p q → Us e q p) {T : Finset (Option (Tl l g B))} {ε : Sym2 (Pc N (Option (Tl l g B)))} (h : ε ∈ cut (pcs G pl Us) (pcSet pl T)) : ∃ e p q, ε = s(.inr (e, p), .inr (e, q)) ∧ p ∈ T ∧ q ∉ T ∧ Us e p q := by
  have key : ∀ x y : Pc N (Option (Tl l g B)), (pcs G pl Us).Adj x y → x ∈ pcSet pl T → y ∉ pcSet pl T → ∃ e p q, s(x, y) = s(.inr (e, p), .inr (e, q)) ∧ p ∈ T ∧ q ∉ T ∧ Us e p q := by
    intro x y h hx hy
    rcases x with u | ⟨e, p1⟩ <;> rcases y with v | ⟨e', q⟩
    · rw [mem_pcSet_l] at hx hy; exact absurd (h.2 ▸ hx) hy
    · rw [mem_pcSet_l] at hx; rw [mem_pcSet_r] at hy; exact absurd (h.2.2 ▸ hx) hy
    · rw [mem_pcSet_r] at hx; rw [mem_pcSet_l] at hy; exact absurd (h.2.2.symm ▸ hx) hy
    · rw [mem_pcSet_r] at hx hy
      obtain ⟨h1, h2, h3⟩ := h
      simp only at hx hy h1 h2 h3
      subst h1
      exact ⟨e, p1, q, rfl, hx, hy, h3.elim id (R _ _ _)⟩
  induction ε with
  | _ x y =>
    obtain ⟨h1, h2⟩ := mem_cut.1 h
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact key x y h1 a b
    · rw [Sym2.eq_swap]; exact key y x h1.symm a b

/-- few wires at the contacts of the tiles in `Q` -/
structure Few (Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop) (cm : Option (Tl l g B) → Option (Tl l g B) → Mark) (κ : ℝ) (W : Tl l g B) : Prop where
  con : ∀ q, ∀ e, Us e (some W) q → ∃ s, Cn (some W) q (cm (some W) q) s
  lod : ∀ q, ∀ e, Us e (some W) q → ((us Us (some W) q).card : ℝ) ≤ κ * (cm (some W) q).q

section

variable {cm : Option (Tl l g B) → Option (Tl l g B) → Mark} {κ : ℝ} {Q : Dq}

theorem Cn.setn {p q : Option (Tl l g B)} {m : Mark} {s : Side} (h : Cn p q m s) (n : ℕ) : Cn p q { m with n := n } s := by
  cases s <;> obtain ⟨a, b, c, d⟩ := h <;> exact ⟨a, b, c, d⟩

/-- the data of an edge that leaves `Q` -/
theorem leav (T : Til l g B) (R : ∀ e p q, Us e p q → Us e q p) (hc : ∀ p q, cm p q = cm q p) (hQ : Vis l g B Q) (F : ∀ W, Und l g B Q W → Few Us cm κ W) {ε : Sym2 (Pc N (Option (Tl l g B)))} (h : ε ∈ cut (pcs G pl Us) (pcSet pl (und Q))) :
    ∃ e W q s, ε = s(.inr (e, some W), .inr (e, q)) ∧ Und l g B Q W ∧ q ∉ und Q ∧ Us e (some W) q ∧ pmk Us cm ε = { cm (some W) q with n := nbr Us (some W) q e } ∧ Cn (some W) q (pmk Us cm ε) s ∧ On (Q.sq l) (pmk Us cm ε) s
      ∧ ((us Us (some W) q).card : ℝ) ≤ κ * (pmk Us cm ε).q := by
  obtain ⟨e, p, q, h1, h2, h3, h4⟩ := cut_set R h
  obtain ⟨W, rfl, hW⟩ : ∃ W, p = some W ∧ Und l g B Q W := by simpa [und] using h2
  obtain ⟨s, hs⟩ := (F W hW).con q e h4
  have hm := pmk_eq R hc e (some W) q
  rw [← h1] at hm
  have hs' : Cn (some W) q (pmk Us cm ε) s := by rw [hm]; exact hs.setn _
  exact ⟨e, W, q, s, h1, hW, h3, h4, hm, hs', hs'.on T hQ hW (fun V hV => by rw [← mem_und, ← hV]; exact h3), by rw [hm]; exact (F W hW).lod q e h4⟩

theorem On.uniq {Q : Sq} (hL : 0 < Q.L) {m : Mark} {s s' : Side} (h : On Q m s) (h' : On Q m s') : s = s' := by
  rw [← h.side hL, ← h'.side hL]

/-- edges with overlapping contacts have the same contact -/
theorem same_con (T : Til l g B) {W W' : Tl l g B} {q q' : Option (Tl l g B)} {m m' : Mark} {s : Side} (hq : q ∉ und Q) (hq' : q' ∉ und Q) (hW : Und l g B Q W) (hW' : Und l g B Q W')
    (c : Cn (some W) q m s) (c' : Cn (some W') q' m' s) (o : On (Q.sq l) m s) (o' : On (Q.sq l) m' s) (h : |m.t - m'.t| < m.q + m'.q) : W = W' ∧ q = q' := by
  unfold Mark.t at h
  cases s <;> obtain ⟨a1, a2, -, -⟩ := o <;> obtain ⟨b1, b2, -, -⟩ := o' <;> rw [a1, b1] at h
  · obtain ⟨r1, r2⟩ := VC.uniq T c c' (a2.trans b2.symm) h; exact ⟨Option.some.inj r2, r1⟩
  · obtain ⟨r1, r2⟩ := VC.uniq T c c' (a2.trans b2.symm) h; exact ⟨Option.some.inj r1, r2⟩
  · obtain ⟨r1, r2⟩ := HC.uniq T c c' (a2.trans b2.symm) h; exact ⟨Option.some.inj r2, r1⟩
  · obtain ⟨r1, r2⟩ := HC.uniq T c c' (a2.trans b2.symm) h; exact ⟨Option.some.inj r1, r2⟩

/-- the edges that leave `Q` through a part of one side -/
def win (G : SimpleGraph N) (pl : N → Option (Tl l g B)) (Us : Sym2 N → Option (Tl l g B) → Option (Tl l g B) → Prop) (cm : Option (Tl l g B) → Option (Tl l g B) → Mark) (Q : Dq) (s : Side) (α β : ℝ) :
    Finset (Sym2 (Pc N (Option (Tl l g B)))) :=
  (cut (pcs G pl Us) (pcSet pl (und Q))).filter fun ε => On (Q.sq l) (pmk Us cm ε) s ∧ α ≤ (pmk Us cm ε).t - (pmk Us cm ε).q ∧ (pmk Us cm ε).t + (pmk Us cm ε).q ≤ β

theorem count (T : Til l g B) (R : ∀ e p q, Us e p q → Us e q p) (hc : ∀ p q, cm p q = cm q p) (hQ : Vis l g B Q) (F : ∀ W, Und l g B Q W → Few Us cm κ W) (hκ : 0 ≤ κ) (s : Side) {α β : ℝ} (hab : α ≤ β) :
    ((win G pl Us cm Q s α β).card : ℝ) ≤ κ * (β - α) / 2 := by
  set S := win G pl Us cm Q s α β with hS
  have hL : 0 < (Q.sq l).L := Q.sd_pos T.hl
  have key : ∀ ε ∈ S, ∃ c : Tl l g B × Option (Tl l g B) × Sym2 N, ε = s(.inr (c.2.2, some c.1), .inr (c.2.2, c.2.1)) ∧ Und l g B Q c.1 ∧ c.2.1 ∉ und Q ∧ Us c.2.2 (some c.1) c.2.1 ∧ pmk Us cm ε = { cm (some c.1) c.2.1 with n := nbr Us (some c.1) c.2.1 c.2.2 }
      ∧ Cn (some c.1) c.2.1 (pmk Us cm ε) s ∧ ((us Us (some c.1) c.2.1).card : ℝ) ≤ κ * (pmk Us cm ε).q := by
    intro ε hε
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hε
    obtain ⟨e, W, q, s', a1, a2, a3, a4, a5, a6, a7, a8⟩ := leav T R hc hQ F h1
    obtain rfl := On.uniq hL h2 a7
    exact ⟨(W, q, e), a1, a2, a3, a4, a5, a6, a8⟩
  rcases S.eq_empty_or_nonempty with hS0 | ⟨ε1, hε1⟩
  · rw [hS0]; simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg hκ (by linarith)) (by norm_num)
  haveI : Nonempty (Tl l g B × Option (Tl l g B) × Sym2 N) := ⟨(key ε1 hε1).choose⟩
  choose! f hf using key
  let ct : Sym2 (Pc N (Option (Tl l g B))) → Tl l g B × Option (Tl l g B) := fun ε => ((f ε).1, (f ε).2.1)
  let cq : Tl l g B × Option (Tl l g B) → Mark := fun c => cm (some c.1) c.2
  have hmq : ∀ ε ∈ S, (pmk Us cm ε).q = (cq (ct ε)).q ∧ (pmk Us cm ε).t = (cq (ct ε)).t := by
    intro ε hε; rw [(hf ε hε).2.2.2.2.1]; exact ⟨rfl, rfl⟩
  have fib : ∀ c ∈ S.image ct, ((S.filter fun ε => ct ε = c).card : ℝ) ≤ κ * (cq c).q := by
    intro c hc'
    obtain ⟨ε0, h0, rfl⟩ := Finset.mem_image.1 hc'
    have := (hf ε0 h0).2.2.2.2.2.2
    rw [(hmq ε0 h0).1] at this
    refine le_trans ?_ this
    norm_cast
    refine Finset.card_le_card_of_injOn (fun ε => (f ε).2.2) ?_ ?_
    · intro ε hε
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hε)
      obtain ⟨e1, e2⟩ : (f ε).1 = (f ε0).1 ∧ (f ε).2.1 = (f ε0).2.1 := Prod.mk.inj h2
      have := (hf ε h1).2.2.2.1
      rw [e1, e2] at this
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩)
    · intro ε hε ε' hε' he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hε)
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hε')
      obtain ⟨e1, e2⟩ : (f ε).1 = (f ε').1 ∧ (f ε).2.1 = (f ε').2.1 := Prod.mk.inj (h2.trans h2'.symm)
      have e3 : (f ε).2.2 = (f ε').2.2 := he
      rw [(hf ε h1).1, (hf ε' h1').1, e1, e2, e3]
  have iv := ivl_sum (S.image ct) (fun c => (cq c).t - (cq c).q) (fun c => (cq c).t + (cq c).q) (α := α) (β := β) ?_ hab ?_ ?_
  · rw [Finset.card_eq_sum_card_image ct S]
    push_cast
    refine (Finset.sum_le_sum fib).trans ?_
    rw [← Finset.mul_sum]
    have : ∑ c ∈ S.image ct, ((cq c).t + (cq c).q - ((cq c).t - (cq c).q)) = 2 * ∑ c ∈ S.image ct, (cq c).q := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this] at iv
    calc κ * ∑ c ∈ S.image ct, (cq c).q ≤ κ * ((β - α) / 2) := mul_le_mul_of_nonneg_left (by linarith) hκ
      _ = _ := by ring
  · intro c hc'
    obtain ⟨ε, h0, rfl⟩ := Finset.mem_image.1 hc'
    have : 0 < (pmk Us cm ε).q := by have := (hf ε h0).2.2.2.2.2.1; cases s <;> exact this.q0
    rw [(hmq ε h0).1] at this; linarith
  · intro c hc'
    obtain ⟨ε, h0, rfl⟩ := Finset.mem_image.1 hc'
    have := (Finset.mem_filter.1 h0).2.2
    rwa [(hmq ε h0).1, (hmq ε h0).2] at this
  · intro c hc1 c' hc2 hne
    obtain ⟨ε, h0, rfl⟩ := Finset.mem_image.1 hc1
    obtain ⟨ε', h0', rfl⟩ := Finset.mem_image.1 hc2
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hne
    have a := hf ε h0; have a' := hf ε' h0'
    have := same_con T a.2.2.1 a'.2.2.1 a.2.1 a'.2.1 a.2.2.2.2.2.1 a'.2.2.2.2.2.1 (Finset.mem_filter.1 h0).2.1 (Finset.mem_filter.1 h0').2.1 (by
      rw [(hmq ε h0).1, (hmq ε h0).2, (hmq ε' h0').1, (hmq ε' h0').2, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2])
    exact Prod.ext this.1 this.2

/-- the start of a side -/
def lo (l : ℝ) (Q : Dq) : Side → ℝ
  | .L => Q.Y l
  | .R => Q.Y l
  | .B => Q.X l
  | .T => Q.X l

theorem On.lo {m : Mark} {s : Side} (h : On (Q.sq l) m s) : lo l Q s + m.q ≤ m.t ∧ m.t + m.q ≤ lo l Q s + Q.sd l ∧ cdist (Q.sq l) m = min (m.t - lo l Q s) (lo l Q s + Q.sd l - m.t) := by
  unfold Mark.t cdist PlanarLayout.lo
  cases s <;> obtain ⟨a1, a2, a3, a4⟩ := h <;> rw [a1] <;> exact ⟨a3, a4, rfl⟩

theorem card_sides {α : Type*} {S : Finset α} {f : Side → Finset α} {x : ℝ} (h : ∀ a ∈ S, ∃ s, a ∈ f s) (hf : ∀ s, ((f s).card : ℝ) ≤ x) : (S.card : ℝ) ≤ 4 * x := by
  have h1 : S ⊆ f .L ∪ (f .R ∪ (f .B ∪ f .T)) := by
    intro a ha
    obtain ⟨s, hs⟩ := h a ha
    simp only [Finset.mem_union]
    cases s <;> tauto
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  have h3 : (S.card : ℝ) ≤ (f .L).card + ((f .R).card + ((f .B).card + (f .T).card)) := by exact_mod_cast h2
  linarith [hf .L, hf .R, hf .B, hf .T]

/-- **Borders.** -/
theorem bor (T : Til l g B) (R : ∀ e p q, Us e p q → Us e q p) (hc : ∀ p q, cm p q = cm q p) (hQ : Vis l g B Q) (F : ∀ W, Und l g B Q W → Few Us cm κ W) (hκ : 0 ≤ κ) {A k : ℝ} (hA : 1 ≤ A) (hk : 4 * A * κ ≤ 1) (hk' : 8 * κ ≤ k) (h1 : 1 ≤ κ * Q.sd l) :
    Bor (pcs G pl Us) (pmk Us cm) A k (Q.sq l) (pcSet pl (und Q)) := by
  have hL : 0 < Q.sd l := Q.sd_pos T.hl
  have q0 : ∀ ε ∈ cut (pcs G pl Us) (pcSet pl (und Q)), 0 < (pmk Us cm ε).q := by
    intro ε hε
    obtain ⟨e, W, q, s, -, -, -, -, -, h6, -, -⟩ := leav T R hc hQ F hε
    cases s <;> exact h6.q0
  refine ⟨?_, q0, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨e, W, q, s, -, -, -, -, -, -, h7, -⟩ := leav T R hc hQ F hε
    exact ⟨s, h7⟩
  · intro ε hε
    obtain ⟨e, W, q, s, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leav T R hc hQ F hε
    have := q0 ε hε
    have hn : (pmk Us cm ε).n = nbr Us (some W) q e := by rw [h5]
    have h9 := (nbr_spec (Us := Us) (some W) q).1 e (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)
    rw [hn]
    have h10 : (nbr Us (some W) q e : ℝ) + 1 ≤ (us Us (some W) q).card := by exact_mod_cast h9
    refine h10.trans (h8.trans ?_)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · intro ε hε ε' hε' hne hv
    obtain ⟨e, W, q, s, a1, a2, a3, a4, a5, a6, a7, a8⟩ := leav T R hc hQ F hε
    obtain ⟨e', W', q', s', b1, b2, b3, b4, b5, b6, b7, b8⟩ := leav T R hc hQ F hε'
    -- on the same side, overlapping
    have fin : s = s' → |(pmk Us cm ε).t - (pmk Us cm ε').t| < (pmk Us cm ε).q + (pmk Us cm ε').q → (pmk Us cm ε).x = (pmk Us cm ε').x ∧ (pmk Us cm ε).y = (pmk Us cm ε').y ∧ (pmk Us cm ε).n ≠ (pmk Us cm ε').n := by
      intro hs h
      subst hs
      obtain ⟨rfl, rfl⟩ := same_con T a3 b3 a2 b2 a6 b6 a7 b7 h
      rw [a5, b5]
      refine ⟨rfl, rfl, fun hn => hne ?_⟩
      have := (nbr_spec (Us := Us) (some W) q).2 e (Finset.mem_filter.2 ⟨Finset.mem_univ _, a4⟩) e' (Finset.mem_filter.2 ⟨Finset.mem_univ _, b4⟩) hn
      rw [a1, b1, this]
    cases hver : (pmk Us cm ε).ver
    · rw [if_neg (by simp)]
      rw [hver] at hv
      intro hy
      by_cases h : (pmk Us cm ε).q + (pmk Us cm ε').q ≤ |(pmk Us cm ε).x - (pmk Us cm ε').x|
      · exact Or.inr h
      · left
        have hs : s = s' := by
          cases s <;> cases s' <;> simp only [On, Dq.sq, hver, ← hv, Bool.false_eq_true, false_and] at a7 b7 <;> first | rfl | (exfalso; linarith [a7.1, a7.2.1, b7.1, b7.2.1, a7.2, b7.2])
        have := fin hs (by unfold Mark.t; rw [hver, ← hv]; simpa using h)
        exact ⟨this.1, this.2.2⟩
    · rw [if_pos rfl]
      rw [hver] at hv
      intro hy
      by_cases h : (pmk Us cm ε).q + (pmk Us cm ε').q ≤ |(pmk Us cm ε).y - (pmk Us cm ε').y|
      · exact Or.inr h
      · left
        have hs : s = s' := by
          cases s <;> cases s' <;> simp only [On, Dq.sq, hver, ← hv, Bool.true_eq_false, false_and] at a7 b7 <;> first | rfl | (exfalso; linarith [a7.1, a7.2.1, b7.1, b7.2.1, a7.2, b7.2])
        have := fin hs (by unfold Mark.t; rw [hver, ← hv]; simpa using h)
        exact ⟨this.2.1, this.2.2⟩
  · intro ε hε
    obtain ⟨e, W, q, s, -, -, -, -, -, -, h7, -⟩ := leav T R hc hQ F hε
    obtain ⟨d, hd⟩ : ∃ d, d = cdist (Q.sq l) (pmk Us cm ε) := ⟨_, rfl⟩
    have d0 : 0 < d := by
      have := q0 ε hε
      obtain ⟨a1, a2, a3⟩ := h7.lo
      rw [hd, a3]; exact lt_min (by linarith) (by linarith)
    rw [← hd]
    have c1 := fun s => count (G := G) (pl := pl) (α := lo l Q s) (β := lo l Q s + 2 * d) T R hc hQ F hκ s (by linarith)
    have c2 := fun s => count (G := G) (pl := pl) (α := lo l Q s + Q.sd l - 2 * d) (β := lo l Q s + Q.sd l) T R hc hQ F hκ s (by linarith)
    refine (card_sides (x := 2 * (κ * d)) (f := fun s => win G pl Us cm Q s (lo l Q s) (lo l Q s + 2 * d) ∪ win G pl Us cm Q s (lo l Q s + Q.sd l - 2 * d) (lo l Q s + Q.sd l)) ?_ (fun s => ?_)).trans (by nlinarith)
    rotate_left
    · refine le_trans (by exact_mod_cast Finset.card_union_le _ _) (le_trans (add_le_add (c1 s) (c2 s)) (le_of_eq (by ring)))
    · intro ε' h'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h'
      obtain ⟨-, -, -, s', -, -, -, -, -, -, b7, -⟩ := leav T R hc hQ F h1
      have := q0 ε' h1
      obtain ⟨a1, a2, a3⟩ := b7.lo
      refine ⟨s', ?_⟩
      rw [a3] at h2
      rcases min_le_iff.1 h2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, b7, by linarith, by linarith⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, b7, by linarith, by linarith⟩)
  · have c1 := fun s => count (G := G) (pl := pl) (α := lo l Q s) (β := lo l Q s + Q.sd l) T R hc hQ F hκ s (by linarith)
    have := card_sides (S := cut (pcs G pl Us) (pcSet pl (und Q))) (x := κ * Q.sd l / 2) (f := fun s => win G pl Us cm Q s (lo l Q s) (lo l Q s + Q.sd l)) ?_ (fun s => (c1 s).trans (le_of_eq (by ring)))
    · change _ ≤ k * Q.sd l
      nlinarith
    · intro ε' h1
      obtain ⟨-, -, -, s', -, -, -, -, -, -, b7, -⟩ := leav T R hc hQ F h1
      obtain ⟨a1, a2, a3⟩ := b7.lo
      exact ⟨s', Finset.mem_filter.2 ⟨h1, b7, by linarith, by linarith⟩⟩

end

end PlanarLayout
