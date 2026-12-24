import conjectures.planar_layout_area.Tld3
import conjectures.planar_layout_area.Cells

/-! The picture of a graph whose wires run through a tiled rectangle. -/

noncomputable section

namespace PlanarLayout

open Classical Finset

theorem walk {α : Type*} {R : α → α → Prop} (f : ℤ → α) {a b : ℤ} (hab : a ≤ b) (H : ∀ l, a ≤ l → l < b → R (f l) (f (l + 1))) : Relation.ReflTransGen R (f a) (f b) := by
  induction b, hab using Int.leInduction with
  | base => exact .refl
  | succ b hb ih => exact (ih fun l h1 h2 => H l h1 (by omega)).tail (H b hb (by omega))

variable {X : Type*} [Fintype X] {S : Gem X} {h : X → ℤ} {F : Fin 3 → X → ℤ} {bat : X → Prop} {N : Type*} [Fintype N]

namespace Gem

/-- a step up in a tile -/
def su (S : Gem X) (h : X → ℤ) (F : Fin 3 → X → ℤ) (bat : X → Prop) (rg : X → Prop) (p q : ℤ × ℤ) : Prop := ∃ e ∈ ups S h bat, rg e.2 ∧ p.1 = mid F e.1 e.2 ∧ row S h e.1 e.2 p.2 ∧ q = (p.1, p.2 + 1)
/-- a step to the right at a node -/
def sr (h : X → ℤ) (F : Fin 3 → X → ℤ) (rg : X → Prop) (p q : ℤ × ℤ) : Prop := ∃ x, rg x ∧ p.2 = h x ∧ (∃ k k', mid F k x ≤ p.1 ∧ p.1 < mid F k' x) ∧ q = (p.1 + 1, p.2)
def stp (S : Gem X) (h : X → ℤ) (F : Fin 3 → X → ℤ) (bat : X → Prop) (rg : X → Prop) (p q : ℤ × ℤ) : Prop := (su S h F bat rg p q ∨ su S h F bat rg q p) ∨ sr h F rg p q ∨ sr h F rg q p

theorem stp_symm {rg : X → Prop} {p q : ℤ × ℤ} (H : stp S h F bat rg p q) : stp S h F bat rg q p := by
  unfold stp at *; tauto

/-- one edge of the network as a walk of cells -/
theorem Tlx.hop (T : S.Tlx h F bat) {rg : X → Prop} {k : Fin 3} {x : X} (hb : ¬(k = 2 ∧ bat x)) (h1 : rg x) (h2 : rg (S.m k x)) :
    Relation.ReflTransGen (stp S h F bat rg) (mid F 0 x, h x) (mid F 0 (S.m k x), h (S.m k x)) := by
  have sy : ∀ {p q : ℤ × ℤ}, Relation.ReflTransGen (stp S h F bat rg) p q → Relation.ReflTransGen (stp S h F bat rg) q p := fun H => by
    induction H with
    | refl => exact .refl
    | tail _ h1 ih => exact (Relation.ReflTransGen.single (stp_symm h1)).trans ih
  have run : ∀ y, rg y → ∀ k k', Relation.ReflTransGen (stp S h F bat rg) (mid F k y, h y) (mid F k' y, h y) := by
    intro y hy
    have : ∀ k k', mid F k y ≤ mid F k' y → Relation.ReflTransGen (stp S h F bat rg) (mid F k y, h y) (mid F k' y, h y) := fun k k' hk =>
      walk (fun i => (i, h y)) hk fun l h3 h4 => Or.inr (Or.inl ⟨y, hy, rfl, ⟨k, k', h3, h4⟩, rfl⟩)
    intro k k'
    rcases le_total (mid F k y) (mid F k' y) with h3 | h3
    · exact this k k' h3
    · exact sy (this k' k h3)
  have ver : ∀ y, rg y → ¬(k = 2 ∧ bat y) → h y < h (S.m k y) → Relation.ReflTransGen (stp S h F bat rg) (mid F k y, h y) (mid F k y, h (S.m k y)) := fun y hy hb hl =>
    walk (fun j => (mid F k y, j)) hl.le fun l h3 h4 => Or.inl (Or.inl ⟨(k, y), mem_ups.2 ⟨hb, hl⟩, hy, rfl, ⟨(min_le_left _ _).trans h3, h4.trans_le (le_max_right _ _)⟩, rfl⟩)
  have hne : h x ≠ h (S.m k x) := by
    intro e
    have := T.live k x hb
    rw [e, sub_self, mul_zero] at this; exact lt_irrefl _ this
  have mv : Relation.ReflTransGen (stp S h F bat rg) (mid F k x, h x) (mid F k (S.m k x), h (S.m k x)) := by
    rw [T.mid_m]
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact ver x h1 hb h3
    · have := ver (S.m k x) h2 (by rintro ⟨rfl, h4⟩; exact hb ⟨rfl, (T.bs x).1 h4⟩) (by rw [S.mm]; exact h3)
      rw [S.mm, T.mid_m] at this
      exact sy this
  exact ((run x h1 0 k).trans mv).trans (run _ h2 k 0)

/-- **The picture.** `r` gives the nodes of `G` their nodes in the network, `reg e` is the part of the network that the edge `e` may use. -/
theorem Tlx.pic (T : S.Tlx h F bat) (G : SimpleGraph N) (r : N → Option X) (reg : Sym2 N → X → Prop) (inj : ∀ u v x, r u = some x → r v = some x → u = v)
    (h4 : ∀ x, (Finset.univ.filter fun e => reg e x).card ≤ 4)
    (hc : ∀ u v, G.Adj u v → ∃ x y, r u = some x ∧ r v = some y ∧ Relation.ReflTransGen (fun x y => ∃ k, ¬(k = 2 ∧ bat x) ∧ y = S.m k x ∧ reg s(u, v) x ∧ reg s(u, v) y) x y) :
    ∃ (P : Pic G 8) (R : Rct), R.Ok ∧ (∀ v, P.loc v ∈ R.cells) ∧ P.X R.cells = 0 ∧ ∀ Z, P.n Z ≤ 6 * Fintype.card X + Fintype.card N := by
  -- a bound for all coordinates
  obtain ⟨M, M0, M1, M2⟩ : ∃ M : ℤ, 0 ≤ M ∧ (∀ x, |h x| < M) ∧ ∀ k x, |mid F k x| < M := by
    refine ⟨∑ x, |h x| + ∑ e : Fin 3 × X, |mid F e.1 e.2| + 1, by positivity, fun x => ?_, fun k x => ?_⟩
    · have a1 := Finset.single_le_sum (f := fun x => |h x|) (fun x _ => abs_nonneg _) (Finset.mem_univ x)
      have a2 : 0 ≤ ∑ e : Fin 3 × X, |mid F e.1 e.2| := by positivity
      omega
    · have a1 := Finset.single_le_sum (f := fun e : Fin 3 × X => |mid F e.1 e.2|) (fun x _ => abs_nonneg _) (Finset.mem_univ (k, x))
      have a2 : 0 ≤ ∑ x, |h x| := by positivity
      change |mid F k x| ≤ _ at a1
      omega
  let ix : N → ℤ := fun v => ((Fintype.equivFin N v : ℕ) : ℤ)
  have ix1 : ∀ v, 0 ≤ ix v ∧ ix v < Fintype.card N := fun v => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (Fintype.equivFin N v).2⟩
  have ix2 : ∀ u v, ix u = ix v → u = v := fun u v e => (Fintype.equivFin N).injective (Fin.ext (Int.ofNat.inj e))
  let lc : N → Cell := fun v => match r v with
    | some x => (mid F 0 x, h x)
    | none => (-M - 1, ix v)
  have lc1 : ∀ v x, r v = some x → lc v = (mid F 0 x, h x) := fun v x e => by simp only [lc, e]
  have lc2 : ∀ v, r v = none → lc v = (-M - 1, ix v) := fun v e => by simp only [lc, e]
  have lcj : Function.Injective lc := by
    intro u v e
    cases hu : r u with
    | none =>
      cases hv : r v with
      | none =>
        rw [lc2 u hu, lc2 v hv] at e
        exact ix2 _ _ (congrArg Prod.snd e)
      | some y =>
        rw [lc2 u hu, lc1 v y hv] at e
        have h1 : -M - 1 = mid F 0 y := congrArg Prod.fst e
        have h2 := abs_lt.1 (M2 0 y); omega
    | some x =>
      cases hv : r v with
      | none =>
        rw [lc1 u x hu, lc2 v hv] at e
        have h1 : mid F 0 x = -M - 1 := congrArg Prod.fst e
        have h2 := abs_lt.1 (M2 0 x); omega
      | some y =>
        rw [lc1 u x hu, lc1 v y hv] at e
        have h1 : mid F 0 x = mid F 0 y := congrArg Prod.fst e
        have h2 : h x = h y := congrArg Prod.snd e
        have : x = y := T.node_inj h2 (T.mid_nod 0 x) (by rw [h1]; exact T.mid_nod 0 y)
        subst this
        exact inj u v x hu hv
  let bx : Finset Cell := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let St : Finset (Sym2 N × Cell × Cell) := ((Finset.univ : Finset (Sym2 N)) ×ˢ (bx ×ˢ bx)).filter fun t => stp S h F bat (reg t.1) t.2.1 t.2.2
  have hbx : ∀ {rg : X → Prop} {p q : ℤ × ℤ}, stp S h F bat rg p q → p ∈ bx ∧ q ∈ bx := by
    have h1 : ∀ {rg : X → Prop} {p q : ℤ × ℤ}, su S h F bat rg p q → p ∈ bx ∧ q ∈ bx := by
      rintro rg ⟨p1, p2⟩ q ⟨e, he, -, h1, ⟨h2, h3⟩, rfl⟩
      have a1 := abs_lt.1 (M2 e.1 e.2)
      have a2 := abs_lt.1 (M1 e.2)
      have a3 := abs_lt.1 (M1 (S.m e.1 e.2))
      simp only at h1 h2 h3
      simp only [bx, Finset.mem_product, Finset.mem_Icc]
      omega
    have h2 : ∀ {rg : X → Prop} {p q : ℤ × ℤ}, sr h F rg p q → p ∈ bx ∧ q ∈ bx := by
      rintro rg ⟨p1, p2⟩ q ⟨x, -, h1, ⟨k, k', h2, h3⟩, rfl⟩
      have a1 := abs_lt.1 (M2 k x)
      have a2 := abs_lt.1 (M2 k' x)
      have a3 := abs_lt.1 (M1 x)
      simp only at h1 h2 h3
      simp only [bx, Finset.mem_product, Finset.mem_Icc]
      omega
    rintro rg p q ((H | H) | H | H)
    exacts [h1 H, (h1 H).symm, h2 H, (h2 H).symm]
  have memSt : ∀ {e p q}, (e, p, q) ∈ St ↔ stp S h F bat (reg e) p q := by
    intro e p q
    simp only [St, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun H => H.2, fun H => ⟨hbx H, H⟩⟩
  have w0 := wt_nonneg (S := S) (h := h) (F := F) (bat := bat)
  let P : Pic G 8 :=
    { w := wt S h F bat
      w0 := w0
      w1 := T.wt_le
      loc := lc
      inj := lcj
      St := St
      symm := fun e x y H => memSt.2 (stp_symm (memSt.1 H))
      step := by
        rintro e p q H
        have h1 : ∀ {rg : X → Prop} {p q : ℤ × ℤ}, su S h F bat rg p q → GridStep p q ∧ GridStep q p := by
          rintro rg p q ⟨e, he, -, -, -, rfl⟩
          exact ⟨Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩
        have h2 : ∀ {rg : X → Prop} {p q : ℤ × ℤ}, sr h F rg p q → GridStep p q ∧ GridStep q p := by
          rintro rg p q ⟨x, -, -, -, rfl⟩
          exact ⟨Or.inr ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inr rfl⟩⟩
        rcases memSt.1 H with (H | H) | H | H
        exacts [(h1 H).1, (h1 H).2, (h2 H).1, (h2 H).2]
      conn := by
        intro u v huv
        obtain ⟨x, y, hx, hy, H⟩ := hc u v huv
        rw [lc1 u x hx, lc1 v y hy]
        have : Relation.ReflTransGen (stp S h F bat (reg s(u, v))) (mid F 0 x, h x) (mid F 0 y, h y) := by
          clear hy
          induction H with
          | refl => exact .refl
          | tail _ hyz ih =>
            obtain ⟨k, k1, rfl, k2, k3⟩ := hyz
            exact ih.trans (T.hop k1 k2 k3)
        exact Relation.ReflTransGen.mono (fun p q H => memSt.2 H) _ _ this
      ver := by
        intro i a b _
        have h1 : (St.filter fun t => t.2.1.1 = i ∧ t.2.2.1 = i + 1 ∧ a ≤ t.2.1.2 ∧ t.2.1.2 < b) ⊆
            (Finset.univ.filter fun x => (a ≤ h x ∧ h x < b) ∧ nod F x i).biUnion fun x => (Finset.univ.filter fun e => reg e x).image fun e => (e, (i, h x), (i + 1, h x)) := by
          rintro ⟨e, ⟨p1, p2⟩, q1, q2⟩ ht
          obtain ⟨h2, h3, h4, h5, h6⟩ := Finset.mem_filter.1 ht
          simp only at h3 h4 h5 h6
          subst h3 h4
          rcases memSt.1 h2 with (H | H) | H | H
          · obtain ⟨_, _, _, _, _, H⟩ := H; simp at H
          · obtain ⟨_, _, _, _, _, H⟩ := H; simp at H
          · obtain ⟨x, x1, x2, ⟨k, k', x3, x4⟩, x5⟩ := H
            simp only at x2 x3 x4
            simp only [Prod.mk.injEq, true_and] at x5
            subst x5
            exact Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by omega, by omega⟩, T.between x3 x4⟩, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, x1⟩, by rw [x2]⟩⟩
          · obtain ⟨_, _, _, _, H⟩ := H
            simp only [Prod.mk.injEq] at H; omega
        have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ 4 fun x _ => Finset.card_image_le.trans (h4 x))
        have h3 : ((St.filter fun t => t.2.1.1 = i ∧ t.2.2.1 = i + 1 ∧ a ≤ t.2.1.2 ∧ t.2.1.2 < b).card : ℝ) ≤ (Finset.univ.filter fun x => (a ≤ h x ∧ h x < b) ∧ nod F x i).card * 4 := by exact_mod_cast h2
        have h5 := T.ver_count i a b
        have h6 : 0 ≤ ∑ j ∈ Finset.Ico a b, wt S h F bat (i, j) := Finset.sum_nonneg fun j _ => w0 _
        linarith
      hor := by
        intro j a b _
        have h1 : (St.filter fun t => t.2.1.2 = j ∧ t.2.2.2 = j + 1 ∧ a ≤ t.2.1.1 ∧ t.2.1.1 < b) ⊆
            ((ups S h bat).filter fun e => (a ≤ mid F e.1 e.2 ∧ mid F e.1 e.2 < b) ∧ row S h e.1 e.2 j).biUnion fun u => (Finset.univ.filter fun e => reg e u.2).image fun e => (e, (mid F u.1 u.2, j), (mid F u.1 u.2, j + 1)) := by
          rintro ⟨e, ⟨p1, p2⟩, q1, q2⟩ ht
          obtain ⟨h2, h3, h4, h5, h6⟩ := Finset.mem_filter.1 ht
          simp only at h3 h4 h5 h6
          subst h3 h4
          rcases memSt.1 h2 with (H | H) | H | H
          · obtain ⟨u, u1, u2, u3, u4, u5⟩ := H
            simp only at u3 u4
            simp only [Prod.mk.injEq, and_true] at u5
            subst u5
            exact Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨u1, ⟨by omega, by omega⟩, u4⟩, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, u2⟩, by rw [← u3]⟩⟩
          · obtain ⟨_, _, _, _, _, H⟩ := H
            simp only [Prod.mk.injEq] at H; omega
          · obtain ⟨_, _, _, _, H⟩ := H; simp at H
          · obtain ⟨_, _, _, _, H⟩ := H; simp at H
        have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ 4 fun x _ => Finset.card_image_le.trans (h4 x.2))
        have h3 : ((St.filter fun t => t.2.1.2 = j ∧ t.2.2.2 = j + 1 ∧ a ≤ t.2.1.1 ∧ t.2.1.1 < b).card : ℝ) ≤ ((ups S h bat).filter fun e => (a ≤ mid F e.1 e.2 ∧ mid F e.1 e.2 < b) ∧ row S h e.1 e.2 j).card * 4 := by exact_mod_cast h2
        have h5 := T.hor_count j a b
        have h6 : 0 ≤ ∑ i ∈ Finset.Ico a b, wt S h F bat (i, j) := Finset.sum_nonneg fun i _ => w0 _
        linarith }
  let R : Rct := ⟨-M - 2, M + Fintype.card N + 2, -M - 2, M + Fintype.card N + 2⟩
  refine ⟨P, R, ⟨by simp only [R]; omega, by simp only [R]; omega, by simp only [R]; omega, by simp only [R]; omega⟩, fun v => ?_, ?_, fun Z => ?_⟩
  · change lc v ∈ _
    rw [Rct.mem_cells]
    cases hv : r v with
    | none => rw [lc2 v hv]; have := ix1 v; simp only [R]; omega
    | some x =>
      rw [lc1 v x hv]
      have a1 := abs_lt.1 (M2 0 x)
      have a2 := abs_lt.1 (M1 x)
      simp only [R]; omega
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht H => H.2 ?_)
    have h1 : t.2.2 ∈ bx := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_filter.1 ht).1).2).2
    simp only [bx, Finset.mem_product, Finset.mem_Icc] at h1
    rw [Rct.mem_cells]
    simp only [R]; omega
  · have h1 : P.n Z = ∑ z ∈ Z, wt S h F bat z ^ 2 + ((Z.filter fun z => ∃ u, lc u = z).card : ℝ) := by
      unfold Pic.n Pic.m
      rw [Finset.sum_add_distrib, Finset.card_filter]
      push_cast
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun x _ => ?_)
      by_cases hx : ∃ u, lc u = x
      · rw [if_pos hx, if_pos (show ∃ u, P.loc u = x from hx)]
      · rw [if_neg hx, if_neg (show ¬∃ u, P.loc u = x from hx)]
    have h2 : (Z.filter fun z => ∃ u, lc u = z).card ≤ Fintype.card N := by
      refine (Finset.card_le_card (t := Finset.univ.image lc) fun z hz => ?_).trans Finset.card_image_le
      obtain ⟨-, u, rfl⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h3 : ((Z.filter fun z => ∃ u, lc u = z).card : ℝ) ≤ Fintype.card N := by exact_mod_cast h2
    rw [h1]
    exact add_le_add (T.wt_sq T.r2 Z) h3

end Gem

end PlanarLayout
