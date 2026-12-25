import conjectures.posa_square_cycle.Case2
import conjectures.posa_square_cycle.Gap
import conjectures.posa_square_cycle.Jump
import conjectures.posa_square_cycle.Fk

/-!
**From the longest square cycle to the facts of `Sys`**: the easy facts, the count at two neighbouring
places (`nb`) and the joining fact (`hj`).
-/

namespace Posa

open Finset Classical

/-- the points of `H` joined to place `t` -/
noncomputable def Pl {V : Type} (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (t : ℕ) : Finset V :=
  {x ∈ H | G.Adj x (f t)}

/-- the point at place `t` is joined to all others on the cycle -/
def Fu {V : Type} (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) (t : ℕ) : Prop := nu G c f t = 0

theorem mem_Pl {V : Type} {G : SimpleGraph V} {f : ℕ → V} {H : Finset V} {t : ℕ} {x : V} :
    x ∈ Pl G f H t ↔ x ∈ H ∧ G.Adj x (f t) := by simp [Pl]

theorem Fu.adj {V : Type} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V} {t : ℕ} (h : Fu G c f t) {i : ℕ}
    (h0 : 0 < i) (h1 : i < c) : G.Adj (f t) (f (t + i)) := by
  by_contra hh
  rw [Fu, nu, sum_eq_zero_iff] at h
  have := h i (mem_range.2 h1)
  rw [ite_eq_left ⟨by omega, hh⟩] at this
  omega

theorem card_nonN {V : Type} {G : SimpleGraph V} {H : Finset V} {x : V} (hx : x ∈ H) :
    #(nonN G H x) = mu G H x + 1 := by
  have : nonN G H x = insert x {y ∈ H | y ≠ x ∧ ¬ G.Adj x y} := by
    ext y; simp only [nonN, mem_filter, mem_insert]
    by_cases e : y = x
    · subst e; simp [hx]
    · simp [e]
  rw [this, card_insert_of_notMem (by simp), mu]

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

theorem deg_nu (h : Side G k u c f H) (i : ℕ) : deg G c f (f i) + nu G c f i + 1 = c := by
  have hC := h.opt.toCycF
  have h3 := hC.three
  rw [deg, ← sum_period (row_per hC (f i)) i, nu, ← sum_add_distrib]
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  rw [sum_range_succ']
  have e : ∀ t ∈ range m, row G f (f i) (i + (t + 1)) +
      (if t + 1 ≠ 0 ∧ ¬ G.Adj (f i) (f (i + (t + 1))) then 1 else 0) = 1 := by
    intro t _
    by_cases g : G.Adj (f i) (f (i + (t + 1))) <;> simp [row, g]
  rw [sum_congr rfl e]
  simp [row]

theorem nu_le (h : Side G k u c f H) (t : ℕ) : nu G c f t + u ≤ #(Pl G f H t) := by
  have h1 := h.min (f t)
  rw [h.nbr_split] at h1
  have h2 := h.deg_nu t
  have h3 := h.cu
  have : #{y ∈ H | G.Adj (f t) y} = #(Pl G f H t) := by
    simp only [Pl, G.adj_comm]
  omega

omit [Fintype V] in
/-- two joined points as an end -/
theorem end_pair {S : Finset V} {x y : V} {s : ℕ} (hx : x ∈ H) (hy : y ∈ H) (hxS : x ∉ S)
    (hyS : y ∉ S) (g : G.Adj x y) (h1 : mu G S x + 2 * mu G S y ≤ s) : End G H S x y s [x, y] :=
  ⟨⟨[], rfl⟩, ⟨[], x, y, rfl, h1⟩, g, by simp [g.ne], by simp [*]⟩

/-- a path through all of a dense set -/
theorem path_pair (h : Side G k u c f H) {S : Finset V} {a y a' y' : V} {m m' b e : ℕ} (hS : S ⊆ H)
    (ha : a ∈ H) (hy : y ∈ H) (ha' : a' ∈ H) (hy' : y' ∈ H) (g : G.Adj a y) (g' : G.Adj a' y')
    (ap : Apart a y a' y') (n1 : a ∉ S) (n2 : y ∉ S) (n3 : a' ∉ S) (n4 : y' ∉ S)
    (hb : ∀ v ∈ S, mu G H v ≤ b) (d1 : mu G H a ≤ m) (d2 : mu G H y ≤ b) (d3 : mu G H a' ≤ m')
    (d4 : mu G H y' ≤ b) (q1 : 3 * b + 3 ≤ #S) (q2 : m + 2 * b < #S) (q3 : m' + 2 * b < #S)
    (q4 : m + m' + 4 * b + 3 ≤ 2 * #S) (q5 : e ≤ #S) (q6 : e + m + m' + 4 * b + 1 ≤ 2 * #S) :
    ∃ P, Path G f a y y' a' P ∧ e + 4 ≤ P.length := by
  have l := fun v => mu_mono (G := G) hS v
  obtain ⟨P, hP, hl, -⟩ := h.path_ends hS (s := m + 2 * b) (s' := m' + 2 * b) (e := e)
    (end_pair ha hy n1 n2 g (by have := l a; have := l y; omega))
    (end_pair ha' hy' n3 n4 g' (by have := l a'; have := l y'; omega))
    (by
      obtain ⟨p1, p2, p3, p4⟩ := ap
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl) <;> simp [*])
    (Or.inl ⟨fun v hv => by have := l v; have := hb v hv; omega, by omega, by omega, by omega, q5,
      by omega⟩)
  exact ⟨P, hP, by simpa using hl⟩

end Side

/-- the count at two neighbouring places, from one path -/
theorem Opt.neighbours' {V : Type} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V} (hC : Opt G c f)
    {x y x' y' : V} {P : List V} {i : ℕ} (hP : Path G f x y y' x' P)
    (hx : ∀ t, f t ≠ x) (hx' : ∀ t, f t ≠ x') (h1 : G.Adj x (f i)) (h2 : G.Adj y (f i))
    (h1' : G.Adj x' (f (i + 1))) (h2' : G.Adj y' (f (i + 1))) (n1 : ¬ G.Adj x (f (i + 1)))
    (n2 : ¬ G.Adj x' (f i)) :
    deg G c f x ≤ nu G c f i + lam G c f x + 2 ∨
    deg G c f x' ≤ nu G c f (i + 1) + lam G c f x' + 2 ∨
    P.length + deg G c f x + deg G c f x' ≤
      nu G c f i + nu G c f (i + 1) + lam G c f x + lam G c f x' + c + 1 := by
  have h3 := hC.three
  obtain ⟨a, a1, a2, a3, a4⟩ := first_way (Behind G c f i x) (c := c) (by omega)
  obtain ⟨b, b1, b2, b3, b4⟩ := first_way (Ahead G f i x) (c := c) (by omega)
  obtain ⟨a', a1', a2', a3', a4'⟩ := first_way (Behind G c f (i + 1) x') (c := c) (by omega)
  obtain ⟨b', b1', b2', b3', b4'⟩ := first_way (Ahead G f (i + 1) x') (c := c) (by omega)
  have hb : b ≠ 1 := by rintro rfl; exact n1 (b4 (by omega)).1
  have ha' : a' ≠ 1 := by
    rintro rfl
    have := (a4' (by omega)).1
    rw [show i + 1 + c - 1 = i + c by omega, hC.per] at this
    exact n2 this
  have k1 := hC.count' hx h1 a1 b1 b3 a3
  have k2 := hC.count' hx' h1' a1' b1' b3' a3'
  have j1 : a + b' + 2 ≤ c → P.length + 2 ≤ a + b' := fun h => by
    have := hC.join hP (i := i) (j := i + 1) (a := a) (b := b') (by omega) a1 b1' (by omega)
      (by omega) (by omega) h1 h2 (a4 (by omega)) h1' h2' (b4' (by omega))
    omega
  have j2 : a' + b ≤ c → P.length + 4 ≤ a' + b := fun h => by
    have := hC.join hP.symm (i := i + 1) (j := i) (a := a') (b := b) (by omega) a1' b1 (by omega)
      (by omega) (by omega) h1' h2' (a4' (by omega)) h1 h2 (b4 (by omega))
    rw [List.length_reverse] at this
    omega
  omega

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

omit [Fintype V] in
theorem lm_lam {x : V} (hx : x ∈ H) : lm (Pl G f H) c x = lam G c f x := by
  rw [lm, lam, card_filter]
  simp only [mem_Pl, hx, true_and]

theorem nb (h : Side G k u c f H) : ∀ R ⊆ H, ∀ b, (∀ z ∈ H, z ∉ R → #(nonN G H z) ≤ b + 1) →
    3 * b + 7 + #R ≤ #H → ∀ j, ∀ x ∈ Pl G f H j, ∀ y ∈ Pl G f H j, ∀ x' ∈ Pl G f H (j + 1),
    ∀ y' ∈ Pl G f H (j + 1), x ∉ Pl G f H (j + 1) → x' ∉ Pl G f H j →
    G.Adj x y → G.Adj x' y' → y ≠ y' → x ∉ R → y ∉ R → x' ∉ R → y' ∉ R →
    k + #(nonN G H x) ≤ #(Pl G f H j) + lm (Pl G f H) c x + 1 ∨
    k + #(nonN G H x') ≤ #(Pl G f H (j + 1)) + lm (Pl G f H) c x' + 1 ∨
    u + 2 ≤ #(Pl G f H j ∩ Pl G f H (j + 1)) + #R + lm (Pl G f H) c x + lm (Pl G f H) c x' +
      (4 * b + 5 + #R - #H) := by
  intro R hR b hb hs j x x1 y y1 x' x1' y' y1' x2 x2' g g' yy xR yR xR' yR'
  have xx : x ≠ x' := by rintro rfl; exact x2 x1'
  have xy' : x ≠ y' := by rintro rfl; exact x2 y1'
  have yx' : y ≠ x' := by rintro rfl; exact x2' y1
  have hx := (mem_Pl.1 x1).1
  have hy := (mem_Pl.1 y1).1
  have hx' := (mem_Pl.1 x1').1
  have hy' := (mem_Pl.1 y1').1
  have hm : ∀ z ∈ H, z ∉ R → mu G H z ≤ b := fun z hz hn => by
    have := hb z hz hn; rw [card_nonN hz] at this; omega
  set W : Finset V := {x, y, x', y'} with hW
  have cW : #W = 4 := by
    rw [hW, card_insert_of_notMem (by simp [xx, xy', g.ne]),
      card_insert_of_notMem (by simp [yy, yx']), card_pair g'.ne]
  have dW : Disjoint R W := by
    rw [disjoint_left]
    intro z hz hw
    simp only [hW, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> contradiction
  have WH : W ⊆ H := by simp [hW, insert_subset_iff, hx, hy, hx', hy']
  have cS := card_sdiff_add_card_eq_card (union_subset hR WH)
  rw [card_union_of_disjoint dW, cW] at cS
  have mS : ∀ z ∈ H \ (R ∪ W), z ∈ H ∧ z ∉ R := fun z hz => by
    simp only [mem_sdiff, mem_union, not_or] at hz; exact ⟨hz.1, hz.2.1⟩
  have m1 := hm x hx xR
  have m2 := hm x' hx' xR'
  obtain ⟨P, hP, hl⟩ := h.path_pair (S := H \ (R ∪ W)) (b := b) (m := mu G H x) (m' := mu G H x')
    (e := #(H \ (R ∪ W)) - (mu G H x + mu G H x' + 4 * b + 1 - #(H \ (R ∪ W)))) sdiff_subset
    hx hy hx' hy' g g' ⟨xx, xy', yx', yy⟩ (by simp [hW]) (by simp [hW]) (by simp [hW]) (by simp [hW])
    (fun z hz => hm z (mS z hz).1 (mS z hz).2) le_rfl (hm y hy yR) le_rfl (hm y' hy' yR') (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have n1 := h.nu_le j
  have n2 := h.nu_le (j + 1)
  have d1 := h.deg_ge hx
  have d2 := h.deg_ge hx'
  have cu := h.cu
  have hH := h.cardH
  rw [card_nonN hx, card_nonN hx', lm_lam hx, lm_lam hx']
  have un := card_union_add_card_inter (Pl G f H j) (Pl G f H (j + 1))
  have unH := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
    Pl G f H j ∪ Pl G f H (j + 1) ⊆ H)
  rcases h.opt.neighbours' hP (h.out hx) (h.out hx') (mem_Pl.1 x1).2 (mem_Pl.1 y1).2 (mem_Pl.1 x1').2
    (mem_Pl.1 y1').2 (fun q => x2 (mem_Pl.2 ⟨hx, q⟩)) (fun q => x2' (mem_Pl.2 ⟨hx', q⟩)) with e | e | e
  · left; omega
  · right; left; omega
  · right; right; omega

/-- the count at two neighbouring places, with a weaker partner at each end -/
theorem nb2 (h : Side G k u c f H) : ∀ R ⊆ H, ∀ b b1 b2, ∀ j, ∀ x ∈ Pl G f H j, ∀ y ∈ Pl G f H j,
    ∀ x' ∈ Pl G f H (j + 1), ∀ y' ∈ Pl G f H (j + 1), x ∉ Pl G f H (j + 1) → x' ∉ Pl G f H j →
    G.Adj x y → G.Adj x' y' → y ≠ y' → x ∉ R → y ∉ R → x' ∉ R → y' ∉ R →
    (∀ z ∈ H, z ∉ R → z ≠ y → z ≠ y' → #(nonN G H z) ≤ b + 1) → #(nonN G H y) ≤ b1 + 1 →
    #(nonN G H y') ≤ b2 + 1 → 3 * b + 7 + #R ≤ #H → #(nonN G H x) + 2 * b1 + 4 + #R ≤ #H →
    #(nonN G H x') + 2 * b2 + 4 + #R ≤ #H →
    ∀ e, e + 4 + #R ≤ #H →
    e + #(nonN G H x) + #(nonN G H x') + 2 * b1 + 2 * b2 + 7 + 2 * #R ≤ 2 * #H →
    #(nonN G H x) + #(nonN G H x') + 2 * b1 + 2 * b2 + 9 + 2 * #R ≤ 2 * #H →
    k + #(nonN G H x) ≤ #(Pl G f H j) + lm (Pl G f H) c x + 1 ∨
    k + #(nonN G H x') ≤ #(Pl G f H (j + 1)) + lm (Pl G f H) c x' + 1 ∨
    e + 4 + u + #(nonN G H x) + #(nonN G H x') ≤ #(Pl G f H j) + #(Pl G f H (j + 1)) +
      lm (Pl G f H) c x + lm (Pl G f H) c x' := by
  intro R hR b b1 b2 j x x1 y y1 x' x1' y' y1' x2 x2' g g' yy xR yR xR' yR' hb hb1 hb2 s1 s2 s3 e s4
    s5 s6
  have xx : x ≠ x' := by rintro rfl; exact x2 x1'
  have xy' : x ≠ y' := by rintro rfl; exact x2 y1'
  have yx' : y ≠ x' := by rintro rfl; exact x2' y1
  have hx := (mem_Pl.1 x1).1
  have hy := (mem_Pl.1 y1).1
  have hx' := (mem_Pl.1 x1').1
  have hy' := (mem_Pl.1 y1').1
  set W : Finset V := {x, y, x', y'} with hW
  have cW : #W = 4 := by
    rw [hW, card_insert_of_notMem (by simp [xx, xy', g.ne]),
      card_insert_of_notMem (by simp [yy, yx']), card_pair g'.ne]
  have dW : Disjoint R W := by
    rw [disjoint_left]
    intro z hz hw
    simp only [hW, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> contradiction
  have WH : W ⊆ H := by simp [hW, insert_subset_iff, hx, hy, hx', hy']
  have cS := card_sdiff_add_card_eq_card (union_subset hR WH)
  rw [card_union_of_disjoint dW, cW] at cS
  have hS : H \ (R ∪ W) ⊆ H := sdiff_subset
  have l := fun v => mu_mono (G := G) hS v
  have lx := l x; have ly := l y; have lx' := l x'; have ly' := l y'
  rw [card_nonN hx] at s2 s5 s6 ⊢
  rw [card_nonN hx'] at s3 s5 s6 ⊢
  rw [card_nonN hy] at hb1
  rw [card_nonN hy'] at hb2
  obtain ⟨P, hP, hl, -⟩ := h.path_ends hS (s := mu G H x + 2 * b1) (s' := mu G H x' + 2 * b2) (e := e)
    (end_pair hx hy (by simp [hW]) (by simp [hW]) g (by omega))
    (end_pair hx' hy' (by simp [hW]) (by simp [hW]) g' (by omega))
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl) <;> simp [*])
    (Or.inl ⟨fun z hz => by
      have hz' := hz
      simp only [hW, mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hz'
      have := hb z hz'.1 hz'.2.1 hz'.2.2.2.1 hz'.2.2.2.2.2
      rw [card_nonN hz'.1] at this
      have := l z
      omega, by omega, by omega, by omega, by omega, by omega⟩)
  have hl : e + 4 ≤ P.length := by simpa using hl
  have n1 := h.nu_le j
  have n2 := h.nu_le (j + 1)
  have d1 := h.deg_ge hx
  have d2 := h.deg_ge hx'
  have cu := h.cu
  rw [lm_lam hx, lm_lam hx']
  rcases h.opt.neighbours' hP (h.out hx) (h.out hx') (mem_Pl.1 x1).2 (mem_Pl.1 y1).2 (mem_Pl.1 x1').2
    (mem_Pl.1 y1').2 (fun q => x2 (mem_Pl.2 ⟨hx, q⟩)) (fun q => x2' (mem_Pl.2 ⟨hx', q⟩)) with e | e | e
  · left; omega
  · right; left; omega
  · right; right; omega

end Side

end Posa
