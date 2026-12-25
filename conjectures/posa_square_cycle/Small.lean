import conjectures.posa_square_cycle.Weave
import conjectures.posa_square_cycle.Full2
import conjectures.posa_square_cycle.Tri

/-!
The cases of 2 left-over points, and of 5 with exactly one pair that is not joined.
-/

namespace Posa

open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {c m q k : ℕ} {f : ℕ → V} {x : V} {H : Finset V}

/-- the place of the `s`-th point of the cycle that is not at a zero -/
def pl (q s : ℕ) : ℕ := q + 1 + (s + (s - 1) / 2)

theorem pl_cases (s : ℕ) : s = 0 ∨ ∃ i, s = 2 * i + 1 ∨ s = 2 * i + 2 := by
  by_cases h : s = 0
  · exact Or.inl h
  · exact Or.inr ⟨(s - 1) / 2, by omega⟩

theorem Shape.sees (h : Shape G f m q x) {s : ℕ} (hs : s ≤ 2 * m) :
    G.Adj x (f (pl q s)) := by
  unfold pl
  rcases pl_cases s with rfl | ⟨i, rfl | rfl⟩
  · exact h.one
  · cases i with
    | zero => exact h.two
    | succ i =>
      have := h.a i (by omega)
      rwa [show q + 4 + 3 * i + 1 = q + 1 + (2 * (i + 1) + 1 + (2 * (i + 1) + 1 - 1) / 2) by omega]
        at this
  · cases i with
    | zero => exact h.three
    | succ i =>
      have := h.b i (by omega)
      rwa [show q + 4 + 3 * i + 2 = q + 1 + (2 * (i + 1) + 2 + (2 * (i + 1) + 2 - 1) / 2) by omega]
        at this

/-- the cycle without the zeros -/
def rest (f : ℕ → V) (m q s : ℕ) : V := f (pl q (s % (2 * m + 1)))

/-- the points at the zeros, and `x` -/
noncomputable def zeros (f : ℕ → V) (m q : ℕ) (x : V) : Finset V :=
  insert x ((range m).image fun i => f (q + 4 + 3 * i))

theorem Shape.web (hC : Opt G c f) (hx : ∀ t, f t ≠ x) (hc : c = 3 * m + 1) (hm : 2 ≤ m)
    (h : Shape G f m q x)
    (ht : ∀ i < m, deg G c (swap c f (q + 4 + 3 * i) x) (f (q + 4 + 3 * i)) = 2 * m + 1) :
    Web G m (rest f m q) (zeros f m q x) := by
  have hall := h.all hC hx hc hm ht
  have hlt : ∀ t, t % (2 * m + 1) < 2 * m + 1 := fun t => Nat.mod_lt _ (by omega)
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rest, Nat.add_mod_right]
  · have key : ∀ s t, s < t → t < 2 * m + 1 → f (pl q s) ≠ f (pl q t) := by
      intro s t hst ht'
      exact hC.inj _ _ (by unfold pl; omega) (by unfold pl; omega)
    intro s t hst hts
    have hne := mod_ne (c := 2 * m + 1) (s := t) (z := s) (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (key _ _ h' (hlt s)).symm
    · exact key _ _ h' (hlt t)
  · intro t
    simp only [rest]
    rcases mod_succ t (N := 2 * m + 1) (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h4]
      set s := t % (2 * m + 1)
      have : pl q (s + 1) = pl q s + 1 ∨ pl q (s + 1) = pl q s + 2 := by unfold pl; omega
      rcases this with h5 | h5 <;> rw [h5]
      · exact hC.adj1 _
      · exact hC.adj2 _
    · rw [h3, h4]
      have := hC.adj2 (pl q (2 * m + 1 - 1))
      rwa [show pl q (2 * m + 1 - 1) + 2 = pl q 0 + c by unfold pl; omega, hC.per] at this
  · rw [zeros, card_insert_of_notMem, card_image_of_injOn, card_range]
    · intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd hij (hC.inj _ _ (by omega) (by omega))
      · exact h'
      · exact absurd hij.symm (hC.inj _ _ (by omega) (by omega))
    · simp only [mem_image, not_exists, not_and]
      exact fun i _ => hx _
  · intro u hu t
    have hs := hlt t
    simp only [rest]
    set s := t % (2 * m + 1)
    simp only [zeros, mem_insert, mem_image, mem_range] at hu
    rcases hu with rfl | ⟨i, hi, rfl⟩
    · exact h.sees (by omega)
    · have := (hall i hi).sees (s := s) (by omega)
      rwa [swap_ne x (by unfold pl; omega) (by unfold pl; omega) (by unfold pl; omega)] at this

theorem sum_zeros (g : ℕ → ℕ) (m : ℕ) : ∑ t ∈ range (3 * m + 1), g t
    = ∑ s ∈ range (2 * m + 1), g (s + (s - 1) / 2) + ∑ i ∈ range m, g (3 * i + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) + 1 = 3 * m + 1 + 1 + 1 + 1 by ring,
      show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ _ (2 * m + 1 + 1), sum_range_succ _ (2 * m + 1),
      sum_range_succ _ m, show 2 * m + 1 + (2 * m + 1 - 1) / 2 = 3 * m + 1 by omega,
      show 2 * m + 1 + 1 + (2 * m + 1 + 1 - 1) / 2 = 3 * m + 1 + 1 by omega,
      show 3 * m + 1 + 1 + 1 = 3 * m + 3 by ring]
    ring

theorem deg_split (hC : CycF G c f) (hc : c = 3 * m + 1) (q : ℕ) (y : V) :
    deg G c f y = ∑ s ∈ range (2 * m + 1), row G (rest f m q) y s
      + ∑ i ∈ range m, row G f y (q + 4 + 3 * i) := by
  rw [deg, ← sum_period (row_per hC y) (q + 1), hc, sum_zeros]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    have : rest f m q s = f (pl q s) := by rw [rest, Nat.mod_eq_of_lt (mem_range.1 hs)]
    unfold row
    simp only [this, pl]
  · exact sum_congr rfl fun i _ => by congr 1; ring

/-- more than half of the points of a cycle: two consecutive ones -/
theorem consecutive {g : ℕ → ℕ} {N : ℕ} (hp : ∀ t, g (t + N) = g t) (h1 : ∀ t, g t ≤ 1)
    (hs : N < 2 * ∑ s ∈ range N, g s) : ∃ j, g j = 1 ∧ g (j + 1) = 1 := by
  by_contra hcon
  push Not at hcon
  have h2 := sum_period hp 1
  have h3 : ∑ s ∈ range N, (g s + g (1 + s)) ≤ ∑ s ∈ range N, 1 := sum_le_sum fun s _ => by
    have := hcon s
    have h4 := h1 s
    have h5 := h1 (s + 1)
    rw [add_comm 1 s]
    omega
  rw [sum_add_distrib, h2] at h3
  simp at h3
  omega

/-- two sets of `m` points of a cycle on `2m+1` points, neither with two consecutive points -/
theorem two_apart {a b : ℕ → ℕ} (hm : 2 ≤ m) (pa : ∀ t, a (t + (2 * m + 1)) = a t)
    (pb : ∀ t, b (t + (2 * m + 1)) = b t) (a1 : ∀ t, a t + a (t + 1) ≤ 1)
    (b1 : ∀ t, b t + b (t + 1) ≤ 1) (ha : m ≤ ∑ s ∈ range (2 * m + 1), a s)
    (hb : m ≤ ∑ s ∈ range (2 * m + 1), b s) :
    ∃ j, (a j = 1 ∧ b (j + 2) = 1) ∨ (b j = 1 ∧ a (j + 2) = 1) := by
  -- at most one place `t` in a period with `g t = g (t+1) = 0`
  have gap : ∀ g : ℕ → ℕ, (∀ t, g (t + (2 * m + 1)) = g t) → (∀ t, g t + g (t + 1) ≤ 1) →
      m ≤ ∑ s ∈ range (2 * m + 1), g s → ∀ s d, 0 < d → d < 2 * m + 1 → g s + g (s + 1) = 0 →
      g (s + d) + g (s + d + 1) = 0 → False := by
    intro g pg g1 hg s d hd hd' e1 e2
    have h2 := sum_period pg s
    have h3 := sum_period pg (s + 1)
    have h4 : ∑ t ∈ range (2 * m + 1), (g (s + t) + g (s + 1 + t)) + 2 ≤ 2 * m + 1 := by
      rw [← add_sum_erase _ _ (mem_range.2 (show 0 < 2 * m + 1 by omega)),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hd.ne', mem_range.2 hd'⟩)]
      have h5 : ∑ t ∈ ((range (2 * m + 1)).erase 0).erase d, (g (s + t) + g (s + 1 + t))
          ≤ ∑ t ∈ ((range (2 * m + 1)).erase 0).erase d, 1 := sum_le_sum fun t _ => by
        rw [show s + 1 + t = s + t + 1 by ring]; exact g1 _
      rw [sum_const, card_erase_of_mem (mem_erase.2 ⟨hd.ne', mem_range.2 hd'⟩),
        card_erase_of_mem (mem_range.2 (by omega)), card_range] at h5
      rw [show s + 1 + d = s + d + 1 by ring, e2, add_zero, add_zero, e1]
      simp only [smul_eq_mul, mul_one] at h5
      omega
    rw [sum_add_distrib, h2, h3] at h4
    omega
  have ex : ∃ s, a s + a (s + 1) = 0 := by
    by_contra hcon
    push Not at hcon
    have h2 := sum_period pa 1
    have h3 : ∑ s ∈ range (2 * m + 1), (a s + a (1 + s)) = ∑ s ∈ range (2 * m + 1), 1 :=
      sum_congr rfl fun s _ => by
        have := hcon s
        have := a1 s
        rw [add_comm 1 s]; omega
    rw [sum_add_distrib, h2] at h3
    simp at h3
    omega
  obtain ⟨s, hs⟩ := ex
  by_contra hcon
  push Not at hcon
  have ga : ∀ d, 0 < d → d < 2 * m + 1 → a (s + d) + a (s + d + 1) ≠ 0 :=
    fun d h1 h2 h3 => gap a pa a1 ha s d h1 h2 hs h3
  have g1 := ga 1 (by omega) (by omega)
  have g2 := ga 2 (by omega) (by omega)
  have g3 := ga 3 (by omega) (by omega)
  have g4 := ga (2 * m) (by omega) (by omega)
  have p0 := pa s
  rw [← add_assoc] at p0
  simp only [add_assoc, Nat.reduceAdd] at g1 g2 g3 g4 p0
  have q1 := a1 s
  have q2 := a1 (s + 1)
  have q3 := a1 (s + 2)
  have q4 := a1 (s + 3)
  have q5 := a1 (s + 2 * m)
  simp only [add_assoc, Nat.reduceAdd] at q1 q2 q3 q4 q5
  have a2 : a (s + 2) = 1 := by omega
  have a4 : a (s + 4) = 1 := by omega
  have a5 : a (s + 2 * m) = 1 := by omega
  have b0 := (hcon s).2
  have b2 := (hcon (s + 2)).1 a2
  have b3 := (hcon (s + 2 * m)).1 a5
  have b4 := (hcon (s + 2)).2
  rw [show s + 2 * m + 2 = s + 1 + (2 * m + 1) by ring, pb] at b3
  have c0 := b1 s
  have c1 := b1 (s + 1)
  have c2 := b1 (s + 2)
  simp only [add_assoc, Nat.reduceAdd] at c0 c1 c2 b2 b4
  have e0 : b s = 0 := by have := fun h => b0 h a2; omega
  have e1 : b (s + 1) = 0 := by omega
  have e2 : b (s + 2) = 0 := by have := fun h => b4 h a4; omega
  exact gap b pb b1 hb s 1 (by omega) (by omega) (by omega) (by
    simp only [add_assoc, Nat.reduceAdd]; omega)

variable [Fintype V]

/-- exchanging a point of `H` for a point of the cycle -/
theorem Ctx.swap (h : Ctx G k c f H) (hx : x ∈ H) {z : ℕ} (hO : Opt G c (swap c f z x)) :
    Ctx G k c (Posa.swap c f z x) (insert (f z) (H.erase x)) := by
  have hz : f z ∉ H := fun hz => h.out hz z rfl
  have hc : #(insert (f z) (H.erase x)) = #H := by
    rw [card_insert_of_notMem (fun h' => hz (mem_of_mem_erase h')), card_erase_of_mem hx]
    have := h.pos
    omega
  have h3 := h.opt.three
  refine ⟨hO, fun v => ?_, by rw [hc]; exact h.card, by rw [hc]; exact h.small,
    by rw [hc]; exact h.pos, h.univ, h.min, h.ih⟩
  simp only [mem_insert, mem_erase]
  constructor
  · rintro (rfl | ⟨h1, h2⟩) t
    · unfold Posa.swap
      split_ifs with h4
      · exact (h.out hx z).symm
      · intro h5
        apply h4
        rw [← h.opt.mod t, ← h.opt.mod z] at h5
        exact h.inj (by simpa using Nat.mod_lt _ (by omega)) (by simpa using Nat.mod_lt _ (by omega)) h5
    · unfold Posa.swap
      split_ifs with h4
      · exact h1.symm
      · exact h.out h2 t
  · intro h1
    by_cases h2 : v = f z
    · exact Or.inl h2
    · refine Or.inr ⟨?_, (h.mem v).2 fun t => ?_⟩
      · have := h1 z; rw [swap_self] at this; exact this.symm
      · by_cases h4 : t % c = z % c
        · rw [← h.opt.mod t, h4, h.opt.mod]; exact fun h' => h2 h'.symm
        · have := h1 t; unfold Posa.swap at this; rwa [ite_eq_right h4] at this

omit [Fintype V] in
theorem adj_of_mu {S : Finset V} {u v : V} (h : mu G S u = 0) (hv : v ∈ S) (huv : v ≠ u) :
    G.Adj u v := by
  by_contra hcon
  have := card_eq_zero.1 h
  have h2 : v ∈ ({y ∈ S | y ≠ u ∧ ¬ G.Adj u y} : Finset V) := by simp [hv, huv, hcon]
  rw [this] at h2
  simp at h2

omit [Fintype V] in
theorem Opt.no_long (hC : Opt G c f) {n : ℕ} (hn : c < n) (h : ∃ g, CycF G n g) : False := by
  obtain ⟨g, hg⟩ := h
  have := hC.longest _ (hg.toList 0)
  simp at this
  omega

omit [Fintype V] in
theorem row_rest_per (y : V) (t : ℕ) : row G (rest f m q) y (t + (2 * m + 1)) = row G (rest f m q) y t := by
  unfold row rest; simp only [Nat.add_mod_right]

/-- **Two points left out.** -/
theorem Ctx.two (h : Ctx G k c f H) (h2 : #H = 2) : False := by
  have hcard := h.card
  have hsm := h.small
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hc : c = 3 * m + 1 := by omega
  have hm : 2 ≤ m := by omega
  -- both points are tight and joined
  have both : ∀ (f' : ℕ → V) (H' : Finset V), Ctx G (m + 1) c f' H' → #H' = 2 →
      ∀ u ∈ H', deg G c f' u = 2 * m + 1 ∧ ∀ v ∈ H', v ≠ u → G.Adj u v := by
    intro f' H' h' e u hu
    have h3 := h'.deg_ge hu
    have h4 := h'.opt.bound (h'.out hu)
    have h5 := h'.mu_le hu
    exact ⟨by omega, fun v hv hvu => adj_of_mu (by omega) hv hvu⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
  have hx : x ∈ ({x, y} : Finset V) := by simp
  have hy : y ∈ ({x, y} : Finset V) := by simp
  obtain ⟨tx, ax⟩ := both f _ h h2 x hx
  obtain ⟨ty, -⟩ := both f _ h h2 y hy
  obtain ⟨q, hq⟩ := h.opt.tight_shape (h.out hx) hc tx
  have hz : ∀ i < m, deg G c (Posa.swap c f (q + 4 + 3 * i) x) (f (q + 4 + 3 * i)) = 2 * m + 1 ∧
      G.Adj (f (q + 4 + 3 * i)) y := by
    intro i hi
    have hs := h.swap hx (hq.swap_opt h.opt (h.out hx) hc hm hi)
    have hne : f (q + 4 + 3 * i) ≠ y := h.out hy _
    have := both _ _ hs (by
      rw [show ({x, y} : Finset V).erase x = {y} by
        ext v; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact absurd h2 h1
          · exact h2
        · rintro rfl; exact ⟨hxy.symm, Or.inr rfl⟩]
      exact card_pair hne) _ (mem_insert_self _ _)
    exact ⟨this.1, this.2 y (by simp [hxy.symm]) hne.symm⟩
  have hw := hq.web h.opt (h.out hx) hc hm (fun i hi => (hz i hi).1)
  have hs := deg_split h.opt.toCycF hc q y
  have hle : ∑ i ∈ range m, row G f y (q + 4 + 3 * i) ≤ m := by
    simpa using sum_le_sum (s := range m) fun i _ => row_le (G := G) (f := f) y (q + 4 + 3 * i)
  obtain ⟨j, j1, j2⟩ := consecutive (row_rest_per (G := G) (f := f) (m := m) (q := q) y)
    (row_le y) (by omega)
  refine h.opt.no_long (n := 3 * (m + 1)) (by omega) (hw.fill (by omega) (y := y) ?_ ?_ (row_one.1 j1)
    (row_one.1 j2) (u₁ := x) (u₂ := f (q + 4)) (by simp [zeros]) ?_ (h.out hx _).symm
    (ax y hy hxy.symm) (hz 0 (by omega)).2)
  · intro t; exact h.out hy _
  · simp only [zeros, mem_insert, mem_image, not_or, not_exists, not_and]
    exact ⟨hxy.symm, fun i _ => h.out hy _⟩
  · simp only [zeros, mem_insert, mem_image, mem_range]
    exact Or.inr ⟨0, by omega, rfl⟩

end Posa
