import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! The chain of small closed sets, and the two disjointness statements about it. -/

namespace SCF

variable {V : Type}

/-- `W A m x y`: a directed walk with `m` arcs from `x` to `y`. -/
def W (A : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | m + 1, x, y => ∃ z, W A m x z ∧ A z y

/-- `x` and `y` are joined by an arc. -/
def Jn (A : V → V → Prop) (x y : V) : Prop := A x y ∨ A y x

/-- No directed cycle of length at most `l`, no in-pendant, no twisted cycle on `4, …, l + 1` points. -/
structure Good (l : ℕ) (A : V → V → Prop) : Prop where
  cyc : ∀ m, 1 ≤ m → m ≤ l → ∀ x, ¬ W A m x x
  inp : ∀ a b c p, A a b → A b c → A a c → A p b → p ≠ a → p ≠ c → Jn A p a ∨ Jn A p c
  twi : ∀ M, 3 ≤ M → M ≤ l → ∀ c : ℕ → V, (∀ a < M, A (c a) (c (a + 1))) → A (c 0) (c M) →
    ¬ ∀ a ≤ M, ∀ b ≤ M, A (c a) (c b) → b = a + 1 ∨ (a = 0 ∧ b = M)

/-- One of the three patterns out-pendant, in-fan, squared path is missing. -/
def Extra (A : V → V → Prop) : Prop :=
  (∀ a b c p, A a b → A b c → A a c → A b p → p ≠ a → p ≠ c → Jn A p a ∨ Jn A p c) ∨
  (∀ a b c d, A a b → A b c → A c d → A a d → A b d → Jn A a c) ∨
  (∀ a b c d, A a b → A b c → A c d → A a c → A b d → Jn A a d)

structure Chain (A : V → V → Prop) (y : ℕ → V) (K : ℕ → Finset V) : Prop where
  hy : ∀ p, y p ∈ K p
  h0 : K 0 = {y 0}
  sub : ∀ p, ∀ t ∈ K (p + 1), A (y p) t ∧ t ∉ K p
  cl : ∀ p, ∀ s ∈ K (p + 1), ∀ t, A s t → A (y p) t → t ∉ K p → t ∈ K (p + 1)
  mn : ∀ p, ∀ T ⊆ K (p + 1), T.Nonempty → (∀ s ∈ T, ∀ t ∈ K (p + 1), A s t → t ∈ T) →
    T = K (p + 1)

variable {l : ℕ} {A : V → V → Prop} {y : ℕ → V} {K : ℕ → Finset V}

theorem W_cons {m : ℕ} {x z w : V} (h : A x z) (h' : W A m z w) : W A (m + 1) x w := by
  induction m generalizing w with
  | zero =>
    have h' : z = w := h'
    subst h'
    exact ⟨x, rfl, h⟩
  | succ m ih =>
    obtain ⟨u, hu, huw⟩ := h'
    exact ⟨u, ih hu, huw⟩

theorem Good.irr (hG : Good l A) (hl : 3 ≤ l) (x : V) : ¬ A x x := fun h =>
  hG.cyc 1 le_rfl (by omega) x ⟨x, rfl, h⟩

theorem Good.two (hG : Good l A) (hl : 3 ≤ l) {x z : V} (h : A x z) : ¬ A z x := fun h' =>
  hG.cyc 2 (by omega) (by omega) x ⟨z, ⟨x, rfl, h⟩, h'⟩

theorem Good.three (hG : Good l A) (hl : 3 ≤ l) {x z w : V} (h : A x z) (h' : A z w) : ¬ A w x :=
  fun h'' => hG.cyc 3 (by omega) hl x ⟨w, ⟨z, ⟨x, rfl, h⟩, h'⟩, h''⟩

theorem Chain.arc (hC : Chain A y K) (p : ℕ) : A (y p) (y (p + 1)) :=
  (hC.sub p _ (hC.hy (p + 1))).1

theorem Chain.path (hC : Chain A y K) (p m : ℕ) : W A m (y p) (y (p + m)) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ⟨_, ih, hC.arc (p + m)⟩

/-- No short way back along the chain. -/
theorem Chain.back (hC : Chain A y K) (hG : Good l A) {p q : ℕ} (hpq : p ≤ q) (h : q - p + 1 ≤ l) :
    ¬ A (y q) (y p) := fun h' => by
  have := hC.path p (q - p)
  rw [Nat.add_sub_cancel' hpq] at this
  exact hG.cyc (q - p + 1) (by omega) h (y p) ⟨_, this, h'⟩

theorem Chain.ne (hC : Chain A y K) (hG : Good l A) {p q : ℕ} (hpq : p < q) (h : q - p ≤ l) :
    y q ≠ y p := fun h' => by
  have := hC.path p (q - p)
  rw [Nat.add_sub_cancel' hpq.le, h'] at this
  exact hG.cyc (q - p) (by omega) h (y p) this

theorem Chain.stepA (hC : Chain A y K) (hG : Good l A) (hl : 3 ≤ l) (p : ℕ) :
    ∀ z s, A (y p) z → z ∉ K p → s ∈ K p → ¬ A z s := by
  classical
  induction p with
  | zero =>
    intro z s hz _ hs h
    rw [hC.h0, Finset.mem_singleton] at hs
    subst hs
    exact hG.two hl hz h
  | succ p ih =>
    intro z s hz hzK hs h
    have hT : (K (p + 1)).filter (fun t => A z t) = K (p + 1) := by
      refine hC.mn p _ (Finset.filter_subset _ _) ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩ ?_
      intro s hs t ht hst
      obtain ⟨hs, hzs⟩ := Finset.mem_filter.1 hs
      refine Finset.mem_filter.2 ⟨ht, ?_⟩
      have h1 := (hC.sub p s hs).1
      have h2 := (hC.sub p t ht).1
      have hv := hC.arc p
      have hzv : z ≠ y p := fun e => hG.two hl hv (e ▸ hz)
      have hzt : z ≠ t := fun e => hzK (e ▸ ht)
      rcases hG.inp (y p) s t z h1 hst h2 hzs hzv hzt with (h3 | h3) | (h3 | h3)
      · exact absurd h3 (hG.three hl hv hz)
      · by_cases hzp : z ∈ K p
        · exact absurd hz (ih (y (p + 1)) z hv (hC.sub p _ (hC.hy _)).2 hzp)
        · exact absurd (hC.cl p _ (hC.hy (p + 1)) z hz h3 hzp) hzK
      · exact h3
      · exact absurd h3 (hG.three hl hzs hst)
    have := hC.hy (p + 1)
    rw [← hT, Finset.mem_filter] at this
    exact hG.two hl hz this.2

theorem Chain.cl' (hC : Chain A y K) (hG : Good l A) (hl : 3 ≤ l) {p : ℕ} {s t : V}
    (hs : s ∈ K (p + 1)) (h : A s t) (h' : A (y p) t) : t ∈ K (p + 1) := by
  by_cases ht : t ∈ K p
  · exact absurd h (hC.stepA hG hl p s t (hC.sub p s hs).1 (hC.sub p s hs).2 ht)
  · exact hC.cl p s hs t h h' ht

/-- If `u` sends an arc into `K (p + 1)` and is not joined to `y p`, it sends arcs to all of `K (p + 1)`. -/
theorem Chain.all_of (hC : Chain A y K) (hG : Good l A) (hl : 3 ≤ l) {p : ℕ} {u t : V}
    (hu : u ≠ y p) (h1 : ¬ A u (y p)) (h2 : ¬ A (y p) u) (ht : t ∈ K (p + 1)) (h : A u t) :
    A u (y (p + 1)) := by
  classical
  have hT : (K (p + 1)).filter (fun t => A u t) = K (p + 1) := by
    refine hC.mn p _ (Finset.filter_subset _ _) ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩ ?_
    intro s hs t ht hst
    obtain ⟨hs, hus⟩ := Finset.mem_filter.1 hs
    refine Finset.mem_filter.2 ⟨ht, ?_⟩
    have hvt := (hC.sub p t ht).1
    rcases hG.inp (y p) s t u (hC.sub p s hs).1 hst hvt hus hu (fun e => h2 (e ▸ hvt)) with
      (h3 | h3) | (h3 | h3)
    · exact absurd h3 h1
    · exact absurd h3 h2
    · exact h3
    · exact absurd h3 (hG.three hl hus hst)
  have := hC.hy (p + 1)
  rw [← hT, Finset.mem_filter] at this
  exact this.2

/-- The sets `O (y i) \ K i` and `O (y (i + m)) \ K (i + m)` are disjoint for `1 ≤ m < l`. -/
theorem Chain.P (hC : Chain A y K) (hG : Good l A) (hl : 3 ≤ l) (m : ℕ) :
    1 ≤ m → m + 1 ≤ l → ∀ i t, A (y i) t → t ∉ K i → A (y (i + m)) t → t ∉ K (i + m) → False := by
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro hm1 hml i
  induction i with
  | zero => exact Pstep hC hG hl m ihm hm1 hml 0 (fun i' h => absurd h (by omega))
  | succ i ihi =>
    exact Pstep hC hG hl m ihm hm1 hml (i + 1) (fun i' h => by
      obtain rfl : i' = i := by omega
      exact ihi)
where
  Pstep (hC : Chain A y K) (hG : Good l A) (hl : 3 ≤ l) (m : ℕ)
      (ihm : ∀ m' < m, 1 ≤ m' → m' + 1 ≤ l → ∀ i t, A (y i) t → t ∉ K i →
        A (y (i + m')) t → t ∉ K (i + m') → False)
      (hm1 : 1 ≤ m) (hml : m + 1 ≤ l) (i : ℕ)
      (ihi : ∀ i', i' + 1 = i → ∀ t, A (y i') t → t ∉ K i' →
        A (y (i' + m)) t → t ∉ K (i' + m) → False) :
      ∀ t, A (y i) t → t ∉ K i → A (y (i + m)) t → t ∉ K (i + m) → False := by
    intro t h1 h2 h3 h4
    rcases Nat.lt_or_ge m 2 with hm | hm2
    · obtain rfl : m = 1 := by omega
      exact h4 (hC.cl' hG hl (hC.hy (i + 1)) h3 h1)
    -- arcs forward along the chain
    have fwd : ∀ a b, a + 2 ≤ b → b ≤ m → ¬ A (y (i + a)) (y (i + b)) := by
      intro a b hab hbm h
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨hb1, hb2⟩ := hC.sub (i + b) _ (hC.hy (i + b + 1))
      by_cases hin : y (i + b + 1) ∈ K (i + a)
      · rcases hp : i + a with _ | p
        · rw [hp, hC.h0, Finset.mem_singleton] at hin
          exact hC.ne hG (p := 0) (q := i + b + 1) (by omega) (by omega) hin
        · rw [hp] at hin
          obtain ⟨hp1, hp2⟩ := hC.sub p _ hin
          have e : i + b = p + (b + 1 - a) := by omega
          by_cases hlt : b + 1 - a < m
          · rw [e] at hb1 hb2 hp1 hp2
            exact ihm (b + 1 - a) hlt (by omega) (by omega) p _ hp1 hp2 hb1 hb2
          · have ha : b + 1 - a = m := by omega
            rw [ha] at e
            rw [e] at hb1 hb2 hp1 hp2
            exact ihi p (by omega) _ hp1 hp2 hb1 hb2
      · have e : i + b = (i + a) + (b - a) := by omega
        have h' : A (y (i + a)) (y (i + b + 1)) := h
        rw [e] at hb1 hb2 h' hin
        exact ihm (b - a) (by omega) (by omega) (by omega) (i + a) _ h' hin hb1 hb2
    have hfa : ¬ A (y i) (y (i + m)) := fwd 0 m (by omega) le_rfl
    have hC1 : t ∉ K (i + 1) := by
      intro ht
      have := hC.all_of hG hl (hC.ne hG (p := i) (q := i + m) (by omega) (by omega))
        (hC.back hG (by omega) (by omega)) hfa ht h3
      exact hC.back hG (by omega) (by omega) this
    refine hG.twi (m + 1) (by omega) hml (fun k => if k ≤ m then y (i + k) else t) ?_ ?_ ?_
    · intro a ha
      by_cases h : a + 1 ≤ m
      · simp only [h, show a ≤ m by omega, ite_true]
        exact hC.arc (i + a)
      · obtain rfl : a = m := by omega
        simpa using h3
    · simpa using h1
    · intro a ha b hb h
      by_cases ha' : a ≤ m <;> by_cases hb' : b ≤ m <;> simp only [ha', hb', ite_true, ite_false] at h
      · left
        by_contra hne
        rcases Nat.lt_or_ge a b with hab | hab
        · exact fwd a b (by omega) hb' h
        · exact hC.back hG (p := i + b) (q := i + a) (by omega) (by omega) h
      · obtain rfl : b = m + 1 := by omega
        by_contra hne
        have ha0 : a ≠ 0 := fun e => hne (Or.inr ⟨e, rfl⟩)
        have ham : a ≠ m := fun e => hne (Or.inl (by omega))
        by_cases hin : t ∈ K (i + a)
        · by_cases ha1 : a = 1
          · exact hC1 (ha1 ▸ hin)
          · obtain ⟨p, hp⟩ : ∃ p, i + a = p + 1 := ⟨i + a - 1, by omega⟩
            rw [hp] at hin
            obtain ⟨hp1, hp2⟩ := hC.sub p _ hin
            have e : i + m = p + (m + 1 - a) := by omega
            rw [e] at h3 h4
            exact ihm (m + 1 - a) (by omega) (by omega) (by omega) p t hp1 hp2 h3 h4
        · have e : i + m = (i + a) + (m - a) := by omega
          rw [e] at h3 h4
          exact ihm (m - a) (by omega) (by omega) (by omega) (i + a) t h hin h3 h4
      · obtain rfl : a = m + 1 := by omega
        exfalso
        rcases Nat.eq_zero_or_pos b with rfl | hb0
        · exact hG.two hl h1 h
        have hw := hC.path (i + b) (m - b)
        rw [show i + b + (m - b) = i + m by omega] at hw
        exact hG.cyc (m - b + 1 + 1) (by omega) (by omega) t ⟨_, W_cons h hw, h3⟩
      · exact absurd h (hG.irr hl t)

/-- `K (i + 1)` and `O (y (i + l)) \ K (i + l)` are disjoint. -/
theorem Chain.Q (hC : Chain A y K) (hG : Good l A) (hl : 3 ≤ l) (hE : Extra A) (i : ℕ) :
    ∀ t, t ∈ K (i + 1) → A (y (i + l)) t → t ∉ K (i + l) → False := by
  classical
  induction i with
  | zero => exact Qstep hC hG hl hE 0 (fun i' h => absurd h (by omega))
  | succ i ihi =>
    exact Qstep hC hG hl hE (i + 1) (fun i' h => by
      obtain rfl : i' = i := by omega
      exact ihi)
where
  Qstep (hC : Chain A y K) (hG : Good l A) (hl : 3 ≤ l) (hE : Extra A) (i : ℕ)
      (ihi : ∀ i', i' + 1 = i → ∀ t, t ∈ K (i' + 1) → A (y (i' + l)) t → t ∉ K (i' + l) → False) :
      ∀ t, t ∈ K (i + 1) → A (y (i + l)) t → t ∉ K (i + l) → False := by
    classical
    intro t ht h3 h4
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
    obtain ⟨hb1, hb2⟩ := hC.sub (i + (k + 2)) _ (hC.hy (i + (k + 2) + 1))
    have hvu : ¬ A (y i) (y (i + (k + 3))) := by
      intro h
      by_cases hin : y (i + (k + 3)) ∈ K i
      · rcases i with _ | i
        · rw [hC.h0, Finset.mem_singleton] at hin
          exact hC.ne hG (p := 0) (q := 0 + (k + 3)) (by omega) (by omega) hin
        · have e : i + 1 + (k + 2) = i + (k + 3) := by omega
          rw [e] at hb1 hb2
          refine ihi i rfl _ hin ?_ ?_
          · rw [show i + 1 + (k + 3) = i + (k + 3) + 1 by omega]; exact hb1
          · rw [show i + 1 + (k + 3) = i + (k + 3) + 1 by omega]; exact hb2
      · exact hC.P hG hl (k + 2) (by omega) (by omega) i _ h hin hb1 hb2
    have hback : ¬ A (y (i + (k + 3))) (y (i + 1)) := hC.back hG (by omega) (by omega)
    by_cases huv : A (y (i + (k + 3))) (y i)
    · rcases hE with hO | hX | hY
      · -- the out-pendant is missing
        have hz := hC.sub (i + 1) _ (hC.hy (i + 1 + 1))
        have hU : (K (i + 1)).filter (fun s => A s (y (i + 1 + 1))) = K (i + 1) := by
          refine hC.mn i _ (Finset.filter_subset _ _)
            ⟨_, Finset.mem_filter.2 ⟨hC.hy (i + 1), hz.1⟩⟩ ?_
          intro s hs t' ht' hst
          obtain ⟨hs, hsz⟩ := Finset.mem_filter.1 hs
          refine Finset.mem_filter.2 ⟨ht', ?_⟩
          have hvs := (hC.sub i s hs).1
          rcases hO (y i) s t' _ hvs hst (hC.sub i t' ht').1 hsz
            (hC.ne hG (by omega) (by omega)) (fun e => hz.2 (e ▸ ht')) with (h | h) | (h | h)
          · exact absurd h (hG.three hl hvs hsz)
          · exact absurd (hC.cl' hG hl hs hsz h) hz.2
          · exact absurd h (hC.stepA hG hl (i + 1) _ _ hz.1 hz.2 ht')
          · exact h
        rw [← hU, Finset.mem_filter] at ht
        have hw := hC.path (i + 1 + 1) (k + 1)
        rw [show i + 1 + 1 + (k + 1) = i + (k + 3) by omega] at hw
        exact hG.cyc (k + 1 + 1 + 1) (by omega) (by omega) t ⟨_, W_cons ht.2 hw, h3⟩
      · -- the in-fan is missing
        have hU : (K (i + 1)).filter (fun s => ¬ A (y (i + (k + 3))) s) = K (i + 1) := by
          refine hC.mn i _ (Finset.filter_subset _ _)
            ⟨_, Finset.mem_filter.2 ⟨hC.hy (i + 1), hback⟩⟩ ?_
          intro s hs t' ht' hst
          obtain ⟨hs, hus⟩ := Finset.mem_filter.1 hs
          refine Finset.mem_filter.2 ⟨ht', fun hut => ?_⟩
          have hvs := (hC.sub i s hs).1
          rcases hX _ (y i) s t' huv hvs hst hut (hC.sub i t' ht').1 with h | h
          · exact hus h
          · exact hG.three hl huv hvs h
        rw [← hU, Finset.mem_filter] at ht
        exact ht.2 h3
      · -- the squared path is missing
        have hU : (K (i + 1)).filter (fun s => A (y (i + (k + 3))) s) = K (i + 1) := by
          refine hC.mn i _ (Finset.filter_subset _ _) ⟨t, Finset.mem_filter.2 ⟨ht, h3⟩⟩ ?_
          intro s hs t' ht' hst
          obtain ⟨hs, hus⟩ := Finset.mem_filter.1 hs
          refine Finset.mem_filter.2 ⟨ht', ?_⟩
          rcases hY _ (y i) s t' huv (hC.sub i s hs).1 hst hus (hC.sub i t' ht').1 with h | h
          · exact h
          · exact absurd h (hG.three hl hus hst)
        have := hC.hy (i + 1)
        rw [← hU, Finset.mem_filter] at this
        exact hback this.2
    · exact hback (hC.all_of hG hl (hC.ne hG (by omega) (by omega)) huv hvu ht h3)

end SCF
