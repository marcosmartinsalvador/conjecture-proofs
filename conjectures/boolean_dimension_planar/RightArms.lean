import conjectures.boolean_dimension_planar.Colour
import conjectures.boolean_dimension_planar.Ports
import conjectures.boolean_dimension_planar.Cost

/-!
PROOF.md, C2: for the right parts the relation "an arm of `x` covers `b`" has bounded cost.
-/

namespace BDP

open Classical

variable {X Y U : Type*}

/-- the right parts, with their gaps and arms -/
structure RP (Q : X → U → Prop) (m f : U → ℤ) (γ : X → ℤ) : Prop where
  us : ∀ u, ∃ n, Q n u
  inj : ∀ u v, m u = m v → u = v
  mf : ∀ u, m u < f u
  lam : ∀ u v, m u < m v → f u < m v ∨ f v < f u
  lt : ∀ n u, Q n u → γ n < m u
  gm : ∀ n u, γ n ≠ m u
  gf : ∀ n u, γ n ≠ f u
  cr : ∀ x y e q r, Q y q → Q x e → Q x r → γ y < m e → m e < m q → m q < m r → Q x q
  ar : ∀ x y e q, Q y q → Q x e → γ x < γ y → γ y < m e → m e < m q → Q x q

/-- at the first difference, which exists, `K` is smaller -/
def DL (K K' : List ℤ) : Prop := ∃ p a b s t, K = p ++ a :: s ∧ K' = p ++ b :: t ∧ a < b

theorem DL.lt {K K' : List ℤ} (h : DL K K') : K < K' := by
  obtain ⟨p, a, b, s, t, rfl, rfl, h⟩ := h
  induction p with
  | nil => exact List.cons_lt_cons_iff.2 (Or.inl h)
  | cons x p ih => exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)

theorem DL.app {K K' : List ℤ} (h : DL K K') (s t : List ℤ) : DL (K ++ s) (K' ++ t) := by
  obtain ⟨p, a, b, s', t', rfl, rfl, h⟩ := h
  exact ⟨p, a, b, s' ++ s, t' ++ t, by simp, by simp, h⟩

theorem DL.head (K : List ℤ) {a b : ℤ} (s t : List ℤ) (h : a < b) : DL (K ++ a :: s) (K ++ b :: t) :=
  ⟨K, a, b, s, t, rfl, rfl, h⟩

variable {Q : X → U → Prop} {m f : U → ℤ} {γ : X → ℤ}

/-- the least gap of a set that contains `u` -/
theorem RP.exl [Finite X] (R : RP Q m f γ) : ∃ l : U → ℤ, (∀ u, ∃ n, Q n u ∧ γ n = l u) ∧
    ∀ n u, Q n u → l u ≤ γ n := by
  have h : ∀ u, ∃ n, Q n u ∧ ∀ n', Q n' u → γ n ≤ γ n' := fun u =>
    Set.exists_min_image {n | Q n u} γ (Set.toFinite _) (R.us u)
  choose n h1 h2 using h
  exact ⟨fun u => γ (n u), fun u => ⟨n u, h1 u, rfl⟩, fun n' u hu => h2 u n' hu⟩

/-- two ports that must have different colours -/
def Jn (Q : X → U → Prop) (m f l : U → ℤ) (e h : U) : Prop :=
  m e < m h ∧ l h < f e ∧ f e < m h ∧
    ∃ y, Q y e ∧ (∃ r, Q y r ∧ m h < m r) ∧ ∀ r, Q y r → f e < m r → m h < m r

/-- the colouring -/
theorem RP.colour [Finite U] (R : RP Q m f γ) {l : U → ℤ} (l1 : ∀ u, ∃ n, Q n u ∧ γ n = l u)
    (l2 : ∀ n u, Q n u → l u ≤ γ n) : ∃ c : U → Fin 54, ∀ e h, Jn Q m f l e h → c e ≠ c h := by
  haveI := Fintype.ofFinite U
  -- a bound for the numbers
  obtain ⟨H, h1, -⟩ := exMax m (fun _ => True) 0
  obtain ⟨L, h2, -⟩ := exMin m (fun _ => True) 0
  have b1 : ∀ u, m u ≤ H := fun u => h1 u trivial
  have b2 : ∀ u, L ≤ m u := fun u => h2 u trivial
  by_cases hU : Nonempty U
  swap
  · exact ⟨fun _ => 0, fun e => (hU ⟨e⟩).elim⟩
  obtain ⟨u0⟩ := hU
  have b3 : L ≤ H := (b2 u0).trans (b1 u0)
  set K := H - L + 2 with hK
  have lt' : ∀ {a b r s : ℤ}, a < b → r < K → 0 ≤ s → K * a + r < K * b + s := by
    intro a b r s h hr hs
    have := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) (show (0 : ℤ) ≤ K by omega)
    linarith [mul_add K a 1]
  have ne' : ∀ {a b r s : ℤ}, a ≠ b → 0 ≤ r → r < K → 0 ≤ s → s < K → K * a + r ≠ K * b + s := by
    intro a b r s h h1 h2 h3 h4
    rcases lt_or_gt_of_ne h with q | q
    · exact (lt' q h2 h3).ne
    · exact (lt' q h4 h1).ne'
  have lm : ∀ u, l u < m u := fun u => by
    obtain ⟨n, h1, h2⟩ := l1 u; rw [← h2]; exact R.lt n u h1
  have lneM : ∀ u v, l u ≠ m v := fun u v => by
    obtain ⟨n, h1, h2⟩ := l1 u; rw [← h2]; exact R.gm n v
  have lneF : ∀ u v, l u ≠ f v := fun u v => by
    obtain ⟨n, h1, h2⟩ := l1 u; rw [← h2]; exact R.gf n v
  have fm : ∀ u v, f u ≠ m v := by
    intro u v e
    rcases lt_or_ge (m u) (m v) with q | q
    · have := R.mf v
      rcases R.lam u v q with q | q <;> omega
    · have := R.mf u; omega
  have ff : ∀ u v, f u = f v → u = v := by
    intro u v e
    have := R.mf u
    have := R.mf v
    rcases lt_trichotomy (m u) (m v) with q | q | q
    · rcases R.lam u v q with q | q <;> omega
    · exact R.inj _ _ q
    · rcases R.lam v u q with q | q <;> omega
  have r1 : ∀ u, 1 ≤ H - m u + 1 := fun u => by have := b1 u; omega
  have r2 : ∀ u, H - m u + 1 < K := fun u => by have := b2 u; omega
  have F : Fam (fun u => K * l u + (H - m u + 1)) (fun u => K * m u + 0) (fun u => K * f u + 0) := by
    constructor
    · intro v; exact lt' (lm v) (r2 v) le_rfl
    · intro v; exact lt' (R.mf v) (by omega) le_rfl
    · intro u v h
      by_cases q : l u = l v
      · rw [q] at h; exact R.inj _ _ (by omega)
      · exact absurd h (ne' q (by have := r1 u; omega) (r2 u) (by have := r1 v; omega) (r2 v))
    · intro u v h
      by_contra q
      exact ne' (fun e => q (R.inj _ _ e)) le_rfl (by omega) le_rfl (by omega) h
    · intro u v h
      by_contra q
      exact ne' (fun e => q (ff _ _ e)) le_rfl (by omega) le_rfl (by omega) h
    · intro u v; exact ne' (lneM u v) (by have := r1 u; omega) (r2 u) le_rfl (by omega)
    · intro u v; exact ne' (lneF u v) (by have := r1 u; omega) (r2 u) le_rfl (by omega)
    · intro u v; exact ne' (fun e => fm v u e.symm) le_rfl (by omega) le_rfl (by omega)
    · intro u v h1 h2 h3
      have a3 : m u < m v := by
        by_contra q
        rcases lt_or_eq_of_le (not_lt.1 q) with q | q
        · have := lt' q (show (0 : ℤ) < K by omega) (le_refl 0); omega
        · rw [q] at h3; omega
      have a2 : l v < m u := by
        by_contra q
        have := lt' (lt_of_le_of_ne (not_lt.1 q) (lneM v u).symm) (show (0 : ℤ) < K by omega)
          (show 0 ≤ H - m v + 1 by have := r1 v; omega)
        omega
      have a1 : l u < l v := by
        by_contra q
        rcases lt_or_eq_of_le (not_lt.1 q) with q | q
        · have := lt' q (r2 v) (show 0 ≤ H - m u + 1 by have := r1 u; omega); omega
        · rw [q] at h1; omega
      obtain ⟨x, x1, x2⟩ := l1 u
      obtain ⟨y, y1, y2⟩ := l1 v
      have := R.ar x y u v y1 x1 (by omega) (by omega) a3
      have := l2 x v this
      omega
    · intro u v h1 h2 h3
      have a1 : m u < m v := by
        by_contra q
        rcases lt_or_eq_of_le (not_lt.1 q) with q | q
        · have := lt' q (show (0 : ℤ) < K by omega) (le_refl 0); omega
        · rw [q] at h1; omega
      have a2 : m v < f u := by
        by_contra q
        have := lt' (lt_of_le_of_ne (not_lt.1 q) (fm u v)) (show (0 : ℤ) < K by omega) (le_refl 0)
        omega
      rcases R.lam u v a1 with q | q
      · omega
      · have := lt' q (show (0 : ℤ) < K by omega) (le_refl 0); omega
  obtain ⟨c, hc⟩ := lemma11 F
  refine ⟨c, fun e h hj => hc e h ?_⟩
  obtain ⟨j1, j2, j3, y, j4, ⟨r, j5, j6⟩, j7⟩ := hj
  have a : m e < l h := by
    by_contra q
    obtain ⟨n, n1, n2⟩ := l1 h
    have := lneM h e
    have := R.cr y n e h r n1 j4 j5 (by omega) j1 j6
    have := j7 h this j3
    omega
  exact ⟨lt' a (by omega) (by have := r1 h; omega), lt' j2 (r2 h) le_rfl, lt' j3 (by omega) le_rfl⟩

/-- `c` is the innermost arm of `A` that contains `z` -/
def Inn (m f : U → ℤ) (A : U → Prop) (c : U) (z : ℤ) : Prop :=
  A c ∧ m c < z ∧ z < f c ∧ ∀ d, A d → m d < z → z < f d → m d ≤ m c

theorem exInn [Finite U] (m f : U → ℤ) (A : U → Prop) (z : ℤ) :
    (∃ c, Inn m f A c z) ∨ ∀ d, A d → m d < z → ¬ z < f d := by
  by_cases h : ∃ d, A d ∧ m d < z ∧ z < f d
  · obtain ⟨c, h1, h2⟩ := Set.exists_max_image {d | A d ∧ m d < z ∧ z < f d} m (Set.toFinite _) h
    exact Or.inl ⟨c, h1.1, h1.2.1, h1.2.2, fun d a b e => h2 d ⟨a, b, e⟩⟩
  · push Not at h
    exact Or.inr fun d a b => not_lt.2 (h d a b)

theorem indInn [Finite U] {A : U → Prop} {l : U → ℤ} (hl : ∀ u, l u ≤ m u) {C : ℤ → Prop}
    (h : ∀ z, (∀ c, Inn m f A c z → C (l c)) → C z) (z : ℤ) : C z := by
  haveI := Fintype.ofFinite U
  have key : ∀ n z, (Finset.univ.filter fun u => m u < z).card = n → C z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz
      refine h z fun c hc => ih _ ?_ (l c) rfl
      rw [← hz]
      apply Finset.card_lt_card
      refine ⟨fun u hu => ?_, fun q => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have := hl c; have := hc.2.1; omega
      · have := q (show c ∈ _ by simp [hc.2.1])
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        have := hl c; omega
  exact key _ z rfl

/-- lists by recursion from outside to inside -/
theorem exKey [Finite U] (inj : ∀ u v, m u = m v → u = v) (A : U → Prop) (l : U → ℤ)
    (hl : ∀ u, l u ≤ m u) (w : U → ℤ → List ℤ) (w0 : ℤ → List ℤ) :
    ∃ k : ℤ → List ℤ, (∀ c z, Inn m f A c z → k z = k (l c) ++ w c z) ∧
      ∀ z, (∀ c, ¬ Inn m f A c z) → k z = w0 z := by
  haveI := Fintype.ofFinite U
  have uq : ∀ c d z, Inn m f A c z → Inn m f A d z → c = d := fun c d z h h' =>
    inj _ _ (le_antisymm (h'.2.2.2 c h.1 h.2.1 h.2.2.1) (h.2.2.2 d h'.1 h'.2.1 h'.2.2.1))
  let M : ℤ → ℕ := fun z => (Finset.univ.filter fun u => m u < z).card
  have dec : ∀ c z, Inn m f A c z → M (l c) < M z := by
    intro c z h
    apply Finset.card_lt_card
    refine ⟨fun u hu => ?_, fun q => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have := hl c; have := h.2.1; omega
    · have := q (show c ∈ _ by simp [h.2.1])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      have := hl c; omega
  let step : (z : ℤ) → ((y : ℤ) → M y < M z → List ℤ) → List ℤ := fun z ih =>
    if h : ∃ c, Inn m f A c z then ih (l h.choose) (dec _ _ h.choose_spec) ++ w h.choose z else w0 z
  let k := (measure M).wf.fix step
  have ek : ∀ z, k z = step z (fun y _ => k y) := fun z => WellFounded.fix_eq _ _ z
  refine ⟨k, fun c z h => ?_, fun z h => ?_⟩
  · rw [ek z]
    have h' : ∃ c, Inn m f A c z := ⟨c, h⟩
    simp only [step, dif_pos h']
    rw [uq _ _ z h'.choose_spec h]
  · rw [ek z]
    have h' : ¬ ∃ c, Inn m f A c z := fun ⟨c, q⟩ => h c q
    simp only [step, dif_neg h']

/-- a number that is no port and no end -/
def Good (m f : U → ℤ) (z : ℤ) : Prop := ∀ u, z ≠ m u ∧ z ≠ f u

section keys
variable {A : U → Prop} {l : U → ℤ} {k : ℤ → List ℤ}

/-- the data of one colour class -/
structure KD (Q : X → U → Prop) (m f : U → ℤ) (γ : X → ℤ) (A : U → Prop) (l : U → ℤ)
    (k : ℤ → List ℤ) : Prop where
  l1 : ∀ u, ∃ n, Q n u ∧ γ n = l u
  l2 : ∀ n u, Q n u → l u ≤ γ n
  nj : ∀ e h, A e → A h → ¬ Jn Q m f l e h
  k1 : ∀ c z, Inn m f A c z → k z = k (l c) ++ [-m c, z]
  k2 : ∀ z, (∀ c, ¬ Inn m f A c z) → k z = [z]

theorem KD.lm (R : RP Q m f γ) (D : KD Q m f γ A l k) (u : U) : l u < m u := by
  obtain ⟨n, h1, h2⟩ := D.l1 u; rw [← h2]; exact R.lt n u h1

theorem KD.good (R : RP Q m f γ) (D : KD Q m f γ A l k) (u : U) : Good m f (l u) := by
  obtain ⟨n, h1, h2⟩ := D.l1 u; rw [← h2]; exact fun v => ⟨R.gm n v, R.gf n v⟩

/-- by (AR) -/
theorem KD.J (R : RP Q m f γ) (D : KD Q m f γ A l k) {c d : U} (h1 : l c < m d) (h2 : m d < m c) :
    l c ≤ l d := by
  by_contra q
  obtain ⟨x, x1, x2⟩ := D.l1 d
  obtain ⟨y, y1, y2⟩ := D.l1 c
  have := D.l2 x c (R.ar x y d c y1 x1 (by omega) (by omega) h2)
  omega

theorem KD.head [Finite U] (R : RP Q m f γ) (D : KD Q m f γ A l k) (z : ℤ) : ∃ a s, k z = a :: s ∧ a ≤ z := by
  refine indInn (m := m) (f := f) (A := A) (l := l) (fun u => (D.lm R u).le)
    (C := fun z => ∃ a s, k z = a :: s ∧ a ≤ z) (fun z ih => ?_) z
  rcases exInn m f A z with ⟨c, hc⟩ | h
  · obtain ⟨a, s, h1, h2⟩ := ih c hc
    refine ⟨a, s ++ [-m c, z], by rw [D.k1 c z hc, h1]; rfl, ?_⟩
    have := D.lm R c; have := hc.2.1; omega
  · exact ⟨z, [], D.k2 z (fun c hc => h c hc.1 hc.2.1 hc.2.2.1), le_rfl⟩

theorem KD.M2 [Finite U] (R : RP Q m f γ) (D : KD Q m f γ A l k) {c : U}
    (h : ∀ v, Good m f v → l c < v → (∀ d, Inn m f A d v → m d < l c) → DL (k (l c)) (k v)) (v : ℤ) :
    Good m f v → l c < v → v < m c → DL (k (l c) ++ [-m c]) (k v) := by
  refine indInn (m := m) (f := f) (A := A) (l := l) (fun u => (D.lm R u).le)
    (C := fun v => Good m f v → l c < v → v < m c → DL (k (l c) ++ [-m c]) (k v)) (fun v ih => ?_) v
  intro g h1 h2
  by_cases q : ∀ d, Inn m f A d v → m d < l c
  · simpa using (h v g h1 q).app [-m c] []
  · push Not at q
    obtain ⟨d, d1, d2⟩ := q
    have d3 : l c < m d := lt_of_le_of_ne d2 (D.good R c d).1
    have d4 : m d < m c := by have := d1.2.1; omega
    rw [D.k1 d v d1]
    rcases lt_or_eq_of_le (D.J R d3 d4) with e | e
    · simpa using (ih d d1 (D.good R d) e (by have := D.lm R d; omega)).app [] [-m d, v]
    · rw [← e]; exact DL.head _ [] [v] (by omega)

theorem KD.M1 [Finite U] (R : RP Q m f γ) (D : KD Q m f γ A l k) (w : ℤ) :
    Good m f w → ∀ v, Good m f v → w < v → (∀ d, Inn m f A d v → m d < w) → DL (k w) (k v) := by
  refine indInn (m := m) (f := f) (A := A) (l := l) (fun u => (D.lm R u).le)
    (C := fun w => Good m f w → ∀ v, Good m f v → w < v → (∀ d, Inn m f A d v → m d < w) →
      DL (k w) (k v)) (fun w ih => ?_) w
  intro gw v gv h1 h2
  rcases exInn m f A v with ⟨d, hd⟩ | h
  swap
  · obtain ⟨a, s, e1, e2⟩ := D.head R w
    rw [e1, D.k2 v (fun c hc => h c hc.1 hc.2.1 hc.2.2.1)]
    exact DL.head [] s [] (by omega)
  have d1 := h2 d hd
  have d2 := hd.2.2.1
  rcases exInn m f A w with ⟨c, hc⟩ | h
  swap
  · exact absurd (by omega) (h d hd.1 d1)
  have c1 := hc.2.2.2 d hd.1 d1 (by omega)
  have c2 := hc.2.1
  rw [D.k1 c w hc, D.k1 d v hd]
  rcases lt_or_eq_of_le c1 with q | q
  swap
  · rw [R.inj _ _ q]
    have := DL.head (k (l c) ++ [-m c]) [] [] h1
    simpa using this
  have lc := D.lm R c
  rcases lt_or_gt_of_ne (D.good R c d).1 with r | r
  · rcases lt_or_eq_of_le (D.J R r q) with e | e
    · have := KD.M2 R D (c := c) (fun v' g' a b => ih c hc (D.good R c) v' g' a b) (l d) (D.good R d) e
        (by have := D.lm R d; omega)
      simpa using this.app [w] [-m d, v]
    · rw [← e]; exact DL.head _ [w] [v] (by omega)
  · have := ih c hc (D.good R c) v gv (by omega) (fun d' h' => by
      have := hd.2.2.2 d' h'.1 h'.2.1 h'.2.2.1; omega)
    rw [D.k1 d v hd] at this
    simpa using this.app [-m c, w] []

/-- first half of the claim: what lies in the arm of `e` -/
theorem KD.inside [Finite U] (R : RP Q m f γ) (D : KD Q m f γ A l k) {e : U} (he : A e) (v : ℤ) :
    Good m f v → m e < v → v < f e → (∃ s, k v = k (l e) ++ -m e :: s) ∨ DL (k v) (k (l e) ++ [-m e]) := by
  refine indInn (m := m) (f := f) (A := A) (l := l) (fun u => (D.lm R u).le)
    (C := fun v => Good m f v → m e < v → v < f e → (∃ s, k v = k (l e) ++ -m e :: s) ∨
      DL (k v) (k (l e) ++ [-m e])) (fun v ih => ?_) v
  intro g h1 h2
  rcases exInn m f A v with ⟨c, hc⟩ | h
  swap
  · exact absurd h2 (h e he h1)
  have c1 := hc.2.2.2 e he h1 h2
  have c2 := hc.2.1
  rcases lt_or_eq_of_le c1 with q | q
  swap
  · rw [D.k1 c v hc, ← R.inj _ _ q]; exact Or.inl ⟨[v], rfl⟩
  have lc := D.lm R c
  rw [D.k1 c v hc]
  rcases lt_or_gt_of_ne (D.good R c e).1 with r | r
  · right
    rcases lt_or_eq_of_le (D.J R r q) with e1 | e1
    · have := D.M2 R (c := c) (fun v' g' a b => D.M1 R _ (D.good R c) v' g' a b) (l e) (D.good R e) e1
        (by have := D.lm R e; omega)
      simpa using this.app [v] [-m e]
    · rw [← e1]; exact DL.head _ [v] [] (by omega)
  · rcases ih c hc (D.good R c) r (by omega) with ⟨s, e1⟩ | e1
    · left; exact ⟨s ++ [-m c, v], by rw [e1]; simp⟩
    · right; simpa using e1.app [-m c, v] []

/-- second half: what the arms of `x` do not cover -/
theorem KD.outside [Finite U] (R : RP Q m f γ) (D : KD Q m f γ A l k) {x n' : X} {q r : U} (hq : Q x q)
    (hr : Q x r) (q1 : ∀ u, Q x u → m q ≤ m u) (n1 : ∀ u, Q x u → Q n' u)
    (n2 : ∀ n, (∀ u, Q x u → Q n u) → γ n' ≤ γ n) (v : ℤ) :
    Good m f v → γ n' < v → v < m r → (∀ e, Q x e → A e → m e < v → ¬ v < f e) →
      DL (k (γ n') ++ [-m q]) (k v) := by
  have gn : Good m f (γ n') := fun u => ⟨R.gm n' u, R.gf n' u⟩
  have lq := R.lt n' q (n1 q hq)
  refine indInn (m := m) (f := f) (A := A) (l := l) (fun u => (D.lm R u).le)
    (C := fun v => Good m f v → γ n' < v → v < m r → (∀ e, Q x e → A e → m e < v → ¬ v < f e) →
      DL (k (γ n') ++ [-m q]) (k v)) (fun v ih => ?_) v
  intro g h1 h2 h3
  by_cases hin : ∀ d, Inn m f A d v → m d < γ n'
  · simpa using (D.M1 R _ gn v g h1 hin).app [-m q] []
  push Not at hin
  obtain ⟨c, hc, c0⟩ := hin
  have c1 : γ n' < m c := lt_of_le_of_ne c0 (R.gm n' c)
  have c2 := hc.2.1
  have c3 := hc.2.2.1
  have nc : ¬ Q x c := fun h => h3 c h hc.1 c2 c3
  have lc := D.lm R c
  obtain ⟨n, a1, a2⟩ := D.l1 c
  have cq : m c ≠ m q := fun e => nc (by rw [R.inj _ _ e]; exact hq)
  rw [D.k1 c v hc]
  -- a port of `x` between the gap of `c` and `c` is impossible
  have cr : ∀ p, Q x p → l c < m p → ¬ m p < m c := fun p hp b1 b2 =>
    nc (R.cr x n p c r a1 hp hr (by omega) b2 (by omega))
  rcases lt_trichotomy (l c) (γ n') with e | e | e
  · rcases lt_or_gt_of_ne cq with b | b
    · exfalso
      have := n2 n (fun u hu => R.ar n n' c u (n1 u hu) a1 (by omega) c1 (by have := q1 u hu; omega))
      omega
    · exact absurd b (cr q hq (by omega))
  · rcases lt_or_gt_of_ne cq with b | b
    · rw [e]; exact DL.head _ [] [v] (by omega)
    · exact absurd b (cr q hq (by omega))
  · have := ih c hc (D.good R c) e (by omega) (by
      intro e' he Ae h4 h5
      have h6 := h3 e' he Ae (by omega)
      have h7 : f e' < m c := by
        rcases R.lam e' c (by omega) with w | w
        · exact w
        · omega
      refine D.nj e' c Ae hc.1 ⟨by omega, h5, h7, x, he, ⟨r, hr, by omega⟩, fun p hp h8 => ?_⟩
      by_contra h9
      have : m p ≠ m c := fun w => nc (by rw [← R.inj _ _ w]; exact hp)
      exact cr p hp (by omega) (by omega))
    simpa using this.app [] [-m c, v]

end keys

theorem lt_key {K K' : List ℤ} {q : ℤ} (h : (∃ s, K' = K ++ -q :: s) ∨ DL K' (K ++ [-q])) :
    K' < K ++ [1 - q] := by
  rcases h with ⟨s, rfl⟩ | h
  · exact (DL.head K s [] (by omega)).lt
  · obtain ⟨p, a, b, s, t, h1, h2, h3⟩ := h
    rcases List.eq_nil_or_concat t with rfl | ⟨t', z, rfl⟩
    · have := List.append_inj' h2 rfl
      obtain ⟨rfl, e⟩ := this
      rw [h1]
      refine (DL.head K s [] ?_).lt
      simp only [List.cons.injEq, and_true] at e; omega
    · have e : K ++ [-q] = (p ++ b :: t') ++ [z] := by rw [h2]; simp
      obtain ⟨rfl, -⟩ := List.append_inj' e rfl
      rw [h1]
      have := DL.head p s (t' ++ [1 - q]) h3
      simpa using this.lt

theorem not_app_lt (K s : List ℤ) : ¬ K ++ s < K := by
  induction K with
  | nil => exact List.not_lt_nil _
  | cons a K ih =>
    intro h
    rcases List.cons_lt_cons_iff.1 h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact ih h

theorem not_lt_key {K K' : List ℤ} {q : ℤ} (h : DL (K ++ [-q]) K') : ¬ K' < K ++ [1 - q] := by
  obtain ⟨p, a, b, s, t, h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat s with rfl | ⟨s', z, rfl⟩
  · obtain ⟨rfl, e⟩ := List.append_inj' h1 rfl
    simp only [List.cons.injEq, and_true] at e
    rw [h2]
    intro h4
    rcases lt_or_eq_of_le (show 1 - q ≤ b by omega) with w | w
    · exact lt_asymm h4 (DL.head K [] t w).lt
    · subst w
      exact not_app_lt (K ++ [1 - q]) t (by simpa using h4)
  · have e : K ++ [-q] = (p ++ a :: s') ++ [z] := by rw [h1]; simp
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    rw [h2]
    intro h4
    have := (DL.head p (s' ++ [1 - q]) t h3).lt
    exact lt_asymm h4 (by simpa using this)

/-- **Right parts** -/
theorem RP.cost [Finite U] [Finite X] (R : RP Q m f γ) (b : Y → ℤ) (hb : ∀ y, Good m f (b y)) :
    Cost 59 (fun x y => ∃ e, Q x e ∧ m e < b y ∧ b y < f e) := by
  obtain ⟨l, l1, l2⟩ := R.exl
  obtain ⟨c, hc⟩ := R.colour l1 l2
  have lm : ∀ u, l u ≤ m u := fun u => by
    obtain ⟨n, h1, h2⟩ := l1 u; rw [← h2]; exact (R.lt n u h1).le
  have hk := fun i : Fin 54 => exKey (f := f) R.inj (fun u => c u = i) l lm (fun c z => [-m c, z]) (fun z => [z])
  choose k k1 k2 using hk
  have D : ∀ i, KD Q m f γ (fun u => c u = i) l (k i) := fun i =>
    ⟨l1, l2, fun e h he hh hj => hc e h hj (he.trans hh.symm), k1 i, k2 i⟩
  have hmax := fun x => exMax m (fun u => Q x u) 0
  have hmin := fun x => exMin m (fun u => Q x u) 0
  have hend := fun x => exMax f (fun u => Q x u) 0
  choose r r1 r2 using hmax
  choose q q1 q2 using hmin
  choose g g1 g2 using hend
  have hl : ∀ x, ∃ n', (∀ u, Q x u → Q n' u) ∧ ∀ n, (∀ u, Q x u → Q n u) → γ n' ≤ γ n := fun x =>
    Set.exists_min_image {n | ∀ u, Q x u → Q n u} γ (Set.toFinite _) ⟨x, fun _ => id⟩
  choose n' n1 n2 using hl
  have main : ∀ x y, (∃ e, Q x e ∧ m e < b y ∧ b y < f e) ↔
      ((∃ u, Q x u) ∧ q x < b y) ∧ ((r x < b y ∧ b y < g x) ∨
        (¬ r x < b y ∧ ∃ i, k i (b y) < k i (γ (n' x)) ++ [1 - q x])) := by
    intro x y
    by_cases hne : ∃ u, Q x u
    swap
    · refine ⟨fun ⟨e, h, _⟩ => absurd ⟨e, h⟩ hne, fun h => absurd h.1.1 hne⟩
    obtain ⟨rr, h3, h4⟩ : ∃ u, Q x u ∧ m u = r x := (r2 x).resolve_right fun h => hne.elim fun u hu => h.1 u hu
    obtain ⟨qq, h5, h6⟩ : ∃ u, Q x u ∧ m u = q x := (q2 x).resolve_right fun h => hne.elim fun u hu => h.1 u hu
    obtain ⟨gg, h7, h8⟩ : ∃ u, Q x u ∧ f u = g x := (g2 x).resolve_right fun h => hne.elim fun u hu => h.1 u hu
    have lq := R.lt (n' x) qq (n1 x qq h5)
    constructor
    · rintro ⟨e, e1, e2, e3⟩
      have a1 := q1 x e e1
      refine ⟨⟨hne, by omega⟩, ?_⟩
      by_cases h9 : r x < b y
      · left; have := g1 x e e1; exact ⟨h9, by omega⟩
      · right
        refine ⟨h9, c e, ?_⟩
        have D := D (c e)
        have i1 := D.inside R rfl (b y) (hb y) e2 e3
        have a2 := l2 _ _ (n1 x e e1)
        have good : Good m f (γ (n' x)) := fun u => ⟨R.gm _ u, R.gf _ u⟩
        rcases lt_or_eq_of_le a2 with a3 | a3
        · have i2 := D.M2 R (c := e) (fun v' g' a b => D.M1 R _ (D.good R e) v' g' a b) (γ (n' x)) good a3
            (by omega)
          rcases i1 with ⟨s, i1⟩ | i1
          · rw [i1]; simpa using (i2.app s [1 - q x]).lt
          · exact i1.lt.trans (by simpa using (i2.app [] [1 - q x]).lt)
        · refine lt_of_lt_of_le (lt_key i1) ?_
          rw [← a3]
          rcases lt_or_eq_of_le a1 with a4 | a4
          · exact (DL.head (k (c e) (l e)) [] [] (by omega)).lt.le
          · rw [a4]
    · rintro ⟨⟨-, h9⟩, ⟨a1, a2⟩ | ⟨a1, i, a2⟩⟩
      · exact ⟨gg, h7, by have := r1 x gg h7; omega, by omega⟩
      · by_contra hcon
        push Not at hcon
        have o := (D i).outside R h5 h3 (fun u hu => by rw [h6]; exact q1 x u hu) (n1 x) (n2 x) (b y) (hb y)
          (by omega) (by have := (hb y rr).1; omega) (fun e e1 _ e2 => not_lt.2 (hcon e e1 e2))
        rw [h6] at o
        exact not_lt_key o a2
  have cst := ((Cost.un (Y := Y) (fun x => ∃ u, Q x u)).and (Cost.lt q b)).and
    (((Cost.lt r b).and (Cost.gt g b)).or ((Cost.lt r b).not.and
      (Cost.fin (fun i => (Cost.keygt (X := X) (fun x => k i (γ (n' x)) ++ [1 - q x]) (fun y => k i (b y)))))))
  exact cst.congr main

end BDP
