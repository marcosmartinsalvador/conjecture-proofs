import conjectures.boolean_dimension_planar.RightArms

/-!
PROOF.md, C3: the same for the left parts.
-/

namespace BDP

open Classical

variable {X Y U : Type*}

/-- the left parts, with their gaps and arms -/
structure LP (Q : X → U → Prop) (m f : U → ℤ) (g : X → ℤ) : Prop where
  inj : ∀ u v, m u = m v → u = v
  mf : ∀ u, m u < f u
  lam : ∀ u v, m u < m v → f u < m v ∨ f v < f u
  lt : ∀ n u, Q n u → m u < g n
  gf : ∀ n u, g n ≠ f u
  cr : ∀ x y e q r, Q y q → Q x e → Q x r → m e < g y → m q < m e → m r < m q → Q x q
  ar : ∀ x y e q, Q y q → Q x e → g y < g x → m e < g y → m q < m e → Q x q

variable {Q : X → U → Prop} {m f : U → ℤ} {g : X → ℤ}

/-- the jump arms, by recursion from outside to inside -/
theorem exJump [Finite U] (Q : X → U → Prop) (m f : U → ℤ) (g : X → ℤ) : ∃ J : U → Prop, ∀ e, J e ↔
    ∃ y, Q y e ∧ ∀ c, J c → m c < m e → m e < f c → g y < f c := by
  haveI := Fintype.ofFinite U
  let M : U → ℕ := fun z => (Finset.univ.filter fun u => m u < m z).card
  have dec : ∀ c z, m c < m z → M c < M z := by
    intro c z h
    apply Finset.card_lt_card
    refine ⟨fun u hu => ?_, fun q => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
    · have := q (show c ∈ _ by simp [h])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
  let step : (z : U) → ((y : U) → M y < M z → Prop) → Prop := fun z ih =>
    ∃ y, Q y z ∧ ∀ c, ∀ h : m c < m z, ih c (dec _ _ h) → m z < f c → g y < f c
  let k := (measure M).wf.fix step
  have ek : ∀ z, k z = step z (fun y _ => k y) := fun z => WellFounded.fix_eq _ _ z
  refine ⟨k, fun e => ?_⟩
  rw [ek e]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, fun c a b d => h2 c b a d⟩,
    fun ⟨y, h1, h2⟩ => ⟨y, h1, fun c a b d => h2 c b a d⟩⟩

section nodes
variable {J : U → Prop}

/-- the innermost arm, or the whole line -/
def InO (m f : U → ℤ) (J : U → Prop) : Option U → ℤ → Prop
  | none, z => ∀ c, ¬ Inn m f J c z
  | some c, z => Inn m f J c z

/-- the arm, or the line, contains `z` -/
def Ct' (m f : U → ℤ) (J : U → Prop) : Option U → ℤ → Prop
  | none, _ => True
  | some c, z => J c ∧ m c < z ∧ z < f c

def K0 (k : ℤ → List ℤ) (w m : U → ℤ) : Option U → List ℤ
  | none => []
  | some c => k (m c) ++ [w c, m c]

theorem exInO [Finite U] (m f : U → ℤ) (J : U → Prop) (z : ℤ) : ∃ o, InO m f J o z := by
  rcases exInn m f J z with ⟨c, hc⟩ | h
  · exact ⟨some c, hc⟩
  · exact ⟨none, fun c hc => h c hc.1 hc.2.1 hc.2.2.1⟩

/-- inside the node `o` either nothing more contains `z`, or a next arm -/
theorem node [Finite U] (inj : ∀ u v, m u = m v → u = v)
    (lam : ∀ u v, m u < m v → f u < m v ∨ f v < f u) {k : ℤ → List ℤ} {w : U → ℤ}
    (k1 : ∀ c z, Inn m f J c z → k z = k (m c) ++ [w c, m c]) (k2 : ∀ z, (∀ c, ¬ Inn m f J c z) → k z = [])
    (o : Option U) (z : ℤ) : Ct' m f J o z → (InO m f J o z ∧ k z = K0 k w m o) ∨
      ∃ c, J c ∧ InO m f J o (m c) ∧ m c < z ∧ z < f c ∧ ∃ s, k z = K0 k w m o ++ w c :: m c :: s := by
  refine indInn (m := m) (f := f) (A := J) (l := m) (fun _ => le_rfl) (C := fun z => Ct' m f J o z →
    (InO m f J o z ∧ k z = K0 k w m o) ∨
      ∃ c, J c ∧ InO m f J o (m c) ∧ m c < z ∧ z < f c ∧ ∃ s, k z = K0 k w m o ++ w c :: m c :: s)
      (fun z ih => ?_) z
  intro hz
  rcases exInn m f J z with ⟨c, hc⟩ | h
  swap
  · left
    cases o with
    | none => exact ⟨fun c hc => h c hc.1 hc.2.1 hc.2.2.1, k2 z (fun c hc => h c hc.1 hc.2.1 hc.2.2.1)⟩
    | some d => exact absurd hz.2.2 (h d hz.1 hz.2.1)
  by_cases e : o = some c
  · subst e; left; exact ⟨hc, k1 c z hc⟩
  have c2 := hc.2.1
  have c3 := hc.2.2.1
  have hm : Ct' m f J o (m c) := by
    cases o with
    | none => trivial
    | some d =>
      have d1 := hc.2.2.2 d hz.1 hz.2.1 hz.2.2
      have d2 : m d ≠ m c := fun q => e (by rw [inj _ _ q])
      have := hz.2.2
      exact ⟨hz.1, by omega, by omega⟩
  right
  rcases ih c hc hm with ⟨h1, h2⟩ | ⟨c', h1, h2, h3, h4, s, h5⟩
  · exact ⟨c, hc.1, h1, hc.2.1, hc.2.2.1, [], by rw [k1 c z hc, h2]⟩
  · refine ⟨c', h1, h2, by omega, ?_, s ++ [w c, m c], by rw [k1 c z hc, h5]; simp⟩
    rcases lam c' c h3 with q | q <;> omega

theorem cons_key (K s : List ℤ) (a b c : ℤ) : K ++ [a] < K ++ b :: c :: s ↔ a ≤ b := by
  constructor
  · intro h
    by_contra q
    exact lt_asymm h (DL.head K (c :: s) [] (by omega)).lt
  · intro h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (DL.head K [] (c :: s) h).lt
    · have : K ++ [a] < (K ++ [a]) ++ c :: s := by
        generalize K ++ [a] = L
        induction L with
        | nil => exact List.nil_lt_cons _ _
        | cons x L ih => exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)
      simpa using this

end nodes

/-- the data: jump arms and the largest gap that they reach -/
structure LD (Q : X → U → Prop) (m f : U → ℤ) (g : X → ℤ) (J : U → Prop) (sh : U → ℤ) : Prop
    extends LP Q m f g where
  fg : ∀ n u, Q n u → f u < g n
  j : ∀ e, J e ↔ ∃ y, Q y e ∧ ∀ c, J c → m c < m e → m e < f c → g y < f c
  s1 : ∀ e, J e → ∃ y, Q y e ∧ (∀ c, J c → m c < m e → m e < f c → g y < f c) ∧ g y = sh e
  s2 : ∀ e y, Q y e → (∀ c, J c → m c < m e → m e < f c → g y < f c) → g y ≤ sh e

variable {J : U → Prop} {sh : U → ℤ}

/-- if `a` lies in the node then it lies in everything outside it -/
theorem LD.out [Finite U] (D : LD Q m f g J sh) {o : Option U} {z a : ℤ} (h : InO m f J o z)
    (ha : ∀ c, o = some c → a < f c) (c : U) (hc : J c) (h1 : m c < z) (h2 : z < f c) : a < f c := by
  cases o with
  | none =>
    rcases exInn m f J z with ⟨d, hd⟩ | q
    · exact absurd hd (h d)
    · exact absurd h2 (q c hc h1)
  | some d =>
    have d1 := h.2.2.2 c hc h1 h2
    have d2 := ha d rfl
    rcases lt_or_eq_of_le d1 with e | e
    · have := h.2.1
      rcases D.lam c d e with q | q <;> omega
    · rw [D.inj _ _ e]; exact d2

/-- the test with `sh` -/
theorem LD.T2 [Finite U] (D : LD Q m f g J sh) {x : X} {q r : U} {b : ℤ} {o : Option U} (hq : Q x q)
    (hr : Q x r) (q1 : ∀ u, Q x u → m q ≤ m u) (br : b < m r)
    (n1 : ∀ c, o = some c → J c ∧ m c < m q ∧ g x < f c)
    (bar : ∀ c, J c → InO m f J o (m c) → m c < b → b < f c → m q ≤ m c) :
    (∃ c, J c ∧ InO m f J o (m c) ∧ m c < b ∧ b < f c ∧ g x ≤ sh c) ↔
      ∃ e, Q x e ∧ m e < b ∧ b < f e := by
  constructor
  · rintro ⟨c, c1, c2, c3, c4, c5⟩
    refine ⟨c, ?_, c3, c4⟩
    have := bar c c1 c2 c3 c4
    rcases lt_or_eq_of_le this with e | e
    · obtain ⟨y, y1, -, y2⟩ := D.s1 c c1
      have := D.lt x r hr
      exact D.cr x y r c q y1 hr hq (by omega) (by omega) e
    · rw [← D.inj _ _ e]; exact hq
  · rintro ⟨e, e1, e2, e3⟩
    have e4 := D.lt x e e1
    have e5 := q1 e e1
    have hx : ∀ c, o = some c → g x < f c := fun c h => (n1 c h).2.2
    have reach : ∀ c, InO m f J o (m c) → Q x c → J c ∧ g x ≤ sh c := fun c h1 h2 =>
      ⟨(D.j c).2 ⟨x, h2, fun d a1 a2 a3 => D.out h1 hx d a1 a2 a3⟩,
        D.s2 c x h2 fun d a1 a2 a3 => D.out h1 hx d a1 a2 a3⟩
    have ct : Ct' m f J o (m e) := by
      cases o with
      | none => trivial
      | some c => obtain ⟨a1, a2, a3⟩ := n1 c rfl; exact ⟨a1, by omega, by omega⟩
    have nd : InO m f J o (m e) ∨ ∃ c, J c ∧ InO m f J o (m c) ∧ m c < m e ∧ m e < f c := by
      obtain ⟨k, k1, k2⟩ := exKey (f := f) D.inj J m (fun _ => le_rfl) (fun c _ => [sh c, m c]) (fun _ => [])
      rcases node D.inj D.lam k1 k2 o (m e) ct with h | ⟨c, h1, h2, h3, h4, -⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨c, h1, h2, h3, h4⟩
    rcases nd with h | ⟨c, h1, h2, h3, h4⟩
    · obtain ⟨a1, a2⟩ := reach e h e1
      exact ⟨e, a1, h, e2, e3, a2⟩
    · have bc : b < f c := by rcases D.lam c e h3 with w | w <;> omega
      have qc := bar c h1 h2 (by omega) bc
      refine ⟨c, h1, h2, by omega, bc, ?_⟩
      by_contra con
      obtain ⟨y, y1, -, y2⟩ := D.s1 c h1
      have := D.fg y c y1
      exact con (reach c h2 (D.ar x y e c y1 e1 (by omega) (by omega) h3)).2

/-- free ports: some gap lies beyond the innermost jump arm -/
def Free (Q : X → U → Prop) (m f : U → ℤ) (g : X → ℤ) (J : U → Prop) (e : U) : Prop :=
  ∃ y c, Q y e ∧ Inn m f J c (m e) ∧ f c < g y

theorem LD.T1 [Finite U] (D : LD Q m f g J sh) {x : X} {q c : U} {b : ℤ} (hq : Q x q)
    (q1 : ∀ u, Q x u → m q ≤ m u) (hc : Inn m f J c (m q)) (hg : f c < g x) (hb : b < f c)
    (bm : ∀ u, b ≠ m u) :
    ((∃ e, Free Q m f g J e ∧ Inn m f J c (m e) ∧ m q ≤ m e ∧ m e < b ∧ b < f e) ∧
      ∃ e, Q x e ∧ m e < f c ∧ b < f e) ↔ ∃ e, Q x e ∧ m e < b ∧ b < f e := by
  have c1 := hc.2.1
  constructor
  · rintro ⟨⟨e, ⟨y, c', y1, y2, y3⟩, h1, h2, h3, h4⟩, e0, p1, p2, p3⟩
    have : c' = c := D.inj _ _ (le_antisymm (h1.2.2.2 c' y2.1 y2.2.1 y2.2.2.1)
      (y2.2.2.2 c h1.1 h1.2.1 h1.2.2.1))
    subst this
    obtain ⟨r, ⟨r1, r2⟩, r3⟩ := Set.exists_max_image {u | Q x u ∧ m u < f c'} m (Set.toFinite _)
      ⟨q, hq, hc.2.2.1⟩
    rcases lt_trichotomy (m e) (m r) with h | h | h
    · rcases lt_or_eq_of_le h2 with h5 | h5
      · exact ⟨e, D.cr x y r e q y1 r1 hq (by have := r2; omega) h h5, h3, h4⟩
      · rw [D.inj _ _ h5] at hq; exact ⟨e, hq, h3, h4⟩
    · rw [← D.inj _ _ h] at r1; exact ⟨e, r1, h3, h4⟩
    · have := r3 e0 ⟨p1, p2⟩
      exact ⟨e0, p1, by omega, p3⟩
  · rintro ⟨e, e1, e2, e3⟩
    have e5 := q1 e e1
    refine ⟨?_, e, e1, by omega, e3⟩
    have ct : Ct' m f J (some c) (m e) := ⟨hc.1, by omega, by omega⟩
    have nd : Inn m f J c (m e) ∨ ∃ d, J d ∧ Inn m f J c (m d) ∧ m d < m e ∧ m e < f d := by
      obtain ⟨k, k1, k2⟩ := exKey (f := f) D.inj J m (fun _ => le_rfl) (fun c _ => [sh c, m c]) (fun _ => [])
      rcases node D.inj D.lam k1 k2 (some c) (m e) ct with h | ⟨d, h1, h2, h3, h4, -⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨d, h1, h2, h3, h4⟩
    rcases nd with h | ⟨d, h1, h2, h3, h4⟩
    · exact ⟨e, ⟨x, c, e1, h, hg⟩, h, e5, e2, e3⟩
    · obtain ⟨y, y1, y2, -⟩ := D.s1 d h1
      have a1 := y2 c h2.1 h2.2.1 h2.2.2.1
      have a2 := D.fg y d y1
      have a3 := D.ar x y e d y1 e1 (by omega) (by omega) h3
      refine ⟨d, ⟨x, c, a3, h2, hg⟩, h2, q1 d a3, by omega, ?_⟩
      rcases D.lam d e h3 with w | w <;> omega

theorem InO.none_of [Finite U] {o : Option U} {z : ℤ} (h : InO m f J o z) {c : U} (hc : J c)
    (h1 : m c < z) (h2 : z < f c) : ∃ d, o = some d ∧ m c ≤ m d := by
  cases o with
  | none =>
    rcases exInn m f J z with ⟨d, hd⟩ | q
    · exact absurd hd (h d)
    · exact absurd h2 (q c hc h1)
  | some d => exact ⟨d, rfl, h.2.2.2 c hc h1 h2⟩

/-- the second test as a comparison of lists -/
theorem LD.key2 [Finite U] (D : LD Q m f g J sh) {k : ℤ → List ℤ}
    (k1 : ∀ c z, Inn m f J c z → k z = k (m c) ++ [sh c, m c]) (k2 : ∀ z, (∀ c, ¬ Inn m f J c z) → k z = [])
    {o : Option U} {b : ℤ} (hb : Ct' m f J o b) (a : ℤ) :
    K0 k sh m o ++ [a] < k b ↔ ∃ c, J c ∧ InO m f J o (m c) ∧ m c < b ∧ b < f c ∧ a ≤ sh c := by
  rcases node D.inj D.lam k1 k2 o b hb with ⟨h1, h2⟩ | ⟨c, h1, h2, h3, h4, s, h5⟩
  · rw [h2]
    refine iff_of_false (not_app_lt _ _) ?_
    rintro ⟨c, c1, c2, c3, c4, -⟩
    obtain ⟨d, rfl, d2⟩ := h1.none_of c1 c3 c4
    have := c2.2.1; omega
  · rw [h5, cons_key]
    refine ⟨fun h => ⟨c, h1, h2, h3, h4, h⟩, ?_⟩
    rintro ⟨c', c1, c2, c3, c4, c5⟩
    have : c' = c := by
      apply D.inj
      rcases lt_trichotomy (m c') (m c) with e | e | e
      · obtain ⟨d, rfl, d2⟩ := h2.none_of c1 e (by omega)
        have := c2.2.1; omega
      · exact e
      · obtain ⟨d, rfl, d2⟩ := c2.none_of h1 e (by omega)
        have := h2.2.1; omega
    rw [← this]; exact c5

/-- the first test as a comparison of lists -/
theorem LD.key1 [Finite U] (D : LD Q m f g J sh) {k : ℤ → List ℤ} {w : U → ℤ} {u : ℤ → ℤ}
    (k1 : ∀ c z, Inn m f J c z → k z = k (m c) ++ [w c, m c]) (k2 : ∀ z, (∀ c, ¬ Inn m f J c z) → k z = [])
    {a : ℤ}
    (w1 : ∀ d e, (Free Q m f g J e ∧ m e ≤ m d ∧ m d < f e ∧ ∃ c, Inn m f J c (m d) ∧ Inn m f J c (m e)) →
      m e ≤ w d)
    (w2 : ∀ d, a ≤ w d → ∃ e, (Free Q m f g J e ∧ m e ≤ m d ∧ m d < f e ∧
      ∃ c, Inn m f J c (m d) ∧ Inn m f J c (m e)) ∧ m e = w d)
    (u1 : ∀ z e, (Free Q m f g J e ∧ m e < z ∧ z < f e ∧ ∃ c, Inn m f J c z ∧ Inn m f J c (m e)) →
      m e ≤ u z)
    (u2 : ∀ z, a ≤ u z → ∃ e, (Free Q m f g J e ∧ m e < z ∧ z < f e ∧
      ∃ c, Inn m f J c z ∧ Inn m f J c (m e)) ∧ m e = u z)
    {c : U} {b : ℤ} (hb : J c ∧ m c < b ∧ b < f c) :
    K0 k w m (some c) ++ [a] < k b ++ [u b, 0] ↔
      ∃ e, Free Q m f g J e ∧ Inn m f J c (m e) ∧ a ≤ m e ∧ m e < b ∧ b < f e := by
  have uq : ∀ {c d z}, Inn m f J c z → Inn m f J d z → c = d := fun h h' =>
    D.inj _ _ (le_antisymm (h'.2.2.2 _ h.1 h.2.1 h.2.2.1) (h.2.2.2 _ h'.1 h'.2.1 h'.2.2.1))
  rcases node D.inj D.lam k1 k2 (some c) b hb with ⟨h1, h2⟩ | ⟨d, h1, h2, h3, h4, s, h5⟩
  · rw [h2, cons_key]
    constructor
    · intro h
      obtain ⟨e, ⟨e1, e2, e3, c', e4, e5⟩, e6⟩ := u2 b h
      rw [uq e4 h1] at e5
      exact ⟨e, e1, e5, by omega, e2, e3⟩
    · rintro ⟨e, e1, e2, e3, e4, e5⟩
      exact e3.trans (u1 b e ⟨e1, e4, e5, c, h1, e2⟩)
  · rw [h5, List.append_assoc, List.cons_append, List.cons_append, cons_key]
    constructor
    · intro h
      obtain ⟨e, ⟨e1, e2, e3, c', e4, e5⟩, e6⟩ := w2 d h
      rw [uq e4 h2] at e5
      refine ⟨e, e1, e5, by omega, by omega, ?_⟩
      rcases lt_or_eq_of_le e2 with e7 | e7
      · rcases D.lam e d e7 with q | q <;> omega
      · rw [D.inj _ _ e7]; exact h4
    · rintro ⟨e, e1, e2, e3, e4, e5⟩
      refine e3.trans (w1 d e ⟨e1, ?_, by omega, c, h2, e2⟩)
      by_contra q
      have := e2.2.2.2 d h1 (by omega) (by omega)
      have := h2.2.1; omega

theorem LD.cost [Finite U] [Finite X] (D : LD Q m f g J sh) (b : Y → ℤ) (hb : ∀ y, Good m f (b y)) :
    Cost 12 (fun x y => ∃ e, Q x e ∧ m e < b y ∧ b y < f e) := by
  obtain ⟨L, hL, -⟩ := exMin m (fun _ => True) 0
  have hw := fun d => exMax m (fun e => Free Q m f g J e ∧ m e ≤ m d ∧ m d < f e ∧
    ∃ c, Inn m f J c (m d) ∧ Inn m f J c (m e)) (L - 1)
  choose w w1 w2 using hw
  have hu := fun z => exMax m (fun e => Free Q m f g J e ∧ m e < z ∧ z < f e ∧
    ∃ c, Inn m f J c z ∧ Inn m f J c (m e)) (L - 1)
  choose u u1 u2 using hu
  obtain ⟨k2, k21, k22⟩ := exKey (f := f) D.inj J m (fun _ => le_rfl) (fun c _ => [sh c, m c]) (fun _ => [])
  obtain ⟨k1, k11, k12⟩ := exKey (f := f) D.inj J m (fun _ => le_rfl) (fun c _ => [w c, m c]) (fun _ => [])
  have hmax := fun x => exMax m (fun u => Q x u) 0
  have hmin := fun x => exMin m (fun u => Q x u) 0
  have hend := fun x => exMax f (fun u => Q x u) 0
  choose r r1 r2 using hmax
  choose q q1 q2 using hmin
  choose F g1 g2 using hend
  have ho1 := fun x => exInO m f J (q x)
  choose o1 o1h using ho1
  set fend : X → ℤ := fun x => match o1 x with | some c => f c | none => 0 with hfend
  set case2 : X → Prop := fun x => ∃ c, o1 x = some c ∧ f c < g x with hcase
  have ho2 : ∀ x, ∃ o, (∀ c, o1 x = some c → f c < g x → InO m f J o (m c)) ∧ (¬ case2 x → o = o1 x) := by
    intro x
    by_cases h : case2 x
    · obtain ⟨c, h1, h2⟩ := h
      obtain ⟨o, ho⟩ := exInO m f J (m c)
      refine ⟨o, fun c' h3 _ => ?_, fun h4 => absurd ⟨c, h1, h2⟩ h4⟩
      rw [h1] at h3; cases h3; exact ho
    · exact ⟨o1 x, fun c h1 h2 => absurd ⟨c, h1, h2⟩ h, fun _ => rfl⟩
  choose o2 o2h o2e using ho2
  have hfc := fun x => exMax f (fun e => Q x e ∧ m e < fend x) 0
  choose FC fc1 fc2 using hfc
  have main : ∀ x y, (∃ e, Q x e ∧ m e < b y ∧ b y < f e) ↔
      ((∃ u, Q x u) ∧ q x < b y) ∧ ((r x < b y ∧ b y < F x) ∨ (¬ r x < b y ∧
        (((¬ case2 x ∨ fend x < b y) ∧ K0 k2 sh m (o2 x) ++ [g x] < k2 (b y)) ∨
          ((case2 x ∧ b y < fend x) ∧ (b y < FC x ∧ K0 k1 w m (o1 x) ++ [q x] < k1 (b y) ++ [u (b y), 0]))))) := by
    intro x y
    by_cases hne : ∃ u, Q x u
    swap
    · exact ⟨fun ⟨e, h, _⟩ => absurd ⟨e, h⟩ hne, fun h => absurd h.1.1 hne⟩
    obtain ⟨rr, h3, h4⟩ : ∃ u, Q x u ∧ m u = r x := (r2 x).resolve_right fun h => hne.elim fun u hu => h.1 u hu
    obtain ⟨qq, h5, h6⟩ : ∃ u, Q x u ∧ m u = q x := (q2 x).resolve_right fun h => hne.elim fun u hu => h.1 u hu
    obtain ⟨gg, h7, h8⟩ : ∃ u, Q x u ∧ f u = F x := (g2 x).resolve_right fun h => hne.elim fun u hu => h.1 u hu
    have qmin : ∀ u, Q x u → m qq ≤ m u := fun u hu => by rw [h6]; exact q1 x u hu
    by_cases hq : q x < b y
    swap
    · refine iff_of_false ?_ (fun h => hq h.1.2)
      rintro ⟨e, e1, e2, -⟩
      have := q1 x e e1; omega
    by_cases hr : r x < b y
    · refine ⟨fun ⟨e, e1, e2, e3⟩ => ⟨⟨hne, hq⟩, Or.inl ⟨hr, by have := g1 x e e1; omega⟩⟩, ?_⟩
      rintro ⟨-, ⟨-, a⟩ | ⟨a, -⟩⟩
      · exact ⟨gg, h7, by have := r1 x gg h7; omega, by omega⟩
      · exact absurd hr a
    have br : b y < m rr := by have := (hb y rr).1; omega
    have rg := D.lt x rr h3
    have o1x := o1h x
    rw [← h6] at o1x
    -- the test with `sh`, for a node that contains the gap
    have two : (∀ c, o2 x = some c → J c ∧ m c < m qq ∧ g x < f c) →
        (∀ c, J c → InO m f J (o2 x) (m c) → m c < b y → b y < f c → m qq ≤ m c) →
        (K0 k2 sh m (o2 x) ++ [g x] < k2 (b y) ↔ ∃ e, Q x e ∧ m e < b y ∧ b y < f e) := by
      intro n1 bar
      rw [D.key2 k21 k22, D.T2 h5 h3 qmin br n1 bar]
      revert n1
      cases o2 x with
      | none => intro _; trivial
      | some c => intro n1; obtain ⟨a1, a2, a3⟩ := n1 c rfl; exact ⟨a1, by omega, by omega⟩
    have red : ∀ A : Prop, (((∃ u, Q x u) ∧ q x < b y) ∧ ((r x < b y ∧ b y < F x) ∨ (¬ r x < b y ∧ A))) ↔ A :=
      fun A => ⟨fun h => (h.2.resolve_left fun h' => hr h'.1).2, fun h => ⟨⟨hne, hq⟩, Or.inr ⟨hr, h⟩⟩⟩
    rw [red]
    by_cases hcs : case2 x
    swap
    · have e := o2e x hcs
      rw [two ?_ ?_]
      · exact ⟨fun h => Or.inl ⟨Or.inl hcs, h⟩, fun h => (h.resolve_right fun h' => hcs h'.1.1).2⟩
      · rw [e]; intro c hc
        rw [hc] at o1x
        refine ⟨o1x.1, o1x.2.1, ?_⟩
        have := D.gf x c
        have : ¬ f c < g x := fun q => hcs ⟨c, hc, q⟩
        omega
      · rw [e]; intro c c1 c2 c3 c4
        by_contra con
        obtain ⟨d, d1, d2⟩ := o1x.none_of c1 (by omega) (by omega)
        rw [d1] at c2
        have := c2.2.1; omega
    obtain ⟨c, c1, c2⟩ := id hcs
    have fe : fend x = f c := by simp only [hfend, c1]
    have o1c := o1x
    rw [c1] at o1c
    have o2c := o2h x c c1 c2
    have cq := o1c.2.1
    rw [fe]
    by_cases hbf : b y < f c
    · rw [c1, D.key1 k11 k12 (w1) (fun d h => by
        rcases w2 d with h' | h'
        · exact h'
        · have := hL qq trivial; omega) (u1) (fun z h => by
        rcases u2 z with h' | h'
        · exact h'
        · have := hL qq trivial; omega) ⟨o1c.1, by omega, hbf⟩]
      rw [← D.T1 h5 qmin o1c c2 hbf (fun u => (hb y u).1)]
      have : b y < FC x ↔ ∃ e, Q x e ∧ m e < f c ∧ b y < f e := by
        constructor
        · intro h
          rcases fc2 x with ⟨e, ⟨e1, e2⟩, e3⟩ | ⟨e1, -⟩
          · exact ⟨e, e1, by rw [← fe]; exact e2, by omega⟩
          · exact absurd ⟨h5, by rw [fe]; exact o1c.2.2.1⟩ (e1 qq)
        · rintro ⟨e, e1, e2, e3⟩
          have := fc1 x e ⟨e1, by rw [fe]; exact e2⟩; omega
      rw [this, h6]
      constructor
      · intro h; exact Or.inr ⟨⟨hcs, hbf⟩, h.2, h.1⟩
      · rintro (⟨h | h, -⟩ | h)
        · exact absurd hcs h
        · omega
        · exact ⟨h.2.2, h.2.1⟩
    · have hfb : f c < b y := by have := (hb y c).2; omega
      rw [two ?_ ?_]
      · exact ⟨fun h => Or.inl ⟨Or.inr hfb, h⟩, fun h => (h.resolve_right fun h' => hbf h'.1.2).2⟩
      · intro c' hc'
        rw [hc'] at o2c
        have a1 := o2c.2.1
        refine ⟨o2c.1, by omega, ?_⟩
        obtain ⟨y', y1, y2, -⟩ := D.s1 c o1c.1
        have a2 := y2 c' o2c.1 a1 o2c.2.2.1
        have a3 := D.fg y' c y1
        have a4 := o1c.2.2.1
        by_contra con
        have := qmin c (D.ar x y' qq c y1 h5 (by omega) (by omega) cq)
        omega
      · intro c' a1 a2 a3 a4
        by_contra con
        have a5 := o1c.2.2.2 c' a1 (by omega) (by omega)
        have a6 : m c' ≠ m c := fun e => by rw [D.inj _ _ e] at a4; omega
        obtain ⟨d, d1, d2⟩ := o2c.none_of a1 (by omega) (by have := o1c.2.2.1; omega)
        rw [d1] at a2
        have := a2.2.1; omega
  have cst := ((Cost.un (Y := Y) (fun x => ∃ u, Q x u)).and (Cost.lt q b)).and
    (((Cost.lt r b).and (Cost.gt F b)).or ((Cost.lt r b).not.and
      ((((Cost.un (Y := Y) (fun x => ¬ case2 x)).or (Cost.lt fend b)).and
        (Cost.key (fun x => K0 k2 sh m (o2 x) ++ [g x]) (fun y => k2 (b y)))).or
      (((Cost.un (Y := Y) case2).and (Cost.gt fend b)).and ((Cost.gt FC b).and
        (Cost.key (fun x => K0 k1 w m (o1 x) ++ [q x]) (fun y => k1 (b y) ++ [u (b y), 0])))))))
  exact cst.congr main

/-- **Left parts** -/
theorem LP.cost [Finite U] [Finite X] (R : LP Q m f g) (b : Y → ℤ) (hb : ∀ y, Good m f (b y)) :
    Cost 15 (fun x y => ∃ e, Q x e ∧ m e < b y ∧ b y < f e) := by
  set P : X → U → Prop := fun x u => Q x u ∧ ∀ e, Q x e → m e ≤ m u → f e < g x with hP
  have R' : LP P m f g :=
    { inj := R.inj, mf := R.mf, lam := R.lam, gf := R.gf
      lt := fun n u h => R.lt n u h.1
      cr := fun x y e q r h1 h2 h3 h4 h5 h6 => ⟨R.cr x y e q r h1.1 h2.1 h3.1 h4 h5 h6,
        fun e' a1 a2 => h2.2 e' a1 (by omega)⟩
      ar := fun x y e q h1 h2 h3 h4 h5 => ⟨R.ar x y e q h1.1 h2.1 h3 h4 h5,
        fun e' a1 a2 => h2.2 e' a1 (by omega)⟩ }
  obtain ⟨J, hJ⟩ := exJump P m f g
  have hs := fun e => exMax g (fun y => P y e ∧ ∀ c, J c → m c < m e → m e < f c → g y < f c) 0
  choose sh s1 s2 using hs
  have D : LD P m f g J sh :=
    { R' with
      fg := fun n u h => h.2 u h.1 le_rfl
      j := hJ
      s1 := fun e he => by
        obtain ⟨y, y1, y2⟩ := (hJ e).1 he
        rcases s2 e with ⟨y', ⟨a1, a2⟩, a3⟩ | ⟨a1, -⟩
        · exact ⟨y', a1, a2, a3⟩
        · exact absurd ⟨y1, y2⟩ (a1 y)
      s2 := fun e y h1 h2 => s1 e y ⟨h1, h2⟩ }
  have hB := fun x => exMin m (fun u => Q x u ∧ ¬ P x u) 0
  choose B b1 b2 using hB
  have hB' : ∀ x, ∃ fB, ∀ u, Q x u → ¬ P x u → m u = B x → f u = fB := by
    intro x
    by_cases h : ∃ u, Q x u ∧ ¬ P x u ∧ m u = B x
    · obtain ⟨u, h1, h2, h3⟩ := h
      exact ⟨f u, fun v a1 a2 a3 => by rw [R.inj v u (by omega)]⟩
    · push Not at h
      exact ⟨0, fun u a1 a2 a3 => absurd a3 (h u a1 a2)⟩
  choose fB fb1 using hB'
  have cst := (D.cost b hb).or (((Cost.un (Y := Y) (fun x => ∃ u, Q x u ∧ ¬ P x u)).and (Cost.lt B b)).and
    (Cost.gt fB b))
  refine cst.congr fun x y => ?_
  constructor
  · rintro ⟨e, e1, e2, e3⟩
    by_cases h : P x e
    · exact Or.inl ⟨e, h, e2, e3⟩
    right
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := (b2 x).resolve_right fun h' => h'.1 e ⟨e1, h⟩
    have a1 := b1 x e ⟨e1, h⟩
    refine ⟨⟨⟨e, e1, h⟩, by omega⟩, ?_⟩
    rw [← fb1 x u u1 u2 u3]
    rcases lt_or_eq_of_le a1 with a2 | a2
    · -- the arm of `u` is long
      have : g x < f u := by
        have u2' := u2
        simp only [hP] at u2'
        push Not at u2'
        obtain ⟨e', v1, v2, v3⟩ := u2' u1
        have v4 : ¬ P x e' := fun q => by have := q.2 e' v1 le_rfl; omega
        have v5 := b1 x e' ⟨v1, v4⟩
        have v6 := R.gf x e'
        rw [R.inj u e' (by omega)]; omega
      have := R.lt x e e1
      rcases R.lam u e (by omega) with w | w <;> omega
    · rw [R.inj u e (by omega)]; exact e3
  · rintro (⟨e, e1, e2, e3⟩ | ⟨⟨⟨e, e1, e2⟩, h2⟩, h3⟩)
    · exact ⟨e, e1.1, e2, e3⟩
    · obtain ⟨u, ⟨u1, u2⟩, u3⟩ := (b2 x).resolve_right fun h' => h'.1 e ⟨e1, e2⟩
      exact ⟨u, u1, by omega, by rw [fb1 x u u1 u2 u3]; exact h3⟩

end BDP
