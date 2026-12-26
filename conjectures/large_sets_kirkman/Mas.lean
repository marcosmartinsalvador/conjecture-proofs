import conjectures.large_sets_kirkman.Conic

/-! The master design on `A × U`, built one field after the other. -/
namespace Kirk

/-- `lin`: every two points in different layers are on one line; `blk`: every three points not in a layer and not on a line are in one block. `T` lists the orders of the fields. -/
structure Mas (A U : Type*) (lin : Set (U → A)) (blk : Set (Set (A × U))) (T : List ℕ) : Prop where
  lex : ∀ {p q : A × U}, p.2 ≠ q.2 → ∃ l ∈ lin, l p.2 = p.1 ∧ l q.2 = q.1
  lun : ∀ {l l' : U → A} {y y' : U}, l ∈ lin → l' ∈ lin → y ≠ y' → l y = l' y → l y' = l' y' → l = l'
  bex : ∀ {p q r : A × U}, p ≠ q → p ≠ r → q ≠ r → ¬ (p.2 = q.2 ∧ p.2 = r.2) → (¬ ∃ l ∈ lin, l p.2 = p.1 ∧ l q.2 = q.1 ∧ l r.2 = r.1) →
    ∃ B ∈ blk, p ∈ B ∧ q ∈ B ∧ r ∈ B
  bun : ∀ {B B'} {p q r : A × U}, B ∈ blk → B' ∈ blk → p ≠ q → p ≠ r → q ≠ r → p ∈ B → q ∈ B → r ∈ B → p ∈ B' → q ∈ B' → r ∈ B' → B = B'
  lay : ∀ {B} {p q r : A × U}, B ∈ blk → p ≠ q → p ≠ r → q ≠ r → p ∈ B → q ∈ B → r ∈ B → ¬ (p.2 = q.2 ∧ p.2 = r.2)
  nl : ∀ {B l} {p q r : A × U}, B ∈ blk → l ∈ lin → p ≠ q → p ≠ r → q ≠ r → p ∈ B → q ∈ B → r ∈ B → ¬ (l p.2 = p.1 ∧ l q.2 = q.1 ∧ l r.2 = r.1)
  size : ∀ {B}, B ∈ blk → ∃ t ∈ T, B.ncard ≤ t + 1 ∧ 2 * Nat.card U + 1 ≤ B.ncard + t

theorem mas_one (U : Type*) : Mas PUnit U Set.univ ∅ [] where
  lex := fun _ => ⟨fun _ => ⟨⟩, trivial, rfl, rfl⟩
  lun := fun _ _ _ _ _ => funext fun _ => rfl
  bex := fun _ _ _ _ h => absurd ⟨fun _ => ⟨⟩, trivial, rfl, rfl, rfl⟩ h
  bun := fun h => absurd h (Set.notMem_empty _)
  lay := fun h => absurd h (Set.notMem_empty _)
  nl := fun h => absurd h (Set.notMem_empty _)
  size := fun h => absurd h (Set.notMem_empty _)

/-- the array of strength 3 -/
def arr {F : Type*} [Field F] (b : F × F × F) : Option F → F
  | none => b.1
  | some t => b.1 * (t * t) + b.2.1 * t + b.2.2

theorem arr_ex {F : Type*} [Field F] {t₁ t₂ t₃ : Option F} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) (v₁ v₂ v₃ : F) :
    ∃ b, arr b t₁ = v₁ ∧ arr b t₂ = v₂ ∧ arr b t₃ = v₃ := by
  have two : ∀ {s t : F}, s ≠ t → ∀ a v w : F, ∃ b, arr b none = a ∧ arr b (some s) = v ∧ arr b (some t) = w := by
    intro s t h a v w
    have h' : s - t ≠ 0 := sub_ne_zero.mpr h
    set m := (v - w) / (s - t) - a * (s + t) with hm
    have k : m * (s - t) = v - w - a * (s + t) * (s - t) := by rw [hm]; field_simp
    refine ⟨(a, m, v - a * (s * s) - m * s), rfl, by simp only [arr]; ring, ?_⟩
    simp only [arr]; linear_combination -k
  rcases t₁ with _ | r <;> rcases t₂ with _ | s <;> rcases t₃ with _ | t
  · exact absurd rfl h12
  · exact absurd rfl h12
  · exact absurd rfl h13
  · exact two (fun e => h23 (by rw [e])) v₁ v₂ v₃
  · exact absurd rfl h23
  · obtain ⟨b, h1, h2, h3⟩ := two (s := r) (t := t) (fun e => h13 (by rw [e])) v₂ v₁ v₃; exact ⟨b, h2, h1, h3⟩
  · obtain ⟨b, h1, h2, h3⟩ := two (s := r) (t := s) (fun e => h12 (by rw [e])) v₃ v₁ v₂; exact ⟨b, h2, h3, h1⟩
  · have e1 : r - s ≠ 0 := sub_ne_zero.mpr fun e => h12 (by rw [e])
    have e2 : r - t ≠ 0 := sub_ne_zero.mpr fun e => h13 (by rw [e])
    have e3 : s - t ≠ 0 := sub_ne_zero.mpr fun e => h23 (by rw [e])
    set a := ((v₁ - v₂) * (r - t) - (v₁ - v₃) * (r - s)) / ((r - s) * (r - t) * (s - t)) with ha
    have k : a * ((r - s) * (r - t) * (s - t)) = (v₁ - v₂) * (r - t) - (v₁ - v₃) * (r - s) := by rw [ha]; field_simp
    clear_value a
    set m := (v₁ - v₂) / (r - s) - a * (r + s) with hm
    have k2 : m * (r - s) = v₁ - v₂ - a * (r + s) * (r - s) := by rw [hm]; field_simp
    clear_value m
    refine ⟨(a, m, v₁ - a * (r * r) - m * r), by simp only [arr]; ring, by simp only [arr]; linear_combination -k2, ?_⟩
    simp only [arr]
    apply mul_right_cancel₀ e1
    linear_combination -(r - t) * k2 + k

theorem arr_un {F : Type*} [Field F] {t₁ t₂ t₃ : Option F} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) {b b' : F × F × F}
    (h1 : arr b t₁ = arr b' t₁) (h2 : arr b t₂ = arr b' t₂) (h3 : arr b t₃ = arr b' t₃) : b = b' := by
  have two : ∀ {s t : F}, s ≠ t → arr b none = arr b' none → arr b (some s) = arr b' (some s) → arr b (some t) = arr b' (some t) → b = b' := by
    intro s t h h1 h2 h3
    obtain ⟨a, p, q⟩ := b
    obtain ⟨a', p', q'⟩ := b'
    simp only [arr] at h1 h2 h3
    subst h1
    have : (p - p') * (s - t) = 0 := by linear_combination h2 - h3
    have e := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h))
    subst e
    have : q = q' := by linear_combination h2
    rw [this]
  rcases t₁ with _ | r <;> rcases t₂ with _ | s <;> rcases t₃ with _ | t
  · exact absurd rfl h12
  · exact absurd rfl h12
  · exact absurd rfl h13
  · exact two (fun e => h23 (by rw [e])) h1 h2 h3
  · exact absurd rfl h23
  · exact two (fun e => h13 (by rw [e])) h2 h1 h3
  · exact two (fun e => h12 (by rw [e])) h3 h1 h2
  · have e1 : r ≠ s := fun e => h12 (by rw [e])
    have e2 : r ≠ t := fun e => h13 (by rw [e])
    have e3 : s ≠ t := fun e => h23 (by rw [e])
    refine two e1 ?_ h1 h2
    by_contra h0
    simp only [arr] at h1 h2 h3 h0
    exact quad3 (a := b.1 - b'.1) (b := b.2.1 - b'.2.1) (c := b.2.2 - b'.2.2) (sub_ne_zero.mpr h0) (t₁ := r) (t₂ := s) (t₃ := t)
      (by linear_combination h1) (by linear_combination h2) (by linear_combination h3) e1 e2 e3

section
variable {A U F : Type*} [Field F] {lin : Set (U → A)} {blk : Set (Set (A × U))} {T : List ℕ}

def lin' (lin : Set (U → A)) (e : U → F) : Set (U → A × F) := {l' | ∃ l ∈ lin, ∃ s d, l' = fun y => (l y, s * e y + d)}
def lift1 (φ : Set (A × U) → A × U → Option F) (B : Set (A × U)) (b : F × F × F) : Set ((A × F) × U) :=
  {q | (q.1.1, q.2) ∈ B ∧ q.1.2 = arr b (φ B (q.1.1, q.2))}
def lift2 (c : F) (e : U → F) (l : U → A) (b : F × F × F) : Set ((A × F) × U) := {q | q.1.1 = l q.2 ∧ cq c b q.1.2 (e q.2) = 0}
def blk' (lin : Set (U → A)) (blk : Set (Set (A × U))) (φ : Set (A × U) → A × U → Option F) (c : F) (e : U → F) : Set (Set ((A × F) × U)) :=
  {B' | (∃ B ∈ blk, ∃ b, B' = lift1 φ B b) ∨ (∃ l ∈ lin, ∃ b, (∃ q ∈ conic c b, ∃ q' ∈ conic c b, q ≠ q') ∧ B' = lift2 c e l b)}

/-- three points of the plane that are not on a line `x = s y + d` -/
def Ncl (e : U → F) (p q r : (A × F) × U) : Prop := ∀ s d, ¬ (p.1.2 = s * e p.2 + d ∧ q.1.2 = s * e q.2 + d ∧ r.1.2 = s * e r.2 + d)

variable (M : Mas A U lin blk T) {e : U → F} (he : Function.Injective e) {c : F} (hc : NoRoot c)
  {φ : Set (A × U) → A × U → Option F} (hφ : ∀ B ∈ blk, Set.InjOn (φ B) B)

theorem proj_ne1 {φ : Set (A × U) → A × U → Option F} {B b} {p q : (A × F) × U} (hp : p ∈ lift1 φ B b) (hq : q ∈ lift1 φ B b) (h : p ≠ q) : (p.1.1, p.2) ≠ (q.1.1, q.2) := by
  obtain ⟨⟨a, f⟩, y⟩ := p
  obtain ⟨⟨a', f'⟩, y'⟩ := q
  intro h'
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact h (by rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨rfl, hp.2.trans hq.2.symm⟩, rfl⟩)

omit [Field F] in
theorem proj_ne2 {l : U → A} {p q : (A × F) × U} (hp : l p.2 = p.1.1) (hq : l q.2 = q.1.1) (he : Function.Injective e) (h : p ≠ q) : (p.1.2, e p.2) ≠ (q.1.2, e q.2) := by
  obtain ⟨⟨a, f⟩, y⟩ := p
  obtain ⟨⟨a', f'⟩, y'⟩ := q
  intro h'
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  obtain rfl := he h'
  exact h (by rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨hp.symm.trans hq, rfl⟩, rfl⟩)

theorem conic_ncl {c : F} (hc : NoRoot c) {l : U → A} {b} (he : Function.Injective e) {p q r : (A × F) × U} (hp : p ∈ lift2 c e l b) (hq : q ∈ lift2 c e l b) (hr : r ∈ lift2 c e l b)
    (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) : Ncl e p q r := by
  rintro s d ⟨k1, k2, k3⟩
  have n1 := proj_ne2 hp.1.symm hq.1.symm he h1
  have n2 := proj_ne2 hp.1.symm hr.1.symm he h2
  have n3 := proj_ne2 hq.1.symm hr.1.symm he h3
  rw [k1, k2] at n1; rw [k1, k3] at n2; rw [k2, k3] at n3
  exact conic_line hc (k1 ▸ hp.2) (k2 ▸ hq.2) (k3 ▸ hr.2) (fun e => n1 (by rw [e])) (fun e => n2 (by rw [e])) (fun e => n3 (by rw [e]))

theorem conic_nl {c : F} {l : U → A} {b} (he : Function.Injective e) {p q r : (A × F) × U} (hp : p ∈ lift2 c e l b) (hq : q ∈ lift2 c e l b) (hr : r ∈ lift2 c e l b)
    (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) : ¬ (p.2 = q.2 ∧ p.2 = r.2) := by
  rintro ⟨k1, k2⟩
  have n1 := proj_ne2 hp.1.symm hq.1.symm he h1
  have n2 := proj_ne2 hp.1.symm hr.1.symm he h2
  have n3 := proj_ne2 hq.1.symm hr.1.symm he h3
  rw [← k1] at n1 n3; rw [← k2] at n2 n3
  exact conic_layer hp.2 (k1 ▸ hq.2) (k2 ▸ hr.2) (fun e => n1 (by rw [e])) (fun e => n2 (by rw [e])) (fun e => n3 (by rw [e]))

theorem lift2_size [Finite F] [Finite U] {c : F} (hc : NoRoot c) (he : Function.Injective e) (l : U → A) {b} (hb : ∃ q ∈ conic c b, ∃ q' ∈ conic c b, q ≠ q') :
    (lift2 c e l b).ncard ≤ Nat.card F + 1 ∧ 2 * Nat.card U + 1 ≤ (lift2 c e l b).ncard + Nat.card F := by
  classical
  have hcard := conic_card hc hb
  have e1 : (lift2 c e l b).ncard = (conic c b ∩ {q | q.2 ∈ Set.range e}).ncard := by
    refine Set.ncard_congr (fun q _ => (q.1.2, e q.2)) ?_ ?_ ?_
    · rintro q hq; exact ⟨hq.2, ⟨q.2, rfl⟩⟩
    · intro p q hp hq h
      by_contra hn
      exact proj_ne2 hp.1.symm hq.1.symm he hn h
    · rintro ⟨f, y⟩ ⟨hq, ⟨u, rfl⟩⟩
      exact ⟨((l u, f), u), ⟨rfl, hq⟩, rfl⟩
  have e2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (conic c b) {q | q.2 ∈ Set.range e} (Set.toFinite _)
  have e3 : (conic c b \ {q | q.2 ∈ Set.range e}).ncard ≤ 2 * (Set.range e)ᶜ.ncard := by
    have := Fintype.ofFinite F
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun q hq => ?_) 2 ?_
    · simp only [Set.mem_toFinset, Set.mem_sdiff] at hq; simpa using hq.2
    · intro y _
      by_contra h
      push Not at h
      obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3⟩ := Finset.two_lt_card.mp h
      rw [Finset.mem_filter, Set.mem_toFinset] at hp hq hr
      obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨r1, r2⟩ := r
      obtain ⟨⟨hp, _⟩, hp2⟩ := hp
      obtain ⟨⟨hq, _⟩, hq2⟩ := hq
      obtain ⟨⟨hr, _⟩, hr2⟩ := hr
      change p2 = y at hp2; change q2 = y at hq2; change r2 = y at hr2
      subst hp2; subst hq2; subst hr2
      exact conic_layer hp hq hr (fun e => h1 (Prod.ext e rfl)) (fun e => h2 (Prod.ext e rfl)) (fun e => h3 (Prod.ext e rfl))
  have e4 : (Set.range e).ncard = Nat.card U := by rw [← Set.image_univ, Set.ncard_image_of_injective _ he, Set.ncard_univ]
  have e5 := Set.ncard_add_ncard_compl (Set.range e)
  omega

theorem lift1_size {φ : Set (A × U) → A × U → Option F} (B b) : (lift1 φ B b).ncard = B.ncard := by
  refine Set.ncard_congr (fun q _ => (q.1.1, q.2)) (fun q hq => hq.1) ?_ ?_
  · intro p q hp hq h
    by_contra hn
    exact proj_ne1 hp hq hn h
  · rintro ⟨a, y⟩ h
    exact ⟨((a, arr b (φ B (a, y))), y), ⟨h, rfl⟩, rfl⟩

include M he hc hφ in
theorem mas_step [Finite F] [Finite U] : Mas (A × F) U (lin' lin e) (blk' lin blk φ c e) (Nat.card F :: T) where
  lex := by
    rintro ⟨⟨a, f⟩, y⟩ ⟨⟨a', f'⟩, y'⟩ h
    dsimp only at h
    obtain ⟨l, hl, h1, h2⟩ := M.lex (p := (a, y)) (q := (a', y')) h
    have h' : e y - e y' ≠ 0 := sub_ne_zero.mpr fun k => h (he k)
    refine ⟨_, ⟨l, hl, (f - f') / (e y - e y'), f - (f - f') / (e y - e y') * e y, rfl⟩, ?_, ?_⟩
    · exact Prod.ext h1 (by dsimp only; ring)
    · exact Prod.ext h2 (by dsimp only; field_simp; ring)
  lun := by
    rintro _ _ y y' ⟨l, hl, s, d, rfl⟩ ⟨l', hl', s', d', rfl⟩ h h1 h2
    simp only [Prod.mk.injEq] at h1 h2
    obtain rfl := M.lun hl hl' h h1.1 h2.1
    have h' : e y - e y' ≠ 0 := sub_ne_zero.mpr fun k => h (he k)
    have : (s - s') * (e y - e y') = 0 := by linear_combination h1.2 - h2.2
    have k := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h')
    subst k
    have : d = d' := by linear_combination h1.2
    rw [this]
  bex := by
    rintro p q r h1 h2 h3 hy hl
    by_cases hL : ∃ l ∈ lin, l p.2 = p.1.1 ∧ l q.2 = q.1.1 ∧ l r.2 = r.1.1
    · obtain ⟨l, hl', k1, k2, k3⟩ := hL
      have n1 := proj_ne2 k1 k2 he h1
      have n2 := proj_ne2 k1 k3 he h2
      have n3 := proj_ne2 k2 k3 he h3
      have hd := det_ne n1 (fun h => hy ⟨he h.1, he h.2⟩) (y₃ := e r.2) (x₃ := r.1.2) (by
        rintro s d ⟨g1, g2, g3⟩
        exact hl ⟨_, ⟨l, hl', s, d, rfl⟩, Prod.ext k1 g1.symm, Prod.ext k2 g2.symm, Prod.ext k3 g3.symm⟩)
      obtain ⟨b, g1, g2, g3⟩ := conic_ex c hd
      exact ⟨_, .inr ⟨l, hl', b, ⟨_, g1, _, g2, n1⟩, rfl⟩, ⟨k1.symm, g1⟩, ⟨k2.symm, g2⟩, ⟨k3.symm, g3⟩⟩
    · have ne : ∀ {p q r : (A × F) × U}, ¬ (p.2 = q.2 ∧ p.2 = r.2) → (¬ ∃ l ∈ lin, l p.2 = p.1.1 ∧ l q.2 = q.1.1 ∧ l r.2 = r.1.1) → (p.1.1, p.2) ≠ (q.1.1, q.2) := by
        intro p q r hy hL h
        simp only [Prod.mk.injEq] at h
        have : p.2 ≠ r.2 := fun h' => hy ⟨h.2, h'⟩
        obtain ⟨l, hl, k1, k2⟩ := M.lex (p := (p.1.1, p.2)) (q := (r.1.1, r.2)) this
        exact hL ⟨l, hl, k1, by rw [← h.1, ← h.2]; exact k1, k2⟩
      have n1 := ne hy hL
      have n2 := ne (p := p) (q := r) (r := q) (fun h => hy ⟨h.2, h.1⟩) (fun ⟨l, hl, k1, k2, k3⟩ => hL ⟨l, hl, k1, k3, k2⟩)
      have n3 := ne (p := q) (q := r) (r := p) (fun h => hy ⟨h.2.symm, h.2.symm.trans h.1⟩) (fun ⟨l, hl, k1, k2, k3⟩ => hL ⟨l, hl, k3, k1, k2⟩)
      obtain ⟨B, hB, g1, g2, g3⟩ := M.bex n1 n2 n3 hy hL
      obtain ⟨b, a1, a2, a3⟩ := arr_ex (fun h => n1 (hφ B hB g1 g2 h)) (fun h => n2 (hφ B hB g1 g3 h)) (fun h => n3 (hφ B hB g2 g3 h)) p.1.2 q.1.2 r.1.2
      exact ⟨_, .inl ⟨B, hB, b, rfl⟩, ⟨g1, a1.symm⟩, ⟨g2, a2.symm⟩, ⟨g3, a3.symm⟩⟩
  bun := by
    rintro _ _ p q r (⟨B, hB, b, rfl⟩ | ⟨l, hl, b, hb, rfl⟩) (⟨B', hB', b', rfl⟩ | ⟨l', hl', b', hb', rfl⟩) h1 h2 h3 hp hq hr hp' hq' hr'
    · have n1 := proj_ne1 hp hq h1
      have n2 := proj_ne1 hp hr h2
      have n3 := proj_ne1 hq hr h3
      obtain rfl := M.bun hB hB' n1 n2 n3 hp.1 hq.1 hr.1 hp'.1 hq'.1 hr'.1
      rw [arr_un (fun h => n1 (hφ B hB hp.1 hq.1 h)) (fun h => n2 (hφ B hB hp.1 hr.1 h)) (fun h => n3 (hφ B hB hq.1 hr.1 h))
        (hp.2.symm.trans hp'.2) (hq.2.symm.trans hq'.2) (hr.2.symm.trans hr'.2)]
    · exact absurd ⟨hp'.1.symm, hq'.1.symm, hr'.1.symm⟩ (M.nl hB hl' (proj_ne1 hp hq h1) (proj_ne1 hp hr h2) (proj_ne1 hq hr h3) hp.1 hq.1 hr.1)
    · exact absurd ⟨hp.1.symm, hq.1.symm, hr.1.symm⟩ (M.nl hB' hl (proj_ne1 hp' hq' h1) (proj_ne1 hp' hr' h2) (proj_ne1 hq' hr' h3) hp'.1 hq'.1 hr'.1)
    · have hy := conic_nl he hp hq hr h1 h2 h3
      have hll : l = l' := by
        by_cases h : p.2 = q.2
        · exact M.lun hl hl' (fun h' => hy ⟨h, h'⟩) (hp.1.symm.trans hp'.1) (hr.1.symm.trans hr'.1)
        · exact M.lun hl hl' h (hp.1.symm.trans hp'.1) (hq.1.symm.trans hq'.1)
      subst hll
      have hd := det_ne (proj_ne2 hp.1.symm hq.1.symm he h1) (fun h => hy ⟨he h.1, he h.2⟩) (conic_ncl hc he hp hq hr h1 h2 h3)
      rw [conic_un hd hp.2 hq.2 hr.2 hp'.2 hq'.2 hr'.2]
  lay := by
    rintro _ p q r (⟨B, hB, b, rfl⟩ | ⟨l, hl, b, hb, rfl⟩) h1 h2 h3 hp hq hr
    · exact M.lay hB (proj_ne1 hp hq h1) (proj_ne1 hp hr h2) (proj_ne1 hq hr h3) hp.1 hq.1 hr.1
    · exact conic_nl he hp hq hr h1 h2 h3
  nl := by
    rintro _ _ p q r (⟨B, hB, b, rfl⟩ | ⟨l, hl, b, hb, rfl⟩) ⟨l', hl', s, d, rfl⟩ h1 h2 h3 hp hq hr ⟨k1, k2, k3⟩
    · exact M.nl hB hl' (proj_ne1 hp hq h1) (proj_ne1 hp hr h2) (proj_ne1 hq hr h3) hp.1 hq.1 hr.1
        ⟨congrArg Prod.fst k1, congrArg Prod.fst k2, congrArg Prod.fst k3⟩
    · exact conic_ncl hc he hp hq hr h1 h2 h3 s d ⟨(congrArg Prod.snd k1).symm, (congrArg Prod.snd k2).symm, (congrArg Prod.snd k3).symm⟩
  size := by
    rintro _ (⟨B, hB, b, rfl⟩ | ⟨l, hl, b, hb, rfl⟩)
    · obtain ⟨t, ht, h⟩ := M.size hB
      exact ⟨t, List.mem_cons_of_mem _ ht, by rw [lift1_size]; exact h⟩
    · exact ⟨_, List.mem_cons_self, lift2_size hc he l hb⟩

end

end Kirk
