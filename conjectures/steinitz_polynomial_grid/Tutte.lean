import conjectures.steinitz_polynomial_grid.Order
import conjectures.steinitz_polynomial_grid.Network

/-! Section 7 of `PROOF.md`: no inner triangle is turned over (7.1), for all weights and all labels. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V}

/-- not one of the three outer corners -/
def Inn (a : Fin 3 → V) (x : V) : Prop := ∀ k, x ≠ a k

/-- a triangle other than the outer one -/
def InF (S : Sphere V) (a : Fin 3 → V) (x y z : V) : Prop :=
  S.T x y z ∧ ¬∃ i, x = a i ∧ y = a (i + 1) ∧ z = a (i + 2)

noncomputable def base (a : Fin 3 → V) : State V := fun x =>
  if x = a 0 then some 0 else if x = a 1 then some 1 else if x = a 2 then some 2 else none

theorem base_a (ha : Function.Injective a) (i : Fin 3) : base a (a i) = some i := by
  fin_cases i <;> simp [base, ha.eq_iff]

theorem base_none {x : V} (h : Inn a x) : base a x = none := by simp [base, h 0, h 1, h 2]

theorem base_ne {x : V} (h : base a x ≠ none) : ∃ i, x = a i := by
  by_contra hcon; push Not at hcon; exact h (base_none hcon)

theorem not_inn {x : V} (h : ¬Inn a x) : ∃ i, x = a i := by unfold Inn at h; push Not at h; exact h

theorem outT (hT : S.T (a 0) (a 1) (a 2)) (i : Fin 3) : S.T (a i) (a (i + 1)) (a (i + 2)) := by
  fin_cases i
  · exact hT
  · exact S.cyc hT
  · exact cyc' hT

theorem a_inj (hT : S.T (a 0) (a 1) (a 2)) : Function.Injective a := by
  have h1 := S.irr hT; have h2 := irr₂ hT; have h3 := irr₃ hT
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by first | assumption | exact Ne.symm ‹_›)

theorem InF.cyc {x y z : V} (h : InF S a x y z) : InF S a y z x := by
  refine ⟨S.cyc h.1, fun ⟨i, h1, h2, h3⟩ => h.2 ⟨i + 2, ?_, ?_, ?_⟩⟩
  · exact h3
  · rw [h1]; congr 1; fin_cases i <;> rfl
  · rw [h2]; congr 1; fin_cases i <;> rfl

theorem InF.of_inn {x y z : V} (h : S.T x y z) (hi : Inn a x ∨ Inn a y ∨ Inn a z) : InF S a x y z := by
  refine ⟨h, fun ⟨i, h1, h2, h3⟩ => ?_⟩
  rcases hi with hi | hi | hi
  · exact hi _ h1
  · exact hi _ h2
  · exact hi _ h3

theorem Ar_cyc {R : Type*} [CommRing R] (X : Fin 3 → V → R) (p q r : V) : Ar X q r p = Ar X p q r := by
  unfold Ar; ring

theorem Ar_swap {R : Type*} [CommRing R] (X : Fin 3 → V → R) (p q r : V) : Ar X q p r = -Ar X p q r := by
  unfold Ar; ring

theorem lap_pos {c : V → V → ℝ} (hc : S.Wt c) {H : V → ℝ} {x y : V} (h : lap c H x = 0) (hxy : S.Adj x y)
    (hy : H x < H y) : ∃ z, S.Adj x z ∧ H z < H x := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ z ∈ univ, c x z * (H x - H z) ≤ 0 := fun z _ => by
    by_cases hz : S.Adj x z
    · exact mul_nonpos_of_nonneg_of_nonpos (hc.pos hz).le (by linarith [hcon z hz])
    · rw [hc.zero hz, zero_mul]
  have := (sum_eq_zero_iff_of_nonpos h1).1 h y (mem_univ y)
  rcases mul_eq_zero.1 this with h2 | h2
  · exact (hc.pos hxy).ne' h2
  · linarith

theorem lap_neg {c : V → V → ℝ} (hc : S.Wt c) {H : V → ℝ} {x y : V} (h : lap c H x = 0) (hxy : S.Adj x y)
    (hy : H y < H x) : ∃ z, S.Adj x z ∧ H x < H z := by
  have h0 : lap c (fun z => -1 * H z) x = 0 := by rw [lap_mul, h, mul_zero]
  obtain ⟨z, hz, h1⟩ := lap_pos hc h0 hxy (by linarith)
  exact ⟨z, hz, by linarith⟩

/-- The key of (7.1): the two triangles at an edge are not folded over each other. -/
theorem no_fold (hT : S.T (a 0) (a 1) (a 2)) {c : V → V → ℝ} (hc : S.Wt c) {H : V → ℝ}
    (hH : ∀ x, Inn a x → lap c H x = 0) {u v w w' : V} (hu : Inn a u) (h1 : S.T u v w) (h2 : S.T v u w')
    (hv : H v = H u) (hw : H u < H w) (hw' : H u < H w') : False := by
  obtain ⟨r, hr, -, -, hc3, hlow, hhigh⟩ := exists_order hT
  -- an order for ties, with `v` below `u`
  obtain ⟨t, ht, htv, hti⟩ : ∃ t : V → ℕ, Function.Injective t ∧ t v < t u ∧
      ∀ x, Inn a x → (∃ y, S.Adj x y ∧ t y < t x) ∧ ∃ y, S.Adj x y ∧ t x < t y := by
    have hi : ∀ x, Inn a x → (∃ y, S.Adj x y ∧ r y < r x) ∧ ∃ y, S.Adj x y ∧ r x < r y := by
      intro x hx
      obtain ⟨y, -, -, hy, -, hy', -⟩ := hlow x (hx 0) (hx 1)
      exact ⟨⟨y, hy, hy'⟩, hhigh x (hx 2)⟩
    rcases lt_or_gt_of_ne (hr.ne (S.irr h1).symm) with h | h
    · exact ⟨r, hr, h, hi⟩
    · have hle : ∀ x, r x ≤ r (a 2) := fun x => by
        by_cases hx : x = a 2
        · rw [hx]
        · exact (hc3 x hx).le
      refine ⟨fun x => r (a 2) - r x, fun x y hxy => hr ?_, ?_, fun x hx => ?_⟩
      · have := hle x; have := hle y; dsimp only at hxy; omega
      · have := hle u; have := hle v; show r (a 2) - r v < r (a 2) - r u; omega
      · obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := hi x hx
        have := hle x; have := hle y; have := hle z
        exact ⟨⟨z, hz, by show r (a 2) - r z < r (a 2) - r x; omega⟩, y, hy, by show r (a 2) - r x < r (a 2) - r y; omega⟩
  let o : V → ℝ ×ₗ ℕ := fun x => toLex (H x, t x)
  have ho : ∀ x y, o x < o y ↔ H x < H y ∨ H x = H y ∧ t x < t y := fun x y => Prod.Lex.toLex_lt_toLex
  have hoi : Function.Injective o := fun x y h => ht (congrArg Prod.snd (toLex.injective h))
  have hs : ∀ x, Inn a x → 1 ≤ S.s o x := by
    intro x hx
    have : (∃ y, S.Adj x y ∧ o y < o x) ∧ ∃ y, S.Adj x y ∧ o x < o y := by
      by_cases hall : ∀ y, S.Adj x y → H y = H x
      · obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := hti x hx
        exact ⟨⟨y, hy, (ho _ _).2 (Or.inr ⟨hall y hy, hy'⟩)⟩, z, hz, (ho _ _).2 (Or.inr ⟨(hall z hz).symm, hz'⟩)⟩
      · push Not at hall
        obtain ⟨y, hy, hne⟩ := hall
        rcases lt_or_gt_of_ne hne with h | h
        · obtain ⟨z, hz, hz'⟩ := lap_neg hc (hH x hx) hy h
          exact ⟨⟨y, hy, (ho _ _).2 (Or.inl h)⟩, z, hz, (ho _ _).2 (Or.inl hz')⟩
        · obtain ⟨z, hz, hz'⟩ := lap_pos hc (hH x hx) hy h
          exact ⟨⟨z, hz, (ho _ _).2 (Or.inl hz')⟩, y, hy, (ho _ _).2 (Or.inl h)⟩
    obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := this
    obtain ⟨p, q, h1, h2, h3⟩ := s_pos hoi hy hy' hz hz'
    exact one_le_s h1 h2 h3
  have hs1 := s_eq_one_of_inner hoi hT (fun x h0 h1 h2 => hs x (fun k => by fin_cases k <;> assumption)) u (hu 0) (hu 1) (hu 2)
  obtain ⟨x, hx, hx'⟩ := lap_pos hc (hH u hu) h1.adj₃ hw
  have := s_two hoi hs1 h1 (S.cyc h2) ((ho _ _).2 (Or.inr ⟨hv, htv⟩)) ((ho _ _).2 (Or.inl hw))
    ((ho _ _).2 (Or.inl hw')) hx ((ho _ _).2 (Or.inl hx'))
  rw [this, hv] at hx'; exact lt_irrefl _ hx'

theorem base_U (hT : S.T (a 0) (a 1) (a 2)) : (base a).U.Nonempty :=
  ⟨a 0, by show base a (a 0) ≠ none; rw [base_a (a_inj hT)]; simp⟩

/-- the area as a function of the third corner is harmonic -/
theorem lap_Ar {c : V → V → ℝ} (hc : S.Wt c) {L : State V} (hL : L.U.Nonempty) (u v : V) {x : V} (hx : x ∉ L.U) :
    lap c (fun z => Ar (B c L) u v z) x = 0 := by
  have h : (fun z => Ar (B c L) u v z) = fun z =>
      ((B c L 0 u * B c L 1 v - B c L 1 u * B c L 0 v) * B c L 2 z +
        (B c L 2 u * B c L 0 v - B c L 0 u * B c L 2 v) * B c L 1 z) +
        (B c L 1 u * B c L 2 v - B c L 2 u * B c L 1 v) * B c L 0 z := by
    funext z; unfold Ar; ring
  rw [h, lap_add, lap_add, lap_mul, lap_mul, lap_mul, (B_spec hc hL 0).2 x hx, (B_spec hc hL 1).2 x hx,
    (B_spec hc hL 2).2 x hx]; ring

theorem Ar_self₁ {R : Type*} [CommRing R] (X : Fin 3 → V → R) (p q : V) : Ar X p q p = 0 := by unfold Ar; ring
theorem Ar_self₂ {R : Type*} [CommRing R] (X : Fin 3 → V → R) (p q : V) : Ar X p q q = 0 := by unfold Ar; ring

/-- the triangles on both sides of an edge have the same sign -/
theorem sign_adj (hT : S.T (a 0) (a 1) (a 2)) {c : V → V → ℝ} (hc : S.Wt c)
    (hne : ∀ x y z, InF S a x y z → Ar (B c (base a)) y x z ≠ 0) {u v w w' : V} (hi : Inn a u ∨ Inn a v)
    (h1 : S.T u v w) (h2 : S.T v u w') : 0 < Ar (B c (base a)) v u w ↔ 0 < Ar (B c (base a)) u v w' := by
  set X := B c (base a)
  have hH : ∀ u v x, Inn a x → lap c (fun z => Ar X u v z) x = 0 := fun u v x hx =>
    lap_Ar hc (base_U hT) u v (by show ¬(base a x ≠ none); rw [base_none hx]; simp)
  have n1 := hne u v w (InF.of_inn h1 (by tauto))
  have n2 := hne v u w' (InF.of_inn h2 (by tauto))
  -- no two of the same sign as functions
  have key : ∀ u v w w', Inn a u → S.T u v w → S.T v u w' → ¬(0 < Ar X u v w ∧ 0 < Ar X u v w') ∧
      ¬(Ar X u v w < 0 ∧ Ar X u v w' < 0) := by
    intro u v w w' hu h1 h2
    constructor
    · rintro ⟨h3, h4⟩
      exact no_fold hT hc (hH u v) hu h1 h2 (by simp only [Ar_self₁, Ar_self₂]) (by simpa only [Ar_self₁] using h3)
        (by simpa only [Ar_self₁] using h4)
    · rintro ⟨h3, h4⟩
      rw [← neg_pos, ← Ar_swap] at h3 h4
      exact no_fold hT hc (hH v u) hu h1 h2 (by simp only [Ar_self₁, Ar_self₂]) (by simpa only [Ar_self₂] using h3)
        (by simpa only [Ar_self₂] using h4)
  have hs := Ar_swap X u v w
  have hs' := Ar_swap X u v w'
  rcases hi with hu | hv
  · obtain ⟨k1, k2⟩ := key u v w w' hu h1 h2
    constructor
    · intro h; by_contra h'; exact k2 ⟨by linarith, lt_of_le_of_ne (not_lt.1 h') n2⟩
    · intro h; by_contra h'; exact k1 ⟨by linarith [lt_of_le_of_ne (not_lt.1 h') n1], h⟩
  · obtain ⟨k1, k2⟩ := key v u w' w hv h2 h1
    constructor
    · intro h; by_contra h'; exact k1 ⟨by linarith [lt_of_le_of_ne (not_lt.1 h') n2], h⟩
    · intro h; by_contra h'; exact k2 ⟨by linarith, lt_of_le_of_ne (not_lt.1 h') n1⟩

/-- if no inner triangle is flat, all are positive -/
theorem all_pos (hT : S.T (a 0) (a 1) (a 2)) {c : V → V → ℝ} (hc : S.Wt c)
    (hne : ∀ x y z, InF S a x y z → Ar (B c (base a)) y x z ≠ 0) :
    ∀ x y z, InF S a x y z → 0 < Ar (B c (base a)) y x z := by
  have hadj := @sign_adj V _ S a hT c hc hne
  have hinj := a_inj hT
  set X := B c (base a) with hX
  -- all inner triangles at one corner have the same sign
  have hloc : ∀ x y0 z0 y z, InF S a x y0 z0 → 0 < Ar X y0 x z0 → InF S a x y z → 0 < Ar X y x z := by
    intro x y0 z0 y z h0 hp0 h
    have harc : ∀ u v w, S.T x u v → S.T x v w → (Inn a x ∨ Inn a v) → (0 < Ar X u x v ↔ 0 < Ar X v x w) := by
      intro u v w h1 h2 hi
      have := hadj hi h2 (cyc' h1)
      rw [this, ← Ar_cyc X u x v]
    by_cases hx : Inn a x
    · refine S.link x {u | ∀ v, S.T x u v → 0 < Ar X u x v} ⟨y0, z0, ?_, h0.1⟩ ?_ y z h.1 z h.1
      · intro v hv; rw [← S.uniq h0.1 hv]; exact hp0
      · intro u v huv hu w hw; exact (harc u v w huv hw (Or.inl hx)).1 (hu v huv)
    · obtain ⟨i, rfl⟩ := not_inn hx
      have ho := outT hT i
      -- a set closed under going round, for each sign
      have hset : ∀ P : Prop, (∀ v, S.T (a i) (a (i + 2)) v → (0 < Ar X (a (i + 2)) (a i) v ↔ P)) →
          ∀ u v, InF S a (a i) u v → (0 < Ar X u (a i) v ↔ P) := by
        intro P hP u v huv
        have := S.link (a i) {u | u = a (i + 1) ∨ ∀ v, S.T (a i) u v → (0 < Ar X u (a i) v ↔ P)}
          ⟨a (i + 1), _, Or.inl rfl, ho⟩ ?_ u v huv.1
        · rcases this with h | h
          · subst h
            exact absurd ⟨i, rfl, rfl, S.uniq huv.1 ho⟩ huv.2
          · exact h v huv.1
        · intro u v huv hu
          rcases hu with rfl | hu
          · rw [S.uniq huv ho]; exact Or.inr hP
          · by_cases hv : v = a (i + 1)
            · exact Or.inl hv
            · by_cases hv2 : v = a (i + 2)
              · subst hv2; exact Or.inr hP
              · refine Or.inr fun w hw => ?_
                rw [← harc u v w huv hw (Or.inr ?_)]; exact hu v huv
                intro k hk
                rcases (by decide : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2) i k with rfl | rfl | rfl
                · exact irr₃ huv hk
                · exact hv hk
                · exact hv2 hk
      obtain ⟨v1, hv1⟩ : S.Adj (a i) (a (i + 2)) := ho.adj₃
      have hP := hset (0 < Ar X (a (i + 2)) (a i) v1) (fun v hv => by rw [S.uniq hv hv1])
      exact (hP y z h).2 ((hP y0 z0 h0).1 hp0)
  -- one positive triangle
  obtain ⟨w0, hw0, hT0⟩ := S.back hT
  have hf0 : InF S a (a 1) (a 0) w0 := by
    refine ⟨hT0, fun ⟨i, h1, h2, h3⟩ => ?_⟩
    rw [hinj.eq_iff] at h1 h2; subst h1; exact absurd h2 (by decide)
  have hp0 : 0 < Ar X (a 0) (a 1) w0 := by
    have hv : ∀ b i, X b (a i) = if i = b then 1 else 0 := fun b i => by
      rw [show X b (a i) = _ from (B_spec hc (base_U hT) b).1 (a i) (by
        show base a (a i) ≠ none; rw [base_a hinj]; simp)]
      simp [bd, base_a hinj]
    have h1 : Ar X (a 0) (a 1) w0 = X 2 w0 := by unfold Ar; rw [hv, hv, hv, hv, hv, hv]; simp
    have h2 : 0 ≤ X 2 w0 := by
      have := max_principle hc (base_U hT) (X := fun z => -1 * X 2 z) (m := 0)
        (fun x hx => by rw [lap_mul, (B_spec hc (base_U hT) 2).2 x hx, mul_zero])
        (fun x hx => by
          rw [show X 2 x = _ from (B_spec hc (base_U hT) 2).1 x hx]; unfold bd; split_ifs <;> norm_num) w0
      linarith
    rw [h1]; exact lt_of_le_of_ne h2 (h1 ▸ hne _ _ _ hf0).symm
  have := S.conn {x | ∀ y z, InF S a x y z → 0 < Ar X y x z}
    ⟨a 1, fun y z h => hloc _ _ _ _ _ hf0 hp0 h⟩ (fun x y z h hx => ?_)
  · exact fun x y z h => this x y z h
  · -- an inner triangle at the edge
    by_cases hin : InF S a x y z
    · have h1 := hx y z hin
      intro y' z' h'
      refine hloc y z x y' z' hin.cyc ?_ h'
      rw [← Ar_cyc X z y x]; exact h1
    · obtain ⟨w, hw, hyx⟩ := S.back h
      have hin' : InF S a y x w := by
        refine ⟨hyx, fun ⟨i, h1, h2, h3⟩ => hin ⟨h, ?_⟩⟩
        rintro ⟨j, h4, h5, h6⟩
        rw [h2, hinj.eq_iff] at h4; rw [h1, hinj.eq_iff] at h5; subst h4
        exact (by decide : ∀ i : Fin 3, i ≠ i + 1 + 1) _ h5
      have h1 := hx w y hin'.cyc
      intro y' z' h'
      refine hloc y x w y' z' hin' ?_ h'
      rw [← Ar_cyc X x y w, ← Ar_cyc X y w x]; exact h1

/-! ### Flat triangles can be avoided -/

noncomputable def mix (c c' : V → V → ℝ) (t : ℝ) (x y : V) : ℝ := (1 - t) * c x y + t * c' x y

theorem mix_wt {c c' : V → V → ℝ} (hc : S.Wt c) (hc' : S.Wt c') {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    S.Wt (mix c c' t) := by
  refine ⟨fun x y => by unfold mix; rw [hc.symm, hc'.symm], fun {x y} h => ?_, fun {x y} h => ?_⟩
  · unfold mix
    have := hc.pos h; have := hc'.pos h
    rcases h0.lt_or_eq with h2 | h2
    · have := mul_nonneg (sub_nonneg.2 h1) (hc.pos h).le; positivity
    · rw [← h2]; simpa using hc.pos h
  · unfold mix; rw [hc.zero h, hc'.zero h]; ring

noncomputable def matA (L : State V) (c : V → V → ℝ) : Matrix V V ℝ := fun x y =>
  if L x ≠ none then (if x = y then 1 else 0) else (if x = y then ∑ z, c x z else 0) - c x y

theorem matA_mulVec (L : State V) (c : V → V → ℝ) (X : V → ℝ) (x : V) :
    (matA L c).mulVec X x = if L x ≠ none then X x else lap c X x := by
  unfold Matrix.mulVec dotProduct matA lap
  by_cases h : L x ≠ none
  · simp only [if_pos h]; simp
  · simp only [if_neg h]
    simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, mul_sub, sum_mul]

open Polynomial in
theorem exists_poly {c c' : V → V → ℝ} (hc : S.Wt c) (hc' : S.Wt c') {L : State V} (hL : L.U.Nonempty)
    (p q r : V) : ∃ R Q : ℝ[X], ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Q.eval t ≠ 0 ∧
      R.eval t = Q.eval t * Ar (B (mix c c' t) L) p q r := by
  let P : Matrix V V ℝ[X] := fun x y => C (matA L c x y) + X * C (matA L c' x y - matA L c x y)
  have hP : ∀ t, P.map (evalRingHom t) = matA L (mix c c' t) := by
    intro t; ext x y
    show eval t (C (matA L c x y) + X * C (matA L c' x y - matA L c x y)) = matA L (mix c c' t) x y
    simp only [eval_add, eval_mul, eval_C, eval_X]
    unfold matA mix
    split_ifs <;> (try simp only [sum_add_distrib, ← mul_sum]) <;> ring
  let N : Fin 3 → V → ℝ[X] := fun b => P.adjugate.mulVec (fun x => C (bd L b x))
  refine ⟨Ar N p q r, P.det ^ 3, fun t h0 h1 => ?_⟩
  have hw := mix_wt hc hc' h0 h1
  have hdet : eval t P.det = (matA L (mix c c' t)).det := by
    rw [← hP t, ← coe_evalRingHom, RingHom.map_det]; rfl
  have hd0 : (matA L (mix c c' t)).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hv (harm_unique hw hL (Y := 0) (fun x hx => ?_) (fun x _ => by simp [lap]) (fun x hx => ?_))
    · have := congrFun hv' x; rw [matA_mulVec, if_neg (show ¬L x ≠ none from hx)] at this; exact this
    · have := congrFun hv' x; rw [matA_mulVec, if_pos (show L x ≠ none from hx)] at this; exact this
  have hN : ∀ b z, eval t (N b z) = (matA L (mix c c' t)).det * B (mix c c' t) L b z := by
    intro b z
    have h2 : (matA L (mix c c' t)).mulVec (B (mix c c' t) L b) = bd L b := by
      funext x; rw [matA_mulVec]
      split_ifs with hx
      · exact (B_spec hw hL b).1 x hx
      · rw [(B_spec hw hL b).2 x hx]; push Not at hx; simp [bd, hx]
    have h3 : eval t (N b z) = ((matA L (mix c c' t)).adjugate.mulVec (bd L b)) z := by
      rw [← hP t, show P.map (evalRingHom t) = (evalRingHom t).mapMatrix P from rfl, ← RingHom.map_adjugate]
      simp only [N, Matrix.mulVec, dotProduct, ← coe_evalRingHom, map_sum, map_mul]
      refine sum_congr rfl fun x _ => ?_
      simp [RingHom.mapMatrix_apply]
    rw [h3, ← h2, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  refine ⟨by rw [eval_pow, hdet]; exact pow_ne_zero _ hd0, ?_⟩
  rw [eval_pow, hdet]
  unfold Ar
  simp only [eval_add, eval_sub, eval_mul, hN]; ring

open Filter Topology Polynomial in
theorem segment {c c' : V → V → ℝ} (hc : S.Wt c) (hc' : S.Wt c') {L : State V} (hL : L.U.Nonempty) (p q r : V) :
    Tendsto (fun t => Ar (B (mix c c' t) L) p q r) (𝓝[>] 0) (𝓝 (Ar (B c L) p q r)) ∧
    (Ar (B c' L) p q r ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), Ar (B (mix c c' t) L) p q r ≠ 0) := by
  obtain ⟨R, Q, h⟩ := exists_poly hc hc' hL p q r
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t ∧ t ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ⟨ht.1.le, ht.2⟩
  have m0 : mix c c' 0 = c := by funext x y; simp [mix]
  have m1 : mix c c' 1 = c' := by funext x y; simp [mix]
  constructor
  · obtain ⟨h1, h2⟩ := h 0 le_rfl zero_le_one
    rw [m0] at h2
    have h3 : Tendsto (fun t => R.eval t / Q.eval t) (𝓝[>] 0) (𝓝 (R.eval 0 / Q.eval 0)) :=
      ((R.continuous.tendsto 0).div (Q.continuous.tendsto 0) h1).mono_left nhdsWithin_le_nhds
    rw [h2, mul_div_cancel_left₀ _ h1] at h3
    refine h3.congr' ?_
    filter_upwards [hev] with t ht
    obtain ⟨h4, h5⟩ := h t ht.1 ht.2
    rw [h5, mul_div_cancel_left₀ _ h4]
  · intro hne
    obtain ⟨h1, h2⟩ := h 1 zero_le_one le_rfl
    rw [m1] at h2
    have hR : R ≠ 0 := by
      rintro rfl; rw [eval_zero] at h2; exact mul_ne_zero h1 hne h2.symm
    have hfin : ({t | R.IsRoot t} \ {0} : Set ℝ).Finite := (Polynomial.finite_setOf_isRoot hR).subset Set.diff_subset
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ ({t | R.IsRoot t} \ {0} : Set ℝ)ᶜ :=
      nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds (by simp))
    filter_upwards [hev, h3, self_mem_nhdsWithin] with t ht h4 h5 h6
    refine h4 ⟨?_, ne_of_gt h5⟩
    show R.eval t = 0
    rw [(h t ht.1 ht.2).2, h6, mul_zero]

open Filter Topology in
/-- (7.1) for the drawing itself -/
theorem base_nonneg (hT : S.T (a 0) (a 1) (a 2))
    (hex : ∀ x y z, InF S a x y z → ∃ c, S.Wt c ∧ Ar (B c (base a)) y x z ≠ 0) {c : V → V → ℝ} (hc : S.Wt c)
    {x y z : V} (h : InF S a x y z) : 0 ≤ Ar (B c (base a)) y x z := by
  by_contra hneg
  push Not at hneg
  have key : ∀ F : Finset (V × V × V), ∃ c, S.Wt c ∧ Ar (B c (base a)) y x z < 0 ∧
      ∀ f ∈ F, InF S a f.1 f.2.1 f.2.2 → Ar (B c (base a)) f.2.1 f.1 f.2.2 ≠ 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨c, hc, hneg, by simp⟩
    | insert f F _ ih =>
      obtain ⟨c1, hc1, h1, h2⟩ := ih
      by_cases hf : InF S a f.1 f.2.1 f.2.2
      · obtain ⟨c2, hc2, h3⟩ := hex _ _ _ hf
        have hU := base_U hT
        have e1 := (segment hc1 hc2 hU y x z).1.eventually_lt_const h1
        have e2 := (segment hc1 hc2 hU f.2.1 f.1 f.2.2).2 h3
        have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ g ∈ F, InF S a g.1 g.2.1 g.2.2 →
            Ar (B (mix c1 c2 t) (base a)) g.2.1 g.1 g.2.2 ≠ 0 := by
          rw [Filter.eventually_all_finset]
          intro g hg
          by_cases hg' : InF S a g.1 g.2.1 g.2.2
          · filter_upwards [(segment hc1 hc2 hU g.2.1 g.1 g.2.2).1.eventually_ne (h2 g hg hg')] with t ht _ using ht
          · exact Eventually.of_forall fun t h => absurd h hg'
        have e4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t ∧ t ≤ 1 := by
          filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ⟨ht.1.le, ht.2⟩
        obtain ⟨t, t1, t2, t3, t4⟩ := (e1.and (e2.and (e3.and e4))).exists
        refine ⟨_, mix_wt hc1 hc2 t4.1 t4.2, t1, fun g hg hg' => ?_⟩
        rcases mem_insert.1 hg with rfl | hg
        · exact t2
        · exact t3 g hg hg'
      · refine ⟨c1, hc1, h1, fun g hg hg' => ?_⟩
        rcases mem_insert.1 hg with rfl | hg
        · exact absurd hg' hf
        · exact h2 g hg hg'
  obtain ⟨c1, hc1, h1, h2⟩ := key univ
  exact absurd (all_pos hT hc1 (fun x y z h => h2 (x, y, z) (mem_univ _) h) x y z h) (not_lt.2 h1.le)

/-- three different labels -/
def Three (L : State V) (x y z : V) : Prop := ∃ i j k, L x = some i ∧ L y = some j ∧ L z = some k ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k

theorem Ar_three {c : V → V → ℝ} (hc : S.Wt c) {L : State V} {x y z : V} (h : Three L x y z) :
    Ar (B c L) x y z = 1 ∨ Ar (B c L) x y z = -1 := by
  obtain ⟨i, j, k, hx, hy, hz, h1, h2, h3⟩ := h
  have hU : L.U.Nonempty := ⟨x, by show L x ≠ none; rw [hx]; simp⟩
  have hv : ∀ b x i, L x = some i → B c L b x = if i = b then 1 else 0 := fun b x i hx => by
    rw [(B_spec hc hU b).1 x (by show L x ≠ none; rw [hx]; simp)]; simp [bd, hx]
  unfold Ar
  simp only [hv _ _ _ hx, hv _ _ _ hy, hv _ _ _ hz]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

open Filter Topology in
/-- (7.1) for all labels -/
theorem area_nonneg (hT : S.T (a 0) (a 1) (a 2))
    (hex : ∀ x y z, InF S a x y z → ∃ c L, S.Wt c ∧ Linked S (base a) L ∧ Three L y x z) {c : V → V → ℝ} (hc : S.Wt c)
    {L : State V} (hL : Linked S (base a) L) {x y z : V} (h : InF S a x y z) : 0 ≤ Ar (B c L) y x z := by
  have hU := base_U hT
  have htend : ∀ {c L}, S.Wt c → Linked S (base a) L → ∀ x y z,
      Tendsto (fun M : ℝ => Ar (B (fun x y => c x y + M * tie S L x y) (base a)) y x z) atTop (𝓝 (Ar (B c L) y x z)) := by
    intro c L hc hL x y z
    have h := fun b z => tendsto_raise hc hL hU b z
    unfold Ar
    exact (((h 0 y).mul (((h 1 x).mul (h 2 z)).sub ((h 2 x).mul (h 1 z)))).sub
      ((h 1 y).mul (((h 0 x).mul (h 2 z)).sub ((h 2 x).mul (h 0 z))))).add
      ((h 2 y).mul (((h 0 x).mul (h 1 z)).sub ((h 1 x).mul (h 0 z))))
  have hex' : ∀ x y z, InF S a x y z → ∃ c, S.Wt c ∧ Ar (B c (base a)) y x z ≠ 0 := by
    intro x y z h
    obtain ⟨c, L, hc, hL, h3⟩ := hex x y z h
    have hne : Ar (B c L) y x z ≠ 0 := by rcases Ar_three hc h3 with h | h <;> rw [h] <;> norm_num
    obtain ⟨M, h1, h2⟩ := (((htend hc hL x y z).eventually_ne hne).and (eventually_ge_atTop 0)).exists
    exact ⟨_, raise_wt hc L h2, h1⟩
  refine ge_of_tendsto (htend hc hL x y z) ?_
  filter_upwards [eventually_ge_atTop 0] with M hM
  exact base_nonneg hT hex' (raise_wt hc L hM) h

/-- giving labels one after the other, with the loss -/
inductive Chain (S : Sphere V) (c : V → V → ℝ) (L0 : State V) : ℝ → State V → Prop
  | refl : Chain S c L0 1 L0
  | step {k : ℝ} {L : State V} (h : Chain S c L0 k L) {x y : V} {b : Fin 3} (hx : L x = none) (hy : L y = some b)
      (hxy : S.Adj x y) {φ : V → ℝ} (h1 : φ x = 1) (h0 : ∀ z, L z ≠ none → φ z = 0) :
      Chain S c L0 (k * (c x y / En c φ)) (Function.update L x (some b))

theorem Chain.linked {c : V → V → ℝ} {L0 L : State V} {k : ℝ} (h : Chain S c L0 k L) : Linked S L0 L := by
  induction h with
  | refl => exact Linked.refl _
  | step _ hx hy hxy _ _ ih => exact ih.step hx hy hxy

theorem Chain.nonneg {c : V → V → ℝ} (hc : S.Wt c) {L0 L : State V} {k : ℝ} (h : Chain S c L0 k L) : 0 ≤ k := by
  induction h with
  | refl => exact zero_le_one
  | step _ _ _ _ _ _ ih => exact mul_nonneg ih (div_nonneg (hc.nonneg _ _) (En_nonneg hc _))

/-- (7.3), the general part: the area is at least the loss. -/
theorem area_bound (hT : S.T (a 0) (a 1) (a 2)) {c : V → V → ℝ} (hc : S.Wt c)
    (hex : ∀ x y z, InF S a x y z → ∃ k L, Chain S c (base a) k L ∧ Three L y x z) {x y z : V} (h : InF S a x y z)
    {k : ℝ} {L : State V} (hk : Chain S c (base a) k L) (h3 : Three L y x z) : k ≤ Ar (B c (base a)) y x z := by
  have hnn := fun {c' : V → V → ℝ} (hc' : S.Wt c') {L} (hL : Linked S (base a) L) =>
    area_nonneg hT (fun x y z h => by
      obtain ⟨k, L, h1, h2⟩ := hex x y z h; exact ⟨c, L, hc, h1.linked, h2⟩) hc' hL h
  have key : ∀ {k L}, Chain S c (base a) k L → k * Ar (B c L) y x z ≤ Ar (B c (base a)) y x z := by
    intro k L hk
    induction hk with
    | refl => rw [one_mul]
    | step hk hx hy hxy h1 h0 ih =>
      refine le_trans ?_ ih
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_step hc hx hy hxy h1 h0 (fun c' hc' => hnn hc' hk.linked)
        (hnn hc (hk.linked.step hx hy hxy))) (hk.nonneg hc)
  have h4 := key hk
  have h5 := hnn hc hk.linked
  rcases Ar_three hc h3 with h6 | h6
  · rw [h6, mul_one] at h4; exact h4
  · rw [h6] at h5; norm_num at h5

end Sphere

end PolyhedraGrid
