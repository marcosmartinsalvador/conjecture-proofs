import conjectures.steinitz_polynomial_grid.Sphere

/-! Section 7 of `PROOF.md`, the part that needs no sphere: harmonic functions for weights on the edges, the
one-step lemma (7.2), and what happens when weights grow. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V}

/-- positive symmetric weights on the edges -/
structure Wt (S : Sphere V) (c : V → V → ℝ) : Prop where
  symm : ∀ x y, c x y = c y x
  pos : ∀ {x y}, S.Adj x y → 0 < c x y
  zero : ∀ {x y}, ¬S.Adj x y → c x y = 0

theorem Wt.nonneg {c : V → V → ℝ} (h : S.Wt c) (x y : V) : 0 ≤ c x y := by
  by_cases hxy : S.Adj x y
  · exact (h.pos hxy).le
  · exact (h.zero hxy).ge

noncomputable def lap (c : V → V → ℝ) (X : V → ℝ) (x : V) : ℝ := ∑ y, c x y * (X x - X y)

noncomputable def En (c : V → V → ℝ) (X : V → ℝ) : ℝ := (∑ x, ∑ y, c x y * (X x - X y) ^ 2) / 2

theorem lap_sub (c : V → V → ℝ) (X Y : V → ℝ) (x : V) : lap c (fun z => X z - Y z) x = lap c X x - lap c Y x := by
  unfold lap; rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring

theorem lap_mul (c : V → V → ℝ) (k : ℝ) (Y : V → ℝ) (x : V) : lap c (fun z => k * Y z) x = k * lap c Y x := by
  unfold lap; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

theorem lap_add (c : V → V → ℝ) (X Y : V → ℝ) (x : V) : lap c (fun z => X z + Y z) x = lap c X x + lap c Y x := by
  unfold lap; rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring

theorem max_principle {c : V → V → ℝ} (hc : S.Wt c) {U : Set V} (hU : U.Nonempty) {X : V → ℝ}
    (hX : ∀ x, x ∉ U → lap c X x = 0) {m : ℝ} (hm : ∀ x ∈ U, X x ≤ m) (x : V) : X x ≤ m := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨x0, -, h0⟩ := exists_max_image univ X ⟨u, mem_univ u⟩
  refine (h0 x (mem_univ x)).trans ?_
  by_contra hcon
  push Not at hcon
  have := S.conn {x | X x = X x0} ⟨x0, rfl⟩ (fun x y z h hx => by
    have hx : X x = X x0 := hx
    have hxU : x ∉ U := fun h => by linarith [hm x h]
    have hs := (sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hc.nonneg x y)
      (sub_nonneg.2 (hx ▸ h0 y (mem_univ y))))).1 (hX x hxU) y (mem_univ y)
    have := (mul_eq_zero.1 hs).resolve_left (hc.pos h.adj).ne'
    show X y = X x0
    linarith) u
  have : X u = X x0 := this
  linarith [hm u hu]

theorem harm_unique {c : V → V → ℝ} (hc : S.Wt c) {U : Set V} (hU : U.Nonempty) {X Y : V → ℝ}
    (hX : ∀ x, x ∉ U → lap c X x = 0) (hY : ∀ x, x ∉ U → lap c Y x = 0) (h : ∀ x ∈ U, X x = Y x) : X = Y := by
  funext x
  have h1 := max_principle hc hU (X := fun z => X z - Y z) (m := 0)
    (fun x hx => by rw [lap_sub, hX x hx, hY x hx, sub_zero]) (fun x hx => by simp [h x hx]) x
  have h2 := max_principle hc hU (X := fun z => Y z - X z) (m := 0)
    (fun x hx => by rw [lap_sub, hX x hx, hY x hx, sub_zero]) (fun x hx => by simp [h x hx]) x
  linarith

theorem harm_exists {c : V → V → ℝ} (hc : S.Wt c) {U : Set V} (hU : U.Nonempty) (g : V → ℝ) :
    ∃ X : V → ℝ, (∀ x ∈ U, X x = g x) ∧ ∀ x, x ∉ U → lap c X x = 0 := by
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun X x => if x ∈ U then X x else lap c X x
      map_add' := fun X Y => by
        funext x; by_cases hx : x ∈ U
        · simp [hx]
        · simp only [hx, if_false, Pi.add_apply]; exact lap_add c X Y x
      map_smul' := fun k X => by
        funext x; by_cases hx : x ∈ U
        · simp [hx]
        · simp only [hx, if_false, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact lap_mul c k X x }
  have hT : Function.Injective T := by
    intro X Y h
    have hx := fun x => congrFun h x
    refine sub_eq_zero.1 ?_
    have h0 : ∀ x, (if x ∈ U then (X - Y) x else lap c (X - Y) x) = 0 := by
      intro x
      have := congrFun (show T (X - Y) = 0 by rw [map_sub, h, sub_self]) x
      exact this
    refine harm_unique hc hU (Y := 0) (fun x hx => by simpa [hx] using h0 x) (fun x _ => by simp [lap]) (fun x hx => by
      simpa [hx] using h0 x)
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective.1 hT) (fun x => if x ∈ U then g x else 0)
  refine ⟨X, fun x hx => ?_, fun x hx => ?_⟩
  · have := congrFun hX x; simpa [T, hx] using this
  · have := congrFun hX x; simpa [T, hx] using this

/-- some corners have a label: they are tied to one of the three outer corners -/
abbrev State (V : Type) := V → Option (Fin 3)

def State.U (L : State V) : Set V := {x | L x ≠ none}

noncomputable def bd (L : State V) (b : Fin 3) (x : V) : ℝ := if L x = some b then 1 else 0

/-- the three coordinates of the drawing -/
noncomputable def B (c : V → V → ℝ) (L : State V) (b : Fin 3) : V → ℝ :=
  if h : ∃ X : V → ℝ, (∀ x ∈ L.U, X x = bd L b x) ∧ ∀ x, x ∉ L.U → lap c X x = 0 then h.choose else 0

theorem B_spec {c : V → V → ℝ} (hc : S.Wt c) {L : State V} (hL : L.U.Nonempty) (b : Fin 3) :
    (∀ x ∈ L.U, B c L b x = bd L b x) ∧ ∀ x, x ∉ L.U → lap c (B c L b) x = 0 := by
  unfold B; rw [dif_pos (harm_exists hc hL _)]; exact (harm_exists hc hL (bd L b)).choose_spec

theorem B_eq {c : V → V → ℝ} (hc : S.Wt c) {L : State V} (hL : L.U.Nonempty) {b : Fin 3} {X : V → ℝ}
    (h1 : ∀ x ∈ L.U, X x = bd L b x) (h2 : ∀ x, x ∉ L.U → lap c X x = 0) : X = B c L b :=
  harm_unique hc hL h2 (B_spec hc hL b).2 fun x hx => by rw [h1 x hx, (B_spec hc hL b).1 x hx]

/-- twice the area of a triangle, in the three coordinates -/
def Ar {R : Type*} [CommRing R] (X : Fin 3 → V → R) (p q r : V) : R :=
  X 0 p * (X 1 q * X 2 r - X 2 q * X 1 r) - X 1 p * (X 0 q * X 2 r - X 2 q * X 0 r) +
    X 2 p * (X 0 q * X 1 r - X 1 q * X 0 r)

/-! ### Energy -/

theorem sum_by_parts {c : V → V → ℝ} (hc : ∀ x y, c x y = c y x) (X Y : V → ℝ) :
    (∑ x, ∑ y, c x y * ((X x - X y) * (Y x - Y y))) / 2 = ∑ x, X x * lap c Y x := by
  have h1 : ∑ x, ∑ y, c x y * (X y * (Y x - Y y)) = -∑ x, ∑ y, c x y * (X x * (Y x - Y y)) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by rw [hc y x]; ring
  have h2 : ∑ x, ∑ y, c x y * ((X x - X y) * (Y x - Y y)) =
      ∑ x, ∑ y, c x y * (X x * (Y x - Y y)) - ∑ x, ∑ y, c x y * (X y * (Y x - Y y)) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  have h3 : ∑ x, X x * lap c Y x = ∑ x, ∑ y, c x y * (X x * (Y x - Y y)) := by
    refine sum_congr rfl fun x _ => ?_
    unfold lap; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [h2, h1, h3]; ring

theorem En_nonneg {c : V → V → ℝ} (hc : S.Wt c) (X : V → ℝ) : 0 ≤ En c X :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hc.nonneg x y) (sq_nonneg _)) two_pos.le

theorem En_eq {c : V → V → ℝ} (hc : S.Wt c) (X : V → ℝ) : En c X = ∑ x, X x * lap c X x := by
  rw [← sum_by_parts hc.symm]; unfold En; congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- a harmonic function has least energy -/
theorem dirichlet {c : V → V → ℝ} (hc : S.Wt c) {U : Set V} {X Y : V → ℝ} (hX : ∀ x, x ∉ U → lap c X x = 0)
    (h : ∀ x ∈ U, X x = Y x) : En c X ≤ En c Y := by
  have h1 : En c Y = En c X + En c (fun x => Y x - X x) +
      2 * ((∑ x, ∑ y, c x y * (((Y x - X x) - (Y y - X y)) * (X x - X y))) / 2) := by
    unfold En
    rw [mul_div_cancel₀ _ (two_ne_zero), ← add_div, ← sum_add_distrib, div_add' _ _ _ two_ne_zero]
    congr 1
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [sum_by_parts hc.symm (fun x => Y x - X x) X] at h1
  have h2 : ∑ x, (Y x - X x) * lap c X x = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ U
    · rw [h x hx, sub_self, zero_mul]
    · rw [hX x hx, mul_zero]
  have := En_nonneg hc (fun x => Y x - X x)
  rw [h2] at h1; linarith

theorem edge_le_En {c : V → V → ℝ} (hc : S.Wt c) (X : V → ℝ) {x y : V} (hxy : x ≠ y) :
    c x y * (X x - X y) ^ 2 ≤ En c X := by
  have h0 : ∀ x y, 0 ≤ c x y * (X x - X y) ^ 2 := fun x y => mul_nonneg (hc.nonneg x y) (sq_nonneg _)
  have h1 : ∑ z, c x z * (X x - X z) ^ 2 + ∑ z, c y z * (X y - X z) ^ 2 ≤
      ∑ x, ∑ z, c x z * (X x - X z) ^ 2 := by
    have := sum_le_sum_of_subset_of_nonneg (subset_univ ({x, y} : Finset V))
      (f := fun x => ∑ z, c x z * (X x - X z) ^ 2) (fun x _ _ => sum_nonneg fun z _ => h0 x z)
    rwa [sum_pair hxy] at this
  have h2 := single_le_sum (f := fun z => c x z * (X x - X z) ^ 2) (fun z _ => h0 x z) (mem_univ y)
  have h3 := single_le_sum (f := fun z => c y z * (X y - X z) ^ 2) (fun z _ => h0 y z) (mem_univ x)
  have h4 : c y x * (X y - X x) ^ 2 = c x y * (X x - X y) ^ 2 := by rw [hc.symm y x]; ring
  unfold En; linarith

/-! ### One step -/

/-- change the weight of one edge -/
noncomputable def setW (c : V → V → ℝ) (x y : V) (s : ℝ) (u v : V) : ℝ :=
  if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then s else c u v

theorem setW_wt {c : V → V → ℝ} (hc : S.Wt c) {x y : V} (hxy : S.Adj x y) {s : ℝ} (hs : 0 < s) :
    S.Wt (setW c x y s) := by
  refine ⟨fun u v => ?_, fun {u v} h => ?_, fun {u v} h => ?_⟩
  · unfold setW; rw [hc.symm u v]
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto)]
  · unfold setW; split_ifs
    · exact hs
    · exact hc.pos h
  · unfold setW; rw [if_neg, hc.zero h]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h hxy
    · exact h hxy.symm

theorem lap_setW_other (c : V → V → ℝ) {x y z : V} (hx : z ≠ x) (hy : z ≠ y) (s : ℝ) (X : V → ℝ) :
    lap (setW c x y s) X z = lap c X z := by
  unfold lap setW; exact sum_congr rfl fun v _ => by rw [if_neg (by tauto)]

theorem lap_setW_at (c : V → V → ℝ) {x y : V} (hxy : x ≠ y) (s : ℝ) (X : V → ℝ) :
    lap (setW c x y s) X x = lap (setW c x y 0) X x + s * (X x - X y) := by
  have : ∑ v, (setW c x y s x v - setW c x y 0 x v) * (X x - X v) = s * (X x - X y) := by
    rw [sum_eq_single y]
    · simp [setW]
    · intro v _ hv
      have : ¬((x = x ∧ v = y) ∨ (x = y ∧ v = x)) := by tauto
      unfold setW; rw [if_neg this, if_neg this, sub_self, zero_mul]
    · simp
  rw [← this]; unfold lap; rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring

theorem setW_self {c : V → V → ℝ} (hc : S.Wt c) (x y : V) : setW c x y (c x y) = c := by
  funext u v; unfold setW; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hc.symm _ _
  · rfl

/-- (7.2): giving `x` the label of its neighbour `y` does not make the area much larger. -/
theorem one_step {c : V → V → ℝ} (hc : S.Wt c) {L : State V} {x y : V} {b : Fin 3} (hx : L x = none)
    (hy : L y = some b) (hxy : S.Adj x y) {φ : V → ℝ} (h1 : φ x = 1) (h0 : ∀ z, L z ≠ none → φ z = 0) {p q r : V}
    (hpos : ∀ c, S.Wt c → 0 ≤ Ar (B c L) p q r) (hpos' : 0 ≤ Ar (B c (Function.update L x (some b))) p q r) :
    c x y / En c φ * Ar (B c (Function.update L x (some b))) p q r ≤ Ar (B c L) p q r := by
  set L' : State V := Function.update L x (some b) with hL'
  have hyx := hxy.ne.symm
  have hLU : L.U.Nonempty := ⟨y, by simp [State.U, hy]⟩
  have hLU' : L'.U.Nonempty := ⟨x, by simp [State.U, hL']⟩
  have hL'x : L' x = some b := by simp [hL']
  have hL'o : ∀ z, z ≠ x → L' z = L z := fun z hz => by simp [hL', hz]
  have hU' : ∀ z, z ∉ L'.U → z ∉ L.U ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have hzx : z ≠ x := fun h => hz (by simp [State.U, h, hL'x])
    refine ⟨fun h => hz (by simpa [State.U, hL'o z hzx] using h), hzx, ?_⟩
    rintro rfl; exact hz (by simp [State.U, hL'o z hzx, hy])
  obtain ⟨h, hh1, hh2⟩ := harm_exists hc hLU' (fun z => if z = x then 1 else 0)
  have hhx : h x = 1 := by rw [hh1 x (by simp [State.U, hL'x])]; simp
  have hh0 : ∀ z, z ≠ x → L z ≠ none → h z = 0 := fun z hz hLz => by
    rw [hh1 z (by simpa [State.U, hL'o z hz] using hLz), if_neg hz]
  have hhy : h y = 0 := hh0 y hyx (by simp [hy])
  have hhle : ∀ z, h z ≤ 1 := max_principle hc hLU' hh2 fun z hz => by
    rw [hh1 z hz]; split_ifs <;> norm_num
  set X' := B c L' with hX'
  have hB' := B_spec hc hLU'
  set G := lap (setW c x y 0) h x with hG
  let F : Fin 3 → ℝ := fun j => lap (setW c x y 0) (X' j) x
  have hG0 : 0 ≤ G := by
    refine sum_nonneg fun z _ => mul_nonneg ?_ (by rw [hhx]; linarith [hhle z])
    unfold setW; split_ifs
    · exact le_rfl
    · exact hc.nonneg _ _
  -- the drawing for any weight of the edge
  have hform : ∀ s, 0 < s → ∀ j, B (setW c x y s) L j = fun z => X' j z + (-(1 / (G + s))) * (F j * h z) := by
    intro s hs j
    have hcs := setW_wt hc hxy hs
    have hs' := B_spec hcs hLU j
    have hXx : X' j x = bd L' j x := (hB' j).1 x (by simp [State.U, hL'x])
    have hXy : X' j y = bd L' j y := (hB' j).1 y (by simp [State.U, hL'o y hyx, hy])
    have hXxy : X' j x = X' j y := by rw [hXx, hXy]; simp [bd, hL'x, hL'o y hyx, hy]
    set β := B (setW c x y s) L j x - X' j x with hβ
    have e : B (setW c x y s) L j = fun z => X' j z + β * h z := by
      refine harm_unique hcs hLU' (fun z hz => hs'.2 z (hU' z hz).1) (fun z hz => ?_) (fun z hz => ?_)
      · obtain ⟨h1, h2, h3⟩ := hU' z hz
        rw [lap_setW_other c h2 h3, lap_add, lap_mul, (hB' j).2 z hz, hh2 z hz]; ring
      · by_cases hzx : z = x
        · subst hzx; rw [hhx, hβ]; ring
        · have hz' : L z ≠ none := by simpa [State.U, hL'o z hzx] using hz
          rw [hs'.1 z hz', hh0 z hzx hz', show X' j z = _ from (hB' j).1 z hz]; simp [bd, hL'o z hzx]
    have hflux := hs'.2 x (by simp [State.U, hx])
    rw [e, lap_add, lap_mul, lap_setW_at c hxy.ne s (X' j), lap_setW_at c hxy.ne s h, hXxy, sub_self, mul_zero, add_zero, hhx,
      hhy, sub_zero, mul_one] at hflux
    have hβ2 : β = -(1 / (G + s)) * F j := by
      have : G + s ≠ 0 := by positivity
      field_simp
      change F j + β * (G + s) = 0 at hflux
      linarith
    rw [e, hβ2]; funext z; ring
  set K := Ar (fun j z => X' j z + 1 * (F j * h z)) p q r - Ar X' p q r with hK
  have hlin : ∀ l : ℝ, Ar (fun j z => X' j z + l * (F j * h z)) p q r = Ar X' p q r + l * K := by
    intro l; rw [hK]; unfold Ar; ring
  have hAr : ∀ s, 0 < s → Ar (B (setW c x y s) L) p q r = Ar X' p q r - K / (G + s) := by
    intro s hs
    rw [show B (setW c x y s) L = _ from funext (hform s hs), hlin]; ring
  have hKs : ∀ s, 0 < s → K ≤ (G + s) * Ar X' p q r := by
    intro s hs
    have h2 := hpos _ (setW_wt hc hxy hs)
    rw [hAr s hs] at h2
    have h3 : K / (G + s) ≤ Ar X' p q r := by linarith
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  have hKG : K ≤ G * Ar X' p q r := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h2 := hKs (ε / (Ar X' p q r + 1)) (by positivity)
    have h3 : ε / (Ar X' p q r + 1) * Ar X' p q r ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hce := hc.pos hxy
  have h5 := hAr _ hce
  rw [setW_self hc] at h5
  -- the energy
  have h6 : lap c h x = G + c x y := by
    have := lap_setW_at c hxy.ne (c x y) h
    rw [setW_self hc, hhx, hhy] at this; rw [this]; ring
  have h7 : En c h = lap c h x := by
    rw [En_eq hc, sum_eq_single x, hhx, one_mul]
    · intro z _ hz
      by_cases hz' : L z = none
      · rw [hh2 z (by simp [State.U, hL'o z hz, hz']), mul_zero]
      · rw [hh0 z hz hz', zero_mul]
    · simp
  have h8 : En c h ≤ En c φ := dirichlet hc hh2 fun z hz => by
    by_cases hzx : z = x
    · rw [hzx, hhx, h1]
    · have hz' : L z ≠ none := by simpa [State.U, hL'o z hzx] using hz
      rw [hh0 z hzx hz', h0 z hz']
  have h9 : 0 < G + c x y := by positivity
  calc c x y / En c φ * Ar X' p q r ≤ c x y / (G + c x y) * Ar X' p q r := by
        refine mul_le_mul_of_nonneg_right ?_ hpos'
        exact div_le_div_of_nonneg_left hce.le h9 (by linarith)
    _ = Ar X' p q r - G * Ar X' p q r / (G + c x y) := by field_simp; ring
    _ ≤ Ar X' p q r - K / (G + c x y) := by
        have := div_le_div_of_nonneg_right hKG h9.le
        linarith
    _ = _ := h5.symm

/-! ### Growing weights -/

/-- the edges between corners with the same label -/
noncomputable def tie (S : Sphere V) (L : State V) (x y : V) : ℝ := if S.Adj x y ∧ L x = L y ∧ L x ≠ none then 1 else 0

/-- every label is carried along edges from the first state -/
def Linked (S : Sphere V) (L0 L : State V) : Prop := (∀ x, L0 x ≠ none → L x = L0 x) ∧
  ∀ x b, L x = some b → ∃ a, L0 a = some b ∧ Relation.ReflTransGen (fun y z => S.Adj y z ∧ L y = some b ∧ L z = some b) a x

theorem Linked.refl (L : State V) : Linked S L L :=
  ⟨fun _ _ => rfl, fun x _ h => ⟨x, h, .refl⟩⟩

theorem Linked.step {L0 L : State V} (h : Linked S L0 L) {x y : V} {b : Fin 3} (hx : L x = none)
    (hy : L y = some b) (hxy : S.Adj x y) : Linked S L0 (Function.update L x (some b)) := by
  have ho : ∀ z d, L z = some d → Function.update L x (some b) z = some d := fun z d hz => by
    rw [Function.update_of_ne, hz]; rintro rfl; rw [hx] at hz; cases hz
  constructor
  · intro z hz
    have := h.1 z hz
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hz
    rw [hd] at this ⊢; exact ho z d this
  · intro z d hz
    have key : ∀ z d, L z = some d → ∃ a, L0 a = some d ∧ Relation.ReflTransGen (fun y z => S.Adj y z ∧
        Function.update L x (some b) y = some d ∧ Function.update L x (some b) z = some d) a z := by
      intro z d hz
      obtain ⟨a, ha, hr⟩ := h.2 z d hz
      exact ⟨a, ha, Relation.ReflTransGen.mono (fun u v huv => ⟨huv.1, ho _ _ huv.2.1, ho _ _ huv.2.2⟩) _ _ hr⟩
    by_cases hzx : z = x
    · subst hzx
      rw [Function.update_self] at hz; cases hz
      obtain ⟨a, ha, hr⟩ := key y b hy
      exact ⟨a, ha, hr.tail ⟨hxy.symm, ho _ _ hy, Function.update_self ..⟩⟩
    · rw [Function.update_of_ne hzx] at hz; exact key z d hz

theorem raise_wt {c : V → V → ℝ} (hc : S.Wt c) (L : State V) {M : ℝ} (hM : 0 ≤ M) :
    S.Wt (fun x y => c x y + M * tie S L x y) := by
  have h0 : ∀ x y, 0 ≤ tie S L x y := fun x y => by unfold tie; split_ifs <;> norm_num
  refine ⟨fun x y => ?_, fun {x y} h => ?_, fun {x y} h => ?_⟩
  · show c x y + M * tie S L x y = c y x + M * tie S L y x
    have : tie S L x y = tie S L y x := by
      unfold tie; congr 1; apply propext
      exact ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
    rw [this, hc.symm]
  · have := hc.pos h; have := mul_nonneg hM (h0 x y); positivity
  · show c x y + M * tie S L x y = 0
    rw [hc.zero h, tie, if_neg (by tauto)]; ring

open Filter Topology in
/-- when the edges inside the labels get large weights, the drawing tends to the one with the labels -/
theorem tendsto_raise {c : V → V → ℝ} (hc : S.Wt c) {L0 L : State V} (h : Linked S L0 L) (h0 : L0.U.Nonempty)
    (b : Fin 3) (z : V) :
    Tendsto (fun M : ℝ => B (fun x y => c x y + M * tie S L x y) L0 b z) atTop (𝓝 (B c L b z)) := by
  set cM := fun (M : ℝ) x y => c x y + M * tie S L x y with hcM
  have hw : ∀ {M}, 0 ≤ M → S.Wt (cM M) := fun hM => raise_wt hc L hM
  have hU : L.U.Nonempty := by
    obtain ⟨a, ha⟩ := h0; refine ⟨a, ?_⟩
    have ha' : L0 a ≠ none := ha
    show L a ≠ none; rw [h.1 a ha']; exact ha'
  have hen : ∀ {M}, 0 ≤ M → En (cM M) (B (cM M) L0 b) ≤ En c (bd L b) := by
    intro M hM
    refine (dirichlet (hw hM) (B_spec (hw hM) h0 b).2 (Y := bd L b) fun x hx => ?_).trans (le_of_eq ?_)
    · rw [(B_spec (hw hM) h0 b).1 x hx]; unfold bd; rw [h.1 x hx]
    · unfold En; congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [hcM, tie]
      split_ifs with ht
      · unfold bd; rw [ht.2.1]; ring
      · ring
  have hedge : ∀ x y, S.Adj x y → L x = L y → L x ≠ none →
      Tendsto (fun M : ℝ => B (cM M) L0 b x - B (cM M) L0 b y) atTop (𝓝 0) := by
    intro x y hxy hl hn
    have hE0 := En_nonneg hc (bd L b)
    have h1 : ∀ᶠ M : ℝ in atTop, |B (cM M) L0 b x - B (cM M) L0 b y| ≤ Real.sqrt (En c (bd L b) / M) := by
      filter_upwards [eventually_gt_atTop 0] with M hM
      refine Real.abs_le_sqrt ?_
      rw [le_div_iff₀ hM]
      have h2 := (edge_le_En (hw hM.le) (B (cM M) L0 b) hxy.ne).trans (hen hM.le)
      have h3 : cM M x y = c x y + M := by simp [hcM, tie, hxy, hl, hl ▸ hn]
      rw [h3] at h2
      have := mul_nonneg (hc.nonneg x y) (sq_nonneg (B (cM M) L0 b x - B (cM M) L0 b y))
      nlinarith
    have h2 : Tendsto (fun M : ℝ => Real.sqrt (En c (bd L b) / M)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := En c (bd L b)).div_atTop tendsto_id)
      simpa [Function.comp_def] using this
    exact squeeze_zero_norm' (by simpa using h1) h2
  have hlab : ∀ x, L x ≠ none → Tendsto (fun M : ℝ => B (cM M) L0 b x) atTop (𝓝 (bd L b x)) := by
    intro x hx
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨a, ha, hr⟩ := h.2 x d hd
    have ha' : L0 a ≠ none := by rw [ha]; simp
    have hdx : bd L b x = bd L b a := by unfold bd; rw [hd, h.1 a ha', ha]
    rw [hdx]; clear hd hdx hx
    induction hr with
    | refl =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M hM
      rw [(B_spec (hw hM) h0 b).1 a ha']; unfold bd; rw [h.1 a ha']
    | tail _ huv ih =>
      have := ih.sub (hedge _ _ huv.1 (by rw [huv.2.1, huv.2.2]) (by rw [huv.2.1]; simp))
      simpa using this
  -- everywhere
  have hsum : Tendsto (fun M : ℝ => ∑ x, if L x = none then 0 else |B (cM M) L0 b x - bd L b x|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ x : V, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun x _ => ?_
    by_cases hx : L x = none
    · simp [hx]
    · simp only [if_neg hx]
      have := ((hlab x hx).sub_const (bd L b x)).abs; simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum
  filter_upwards [eventually_ge_atTop 0] with M hM
  have hs := B_spec hc hU b
  have hs0 := B_spec (hw hM) h0 b
  have hlapM : ∀ x, x ∉ L.U → lap c (B (cM M) L0 b) x = 0 := by
    intro x hx
    have hx' : L x = none := by simpa [State.U] using hx
    rw [← hs0.2 x (fun h2 => by
      have h2 : L0 x ≠ none := h2
      have := h.1 x h2; rw [hx'] at this; exact h2 this.symm)]
    unfold lap; refine sum_congr rfl fun y _ => ?_
    simp [hcM, tie, hx']
  have hle : ∀ x, L x ≠ none → |B (cM M) L0 b x - bd L b x| ≤ ∑ x, if L x = none then 0 else |B (cM M) L0 b x - bd L b x| := by
    intro x hx
    have := single_le_sum (f := fun x => if L x = none then 0 else |B (cM M) L0 b x - bd L b x|)
      (fun x _ => by split_ifs <;> positivity) (mem_univ x)
    simpa [hx] using this
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := max_principle hc hU (X := fun x => B c L b x - B (cM M) L0 b x)
      (fun x hx => by rw [lap_sub, hs.2 x hx, hlapM x hx, sub_zero]) (fun x hx => by
        have h2 := hle x hx
        rw [hs.1 x hx]; rw [abs_le] at h2; linarith [h2.1]) z
    linarith
  · exact max_principle hc hU (X := fun x => B (cM M) L0 b x - B c L b x)
      (fun x hx => by rw [lap_sub, hs.2 x hx, hlapM x hx, sub_zero]) (fun x hx => by
        have h2 := hle x hx
        rw [hs.1 x hx]; rw [abs_le] at h2; linarith [h2.2]) z

end Sphere

end PolyhedraGrid
