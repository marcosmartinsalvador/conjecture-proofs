import conjectures.robot_wall_problem.Moves
import conjectures.robot_wall_problem.Weights

/-! From strips of height `H` to strips of height `κ H`. -/

namespace RobotWall

open Finset

variable {S : Scene}

/-- A strategy for every strip `[lo, hi]` and every target abscissa `e`. -/
abbrev Fam := (lo hi e : ℝ) → ℂ → Prog Bool

/-- The heights `Q` of a route that stays in the strip, and what it is charged, `g`. -/
structure Comp (S : Scene) (u lo hi x e : ℝ) (Q g : ℝ → ℝ) : Prop where
  mem : ∀ s, x ≤ s → s ≤ e → lo ≤ Q s ∧ Q s ≤ hi
  avoid : ∀ O ∈ S.obstacles, x ≤ O.left → O.left < e → ¬(O.bottom < Q O.left ∧ Q O.left < O.top)
  var : ∀ a b, x ≤ a → a ≤ b → b ≤ e → |Q b - Q a| ≤ g b - g a
  len : ∀ a b, x ≤ a → a ≤ b → b ≤ e → u * (b - a) ≤ g b - g a

lemma Comp.sub {u lo hi x e x' e' : ℝ} {Q g : ℝ → ℝ} (h : Comp S u lo hi x e Q g) (hx : x ≤ x')
    (he : e' ≤ e) : Comp S u lo hi x' e' Q g :=
  ⟨fun s h1 h2 => h.mem s (hx.trans h1) (h2.trans he),
    fun O hO h1 h2 => h.avoid O hO (hx.trans h1) (h2.trans_le he),
    fun a b h1 h2 h3 => h.var a b (hx.trans h1) h2 (h3.trans he),
    fun a b h1 h2 h3 => h.len a b (hx.trans h1) h2 (h3.trans he)⟩

lemma Comp.mono {u lo hi x e : ℝ} {Q g : ℝ → ℝ} (h : Comp S u lo hi x e Q g) {a b : ℝ}
    (h1 : x ≤ a) (h2 : a ≤ b) (h3 : b ≤ e) : g a ≤ g b := by
  linarith [abs_nonneg (Q b - Q a), h.var a b h1 h2 h3]

/-- The indicator of giving up. -/
def bad (b : Bool) (_ : ℂ) : ℝ := if b then 0 else 1

lemma bad_nonneg (b : Bool) (w : ℂ) : 0 ≤ bad b w := by unfold bad; split_ifs <;> norm_num
lemma bad_le (b : Bool) (w : ℂ) : bad b w ≤ 1 := by unfold bad; split_ifs <;> norm_num

lemma ex_bad_nonneg (P : Prog Bool) (z : ℂ) : 0 ≤ ex S P z bad := by
  have := ex_mono (S := S) (f := fun _ _ => 0) (g := bad) (sure_true P z)
    fun a w _ _ => bad_nonneg a w
  rwa [ex_const] at this

lemma ex_bad_le (P : Prog Bool) (z : ℂ) : ex S P z bad ≤ 1 := by
  have := ex_mono (S := S) (f := bad) (g := fun _ _ => 1) (sure_true P z)
    fun a w _ _ => bad_le a w
  rwa [ex_const] at this

/-- The guarantee of a family for strips of height at most `H` and windows of length at most `N`. -/
structure Good (F : Fam) (N u H B α : ℝ) : Prop where
  surely : ∀ (S : Scene) (lo hi e : ℝ) (z : ℂ), Ok S lo hi e z → hi - lo ≤ H → e ≤ z.re + N →
    sure S (F lo hi e z) z (Post S lo hi e z B)
  prob : ∀ (S : Scene) (lo hi e : ℝ) (z : ℂ), Ok S lo hi e z → hi - lo ≤ H → e ≤ z.re + N →
    ∀ Q g : ℝ → ℝ, Comp S u lo hi z.re e Q g →
      ex S (F lo hi e z) z bad ≤ α * (g e - g z.re) / H + 1 / 16

/-- The parameters of a step and what is known about them. -/
structure Par where
  F : Fam
  u : ℝ
  H : ℝ
  B : ℝ
  α : ℝ
  κ : ℕ
  K : ℕ
  good : Good F (2 ^ K) u H B α
  u0 : 0 ≤ u
  H0 : 0 < H
  B0 : 0 ≤ B
  α0 : 0 ≤ α
  κ1 : 1 ≤ κ

namespace Par

variable (P : Par)

/-- The number of cells. -/
def m : ℕ := 4 * P.κ + 1

/-- The distance between the centres of the cells. -/
noncomputable def h : ℝ := P.H / 4

lemma h0 : 0 < P.h := by have := P.H0; unfold h; positivity

/-- The lower end of cell `i`. -/
noncomputable def cl (lo hi : ℝ) (i : ℕ) : ℝ := min hi (max lo (lo + ((i : ℝ) - 2) * P.h))
/-- The upper end of cell `i`. -/
noncomputable def ch (lo hi : ℝ) (i : ℕ) : ℝ := min hi (lo + ((i : ℝ) + 2) * P.h)

lemma lo_le_cl {lo hi : ℝ} (hlh : lo ≤ hi) (i : ℕ) : lo ≤ P.cl lo hi i :=
  le_min hlh (le_max_left _ _)

lemma ch_le_hi (lo hi : ℝ) (i : ℕ) : P.ch lo hi i ≤ hi := min_le_left _ _

lemma cl_le_ch (lo hi : ℝ) (i : ℕ) : P.cl lo hi i ≤ P.ch lo hi i := by
  have := P.h0
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  refine min_le_min le_rfl (max_le ?_ ?_) <;> nlinarith

lemma ch_sub_cl {lo hi : ℝ} (i : ℕ) : P.ch lo hi i - P.cl lo hi i ≤ P.H := by
  have := P.h0
  have h4 : P.H = 4 * P.h := by unfold h; ring
  have h1 : P.ch lo hi i ≤ hi := min_le_left _ _
  have h2 : P.ch lo hi i ≤ lo + ((i : ℝ) + 2) * P.h := min_le_right _ _
  have h3 : lo + ((i : ℝ) - 2) * P.h ≤ max lo (lo + ((i : ℝ) - 2) * P.h) := le_max_right _ _
  rcases le_total hi (max lo (lo + ((i : ℝ) - 2) * P.h)) with h5 | h5
  · have : P.cl lo hi i = hi := min_eq_left h5
    linarith
  · have : P.cl lo hi i = max lo (lo + ((i : ℝ) - 2) * P.h) := min_eq_right h5
    linarith

/-- One round with cell `i`. -/
noncomputable def cell (lo hi e : ℝ) (i : ℕ) (z : ℂ) : Prog Bool :=
  open Classical in
  (goto (P.cl lo hi i) (P.ch lo hi i) e (2 ^ P.K) z).bind z fun _ w =>
    if w.re = e then .ret true else P.F (P.cl lo hi i) (P.ch lo hi i) e w

lemma gap_le {lo hi a b y : ℝ} (h1 : lo ≤ a) (h2 : a ≤ b) (h3 : b ≤ hi) (h4 : lo ≤ y)
    (h5 : y ≤ hi) : gap a b y ≤ hi - lo :=
  max_le (by linarith) (max_le (by linarith) (by linarith))

lemma goto_cell {lo hi e : ℝ} {z : ℂ} (hz : Ok S lo hi e z) (he : e ≤ z.re + 2 ^ P.K) (i : ℕ) :
    sure S (goto (P.cl lo hi i) (P.ch lo hi i) e (2 ^ P.K) z) z fun _ w c => Ok S lo hi e w ∧
      z.re ≤ w.re ∧ (w.re = e ∨ (P.cl lo hi i ≤ w.im ∧ w.im ≤ P.ch lo hi i)) ∧
      c ≤ w.re - z.re + (hi - lo) := by
  have hlh : lo ≤ hi := hz.lo.trans hz.hi
  refine sure_mono (goto_sure (P.lo_le_cl hlh i) (P.cl_le_ch lo hi i) (P.ch_le_hi lo hi i) _ z hz
    (by push_cast; linarith)) ?_
  rintro _ w c ⟨a1, a2, a3, a4⟩
  have := gap_le (P.lo_le_cl hlh i) (P.cl_le_ch lo hi i) (P.ch_le_hi lo hi i) hz.lo hz.hi
  exact ⟨a1, a2, a3, by linarith⟩

lemma cell_sure {lo hi e : ℝ} {z : ℂ} (hz : Ok S lo hi e z) (he : e ≤ z.re + 2 ^ P.K) (i : ℕ) :
    sure S (P.cell lo hi e i z) z (Post S lo hi e z (hi - lo + P.B)) := by
  have hlh : lo ≤ hi := hz.lo.trans hz.hi
  have hB := P.B0
  unfold cell
  rw [sure_bind]
  refine sure_mono (P.goto_cell hz he i) ?_
  rintro _ w c ⟨a1, a2, a3, a4⟩
  split_ifs with hw
  · exact ⟨a1.free, a2, a1.re, a1.lo, a1.hi, fun _ => hw, by linarith⟩
  · have a3 := a3.resolve_left hw
    refine sure_mono (P.good.surely S _ _ e w ⟨a1.free, a3.1, a3.2, a1.re⟩ (P.ch_sub_cl i)
      (by linarith)) ?_
    rintro b v d ⟨b1, b2, b3, b4, b5, b6, b7⟩
    exact ⟨b1, by linarith, b3, (P.lo_le_cl hlh i).trans b4, b5.trans (P.ch_le_hi lo hi i), b6,
      by linarith⟩

/-- A cell near the route is bad with small probability. -/
lemma cell_prob {lo hi e : ℝ} {z : ℂ} (hz : Ok S lo hi e z) (he : e ≤ z.re + 2 ^ P.K)
    {Q g : ℝ → ℝ} (hQ : Comp S P.u lo hi z.re e Q g) (i : ℕ)
    (hi' : tent ((Q z.re - lo) / P.h) i ≠ 0) :
    ex S (P.cell lo hi e i z) z bad ≤ (P.α + 1) * (g e - g z.re) / P.h + 1 / 16 := by
  have hh := P.h0
  have hα := P.α0
  have hH : P.H = 4 * P.h := by unfold h; ring
  have hg : 0 ≤ g e - g z.re := by linarith [hQ.mono le_rfl hz.re le_rfl]
  have hlh : lo ≤ hi := hz.lo.trans hz.hi
  rcases le_or_gt P.h (g e - g z.re) with hbig | hsmall
  · refine (ex_bad_le _ _).trans ?_
    have : 1 ≤ (g e - g z.re) / P.h := (one_le_div hh).2 hbig
    have h2 : 0 ≤ P.α * ((g e - g z.re) / P.h) := by positivity
    have h3 : (P.α + 1) * (g e - g z.re) / P.h =
      P.α * ((g e - g z.re) / P.h) + (g e - g z.re) / P.h := by ring
    linarith
  · have ht := tent_supp hi'
    have hcell : ∀ s, z.re ≤ s → s ≤ e → P.cl lo hi i ≤ Q s ∧ Q s ≤ P.ch lo hi i := by
      intro s h1 h2
      have hm := hQ.mem s h1 h2
      have hv := hQ.var z.re s le_rfl h1 h2
      have hv2 := hQ.mono h1 h2 le_rfl
      have hv3 : |Q s - Q z.re| < P.h := by linarith
      rw [abs_lt] at ht hv3
      have e1 : Q z.re = lo + (Q z.re - lo) / P.h * P.h := by field_simp; ring
      set t := (Q z.re - lo) / P.h
      constructor
      · refine (min_le_right _ _).trans (max_le hm.1 ?_)
        nlinarith
      · refine le_min hm.2 ?_
        nlinarith
    unfold cell
    rw [ex_bind]
    have key : ex S (goto (P.cl lo hi i) (P.ch lo hi i) e (2 ^ P.K) z) z
        (fun _ _ => (P.α + 1) * (g e - g z.re) / P.h + 1 / 16) =
        (P.α + 1) * (g e - g z.re) / P.h + 1 / 16 := ex_const _ _ _
    rw [← key]
    refine ex_mono (P.goto_cell hz he i) ?_
    rintro _ w c ⟨a1, a2, a3, a4⟩
    have hpos : 0 ≤ (P.α + 1) * (g e - g z.re) / P.h := by positivity
    split_ifs with hw
    · simp only [ex, bad, ite_true]; linarith
    · have a3 := a3.resolve_left hw
      have hc := hQ.sub a2 le_rfl
      refine (P.good.prob S _ _ e w ⟨a1.free, a3.1, a3.2, a1.re⟩ (P.ch_sub_cl i) (by linarith) Q g
        ⟨fun s h1 h2 => hcell s (a2.trans h1) h2, hc.avoid, hc.var, hc.len⟩).trans ?_
      have g1 : g e - g w.re ≤ g e - g z.re := by linarith [hQ.mono le_rfl a2 a1.re]
      have g2 : P.α * (g e - g w.re) / P.H ≤ (P.α + 1) * (g e - g z.re) / P.h := by
        have g0 : 0 ≤ g e - g w.re := by linarith [hQ.mono a2 a1.re le_rfl]
        calc P.α * (g e - g w.re) / P.H ≤ (P.α + 1) * (g e - g z.re) / P.H := by
              have := P.H0
              gcongr
              linarith
          _ ≤ (P.α + 1) * (g e - g z.re) / P.h := by
              apply div_le_div_of_nonneg_left (by positivity) hh
              linarith
      linarith

/-- The result of a traverse: remaining rounds and weights, or nothing if it gave up. -/
abbrev Res := Option (ℕ × W P.m)

/-- One round, and `rest` if it was bad. -/
noncomputable def body (lo hi e : ℝ) (rest : ℕ → W P.m → ℂ → Prog P.Res) (r : ℕ) (p : W P.m)
    (z : ℂ) : Prog P.Res :=
  open Classical in
  if e ≤ z.re then .ret (some (r, p)) else
    match r with
    | 0 => .ret none
    | r + 1 => .flip p fun i => (P.cell lo hi e i z).bind z fun b w =>
        if b then .ret (some (r, p)) else rest r (upd p i) w

/-- After a bad round in a window of length one. -/
noncomputable def rest0 (lo hi e : ℝ) (r : ℕ) (p : W P.m) (w : ℂ) : Prog P.Res :=
  (crawl lo hi e w).bind w fun b _ => .ret (if b then some (r, p) else none)

/-- One traverse after another. -/
noncomputable def rest1 (t1 t2 : ℕ → W P.m → ℂ → Prog P.Res) (r : ℕ) (p : W P.m) (w : ℂ) :
    Prog P.Res :=
  (t1 r p w).bind w fun o v => match o with
    | none => .ret none
    | some q => t2 q.1 q.2 v

/-- Cross a window of length at most `2 ^ k` that ends at `e`. -/
noncomputable def trav (lo hi : ℝ) : ℕ → ℝ → ℕ → W P.m → ℂ → Prog P.Res
  | 0, e => P.body lo hi e (P.rest0 lo hi e)
  | k + 1, e => P.body lo hi e (P.rest1 (trav lo hi k (e - 2 ^ k)) (trav lo hi k e))

/-- The surely bounded cost of a round. -/
noncomputable def c0 (lo hi : ℝ) : ℝ := 3 * (hi - lo) + P.B

/-- What is always true after a traverse that starts with `r` rounds; `x` is extra cost. -/
def TPost (S : Scene) (lo hi e : ℝ) (r : ℕ) (x : ℝ) (z : ℂ) (o : P.Res) (w : ℂ) (c : ℝ) : Prop :=
  Ok S lo hi (max e z.re) w ∧ z.re ≤ w.re ∧ match o with
    | none => c ≤ w.re - z.re + r * P.c0 lo hi + x
    | some q => e ≤ w.re ∧ q.1 ≤ r ∧ c ≤ w.re - z.re + ((r : ℝ) - q.1) * P.c0 lo hi + x

lemma body_sure {lo hi e : ℝ} {rest : ℕ → W P.m → ℂ → Prog P.Res} {z : ℂ}
    (hz : Ok S lo hi (max e z.re) z) (he : e ≤ z.re + 2 ^ P.K)
    (hrest : ∀ r p w, Ok S lo hi e w → z.re ≤ w.re →
      sure S (rest r p w) w (P.TPost S lo hi e r (2 * (hi - lo)) w)) (r : ℕ) (p : W P.m) :
    sure S (P.body lo hi e rest r p z) z (P.TPost S lo hi e r 0 z) := by
  have hlh : lo ≤ hi := hz.lo.trans hz.hi
  have hB := P.B0
  have hc0 : 0 ≤ P.c0 lo hi := by unfold c0; linarith
  unfold body
  split_ifs with h1
  · exact ⟨hz, le_rfl, h1, le_rfl, by simp⟩
  push Not at h1
  have hmax : max e z.re = e := max_eq_left h1.le
  rw [hmax] at hz
  cases r with
  | zero => exact ⟨by rw [hmax]; exact hz, le_rfl, by simp⟩
  | succ r =>
    intro i
    rw [sure_bind]
    refine sure_mono (P.cell_sure hz he i) ?_
    rintro b w c ⟨a1, a2, a3, a4, a5, a6, a7⟩
    split_ifs with hb
    · refine ⟨by rw [hmax]; exact ⟨a1, a4, a5, a3⟩, a2, (a6 hb).ge, Nat.le_succ r, ?_⟩
      simp only [c0]; push_cast; linarith
    · refine sure_mono (hrest r (upd p i) w ⟨a1, a4, a5, a3⟩ a2) ?_
      rintro o v d ⟨b1, b2, b3⟩
      rw [max_eq_left a3] at b1
      refine ⟨by rw [hmax]; exact b1, a2.trans b2, ?_⟩
      cases o with
      | none =>
        simp only [c0] at b3 ⊢; push_cast; linarith
      | some q =>
        refine ⟨b3.1, b3.2.1.trans (Nat.le_succ r), ?_⟩
        have := b3.2.2
        simp only [c0] at this ⊢; push_cast; linarith

lemma trav_sure {lo hi : ℝ} (k : ℕ) (hk : k ≤ P.K) (e : ℝ) (r : ℕ) (p : W P.m) (z : ℂ)
    (hz : Ok S lo hi (max e z.re) z) (he : e ≤ z.re + 2 ^ k) :
    sure S (P.trav lo hi k e r p z) z (P.TPost S lo hi e r 0 z) := by
  have hpow : ∀ j, j ≤ P.K → (2 : ℝ) ^ j ≤ 2 ^ P.K := fun j hj =>
    pow_le_pow_right₀ (by norm_num) hj
  have hlh : lo ≤ hi := hz.lo.trans hz.hi
  induction k generalizing e r p z with
  | zero =>
    refine P.body_sure hz (he.trans (by linarith [hpow 0 hk])) ?_ r p
    intro r p w hw _
    unfold rest0
    rw [sure_bind]
    refine sure_mono (crawl_sure hw) ?_
    rintro b v c ⟨a1, a2, a3, a4, a5, a6, a7⟩
    have hB := P.B0
    have hc0 : 0 ≤ P.c0 lo hi := by unfold c0; linarith
    refine ⟨by rw [max_eq_left hw.re]; exact ⟨a1, a4, a5, a3⟩, a2, ?_⟩
    cases b with
    | false =>
      have : 0 ≤ (r : ℝ) * P.c0 lo hi := by positivity
      simp; linarith
    | true => exact ⟨(a6 rfl).ge, le_rfl, by simp; linarith⟩
  | succ k ih =>
    refine P.body_sure hz (he.trans (by linarith [hpow (k + 1) hk])) ?_ r p
    intro r p w hw hzw
    unfold rest1
    rw [sure_bind]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hs : (2 : ℝ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    refine sure_mono (ih (by omega) (e - 2 ^ k) r p w
      ⟨hw.free, hw.lo, hw.hi, le_max_right _ _⟩ (by linarith)) ?_
    rintro o v c ⟨a1, a2, a3⟩
    have hv : v.re ≤ e := a1.re.trans (max_le (by linarith) hw.re)
    cases o with
    | none =>
      refine ⟨by rw [max_eq_left hw.re]; exact ⟨a1.free, a1.lo, a1.hi, hv⟩, a2, ?_⟩
      simp only [] at a3 ⊢; linarith
    | some q =>
      obtain ⟨b1, b2, b3⟩ := a3
      refine sure_mono (ih (by omega) e q.1 q.2 v
        ⟨a1.free, a1.lo, a1.hi, le_max_right _ _⟩ (by linarith)) ?_
      rintro o' v' c' ⟨d1, d2, d3⟩
      rw [max_eq_left hv] at d1
      refine ⟨by rw [max_eq_left hw.re]; exact d1, a2.trans d2, ?_⟩
      cases o' with
      | none => linarith
      | some q' =>
        obtain ⟨f1, f2, f3⟩ := d3
        exact ⟨f1, f2.trans b2, by linarith⟩

end Par

end RobotWall
