import conjectures.outerthickness_complete_graphs.GenNC

/-!
# Theorem A, generic

A strict solution of size `m` is given in "item form" (`SolA`): for every letter `X < 3` a set
of items `t` (those with `valid X t`), each with a class `cls`, a kind `kd` (0 tripod, 1 ear,
2 middle ear), a corner `cls + hh * m`, and parameters `pp`, `ee`; and the order of the old
vertices in the last graph (`zn` = zone, `sx` = index inside the zone). The conditions `Ok`
are the hypotheses of Theorem A of PROOF.md (in the form used by its proof: the last graph is
given by its order). The conclusion is that `K_{4m+3}` is covered by `m + 1` graphs with
circular drawings.
-/

namespace OTG
open OT

structure SolA (m : ℕ) where
  valid : ℕ → ℕ × ℕ → Prop
  cls : ℕ → ℕ × ℕ → ℕ
  kd : ℕ → ℕ × ℕ → ℕ
  hh : ℕ → ℕ × ℕ → ℕ
  pp : ℕ → ℕ × ℕ → ℕ
  ee : ℕ → ℕ × ℕ → ℕ
  zn : ℕ → ℕ
  sx : ℕ → ℕ
  B : ℕ

namespace SolA

variable {m : ℕ} (S : SolA m)

def e1 (X : ℕ) (t : ℕ × ℕ) : ℕ := ie1 m (S.cls X t) (S.hh X t) (S.pp X t) (S.kd X t)
def e2 (X : ℕ) (t : ℕ × ℕ) : ℕ :=
  ie2 m (S.cls X t) (S.hh X t) (S.pp X t) (S.ee X t) (S.kd X t)
def corner (X : ℕ) (t : ℕ × ℕ) : ℕ := S.cls X t + S.hh X t * m
def slot (X : ℕ) (t : ℕ × ℕ) : ℕ := islot m (S.hh X t) (S.pp X t) (S.ee X t) (S.kd X t)
def consS (v v' : ℕ) : Prop := S.zn v = S.zn v' ∧ (S.sx v' = S.sx v + 1 ∨ S.sx v = S.sx v' + 1)

structure Ok : Prop where
  m2 : 2 ≤ m
  shape : ∀ X t, X < 3 → S.valid X t → S.cls X t < m ∧ S.hh X t < 4 ∧ S.kd X t ≤ 2 ∧
    S.ee X t ≤ 1 ∧ (S.kd X t ≤ 1 → 1 ≤ 2 * S.pp X t + S.ee X t ∧ 2 * S.pp X t + S.ee X t + 1 ≤ m)
  surj : ∀ X c, X < 3 → c < m → ∃ t, S.valid X t ∧ S.cls X t = c
  inj : ∀ X t t', X < 3 → S.valid X t → S.valid X t' → S.cls X t = S.cls X t' → t = t'
  s1 : ∀ X Y t t', X < 3 → Y < 3 → X ≠ Y → S.valid X t → S.valid Y t' →
    S.cls X t = S.cls Y t' →
    ¬ ((S.e1 X t = S.e1 Y t' ∧ S.e2 X t = S.e2 Y t') ∨
      (S.e1 X t = S.e2 Y t' ∧ S.e2 X t = S.e1 Y t'))
  cov : ∀ v X, v < 4 * m → X < 3 → S.zn v = X ∨
    ∃ t, S.valid X t ∧ (v = S.e1 X t ∨ v = S.e2 X t ∨ (S.kd X t = 0 ∧ v = S.corner X t))
  feet : ∀ X t, X < 3 → S.valid X t → S.kd X t = 0 → S.consS (S.e1 X t) (S.e2 X t)
  dia : ∀ c, c < m → ∃ hd, hd < 4 ∧
    S.consS ((c + hd * m) % (4 * m)) ((c + hd * m + 2 * m) % (4 * m))
  code : ∀ v, v < 4 * m → S.zn v < 3 ∧ S.sx v < S.B
  sinj : ∀ v v', v < 4 * m → v' < 4 * m → S.zn v = S.zn v' → S.sx v = S.sx v' → v = v'

theorem consS_symm {v v' : ℕ} (h : S.consS v v') : S.consS v' v :=
  ⟨h.1.symm, h.2.symm⟩

/-! ## Choices: the item of each letter in each class, the left-over diameter -/

noncomputable def sel (X c : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ t, S.valid X t ∧ S.cls X t = c then Classical.choose h else (0, 0)

theorem sel_spec {S : SolA m} (hS : S.Ok) {X c : ℕ} (hX : X < 3) (hc : c < m) :
    S.valid X (S.sel X c) ∧ S.cls X (S.sel X c) = c := by
  have h := hS.surj X c hX hc
  unfold sel; rw [dif_pos h]; exact Classical.choose_spec h

theorem sel_eq {S : SolA m} (hS : S.Ok) {X : ℕ} {t : ℕ × ℕ} (hX : X < 3) (hv : S.valid X t) :
    S.sel X (S.cls X t) = t := by
  have h := sel_spec hS hX (hS.shape X t hX hv).1
  exact hS.inj X _ _ hX h.1 hv h.2

noncomputable def hdia (c : ℕ) : ℕ := by
  classical
  exact if h : ∃ hd, hd < 4 ∧ S.consS ((c + hd * m) % (4 * m)) ((c + hd * m + 2 * m) % (4 * m))
    then Classical.choose h else 0

theorem hdia_spec {S : SolA m} (hS : S.Ok) {c : ℕ} (hc : c < m) :
    S.hdia c < 4 ∧ S.consS ((c + S.hdia c * m) % (4 * m)) ((c + S.hdia c * m + 2 * m) % (4 * m)) := by
  have h := hS.dia c hc
  unfold hdia; rw [dif_pos h]; exact Classical.choose_spec h

noncomputable def dg (c : ℕ) : ℕ := if S.hdia c % 2 = 0 then 1 else 0

/-! ## The parts -/

noncomputable def SLc (c X : ℕ) : ℕ := S.slot X (S.sel X c)
noncomputable def Zc (c X : ℕ) : ℕ := S.hh X (S.sel X c) * m
def Tc (c X : ℕ) : Prop := S.kd X (S.sel X c) = 0

noncomputable def EH (c : ℕ) : ℕ → ℕ → Prop := HEg m (S.dg c) (S.Tc c) (S.SLc c) (S.Zc c)

noncomputable def phiH (c v : ℕ) : ℕ :=
  if v < 4 * m then 2 * ps m c v else 2 * S.SLc c (v - 4 * m) + 1

def ESg (B a b : ℕ) : Prop :=
  a < b ∧ (b = a + 1 ∨ (a = 0 ∧ (b ≤ B + 1 ∨ b = 2 * (B + 1))) ∨
    (a = B + 1 ∧ b ≤ 2 * (B + 1)) ∨ a = 2 * (B + 1))

theorem nc_ESg (B : ℕ) : NC (ESg B) := by
  intro a b c d h1 h2 h3 h4 h5
  unfold ESg at h1 h2
  omega

def phiS (v : ℕ) : ℕ :=
  if v < 4 * m then 1 + S.zn v * (S.B + 1) + S.sx v else (v - 4 * m) * (S.B + 1)

noncomputable def phi (j v : ℕ) : ℕ := if j < m then S.phiH j v else S.phiS v

noncomputable def Ep (j : ℕ) : ℕ → ℕ → Prop := if j < m then S.EH j else ESg S.B

def Rel (j x y : ℕ) : Prop := S.Ep j (S.phi j x) (S.phi j y) ∨ S.Ep j (S.phi j y) (S.phi j x)

theorem rel_symm {j x y : ℕ} (h : S.Rel j x y) : S.Rel j y x := Or.symm h

/-! ## Facts about the chosen items -/

theorem sel_pos {S : SolA m} (hS : S.Ok) {X c : ℕ} (hX : X < 3) (hc : c < m) :
    S.SLc c X + 1 ≤ 4 * m ∧ S.e1 X (S.sel X c) < 4 * m ∧ S.e2 X (S.sel X c) < 4 * m ∧
    ((ps m c (S.e1 X (S.sel X c)) = S.SLc c X ∧
        ps m c (S.e2 X (S.sel X c)) = (S.SLc c X + 1) % (4 * m)) ∨
      (ps m c (S.e2 X (S.sel X c)) = S.SLc c X ∧
        ps m c (S.e1 X (S.sel X c)) = (S.SLc c X + 1) % (4 * m))) ∧
    (S.Tc c X → S.Zc c X < S.SLc c X ∧ S.SLc c X + 1 ≤ S.Zc c X + m ∧
      ps m c (S.corner X (S.sel X c)) = S.Zc c X ∧
      (S.Zc c X = 0 ∨ S.Zc c X = m ∨ S.Zc c X = 2 * m ∨ S.Zc c X = 3 * m)) := by
  obtain ⟨hv, hcl⟩ := sel_spec hS hX hc
  obtain ⟨a1, a2, a3, a4, a5⟩ := hS.shape X _ hX hv
  have := item_pos (c := S.cls X (S.sel X c)) hS.m2 a1 a2 a3 a4 a5
  simp only [e1, e2, SLc, slot, corner, Zc, Tc]
  rw [hcl] at this ⊢
  obtain ⟨b1, b2, b3, b4, b5⟩ := this
  refine ⟨b1, b2, b3, b4, fun hT => ?_⟩
  obtain ⟨c1, c2⟩ := b5 hT
  refine ⟨c1, c2, pos_corner hc a2, ?_⟩
  generalize S.hh X (S.sel X c) = h at a2 ⊢
  interval_cases h <;> omega

theorem slots_distinct {S : SolA m} (hS : S.Ok) {c X Y : ℕ} (hc : c < m) (hX : X < 3) (hY : Y < 3)
    (h : S.SLc c X = S.SLc c Y) : X = Y := by
  by_contra hne
  obtain ⟨-, x1, x2, hx, -⟩ := sel_pos hS hX hc
  obtain ⟨-, y1, y2, hy, -⟩ := sel_pos hS hY hc
  obtain ⟨vX, cX⟩ := sel_spec hS hX hc
  obtain ⟨vY, cY⟩ := sel_spec hS hY hc
  apply hS.s1 X Y _ _ hX hY hne vX vY (by rw [cX, cY])
  rw [h] at hx
  rcases hx with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hy with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · left; exact ⟨ps_inj hc x1 y1 (by rw [p1, q1]), ps_inj hc x2 y2 (by rw [p2, q2])⟩
  · right; exact ⟨ps_inj hc x1 y2 (by rw [p1, q1]), ps_inj hc x2 y1 (by rw [p2, q2])⟩
  · right; exact ⟨ps_inj hc x1 y2 (by rw [p2, q2]), ps_inj hc x2 y1 (by rw [p1, q1])⟩
  · left; exact ⟨ps_inj hc x1 y1 (by rw [p2, q2]), ps_inj hc x2 y2 (by rw [p1, q1])⟩

theorem tok {S : SolA m} (hS : S.Ok) {c : ℕ} (hc : c < m) : TOK m (S.Tc c) (S.SLc c) (S.Zc c) := by
  refine ⟨fun X hX hT => ?_, fun X hX Y hY _ _ h => slots_distinct hS hc hX hY h⟩
  obtain ⟨-, -, -, -, h⟩ := sel_pos hS hX hc
  obtain ⟨a, b, -, d⟩ := h hT
  exact ⟨d, a, b⟩

/-! ## Each part has a circular drawing -/

theorem phiH_inj {S : SolA m} (hS : S.Ok) {c x y : ℕ} (hc : c < m) (hx : x < 4 * m + 3)
    (hy : y < 4 * m + 3) (h : S.phiH c x = S.phiH c y) : x = y := by
  unfold phiH at h
  split_ifs at h with h1 h2 h2
  · exact ps_inj hc h1 h2 (by omega)
  · omega
  · omega
  · have := slots_distinct hS hc (X := x - 4 * m) (Y := y - 4 * m) (by omega) (by omega) (by omega)
    omega

theorem phiS_inj {S : SolA m} (hS : S.Ok) {x y : ℕ} (hx : x < 4 * m + 3)
    (hy : y < 4 * m + 3) (h : S.phiS x = S.phiS y) : x = y := by
  unfold phiS at h
  split_ifs at h with h1 h2 h2
  · obtain ⟨z1, s1⟩ := hS.code x h1
    obtain ⟨z2, s2⟩ := hS.code y h2
    have key : S.zn x = S.zn y ∧ S.sx x = S.sx y := by
      generalize S.zn x = a at *
      generalize S.zn y = b at *
      interval_cases a <;> interval_cases b <;> omega
    exact hS.sinj x y h1 h2 key.1 key.2
  · obtain ⟨z1, s1⟩ := hS.code x h1
    generalize S.zn x = a at *
    have : y - 4 * m < 3 := by omega
    generalize y - 4 * m = b at *
    interval_cases a <;> interval_cases b <;> omega
  · obtain ⟨z1, s1⟩ := hS.code y h2
    generalize S.zn y = a at *
    have : x - 4 * m < 3 := by omega
    generalize x - 4 * m = b at *
    interval_cases a <;> interval_cases b <;> omega
  · have : x - 4 * m < 3 := by omega
    have : y - 4 * m < 3 := by omega
    have : x - 4 * m = y - 4 * m := by
      generalize x - 4 * m = a at *
      generalize y - 4 * m = b at *
      interval_cases a <;> interval_cases b <;> omega
    omega

theorem draw {S : SolA m} (hS : S.Ok) (j : ℕ) :
    Outerthickness.HasCircularDrawing (mkG (4 * m + 3) (S.phi j) (S.Ep j)) := by
  by_cases hj : j < m
  · have e1 : S.phi j = S.phiH j := by funext v; unfold phi; rw [if_pos hj]
    have e2 : S.Ep j = S.EH j := by funext a b; unfold Ep; rw [if_pos hj]
    rw [e1, e2]
    exact mkG_draw (fun a b h => HEg_lt hS.m2 (tok hS hj) h) (nc_HEg hS.m2 (tok hS hj))
      (fun x y hx hy h => phiH_inj hS hj hx hy h)
  · have e1 : S.phi j = S.phiS := by funext v; unfold phi; rw [if_neg hj]
    have e2 : S.Ep j = ESg S.B := by funext a b; unfold Ep; rw [if_neg hj]
    rw [e1, e2]
    exact mkG_draw (fun a b h => h.1) (nc_ESg _) (fun x y hx hy h => phiS_inj hS hx hy h)

/-! ## Coverage -/

theorem rel_H {S : SolA m} {i x y : ℕ} (hi : i < m) :
    S.Rel i x y ↔ S.EH i (S.phiH i x) (S.phiH i y) ∨ S.EH i (S.phiH i y) (S.phiH i x) := by
  unfold Rel phi Ep; simp only [if_pos hi]

theorem rel_S {S : SolA m} {x y : ℕ} :
    S.Rel m x y ↔ ESg S.B (S.phiS x) (S.phiS y) ∨ ESg S.B (S.phiS y) (S.phiS x) := by
  unfold Rel phi Ep; simp

theorem phiH_old {i v : ℕ} (hv : v < 4 * m) : S.phiH i v = 2 * ps m i v := by
  unfold phiH; rw [if_pos hv]

theorem phiH_letter {i X : ℕ} : S.phiH i (4 * m + X) = 2 * S.SLc i X + 1 := by
  unfold phiH; rw [if_neg (by omega)]; congr 3; omega

theorem phiS_old {v : ℕ} (hv : v < 4 * m) : S.phiS v = 1 + S.zn v * (S.B + 1) + S.sx v := by
  unfold phiS; rw [if_pos hv]

theorem phiS_letter {X : ℕ} : S.phiS (4 * m + X) = X * (S.B + 1) := by
  unfold phiS; rw [if_neg (by omega)]; congr 1; omega

theorem cov_ll {X Y : ℕ} (hX : X < 3) (hY : Y < 3) (hXY : X ≠ Y) :
    S.Rel m (4 * m + X) (4 * m + Y) := by
  rw [rel_S, phiS_letter, phiS_letter]
  unfold ESg
  interval_cases X <;> interval_cases Y <;> omega

theorem cov_cons {S : SolA m} {v v' : ℕ} (hv : v < 4 * m) (hv' : v' < 4 * m)
    (h : S.consS v v') : S.Rel m v v' := by
  rw [rel_S, S.phiS_old hv, S.phiS_old hv']
  obtain ⟨h1, h2⟩ := h
  rw [h1]
  generalize S.zn v' * (S.B + 1) = Z
  unfold ESg
  omega

/-- a letter at odd position `2 s + 1` is adjacent to the positions `s` and `(s + 1) mod 4m` -/
theorem adj_slot {d : ℕ} {T : ℕ → Prop} {SL Z : ℕ → ℕ} {s p : ℕ} (hm : 1 ≤ m) (hs : s + 1 ≤ 4 * m)
    (hp : p = s ∨ p = (s + 1) % (4 * m)) :
    HEg m d T SL Z (2 * p) (2 * s + 1) ∨ HEg m d T SL Z (2 * s + 1) (2 * p) := by
  rcases hp with hp | hp
  · left; left; omega
  · by_cases h : s + 1 < 4 * m
    · rw [Nat.mod_eq_of_lt h] at hp
      right; left; omega
    · rw [show s + 1 = 4 * m by omega, Nat.mod_self] at hp
      left; right; left; omega

theorem cov_lo {S : SolA m} (hS : S.Ok) {v X : ℕ} (hv : v < 4 * m) (hX : X < 3) :
    ∃ j < m + 1, S.Rel j v (4 * m + X) := by
  have hm := hS.m2
  rcases hS.cov v X hv hX with hz | ⟨t, hvt, hmem⟩
  · refine ⟨m, by omega, ?_⟩
    rw [rel_S, S.phiS_old hv, phiS_letter]
    right
    have := (hS.code v hv).2
    rw [hz]
    unfold ESg
    interval_cases X <;> omega
  · obtain ⟨hc, -⟩ := hS.shape X t hX hvt
    set c := S.cls X t with hcdef
    have hsel : S.sel X c = t := sel_eq hS hX hvt
    refine ⟨c, by omega, ?_⟩
    rw [rel_H hc, S.phiH_old hv, phiH_letter]
    obtain ⟨s1, -, -, hpos, hcor⟩ := sel_pos hS hX hc
    rw [hsel] at hpos hcor
    unfold EH
    rcases hmem with h | h | ⟨hk, h⟩
    · rw [← h] at hpos
      exact adj_slot (by omega) s1 (by rcases hpos with ⟨h1, -⟩ | ⟨-, h1⟩ <;> simp [h1])
    · rw [← h] at hpos
      exact adj_slot (by omega) s1 (by rcases hpos with ⟨-, h1⟩ | ⟨h1, -⟩ <;> simp [h1])
    · have hT : S.Tc c X := by unfold Tc; rw [hsel]; exact hk
      obtain ⟨-, -, hz, -⟩ := hcor hT
      rw [← h] at hz
      rw [hz]
      left; right; right; right
      exact ⟨X, hX, hT, rfl, rfl⟩

theorem vert_corner {i x h : ℕ} (hi : i < m) (hx : x < 4 * m) (hh : h < 4)
    (hp : ps m i x = h * m) : x = i + h * m :=
  ps_inj hi hx (by interval_cases h <;> omega) (by rw [hp, pos_corner hi hh])

theorem cov_oo_dir {S : SolA m} (hS : S.Ok) {i x y : ℕ} (hi : i < m) (hx : x < 4 * m)
    (hy : y < 4 * m) (hb : BaseAll m (ps m i x) (ps m i y)) :
    ∃ j < m + 1, S.Rel j x y := by
  have hm := hS.m2
  by_cases hdel : ∃ X < 3, S.Tc i X ∧ isDel m (S.SLc i X) (2 * ps m i x) (2 * ps m i y)
  · obtain ⟨X, hX, hT, hd⟩ := hdel
    obtain ⟨s1, x1, x2, hpos, -⟩ := sel_pos hS hX hi
    have hf := hS.feet X (S.sel X i) hX (sel_spec hS hX hi).1 hT
    refine ⟨m, by omega, ?_⟩
    have hab : (ps m i x = S.SLc i X ∧ ps m i y = (S.SLc i X + 1) % (4 * m)) ∨
        (ps m i y = S.SLc i X ∧ ps m i x = (S.SLc i X + 1) % (4 * m)) := by
      unfold isDel at hd
      rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; rw [Nat.mod_eq_of_lt h1]; omega
      · right; rw [h1, Nat.mod_self]; omega
    rcases hab with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hpos with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · rw [ps_inj hi hx x1 (by rw [p1, q1]), ps_inj hi hy x2 (by rw [p2, q2])]
      exact cov_cons x1 x2 hf
    · rw [ps_inj hi hx x2 (by rw [p1, q1]), ps_inj hi hy x1 (by rw [p2, q2])]
      exact cov_cons x2 x1 (S.consS_symm hf)
    · rw [ps_inj hi hx x2 (by rw [p2, q2]), ps_inj hi hy x1 (by rw [p1, q1])]
      exact cov_cons x2 x1 (S.consS_symm hf)
    · rw [ps_inj hi hx x1 (by rw [p2, q2]), ps_inj hi hy x2 (by rw [p1, q1])]
      exact cov_cons x1 x2 hf
  by_cases hdi : (ps m i x = 0 ∧ ps m i y = 2 * m ∧ S.dg i = 1) ∨
      (ps m i x = m ∧ ps m i y = 3 * m ∧ S.dg i = 0)
  · refine ⟨m, by omega, ?_⟩
    obtain ⟨hd4, hcons⟩ := hdia_spec hS hi
    have hdg : S.dg i = if S.hdia i % 2 = 0 then 1 else 0 := rfl
    generalize S.hdia i = hd at hd4 hcons hdg
    interval_cases hd
    · rw [if_pos (by norm_num)] at hdg
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcons
      have ⟨p1, p2⟩ : ps m i x = 0 * m ∧ ps m i y = 2 * m := by omega
      rw [vert_corner hi hx (by norm_num) p1, vert_corner hi hy (by norm_num) p2]
      exact cov_cons (by omega) (by omega) (by simpa using hcons)
    · rw [if_neg (by norm_num)] at hdg
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcons
      have ⟨p1, p2⟩ : ps m i x = 1 * m ∧ ps m i y = 3 * m := by omega
      rw [vert_corner hi hx (by norm_num) p1, vert_corner hi hy (by norm_num) p2]
      exact cov_cons (by omega) (by omega)
        (by rw [show i + 3 * m = i + 1 * m + 2 * m by omega]; exact hcons)
    · rw [if_pos (by norm_num)] at hdg
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hcons
      have ⟨p1, p2⟩ : ps m i x = 0 * m ∧ ps m i y = 2 * m := by omega
      rw [vert_corner hi hx (by norm_num) p1, vert_corner hi hy (by norm_num) p2]
      refine cov_cons (by omega) (by omega) (S.consS_symm ?_)
      rw [show i + 0 * m = i + 2 * m + 2 * m - 4 * m by omega]; exact hcons
    · rw [if_neg (by norm_num)] at hdg
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hcons
      have ⟨p1, p2⟩ : ps m i x = 1 * m ∧ ps m i y = 3 * m := by omega
      rw [vert_corner hi hx (by norm_num) p1, vert_corner hi hy (by norm_num) p2]
      refine cov_cons (by omega) (by omega) (S.consS_symm ?_)
      rw [show i + 1 * m = i + 3 * m + 2 * m - 4 * m by omega]; exact hcons
  · refine ⟨i, by omega, ?_⟩
    rw [rel_H hi, S.phiH_old hx, S.phiH_old hy]
    left
    have hdg1 : S.dg i ≤ 1 := by unfold dg; split_ifs <;> omega
    have hB : BaseE m (S.dg i) (ps m i x) (ps m i y) := by
      obtain ⟨b1, b2, b3⟩ := hb
      refine ⟨b1, b2, ?_⟩
      rcases b3 with b3 | b3 | b3
      · exact Or.inl b3
      · right; left; omega
      · right; right; omega
    unfold EH HEg
    right; right; left
    exact ⟨DB_two hB, fun X hX hT hd => hdel ⟨X, hX, hT, hd⟩⟩

theorem cov_oo {S : SolA m} (hS : S.Ok) {x y : ℕ} (hx : x < 4 * m) (hy : y < 4 * m)
    (hxy : x ≠ y) : ∃ j < m + 1, S.Rel j x y := by
  have hm := hS.m2
  obtain ⟨i, hi, h | h⟩ := lemma1d (m := m) (by omega) hx hy hxy
  · exact cov_oo_dir hS hi hx hy h
  · obtain ⟨j, hj, h⟩ := cov_oo_dir hS hi hy hx h
    exact ⟨j, hj, S.rel_symm h⟩

theorem cover {S : SolA m} (hS : S.Ok) {x y : ℕ} (hx : x < 4 * m + 3) (hy : y < 4 * m + 3)
    (hxy : x ≠ y) : ∃ j < m + 1, S.Rel j x y := by
  by_cases h1 : x < 4 * m <;> by_cases h2 : y < 4 * m
  · exact cov_oo hS h1 h2 hxy
  · have e : y = 4 * m + (y - 4 * m) := by omega
    rw [e]; exact cov_lo hS h1 (by omega)
  · have e : x = 4 * m + (x - 4 * m) := by omega
    rw [e]
    obtain ⟨j, hj, h⟩ := cov_lo (X := x - 4 * m) hS h2 (by omega)
    exact ⟨j, hj, S.rel_symm h⟩
  · have e1 : x = 4 * m + (x - 4 * m) := by omega
    have e2 : y = 4 * m + (y - 4 * m) := by omega
    rw [e1, e2]
    exact ⟨m, by omega, S.cov_ll (by omega) (by omega) (by omega)⟩

end SolA

/-- **Theorem A** (generic): a strict solution of size `m` gives a cover of `K_{4m+3}` by
`m + 1` graphs with circular drawings. -/
theorem genA {m : ℕ} (S : SolA m) (hS : S.Ok) :
    Outerthickness.CoveredByCircular (4 * m + 3) (m + 1) := by
  refine ⟨fun j => mkG (4 * m + 3) (S.phi j.val) (S.Ep j.val), fun j => SolA.draw hS j, ?_⟩
  intro x y hxy
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  obtain ⟨j, hj, h⟩ := SolA.cover hS x.2 y.2 hne
  exact ⟨⟨j, hj⟩, hxy, h⟩

end OTG
