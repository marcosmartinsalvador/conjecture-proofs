import conjectures.outerthickness_complete_graphs.GenA
import Mathlib.Tactic.Ring

/-!
# Theorem C, generic: growing families

A family (`Fam`) is a base strict solution of size `q` with growth data (PROOF.md, section 3b),
written as tables. Letters `X = 0, 1, 2` (A, B, C); `X = 3` stands for the set `D` of left-over
diameters in the tables `mu` and `gI`. For the base item of letter `X` and class `c`:
`kd` (0 tripod, 1 ear, 2 middle ear), corner `c + hc * q` (for an ear `P(b; P, e)` the corner
is `b - q`), `P`, `e`, `gam` (= γ), `mu` (= μ), `gI` (= g(I)); its two edge ends are the
vertices `x1`, `x2` (reduced mod `4q`; `w1`, `w2` count the reductions). For the diameter of
class `c`: ends `c + hD * q` and `xD` (`= c + (hD + 2) q` reduced, `wD` reductions).
`g`, `lam` (= Λ) are the growth function and its prefix sums; `zone`, `sx` give the order of the
last graph of the base (zone, index inside the zone), `dec` inverts it; `cov x X` is the class
of the base item of letter `X` containing `x` (when `X` is not the zone of `x`).

`Ok` collects the conditions; they are finite and checked by `decide` for each table.
`famC` then gives, for every `k`, a cover of `K_{4(q + k s) + 3}` by `q + k s + 1` graphs with
circular drawings (member of size `q + k s`, built as in the proof of Theorem C and fed to
`genA`). A single strict solution is the case `s = 0`, `g = 0`.
-/

namespace OTG
open OT

/-- table lookups -/
def t1 (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0
def t2 (L : List (List ℕ)) (i j : ℕ) : ℕ := (L.getD i []).getD j 0

structure Fam where
  q : ℕ
  s : ℕ
  kd : ℕ → ℕ → ℕ
  hc : ℕ → ℕ → ℕ
  P : ℕ → ℕ → ℕ
  e : ℕ → ℕ → ℕ
  gam : ℕ → ℕ → ℕ
  mu : ℕ → ℕ → ℕ
  gI : ℕ → ℕ → ℕ
  x1 : ℕ → ℕ → ℕ
  w1 : ℕ → ℕ → ℕ
  x2 : ℕ → ℕ → ℕ
  w2 : ℕ → ℕ → ℕ
  hD : ℕ → ℕ
  xD : ℕ → ℕ
  wD : ℕ → ℕ
  g : ℕ → ℕ
  lam : ℕ → ℕ
  zone : ℕ → ℕ
  sx : ℕ → ℕ
  dec : ℕ → ℕ → ℕ
  cov : ℕ → ℕ → ℕ

namespace Fam

variable (F : Fam)

def consB (x y : ℕ) : Prop := F.zone x = F.zone y ∧ (F.sx y = F.sx x + 1 ∨ F.sx x = F.sx y + 1)

instance (x y : ℕ) : Decidable (F.consB x y) := by unfold consB; exact inferInstance

/-- the base items `(X, c)` and `(Y, c')` have the same edge -/
def edgeEq (X c Y c' : ℕ) : Prop :=
  (F.x1 X c = F.x1 Y c' ∧ F.x2 X c = F.x2 Y c') ∨ (F.x1 X c = F.x2 Y c' ∧ F.x2 X c = F.x1 Y c')

instance (X c Y c' : ℕ) : Decidable (F.edgeEq X c Y c') := by unfold edgeEq; exact inferInstance

structure Ok : Prop where
  q2 : 2 ≤ F.q
  lam0 : F.lam 0 = 0
  lamS : ∀ x < 4 * F.q, F.lam (x + 1) = F.lam x + F.g x
  lamN : F.lam (4 * F.q) = 4 * F.s
  shape : ∀ X < 3, ∀ c < F.q, F.kd X c ≤ 2 ∧ F.hc X c < 4 ∧ F.e X c ≤ 1 ∧
    2 * F.gam X c ≤ F.s ∧ F.mu X c + F.gI X c ≤ F.s ∧
    (F.kd X c ≤ 1 → 1 ≤ 2 * F.P X c + F.e X c ∧ 2 * F.P X c + F.e X c + 1 ≤ F.q) ∧
    F.x1 X c < 4 * F.q ∧ F.x2 X c < 4 * F.q ∧ F.g (F.x1 X c) = F.gI X c ∧
    F.g (F.x2 X c) = F.gI X c
  ends : ∀ X < 3, ∀ c < F.q, F.kd X c ≤ 1 →
    c + (F.hc X c + 1) * F.q + F.P X c = F.x1 X c + 4 * F.q * F.w1 X c ∧
    F.mu X c + (F.hc X c + 1) * F.s + F.gam X c = F.lam (F.x1 X c) + 4 * F.s * F.w1 X c ∧
    c + (F.hc X c + 2) * F.q = F.x2 X c + 4 * F.q * F.w2 X c + F.P X c + F.e X c ∧
    F.mu X c + (F.hc X c + 2) * F.s = F.lam (F.x2 X c) + 4 * F.s * F.w2 X c + F.gam X c
  apex : ∀ X < 3, ∀ c < F.q, F.kd X c = 0 ∨ F.kd X c = 2 →
    F.mu X c + F.hc X c * F.s = F.lam (c + F.hc X c * F.q) ∧
    F.g (c + F.hc X c * F.q) = F.gI X c
  mid : ∀ X < 3, ∀ c < F.q, F.kd X c = 2 →
    F.s % 2 = 0 ∧ F.x1 X c = c + F.hc X c * F.q ∧
    c + (F.hc X c + 1) * F.q + F.q / 2 = F.x2 X c + 4 * F.q * F.w2 X c ∧
    F.mu X c + (F.hc X c + 1) * F.s + F.s / 2 = F.lam (F.x2 X c) + 4 * F.s * F.w2 X c
  chain0 : ∀ X < 4, F.mu X 0 = 0 ∧ F.mu X (F.q - 1) + F.gI X (F.q - 1) = F.s
  chainS : ∀ X < 4, ∀ c < F.q - 1, F.mu X (c + 1) = F.mu X c + F.gI X c
  s1 : ∀ X < 3, ∀ Y < 3, X ≠ Y → ∀ c < F.q, ∀ c' < F.q, ¬ F.edgeEq X c Y c'
  covr : ∀ x < 4 * F.q, ∀ X < 3, F.zone x = X ∨ (F.cov x X < F.q ∧
    (x = F.x1 X (F.cov x X) ∨ x = F.x2 X (F.cov x X) ∨
      (F.kd X (F.cov x X) = 0 ∧ x = F.cov x X + F.hc X (F.cov x X) * F.q)))
  feet : ∀ X < 3, ∀ c < F.q, F.kd X c = 0 → F.consB (F.x1 X c) (F.x2 X c)
  dia : ∀ c < F.q, F.hD c < 4 ∧ F.xD c < 4 * F.q ∧
    c + (F.hD c + 2) * F.q = F.xD c + 4 * F.q * F.wD c ∧
    F.mu 3 c + F.hD c * F.s = F.lam (c + F.hD c * F.q) ∧
    F.mu 3 c + (F.hD c + 2) * F.s = F.lam (F.xD c) + 4 * F.s * F.wD c ∧
    F.g (c + F.hD c * F.q) = F.gI 3 c ∧ F.g (F.xD c) = F.gI 3 c ∧
    F.consB (c + F.hD c * F.q) (F.xD c)
  code : ∀ x < 4 * F.q, F.zone x < 3 ∧ F.sx x < 4 * F.q ∧ F.dec (F.zone x) (F.sx x) = x

/-! ## The map `π` -/

def pi (k x : ℕ) : ℕ := x + k * F.lam x

variable {F}

theorem lam_mono (hF : F.Ok) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 4 * F.q) : F.lam a ≤ F.lam b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [hF.lamS n (by omega)]
    have := ih (by omega)
    omega

theorem pi_succ (hF : F.Ok) {k x : ℕ} (hx : x < 4 * F.q) :
    F.pi k (x + 1) = F.pi k x + 1 + k * F.g x := by
  unfold pi; rw [hF.lamS x hx, Nat.mul_add]; omega

theorem pi_lt (hF : F.Ok) {k x y i : ℕ} (hxy : x < y) (hy : y ≤ 4 * F.q) (hi : i ≤ k * F.g x) :
    F.pi k x + i < F.pi k y := by
  have h1 := pi_succ hF (k := k) (by omega : x < 4 * F.q)
  have h3 : k * F.lam (x + 1) ≤ k * F.lam y := Nat.mul_le_mul_left _ (lam_mono hF (by omega) hy)
  unfold pi at *
  omega

theorem piN (hF : F.Ok) (k : ℕ) : F.pi k (4 * F.q) = 4 * (F.q + k * F.s) := by
  unfold pi; rw [hF.lamN]; ring

theorem pi_range (hF : F.Ok) {k x i : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    F.pi k x + i < 4 * (F.q + k * F.s) := by
  have := pi_lt hF hx le_rfl hi
  rwa [piN hF] at this

theorem pi_uniq (hF : F.Ok) {k x x' i i' : ℕ} (hx : x < 4 * F.q) (hx' : x' < 4 * F.q)
    (hi : i ≤ k * F.g x) (hi' : i' ≤ k * F.g x') (h : F.pi k x + i = F.pi k x' + i') :
    x = x' ∧ i = i' := by
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · have := pi_lt hF hlt (by omega) hi; omega
  · subst heq; omega
  · have := pi_lt hF hgt (by omega) hi'; omega

theorem pi_exists (hF : F.Ok) {k v : ℕ} (hv : v < 4 * (F.q + k * F.s)) :
    ∃ x, x < 4 * F.q ∧ ∃ i, i ≤ k * F.g x ∧ v = F.pi k x + i := by
  have key : ∀ n, n ≤ 4 * F.q → ∀ v, v < F.pi k n →
      ∃ x, x < n ∧ ∃ i, i ≤ k * F.g x ∧ v = F.pi k x + i := by
    intro n
    induction n with
    | zero => intro _ v hv; unfold pi at hv; rw [hF.lam0] at hv; omega
    | succ n ih =>
      intro hn v hv
      rw [pi_succ hF (by omega)] at hv
      by_cases h : v < F.pi k n
      · obtain ⟨x, hx, i, hi, e⟩ := ih (by omega) v h
        exact ⟨x, by omega, i, hi, e⟩
      · exact ⟨n, by omega, v - F.pi k n, by omega, by omega⟩
  obtain ⟨x, hx, i, hi, e⟩ := key (4 * F.q) le_rfl v (by rw [piN hF]; exact hv)
  exact ⟨x, hx, i, hi, e⟩

/-! ## Chains of classes (condition (G4)) -/

theorem chain_mono (hF : F.Ok) {X a b : ℕ} (hX : X < 4) (hab : a ≤ b) (hb : b < F.q) :
    F.mu X a ≤ F.mu X b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [hF.chainS X hX n (by omega)]
    have := ih (by omega)
    omega

theorem chain_cover (hF : F.Ok) {X k : ℕ} (hX : X < 4) :
    ∀ n, n < F.q → ∀ v, v ≤ n + k * F.mu X n + k * F.gI X n →
      ∃ c, c ≤ n ∧ ∃ i, i ≤ k * F.gI X c ∧ v = c + k * F.mu X c + i := by
  intro n
  induction n with
  | zero =>
    intro _ v hv
    have h0 := (hF.chain0 X hX).1
    rw [h0] at hv
    exact ⟨0, le_rfl, v, by omega, by rw [h0]; omega⟩
  | succ n ih =>
    intro hn v hv
    have e := hF.chainS X hX n (by omega)
    have e' : k * F.mu X (n + 1) = k * F.mu X n + k * F.gI X n := by rw [e, Nat.mul_add]
    by_cases h : v ≤ n + k * F.mu X n + k * F.gI X n
    · obtain ⟨c, hc, i, hi, he⟩ := ih (by omega) v h
      exact ⟨c, by omega, i, hi, he⟩
    · exact ⟨n + 1, le_rfl, v - (n + 1 + k * F.mu X (n + 1)), by omega, by omega⟩

theorem chain_surj (hF : F.Ok) {X k v : ℕ} (hX : X < 4) (hv : v < F.q + k * F.s) :
    ∃ c, c < F.q ∧ ∃ i, i ≤ k * F.gI X c ∧ v = c + k * F.mu X c + i := by
  have h2 := hF.q2
  have e := (hF.chain0 X hX).2
  have e' : k * F.mu X (F.q - 1) + k * F.gI X (F.q - 1) = k * F.s := by rw [← e, Nat.mul_add]
  obtain ⟨c, hc, i, hi, he⟩ := chain_cover hF hX (k := k) (F.q - 1) (by omega) v (by omega)
  exact ⟨c, by omega, i, hi, he⟩

theorem chain_inj (hF : F.Ok) {X k c c' i i' : ℕ} (hX : X < 4) (hc : c < F.q) (hc' : c' < F.q)
    (hi : i ≤ k * F.gI X c) (hi' : i' ≤ k * F.gI X c')
    (h : c + k * F.mu X c + i = c' + k * F.mu X c' + i') : c = c' ∧ i = i' := by
  have key : ∀ a b j, a < b → b < F.q → j ≤ k * F.gI X a →
      a + k * F.mu X a + j < b + k * F.mu X b := by
    intro a b j hab hb hj
    have e := hF.chainS X hX a (by omega)
    have m1 : k * F.mu X (a + 1) ≤ k * F.mu X b :=
      Nat.mul_le_mul_left _ (chain_mono hF hX (by omega) hb)
    have e' : k * F.mu X (a + 1) = k * F.mu X a + k * F.gI X a := by rw [e, Nat.mul_add]
    omega
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · have := key c c' i hlt hc' hi; omega
  · subst heq; omega
  · have := key c' c i' hgt hc hi'; omega

/-! ## The member of size `q + k s` -/

variable (F)

noncomputable def dcmp (k v : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, p.1 < 4 * F.q ∧ p.2 ≤ k * F.g p.1 ∧ v = F.pi k p.1 + p.2
    then Classical.choose h else (0, 0)

noncomputable def mem (k : ℕ) : SolA (F.q + k * F.s) where
  valid X t := t.1 < F.q ∧ t.2 ≤ k * F.gI X t.1
  cls X t := t.1 + k * F.mu X t.1 + t.2
  kd X t := F.kd X t.1
  hh X t := F.hc X t.1
  pp X t := F.P X t.1 + k * F.gam X t.1
  ee X t := F.e X t.1
  zn v := F.zone (F.dcmp k v).1
  sx v := (F.dcmp k v).2 * (4 * F.q) + F.sx (F.dcmp k v).1
  B := 4 * (F.q + k * F.s) * (4 * F.q)

variable {F}

theorem dcmp_eq (hF : F.Ok) {k x i : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    F.dcmp k (F.pi k x + i) = (x, i) := by
  have h : ∃ p : ℕ × ℕ, p.1 < 4 * F.q ∧ p.2 ≤ k * F.g p.1 ∧ F.pi k x + i = F.pi k p.1 + p.2 :=
    ⟨(x, i), hx, hi, rfl⟩
  unfold dcmp; rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  obtain ⟨u1, u2⟩ := pi_uniq hF h1 hx h2 hi h3.symm
  exact Prod.ext u1 u2

theorem zn_eq (hF : F.Ok) {k x i : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    (F.mem k).zn (F.pi k x + i) = F.zone x := by
  show F.zone (F.dcmp k (F.pi k x + i)).1 = _
  rw [dcmp_eq hF hx hi]

theorem sx_eq (hF : F.Ok) {k x i : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    (F.mem k).sx (F.pi k x + i) = i * (4 * F.q) + F.sx x := by
  show (F.dcmp k (F.pi k x + i)).2 * (4 * F.q) + F.sx (F.dcmp k (F.pi k x + i)).1 = _
  rw [dcmp_eq hF hx hi]

theorem cons_eq (hF : F.Ok) {k x y i : ℕ} (hx : x < 4 * F.q) (hy : y < 4 * F.q)
    (hix : i ≤ k * F.g x) (hiy : i ≤ k * F.g y) (h : F.consB x y) :
    (F.mem k).consS (F.pi k x + i) (F.pi k y + i) := by
  unfold SolA.consS
  rw [zn_eq hF hx hix, zn_eq hF hy hiy, sx_eq hF hx hix, sx_eq hF hy hiy]
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, by omega⟩

theorem mod_self_add {a w N : ℕ} (h : a < N) : (a + w * N) % N = a := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem e1_eq (hF : F.Ok) {k X c i : ℕ} (hX : X < 3) (hc : c < F.q) (hi : i ≤ k * F.gI X c) :
    (F.mem k).e1 X (c, i) = F.pi k (F.x1 X c) + i := by
  obtain ⟨-, -, -, -, -, -, hx1, -, hg1, -⟩ := hF.shape X hX c hc
  have hr := pi_range hF (k := k) hx1 (i := i) (by rw [hg1]; exact hi)
  show ie1 (F.q + k * F.s) (c + k * F.mu X c + i) (F.hc X c) (F.P X c + k * F.gam X c)
    (F.kd X c) = _
  unfold ie1
  split_ifs with hk
  · obtain ⟨-, hx, -⟩ := hF.mid X hX c hc hk
    obtain ⟨a1, -⟩ := hF.apex X hX c hc (Or.inr hk)
    rw [hx]; unfold pi; rw [← a1]; ring
  · obtain ⟨E1, E2, -, -⟩ := hF.ends X hX c hc (by have := (hF.shape X hX c hc).1; omega)
    have key : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + (F.q + k * F.s) +
        (F.P X c + k * F.gam X c) = F.pi k (F.x1 X c) + i + F.w1 X c * (4 * (F.q + k * F.s)) := by
      have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + (F.q + k * F.s) +
          (F.P X c + k * F.gam X c) = (c + (F.hc X c + 1) * F.q + F.P X c) +
          k * (F.mu X c + (F.hc X c + 1) * F.s + F.gam X c) + i := by ring
      rw [this, E1, E2]; unfold pi; ring
    rw [key, mod_self_add hr]

theorem e2_eq (hF : F.Ok) {k X c i : ℕ} (hX : X < 3) (hc : c < F.q) (hi : i ≤ k * F.gI X c) :
    (F.mem k).e2 X (c, i) = F.pi k (F.x2 X c) + i := by
  obtain ⟨-, -, -, -, -, -, -, hx2, -, hg2⟩ := hF.shape X hX c hc
  have hr := pi_range hF (k := k) hx2 (i := i) (by rw [hg2]; exact hi)
  show ie2 (F.q + k * F.s) (c + k * F.mu X c + i) (F.hc X c) (F.P X c + k * F.gam X c)
    (F.e X c) (F.kd X c) = _
  unfold ie2
  split_ifs with hk
  · obtain ⟨hs, -, E1, E2⟩ := hF.mid X hX c hc hk
    have hh : (F.q + k * F.s) / 2 = F.q / 2 + k * (F.s / 2) := by
      obtain ⟨s', hs'⟩ : ∃ s', F.s = 2 * s' := ⟨F.s / 2, by omega⟩
      rw [hs', show k * (2 * s') = 2 * (k * s') by ring, Nat.add_mul_div_left _ _ (by norm_num)]
      congr 1; rw [Nat.mul_div_cancel_left _ (by norm_num)]
    have key : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + (F.q + k * F.s) +
        (F.q + k * F.s) / 2 = F.pi k (F.x2 X c) + i + F.w2 X c * (4 * (F.q + k * F.s)) := by
      rw [hh]
      have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + (F.q + k * F.s) +
          (F.q / 2 + k * (F.s / 2)) = (c + (F.hc X c + 1) * F.q + F.q / 2) +
          k * (F.mu X c + (F.hc X c + 1) * F.s + F.s / 2) + i := by ring
      rw [this, E1, E2]; unfold pi; ring
    rw [key, mod_self_add hr]
  · obtain ⟨-, -, E3, E4⟩ := hF.ends X hX c hc (by have := (hF.shape X hX c hc).1; omega)
    have key : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 2 * (F.q + k * F.s) =
        (F.pi k (F.x2 X c) + i + F.w2 X c * (4 * (F.q + k * F.s))) +
          (F.P X c + k * F.gam X c) + F.e X c := by
      have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 2 * (F.q + k * F.s) =
          (c + (F.hc X c + 2) * F.q) + k * (F.mu X c + (F.hc X c + 2) * F.s) + i := by ring
      rw [this, E3, E4]; unfold pi; ring
    rw [key, show F.pi k (F.x2 X c) + i + F.w2 X c * (4 * (F.q + k * F.s)) +
        (F.P X c + k * F.gam X c) + F.e X c - (F.P X c + k * F.gam X c) - F.e X c =
        F.pi k (F.x2 X c) + i + F.w2 X c * (4 * (F.q + k * F.s)) by omega, mod_self_add hr]

theorem corner_eq (hF : F.Ok) {k X c i : ℕ} (hX : X < 3) (hc : c < F.q)
    (hk : F.kd X c = 0 ∨ F.kd X c = 2) :
    (F.mem k).corner X (c, i) = F.pi k (c + F.hc X c * F.q) + i := by
  obtain ⟨a1, -⟩ := hF.apex X hX c hc hk
  show c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) = _
  unfold pi; rw [← a1]; ring

theorem corner_lt (hF : F.Ok) {X c : ℕ} (hX : X < 3) (hc : c < F.q) :
    c + F.hc X c * F.q < 4 * F.q := by
  have := (hF.shape X hX c hc).2.1
  have : F.hc X c * F.q ≤ 3 * F.q := Nat.mul_le_mul_right _ (by omega)
  omega

theorem mem_ok (hF : F.Ok) (k : ℕ) : (F.mem k).Ok where
  m2 := by have := hF.q2; show 2 ≤ F.q + k * F.s; omega
  shape := by
    rintro X ⟨c, i⟩ hX ⟨hc, hi⟩
    dsimp only at hc hi
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hF.shape X hX c hc
    have m1 : k * F.gI X c + k * F.mu X c ≤ k * F.s := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have m2 : k * (2 * F.gam X c) ≤ k * F.s := Nat.mul_le_mul_left _ a4
    refine ⟨?_, a2, a1, a3, fun hk => ?_⟩
    · show c + k * F.mu X c + i < F.q + k * F.s
      omega
    · obtain ⟨b1, b2⟩ := a6 hk
      show 1 ≤ 2 * (F.P X c + k * F.gam X c) + F.e X c ∧
        2 * (F.P X c + k * F.gam X c) + F.e X c + 1 ≤ F.q + k * F.s
      rw [show k * (2 * F.gam X c) = 2 * (k * F.gam X c) by ring] at m2
      omega
  surj := by
    intro X v hX hv
    obtain ⟨c, hc, i, hi, e⟩ := chain_surj hF (by omega : X < 4) hv
    exact ⟨(c, i), ⟨hc, hi⟩, e.symm⟩
  inj := by
    rintro X ⟨c, i⟩ ⟨c', i'⟩ hX ⟨hc, hi⟩ ⟨hc', hi'⟩ h
    dsimp only at hc hi hc' hi'
    obtain ⟨u1, u2⟩ := chain_inj hF (by omega : X < 4) hc hc' hi hi' h
    rw [u1, u2]
  s1 := by
    rintro X Y ⟨c, i⟩ ⟨c', i'⟩ hX hY hXY ⟨hc, hi⟩ ⟨hc', hi'⟩ -
    obtain ⟨-, -, -, -, -, -, x1l, x2l, g1, g2⟩ := hF.shape X hX c hc
    obtain ⟨-, -, -, -, -, -, y1l, y2l, h1, h2⟩ := hF.shape Y hY c' hc'
    rw [e1_eq hF hX hc hi, e2_eq hF hX hc hi, e1_eq hF hY hc' hi', e2_eq hF hY hc' hi']
    rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
    · have u1 := pi_uniq hF x1l y1l (by rw [g1]; exact hi) (by rw [h1]; exact hi') p1
      have u2 := pi_uniq hF x2l y2l (by rw [g2]; exact hi) (by rw [h2]; exact hi') p2
      exact hF.s1 X hX Y hY hXY c hc c' hc' (Or.inl ⟨u1.1, u2.1⟩)
    · have u1 := pi_uniq hF x1l y2l (by rw [g1]; exact hi) (by rw [h2]; exact hi') p1
      have u2 := pi_uniq hF x2l y1l (by rw [g2]; exact hi) (by rw [h1]; exact hi') p2
      exact hF.s1 X hX Y hY hXY c hc c' hc' (Or.inr ⟨u1.1, u2.1⟩)
  cov := by
    intro v X hv hX
    obtain ⟨x, hx, i, hi, rfl⟩ := pi_exists hF hv
    rcases hF.covr x hx X hX with hz | ⟨hc, hm⟩
    · left; rw [zn_eq hF hx hi, hz]
    · right
      set c := F.cov x X
      obtain ⟨-, -, -, -, -, -, -, -, g1, g2⟩ := hF.shape X hX c hc
      rcases hm with h | h | ⟨hk, h⟩
      · have hi' : i ≤ k * F.gI X c := by rw [← g1, ← h]; exact hi
        exact ⟨(c, i), ⟨hc, hi'⟩, Or.inl (by rw [e1_eq hF hX hc hi', ← h])⟩
      · have hi' : i ≤ k * F.gI X c := by rw [← g2, ← h]; exact hi
        exact ⟨(c, i), ⟨hc, hi'⟩, Or.inr (Or.inl (by rw [e2_eq hF hX hc hi', ← h]))⟩
      · have hi' : i ≤ k * F.gI X c := by
          rw [← (hF.apex X hX c hc (Or.inl hk)).2, ← h]; exact hi
        refine ⟨(c, i), ⟨hc, hi'⟩, Or.inr (Or.inr ⟨hk, ?_⟩)⟩
        rw [corner_eq hF hX hc (Or.inl hk), ← h]
  feet := by
    rintro X ⟨c, i⟩ hX ⟨hc, hi⟩ hk
    obtain ⟨-, -, -, -, -, -, x1l, x2l, g1, g2⟩ := hF.shape X hX c hc
    rw [e1_eq hF hX hc hi, e2_eq hF hX hc hi]
    exact cons_eq hF x1l x2l (by rw [g1]; exact hi) (by rw [g2]; exact hi) (hF.feet X hX c hc hk)
  dia := by
    intro v hv
    obtain ⟨c, hc, i, hi, rfl⟩ := chain_surj hF (by omega : 3 < 4) hv
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hF.dia c hc
    have hu : c + F.hD c * F.q < 4 * F.q := by
      have : F.hD c * F.q ≤ 3 * F.q := Nat.mul_le_mul_right _ (by omega)
      omega
    have hiu : i ≤ k * F.g (c + F.hD c * F.q) := by rw [d6]; exact hi
    have hix : i ≤ k * F.g (F.xD c) := by rw [d7]; exact hi
    refine ⟨F.hD c, d1, ?_⟩
    have k1 : c + k * F.mu 3 c + i + F.hD c * (F.q + k * F.s) =
        F.pi k (c + F.hD c * F.q) + i := by
      unfold pi; rw [← d4]; ring
    have k2 : c + k * F.mu 3 c + i + F.hD c * (F.q + k * F.s) + 2 * (F.q + k * F.s) =
        F.pi k (F.xD c) + i + F.wD c * (4 * (F.q + k * F.s)) := by
      have : c + k * F.mu 3 c + i + F.hD c * (F.q + k * F.s) + 2 * (F.q + k * F.s) =
          (c + (F.hD c + 2) * F.q) + k * (F.mu 3 c + (F.hD c + 2) * F.s) + i := by ring
      rw [this, d3, d5]; unfold pi; ring
    rw [k2, k1, mod_self_add (pi_range hF d2 hix), Nat.mod_eq_of_lt (pi_range hF hu hiu)]
    exact cons_eq hF hu d2 hiu hix d8
  code := by
    intro v hv
    obtain ⟨x, hx, i, hi, rfl⟩ := pi_exists hF hv
    obtain ⟨c1, c2, -⟩ := hF.code x hx
    refine ⟨by rw [zn_eq hF hx hi]; exact c1, ?_⟩
    rw [sx_eq hF hx hi]
    have hr := pi_range hF hx hi
    have : (i + 1) * (4 * F.q) ≤ 4 * (F.q + k * F.s) * (4 * F.q) :=
      Nat.mul_le_mul_right _ (by unfold pi at hr; omega)
    show i * (4 * F.q) + F.sx x < 4 * (F.q + k * F.s) * (4 * F.q)
    rw [Nat.add_mul] at this
    omega
  sinj := by
    intro v v' hv hv' hz hs
    obtain ⟨x, hx, i, hi, rfl⟩ := pi_exists hF hv
    obtain ⟨x', hx', i', hi', rfl⟩ := pi_exists hF hv'
    rw [zn_eq hF hx hi, zn_eq hF hx' hi'] at hz
    rw [sx_eq hF hx hi, sx_eq hF hx' hi'] at hs
    obtain ⟨-, c2, d1⟩ := hF.code x hx
    obtain ⟨-, c2', d1'⟩ := hF.code x' hx'
    have q0 : 0 < 4 * F.q := by omega
    have hd := congrArg (· / (4 * F.q)) hs
    have hm := congrArg (· % (4 * F.q)) hs
    rw [Nat.mul_comm i, Nat.mul_comm i', Nat.mul_add_div q0, Nat.mul_add_div q0,
      Nat.div_eq_of_lt c2, Nat.div_eq_of_lt c2'] at hd
    rw [Nat.mul_comm i, Nat.mul_comm i', Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt c2, Nat.mod_eq_of_lt c2'] at hm
    have : x = x' := by rw [← d1, ← d1', hz, hm]
    subst this
    omega

/-- **Theorem C** (generic, with Theorem A): every member of a family gives a cover. -/
theorem famC (hF : F.Ok) (k : ℕ) :
    Outerthickness.CoveredByCircular (4 * (F.q + k * F.s) + 3) (F.q + k * F.s + 1) :=
  genA (F.mem k) (mem_ok hF k)

end Fam

end OTG
