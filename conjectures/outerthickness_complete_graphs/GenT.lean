import conjectures.outerthickness_complete_graphs.GenC
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs

/-!
# Twisted solutions and twisted families, lifted (PROOF.md, section 3d)

A *twisted family* (`TF`) is the data of a growing twisted family of PROOF.md, section 3d
(base size `q`, step `s`, type `eps ∈ {1, 3}`, reach `beta`), written as tables in the style of
`Fam` (GenC.lean). A single twisted solution is the case `s = 0`, `g = 0`.

Letters `X = 0, 1, 2`; `X = 3` stands for the set `D` of diameters in `mu`, `gI`. For the base
item of letter `X` and class `c`: `kd` (0 tripod, 1 ear), anchor `c + hc * q` (`hc` may be
`≥ 4`: any representative of the anchor mod `4q`), `P`, `e`, `gam`, `mu`, `gI`; its vertices,
reduced mod `4q` with wrap counts: the corner `x0` (`w0`) of a tripod, and the two ends of its
edge `x1` (`w1`), `x2` (`w2`). For a tripod `x1 = z + eps q + P`, `x2 = z + 2q - P - e`; for an
ear `x1 = b + P`, `x2 = b + eps q - P - e` (before reduction). Diameters as in `Fam`.
`zone`, `sx`, `dec` give an order of the last graph of the base; `tA`, `tB` give, for every
vertex `x`, the number `tau x = tA x * κ + tB x`, where `d = 4 κ + eps` is the lifting
factor: the sheet of `x` on the lifted path (see below).

**What is proved** (`TF.cover`): if the tables satisfy `TF.Ok` (finite conditions, checked by
`decide` for each table), then for every `k` and every `d ≥ beta` with `d % 4 = eps`, the
complete graph on `4 d (q + k s) + 3` vertices is covered by `d (q + k s) + 1` graphs with
circular drawings. The proof builds directly a strict solution of size `d (q + k s)` in the
form `SolA` (GenA.lean): the member of size `M = q + k s` of the family (proof of Theorem G),
lifted by `d` (proof of Theorem E), and applies `genA` (Theorem A).

Every vertex of `Z_{4 d M}` is written uniquely as `V x i t = π x + i + 4 M (t % d)` with
`x < 4q`, `i ≤ k g x` (`π x = x + k Λ x`, as in GenC), `t` a sheet. The order of the last
graph: zone of `x`, then the path sheet `(t - tau x) mod d`, then `i`, then `sx x`.
-/

namespace OTG
open OT

structure TF where
  q : ℕ
  s : ℕ
  eps : ℕ
  beta : ℕ
  kd : ℕ → ℕ → ℕ
  hc : ℕ → ℕ → ℕ
  P : ℕ → ℕ → ℕ
  e : ℕ → ℕ → ℕ
  gam : ℕ → ℕ → ℕ
  mu : ℕ → ℕ → ℕ
  gI : ℕ → ℕ → ℕ
  x0 : ℕ → ℕ → ℕ
  w0 : ℕ → ℕ → ℕ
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
  tA : ℕ → ℕ
  tB : ℕ → ℕ

namespace TF

variable (F : TF)

def consB (x y : ℕ) : Prop := F.zone x = F.zone y ∧ (F.sx y = F.sx x + 1 ∨ F.sx x = F.sx y + 1)

instance (x y : ℕ) : Decidable (F.consB x y) := by unfold consB; exact inferInstance

def edgeEq (X c Y c' : ℕ) : Prop :=
  (F.x1 X c = F.x1 Y c' ∧ F.x2 X c = F.x2 Y c') ∨ (F.x1 X c = F.x2 Y c' ∧ F.x2 X c = F.x1 Y c')

instance (X c Y c' : ℕ) : Decidable (F.edgeEq X c Y c') := by unfold edgeEq; exact inferInstance

/-- the linear forms `a κ + b` and `a' κ + b'` are congruent mod `4 κ + eps` for every `κ` -/
def lc (a b a' b' : ℕ) : Prop := a % 4 = a' % 4 ∧ F.eps * a + 4 * b' = F.eps * a' + 4 * b

instance (a b a' b' : ℕ) : Decidable (F.lc a b a' b') := by unfold lc; exact inferInstance

/-- multiple of `q` from the anchor to the first end of the edge -/
def o1 (X c : ℕ) : ℕ := if F.kd X c = 0 then F.eps else 0
/-- multiple of `q` from the anchor to the second end of the edge (before subtracting `P + e`) -/
def o2 (X c : ℕ) : ℕ := if F.kd X c = 0 then 2 else F.eps

structure Ok : Prop where
  q2 : 2 ≤ F.q
  eps13 : F.eps = 1 ∨ F.eps = 3
  lam0 : F.lam 0 = 0
  lamS : ∀ x < 4 * F.q, F.lam (x + 1) = F.lam x + F.g x
  lamN : F.lam (4 * F.q) = 4 * F.s
  shape : ∀ X < 3, ∀ c < F.q, F.kd X c ≤ 1 ∧ F.e X c ≤ 1 ∧
    2 * F.gam X c ≤ F.beta * F.s ∧ F.mu X c + F.gI X c ≤ F.s ∧
    1 ≤ 2 * F.P X c + F.e X c ∧ 2 * F.P X c + F.e X c + 1 ≤ F.beta * F.q ∧
    F.x1 X c < 4 * F.q ∧ F.x2 X c < 4 * F.q ∧ F.g (F.x1 X c) = F.gI X c ∧
    F.g (F.x2 X c) = F.gI X c
  ends : ∀ X < 3, ∀ c < F.q,
    c + F.hc X c * F.q + F.o1 X c * F.q + F.P X c = F.x1 X c + 4 * F.q * F.w1 X c ∧
    F.mu X c + F.hc X c * F.s + F.o1 X c * F.s + F.gam X c =
      F.lam (F.x1 X c) + 4 * F.s * F.w1 X c ∧
    c + F.hc X c * F.q + F.o2 X c * F.q = F.x2 X c + 4 * F.q * F.w2 X c + F.P X c + F.e X c ∧
    F.mu X c + F.hc X c * F.s + F.o2 X c * F.s =
      F.lam (F.x2 X c) + 4 * F.s * F.w2 X c + F.gam X c
  apex : ∀ X < 3, ∀ c < F.q, F.kd X c = 0 →
    F.x0 X c < 4 * F.q ∧ c + F.hc X c * F.q = F.x0 X c + 4 * F.q * F.w0 X c ∧
    F.mu X c + F.hc X c * F.s = F.lam (F.x0 X c) + 4 * F.s * F.w0 X c ∧
    F.g (F.x0 X c) = F.gI X c
  chain0 : ∀ X < 4, F.mu X 0 = 0 ∧ F.mu X (F.q - 1) + F.gI X (F.q - 1) = F.s
  chainS : ∀ X < 4, ∀ c < F.q - 1, F.mu X (c + 1) = F.mu X c + F.gI X c
  s1 : ∀ X < 3, ∀ Y < 3, X ≠ Y → ∀ c < F.q, ∀ c' < F.q, ¬ F.edgeEq X c Y c'
  covr : ∀ x < 4 * F.q, ∀ X < 3, F.zone x = X ∨ (F.cov x X < F.q ∧
    (x = F.x1 X (F.cov x X) ∨ x = F.x2 X (F.cov x X) ∨
      (F.kd X (F.cov x X) = 0 ∧ x = F.x0 X (F.cov x X))))
  feet : ∀ X < 3, ∀ c < F.q, F.kd X c = 0 → F.consB (F.x1 X c) (F.x2 X c) ∧
    F.lc (F.tA (F.x2 X c) + 1) (F.tB (F.x2 X c) + F.w1 X c)
      (F.tA (F.x1 X c) + 2) (F.tB (F.x1 X c) + F.w2 X c + F.eps / 2)
  dia : ∀ c < F.q, F.hD c < 4 ∧ F.xD c < 4 * F.q ∧
    c + (F.hD c + 2) * F.q = F.xD c + 4 * F.q * F.wD c ∧
    F.mu 3 c + F.hD c * F.s = F.lam (c + F.hD c * F.q) ∧
    F.mu 3 c + (F.hD c + 2) * F.s = F.lam (F.xD c) + 4 * F.s * F.wD c ∧
    F.g (c + F.hD c * F.q) = F.gI 3 c ∧ F.g (F.xD c) = F.gI 3 c ∧
    F.consB (c + F.hD c * F.q) (F.xD c) ∧
    F.lc (F.tA (F.xD c)) (F.tB (F.xD c))
      (F.tA (c + F.hD c * F.q) + 2) (F.tB (c + F.hD c * F.q) + F.wD c + F.eps / 2)
  code : ∀ x < 4 * F.q, F.zone x < 3 ∧ F.sx x < 4 * F.q ∧ F.dec (F.zone x) (F.sx x) = x

/-! ## The map `π` (as in GenC) -/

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

/-! ## Chains of classes (condition (G4)), as in GenC -/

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

theorem chain_lt (hF : F.Ok) {X k c i : ℕ} (hX : X < 4) (hc : c < F.q) (hi : i ≤ k * F.gI X c) :
    c + k * F.mu X c + i < F.q + k * F.s := by
  have := (hF.chain0 X hX).2
  have m1 : F.mu X c + F.gI X c ≤ F.s := by
    have hm := chain_mono hF hX (a := c) (b := F.q - 1) (by omega) (by have := hF.q2; omega)
    -- μ(c) + g(c) ≤ μ(q-1) + g(q-1) = s
    rcases Nat.lt_or_ge c (F.q - 1) with h | h
    · have e := hF.chainS X hX c h
      have := chain_mono hF hX (a := c + 1) (b := F.q - 1) (by omega) (by have := hF.q2; omega)
      omega
    · have : c = F.q - 1 := by omega
      subst this; omega
  have : k * (F.mu X c + F.gI X c) ≤ k * F.s := Nat.mul_le_mul_left _ m1
  rw [Nat.mul_add] at this
  omega

end TF

/-! ## Arithmetic -/

theorem mod_split {a N T d : ℕ} (ha : a < N) (hd : 0 < d) :
    (a + N * T) % (N * d) = a + N * (T % d) := by
  have h1 : a + N * T = (a + N * (T % d)) + (N * d) * (T / d) := by
    have := Nat.mod_add_div T d
    calc a + N * T = a + N * (T % d + d * (T / d)) := by rw [this]
      _ = _ := by ring
  have h2 : a + N * (T % d) < N * d := by
    have : T % d + 1 ≤ d := Nat.mod_lt _ hd
    have : N * (T % d + 1) ≤ N * d := Nat.mul_le_mul_left _ this
    rw [Nat.mul_add] at this
    omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

theorem lc_mod {eps a b a' b' κ : ℕ} (h1 : a % 4 = a' % 4) (h2 : eps * a + 4 * b' = eps * a' + 4 * b) :
    (a * κ + b) % (4 * κ + eps) = (a' * κ + b') % (4 * κ + eps) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ a = 4 * j + r := ⟨a / 4, a % 4, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod a 4).symm⟩
  obtain ⟨j', rfl⟩ : ∃ j', a' = 4 * j' + r := ⟨a' / 4, by omega⟩
  have h3 : eps * j + b' = eps * j' + b := by
    have : 4 * (eps * j + b') = 4 * (eps * j' + b) := by
      have := h2; ring_nf; ring_nf at this; omega
    omega
  have : (4 * j + r) * κ + b + j' * (4 * κ + eps) = (4 * j' + r) * κ + b' + j * (4 * κ + eps) := by
    have : b + j' * eps = b' + j * eps := by
      have := h3; rw [Nat.mul_comm eps j, Nat.mul_comm eps j'] at this; omega
    calc (4 * j + r) * κ + b + j' * (4 * κ + eps)
        = (4 * j + r) * κ + 4 * j' * κ + (b + j' * eps) := by ring
      _ = (4 * j + r) * κ + 4 * j' * κ + (b' + j * eps) := by rw [this]
      _ = _ := by ring
  have := congrArg (· % (4 * κ + eps)) this
  simpa [Nat.add_mul_mod_self_right] using this

/-- the path sheet is preserved along an edge whose two ends satisfy the sheet relation -/
theorem sheet_eq {d sh A B τ1 τ2 : ℕ} (hd : 0 < d) (h : (τ2 + A) % d = (τ1 + B) % d) :
    (sh + A + (d - 1) * τ1) % d = (sh + B + (d - 1) * τ2) % d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e1 : (sh + A + d' * τ1) % (d' + 1) =
      (sh + A + d' * τ1 + (d' + 1) * τ2) % (d' + 1) := by
    rw [Nat.add_mul_mod_self_left]
  have e2 : (sh + B + d' * τ2) % (d' + 1) =
      (sh + B + d' * τ2 + (d' + 1) * τ1) % (d' + 1) := by
    rw [Nat.add_mul_mod_self_left]
  rw [e1, e2]
  have f1 : sh + A + d' * τ1 + (d' + 1) * τ2 = (sh + d' * τ1 + d' * τ2) + (τ2 + A) := by ring
  have f2 : sh + B + d' * τ2 + (d' + 1) * τ1 = (sh + d' * τ1 + d' * τ2) + (τ1 + B) := by ring
  rw [f1, f2, Nat.add_mod, h, ← Nat.add_mod]

/-- returning to the sheet `t` -/
theorem sheet_back {d t W : ℕ} (hd : 0 < d) : ((t + (d - 1) * W) % d + W) % d = t % d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.mod_add_mod, show t + d' * W + W = t + (d' + 1) * W by ring, Nat.add_mul_mod_self_left]

theorem coprime4 {d : ℕ} (hd : d % 2 = 1) : Nat.gcd d 4 = 1 := by
  have : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have := Nat.Coprime.pow_right 2 this
  simpa using this

theorem sheet_inj {d h a b : ℕ} (hd : d % 2 = 1) (ha : a < d) (hb : b < d)
    (e : (h + 4 * a) % d = (h + 4 * b) % d) : a = b := by
  have e' : 4 * a ≡ 4 * b [MOD d] := Nat.ModEq.add_left_cancel' h e
  have := Nat.ModEq.cancel_left_of_coprime (coprime4 hd) e'
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem sheet_surj {d h j : ℕ} (hd : d % 2 = 1) (hj : j < d) :
    ∃ a, a < d ∧ (h + 4 * a) % d = j := by
  have d0 : 0 < d := by omega
  let f : Fin d → Fin d := fun a => ⟨(h + 4 * a.1) % d, Nat.mod_lt _ d0⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg Fin.val hab
    exact Fin.ext (sheet_inj hd a.2 b.2 this)
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hf) ⟨j, hj⟩
  exact ⟨a.1, a.2, congrArg Fin.val ha⟩


/-! ## The lifted member -/

theorem rm_split {R m : ℕ} : R % m + R % (4 * m) / m * m = R % (4 * m) := by
  have h : R % m = R % (4 * m) % m := (Nat.mod_mod_of_dvd R (Dvd.intro_left 4 rfl)).symm
  rw [h, Nat.mod_add_div']

theorem e1_raw {m R p kd : ℕ} (hk : kd ≤ 1) :
    ie1 m (R % m) (R % (4 * m) / m) p kd = (R + m + p) % (4 * m) := by
  unfold ie1
  rw [if_neg (by omega), rm_split, Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc]

theorem e2_raw {m R p e kd : ℕ} (hk : kd ≤ 1) :
    ie2 m (R % m) (R % (4 * m) / m) p e kd = (R % (4 * m) + 2 * m - p - e) % (4 * m) := by
  unfold ie2
  rw [if_neg (by omega), rm_split]

theorem sub_mod {N A Y Z j : ℕ} (hz : Z ≤ N / 2) (hN : N % 2 = 0)
    (h : A + N / 2 = Y + Z + N * j) : (A % N + N / 2 - Z) % N = Y % N := by
  have hA := Nat.mod_add_div A N
  generalize A % N = a at hA
  generalize A / N = b at hA
  subst hA
  have : a + N / 2 - Z + N * b = Y + N * j := by
    have : N * b + N / 2 = N / 2 + N * b := by ring
    omega
  have := congrArg (· % N) this
  simp only [Nat.add_mul_mod_self_left] at this
  exact this

namespace TF

variable (F : TF)

/-- the vertex `π x + i` on the sheet `t` of the lift -/
def V (k d x i t : ℕ) : ℕ := F.pi k x + i + 4 * (F.q + k * F.s) * (t % d)

def tau (d x : ℕ) : ℕ := F.tA x * (d / 4) + F.tB x

/-- the path sheet of the vertex `V x i t` -/
def psh (d x t : ℕ) : ℕ := (t + (d - 1) * F.tau d x) % d

/-- sheet offsets of the two ends of the edge of an item, relative to the sheet of its anchor -/
def s1o (d X c : ℕ) : ℕ := if F.kd X c = 0 then d / 4 else 0
def s2o (d X c : ℕ) : ℕ := if F.kd X c = 0 then 2 * (d / 4) + F.eps / 2 else d / 4

noncomputable def dcmp (k d v : ℕ) : ℕ × ℕ × ℕ := by
  classical
  exact if h : ∃ p : ℕ × ℕ × ℕ, p.1 < 4 * F.q ∧ p.2.1 ≤ k * F.g p.1 ∧ p.2.2 < d ∧
      v = F.V k d p.1 p.2.1 p.2.2 then Classical.choose h else (0, 0, 0)

/-- the anchor of the item `(X, c)`, growth index `i`, sheet `sh` -/
def anc (k X c i sh : ℕ) : ℕ :=
  c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh

/-- the corner (anchor for a tripod, anchor minus `m` for an ear), not reduced -/
def raw (k d X c i sh : ℕ) : ℕ :=
  F.anc k X c i sh + (if F.kd X c = 0 then 0 else 3 * (d * (F.q + k * F.s)))

noncomputable def sol (k d : ℕ) : SolA (d * (F.q + k * F.s)) where
  valid X t := t.1 < F.q * d ∧ t.2 ≤ k * F.gI X (t.1 % F.q)
  cls X t := F.raw k d X (t.1 % F.q) t.2 (t.1 / F.q) % (d * (F.q + k * F.s))
  kd X t := F.kd X (t.1 % F.q)
  hh X t := F.raw k d X (t.1 % F.q) t.2 (t.1 / F.q) % (4 * (d * (F.q + k * F.s))) /
    (d * (F.q + k * F.s))
  pp X t := F.P X (t.1 % F.q) + k * F.gam X (t.1 % F.q)
  ee X t := F.e X (t.1 % F.q)
  zn v := F.zone (F.dcmp k d v).1
  sx v := (F.psh d (F.dcmp k d v).1 (F.dcmp k d v).2.2 * (4 * (F.q + k * F.s)) +
    (F.dcmp k d v).2.1) * (4 * F.q) + F.sx (F.dcmp k d v).1
  B := d * (4 * (F.q + k * F.s)) * (4 * F.q)

variable {F}

section lift

variable (hF : F.Ok) {k d κ : ℕ} (hκ : d = 4 * κ + F.eps)
include hF hκ

theorem d_pos : 0 < d := by have := hF.eps13; omega

theorem d_odd : d % 2 = 1 := by have := hF.eps13; omega

theorem d_div : d / 4 = κ := by have := hF.eps13; omega

theorem V_lt {x i t : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    F.V k d x i t < 4 * (d * (F.q + k * F.s)) := by
  have h1 := pi_range hF (k := k) hx hi
  have h2 : t % d + 1 ≤ d := Nat.mod_lt _ (d_pos hF hκ)
  have h3 : 4 * (F.q + k * F.s) * (t % d + 1) ≤ 4 * (F.q + k * F.s) * d :=
    Nat.mul_le_mul_left _ h2
  unfold V
  rw [Nat.mul_add, Nat.mul_one] at h3
  have : 4 * (d * (F.q + k * F.s)) = 4 * (F.q + k * F.s) * d := by ring
  omega

theorem V_mod {x i T : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    (F.pi k x + i + 4 * (F.q + k * F.s) * T) % (4 * (d * (F.q + k * F.s))) = F.V k d x i T := by
  rw [show 4 * (d * (F.q + k * F.s)) = 4 * (F.q + k * F.s) * d by ring]
  exact mod_split (pi_range hF hx hi) (d_pos hF hκ)

theorem V_uniq {x i t x' i' t' : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x)
    (hx' : x' < 4 * F.q) (hi' : i' ≤ k * F.g x') (h : F.V k d x i t = F.V k d x' i' t') :
    x = x' ∧ i = i' ∧ t % d = t' % d := by
  have a1 := pi_range hF (k := k) hx hi
  have a2 := pi_range hF (k := k) hx' hi'
  unfold V at h
  generalize 4 * (F.q + k * F.s) = N at a1 a2 h
  have h1 := congrArg (· % N) h
  have h2 := congrArg (· / N) h
  have N0 : 0 < N := by omega
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at h1
  simp only [Nat.add_mul_div_left _ _ N0, Nat.div_eq_of_lt a1, Nat.div_eq_of_lt a2] at h2
  obtain ⟨u1, u2⟩ := pi_uniq hF hx hx' hi hi' h1
  exact ⟨u1, u2, by omega⟩

theorem V_exists {v : ℕ} (hv : v < 4 * (d * (F.q + k * F.s))) :
    ∃ x, x < 4 * F.q ∧ ∃ i, i ≤ k * F.g x ∧ ∃ t, t < d ∧ v = F.V k d x i t := by
  have N0 : 0 < 4 * (F.q + k * F.s) := by have := hF.q2; omega
  have hr : v % (4 * (F.q + k * F.s)) < 4 * (F.q + k * F.s) := Nat.mod_lt _ N0
  obtain ⟨x, hx, i, hi, e⟩ := pi_exists hF hr
  have ht : v / (4 * (F.q + k * F.s)) < d := by
    rw [Nat.div_lt_iff_lt_mul N0]
    rw [show 4 * (d * (F.q + k * F.s)) = d * (4 * (F.q + k * F.s)) by ring] at hv
    exact hv
  refine ⟨x, hx, i, hi, v / (4 * (F.q + k * F.s)), ht, ?_⟩
  unfold V
  rw [Nat.mod_eq_of_lt ht, ← e]
  exact (Nat.mod_add_div v _).symm

theorem dcmp_eq {x i t : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    F.dcmp k d (F.V k d x i t) = (x, i, t % d) := by
  have d0 := d_pos hF hκ
  have h : ∃ p : ℕ × ℕ × ℕ, p.1 < 4 * F.q ∧ p.2.1 ≤ k * F.g p.1 ∧ p.2.2 < d ∧
      F.V k d x i t = F.V k d p.1 p.2.1 p.2.2 :=
    ⟨(x, i, t % d), hx, hi, Nat.mod_lt _ d0, by unfold V; rw [Nat.mod_mod]⟩
  unfold dcmp; rw [dif_pos h]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec h
  obtain ⟨u1, u2, u3⟩ := V_uniq hF hκ hx hi h1 h2 h4
  rw [Nat.mod_eq_of_lt h3] at u3
  exact Prod.ext u1.symm (Prod.ext u2.symm u3.symm)

theorem zn_eq {x i t : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    (F.sol k d).zn (F.V k d x i t) = F.zone x := by
  show F.zone (F.dcmp k d _).1 = _
  rw [dcmp_eq hF hκ hx hi]

theorem sx_eq {x i t : ℕ} (hx : x < 4 * F.q) (hi : i ≤ k * F.g x) :
    (F.sol k d).sx (F.V k d x i t) =
      (F.psh d x t * (4 * (F.q + k * F.s)) + i) * (4 * F.q) + F.sx x := by
  show (F.psh d (F.dcmp k d _).1 (F.dcmp k d _).2.2 * (4 * (F.q + k * F.s)) +
    (F.dcmp k d _).2.1) * (4 * F.q) + F.sx (F.dcmp k d _).1 = _
  rw [dcmp_eq hF hκ hx hi]
  simp only
  unfold psh
  rw [Nat.mod_add_mod]

theorem psh_lt {x t : ℕ} : F.psh d x t < d := Nat.mod_lt _ (d_pos hF hκ)

/-- consecutive vertices of the order of the last graph -/
theorem cons_eq {x y i T U : ℕ} (hx : x < 4 * F.q) (hy : y < 4 * F.q)
    (hix : i ≤ k * F.g x) (hiy : i ≤ k * F.g y) (h : F.consB x y)
    (hp : F.psh d x T = F.psh d y U) :
    (F.sol k d).consS (F.V k d x i T) (F.V k d y i U) := by
  unfold SolA.consS
  rw [zn_eq hF hκ hx hix, zn_eq hF hκ hy hiy, sx_eq hF hκ hx hix, sx_eq hF hκ hy hiy, hp]
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, by omega⟩

/-- the sheet relation of the tables gives equal path sheets -/
theorem psh_rel {x y T A B a b a' b' : ℕ} (hl : F.lc a b a' b')
    (hy : F.tau d y + A = a * κ + b) (hx : F.tau d x + B = a' * κ + b') :
    F.psh d x (T + A) = F.psh d y (T + B) := by
  have h := lc_mod (κ := κ) hl.1 hl.2
  rw [← hκ, ← hy, ← hx] at h
  unfold psh
  exact sheet_eq (d_pos hF hκ) h

theorem tau_eq {x : ℕ} : F.tau d x = F.tA x * κ + F.tB x := by
  unfold tau; rw [d_div hF hκ]

/-! ### The vertices of the items -/

variable {X c i : ℕ} (hX : X < 3) (hc : c < F.q) (hi : i ≤ k * F.gI X c)
include hX hc hi

theorem anc_class (sh : ℕ) :
    F.raw k d X c i sh % (d * (F.q + k * F.s)) =
      (c + k * F.mu X c + i) + (F.q + k * F.s) * ((F.hc X c + 4 * sh) % d) := by
  have hC := chain_lt hF (by omega : X < 4) hc hi
  have e : F.anc k X c i sh = (c + k * F.mu X c + i) + (F.q + k * F.s) * (F.hc X c + 4 * sh) := by
    unfold anc; ring
  have : F.raw k d X c i sh % (d * (F.q + k * F.s)) = F.anc k X c i sh % ((F.q + k * F.s) * d) := by
    unfold raw
    rw [Nat.mul_comm d]
    split_ifs
    · rfl
    · rw [show 3 * ((F.q + k * F.s) * d) = (F.q + k * F.s) * d * 3 by ring, Nat.add_mul_mod_self_left]
  rw [this, e, mod_split hC (d_pos hF hκ)]

theorem item_e1 (sh : ℕ) :
    (F.raw k d X c i sh + d * (F.q + k * F.s) + (F.P X c + k * F.gam X c)) %
      (4 * (d * (F.q + k * F.s))) = F.V k d (F.x1 X c) i (sh + F.w1 X c + F.s1o d X c) := by
  obtain ⟨-, -, -, -, -, -, hx1, -, hg1, -⟩ := hF.shape X hX c hc
  obtain ⟨E1, E2, -, -⟩ := hF.ends X hX c hc
  have hi1 : i ≤ k * F.g (F.x1 X c) := by rw [hg1]; exact hi
  rw [← V_mod hF hκ hx1 hi1]
  unfold raw s1o anc
  unfold o1 at E1 E2
  rw [d_div hF hκ]
  split_ifs with hk
  · rw [if_pos hk] at E1 E2
    congr 1
    have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh + 0 +
        d * (F.q + k * F.s) + (F.P X c + k * F.gam X c) =
        (c + F.hc X c * F.q + F.eps * F.q + F.P X c) +
        k * (F.mu X c + F.hc X c * F.s + F.eps * F.s + F.gam X c) + i +
        4 * (F.q + k * F.s) * (sh + κ) := by rw [hκ]; ring
    rw [this, E1, E2]; unfold pi; ring
  · rw [if_neg hk] at E1 E2
    have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh +
        3 * (d * (F.q + k * F.s)) + d * (F.q + k * F.s) + (F.P X c + k * F.gam X c) =
        ((c + F.hc X c * F.q + 0 * F.q + F.P X c) +
        k * (F.mu X c + F.hc X c * F.s + 0 * F.s + F.gam X c) + i +
        4 * (F.q + k * F.s) * sh) + (4 * (d * (F.q + k * F.s))) * 1 := by ring
    rw [this, Nat.add_mul_mod_self_left, E1, E2]
    congr 1; unfold pi; ring

theorem item_e2 (sh : ℕ) :
    F.raw k d X c i sh + 2 * (d * (F.q + k * F.s)) =
      (F.pi k (F.x2 X c) + i + 4 * (F.q + k * F.s) * (sh + F.w2 X c + F.s2o d X c)) +
      (F.P X c + k * F.gam X c) + F.e X c +
      4 * (d * (F.q + k * F.s)) * (if F.kd X c = 0 then 0 else 1) := by
  obtain ⟨-, -, E3, E4⟩ := hF.ends X hX c hc
  unfold raw s2o anc
  unfold o2 at E3 E4
  rw [d_div hF hκ]
  split_ifs with hk
  · rw [if_pos hk] at E3 E4
    rcases hF.eps13 with he | he
    · rw [he] at hκ ⊢
      have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh + 0 +
          2 * (d * (F.q + k * F.s)) =
          (c + F.hc X c * F.q + 2 * F.q) + k * (F.mu X c + F.hc X c * F.s + 2 * F.s) + i +
          4 * (F.q + k * F.s) * (sh + 2 * κ) := by rw [hκ]; ring
      rw [this, E3, E4]; unfold pi; norm_num; ring
    · rw [he] at hκ ⊢
      have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh + 0 +
          2 * (d * (F.q + k * F.s)) =
          (c + F.hc X c * F.q + 2 * F.q) + k * (F.mu X c + F.hc X c * F.s + 2 * F.s) + i +
          4 * (F.q + k * F.s) * (sh + 2 * κ + 1) := by rw [hκ]; ring
      rw [this, E3, E4]; unfold pi; norm_num; ring
  · rw [if_neg hk] at E3 E4
    have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh +
        3 * (d * (F.q + k * F.s)) + 2 * (d * (F.q + k * F.s)) =
        (c + F.hc X c * F.q + F.eps * F.q) + k * (F.mu X c + F.hc X c * F.s + F.eps * F.s) + i +
        4 * (F.q + k * F.s) * (sh + κ) + 4 * (d * (F.q + k * F.s)) := by rw [hκ]; ring
    rw [this, E3, E4]; unfold pi; ring

theorem item_corner (sh : ℕ) (hk : F.kd X c = 0) :
    F.raw k d X c i sh % (4 * (d * (F.q + k * F.s))) = F.V k d (F.x0 X c) i (sh + F.w0 X c) := by
  obtain ⟨h0, A1, A2, A3⟩ := hF.apex X hX c hc hk
  have hi0 : i ≤ k * F.g (F.x0 X c) := by rw [A3]; exact hi
  rw [← V_mod hF hκ h0 hi0]
  unfold raw anc
  rw [if_pos hk]
  congr 1
  have : c + k * F.mu X c + i + F.hc X c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh + 0 =
      (c + F.hc X c * F.q) + k * (F.mu X c + F.hc X c * F.s) + i +
      4 * (F.q + k * F.s) * sh := by ring
  rw [this, A1, A2]; unfold pi; ring

end lift

/-! ### The strict solution -/

theorem t_mod {q c sh : ℕ} (hc : c < q) : (c + q * sh) % q = c := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem t_div {q c sh : ℕ} (hc : c < q) : (c + q * sh) / q = sh := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]

theorem t_lt {q d c sh : ℕ} (hc : c < q) (hsh : sh < d) : c + q * sh < q * d := by
  have : q * (sh + 1) ≤ q * d := Nat.mul_le_mul_left _ hsh
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem divmod_eq {Q a b a' b' : ℕ} (hb : b < Q) (hb' : b' < Q) (h : a * Q + b = a' * Q + b') :
    a = a' ∧ b = b' := by
  have Q0 : 0 < Q := by omega
  have u1 := (Nat.div_mod_unique Q0).mpr ⟨(by ring : b + Q * a = a * Q + b), hb⟩
  have u2 := (Nat.div_mod_unique Q0).mpr ⟨(by ring : b' + Q * a' = a' * Q + b'), hb'⟩
  rw [h] at u1
  exact ⟨u1.1.symm.trans u2.1, u1.2.symm.trans u2.2⟩

theorem psh_inj {d x t t' : ℕ} (F : TF) (ht : t < d) (ht' : t' < d)
    (h : F.psh d x t = F.psh d x t') : t = t' := by
  unfold psh at h
  have := Nat.ModEq.add_right_cancel' _ h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at this

theorem sol_ok (hF : F.Ok) {k d : ℕ} (hd : d % 4 = F.eps) (hb : F.beta ≤ d) :
    (F.sol k d).Ok := by
  obtain ⟨κ, hκ⟩ : ∃ κ, d = 4 * κ + F.eps := ⟨d / 4, by omega⟩
  have d0 := d_pos hF hκ
  have dodd := d_odd hF hκ
  have q2 := hF.q2
  have M0 : 0 < F.q + k * F.s := by omega
  have m0 : 0 < d * (F.q + k * F.s) := Nat.mul_pos d0 M0
  -- the item `t` of letter `X`, unpacked
  have unpack : ∀ X : ℕ, ∀ t : ℕ × ℕ, (F.sol k d).valid X t →
      t.1 % F.q < F.q ∧ t.1 / F.q < d ∧ t.2 ≤ k * F.gI X (t.1 % F.q) := by
    rintro X ⟨a, i⟩ ⟨ha, hi⟩
    exact ⟨Nat.mod_lt _ (by omega), (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.mul_comm]; exact ha), hi⟩
  have hE1 : ∀ X t, X < 3 → (F.sol k d).valid X t →
      (F.sol k d).e1 X t = F.V k d (F.x1 X (t.1 % F.q)) t.2
        (t.1 / F.q + F.w1 X (t.1 % F.q) + F.s1o d X (t.1 % F.q)) := by
    intro X t hX hv
    obtain ⟨hc, -, hi⟩ := unpack X t hv
    have hk := (hF.shape X hX _ hc).1
    show ie1 _ (F.raw k d X (t.1 % F.q) t.2 (t.1 / F.q) % _)
      (F.raw k d X (t.1 % F.q) t.2 (t.1 / F.q) % _ / _) _ (F.kd X (t.1 % F.q)) = _
    rw [e1_raw hk]
    exact item_e1 hF hκ hX hc hi _
  have hE2 : ∀ X t, X < 3 → (F.sol k d).valid X t →
      (F.sol k d).e2 X t = F.V k d (F.x2 X (t.1 % F.q)) t.2
        (t.1 / F.q + F.w2 X (t.1 % F.q) + F.s2o d X (t.1 % F.q)) := by
    intro X t hX hv
    obtain ⟨hc, -, hi⟩ := unpack X t hv
    obtain ⟨hk, he, hg, -, -, hr, -, hx2, -, hg2⟩ := hF.shape X hX _ hc
    have hi2 : t.2 ≤ k * F.g (F.x2 X (t.1 % F.q)) := by rw [hg2]; exact hi
    show ie2 _ (F.raw k d X (t.1 % F.q) t.2 (t.1 / F.q) % _)
      (F.raw k d X (t.1 % F.q) t.2 (t.1 / F.q) % _ / _)
      (F.P X (t.1 % F.q) + k * F.gam X (t.1 % F.q)) (F.e X (t.1 % F.q)) (F.kd X (t.1 % F.q)) = _
    rw [e2_raw hk, ← V_mod hF hκ hx2 hi2]
    -- p + e ≤ m
    have r1 : F.beta * F.q ≤ d * F.q := Nat.mul_le_mul_right _ hb
    have r2 : k * (2 * F.gam X (t.1 % F.q)) ≤ k * (F.beta * F.s) := Nat.mul_le_mul_left _ hg
    have r3 : k * (F.beta * F.s) ≤ k * (d * F.s) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    have r4 : d * (F.q + k * F.s) = d * F.q + k * (d * F.s) := by ring
    have r5 : k * (2 * F.gam X (t.1 % F.q)) = 2 * (k * F.gam X (t.1 % F.q)) := by ring
    have key := item_e2 hF hκ hX hc hi (t.1 / F.q)
    have := sub_mod (N := 4 * (d * (F.q + k * F.s))) (A := F.raw k d X (t.1 % F.q) t.2 (t.1 / F.q))
      (Y := F.pi k (F.x2 X (t.1 % F.q)) + t.2 + 4 * (F.q + k * F.s) *
        (t.1 / F.q + F.w2 X (t.1 % F.q) + F.s2o d X (t.1 % F.q)))
      (Z := F.P X (t.1 % F.q) + k * F.gam X (t.1 % F.q) + F.e X (t.1 % F.q))
      (j := if F.kd X (t.1 % F.q) = 0 then 0 else 1) (by omega) (by omega)
      (by rw [show 4 * (d * (F.q + k * F.s)) / 2 = 2 * (d * (F.q + k * F.s)) by omega, key]; ring)
    rw [show 4 * (d * (F.q + k * F.s)) / 2 = 2 * (d * (F.q + k * F.s)) by omega] at this
    rw [← this]
    congr 1
    omega
  refine
  { m2 := ?_, shape := ?_, surj := ?_, inj := ?_, s1 := ?_, cov := ?_, feet := ?_, dia := ?_,
    code := ?_, sinj := ?_ }
  · have : 1 * F.q ≤ d * F.q := Nat.mul_le_mul_right _ (by omega)
    have : d * F.q ≤ d * (F.q + k * F.s) := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro X t hX hv
    obtain ⟨hc, -, hi⟩ := unpack X t hv
    obtain ⟨hk, he, hg, -, h1, hr, -⟩ := hF.shape X hX _ hc
    refine ⟨Nat.mod_lt _ m0, ?_, by show F.kd X _ ≤ 2; omega, he, fun _ => ?_⟩
    · show _ % _ / _ < 4
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega)
    · show 1 ≤ 2 * (F.P X _ + k * F.gam X _) + F.e X _ ∧
        2 * (F.P X _ + k * F.gam X _) + F.e X _ + 1 ≤ d * (F.q + k * F.s)
      have r1 : F.beta * F.q ≤ d * F.q := Nat.mul_le_mul_right _ hb
      have r2 : k * (2 * F.gam X (t.1 % F.q)) ≤ k * (F.beta * F.s) := Nat.mul_le_mul_left _ hg
      have r3 : k * (F.beta * F.s) ≤ k * (d * F.s) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
      have r4 : d * (F.q + k * F.s) = d * F.q + k * (d * F.s) := by ring
      have r5 : k * (2 * F.gam X (t.1 % F.q)) = 2 * (k * F.gam X (t.1 % F.q)) := by ring
      omega
  · intro X C hX hC
    have hCM : C % (F.q + k * F.s) < F.q + k * F.s := Nat.mod_lt _ M0
    obtain ⟨c, hc, i, hi, e⟩ := chain_surj hF (by omega : X < 4) hCM
    have hj : C / (F.q + k * F.s) < d := by
      rw [Nat.div_lt_iff_lt_mul M0]; exact hC
    obtain ⟨sh, hsh, hs⟩ := sheet_surj (h := F.hc X c) dodd hj
    refine ⟨(c + F.q * sh, i), ⟨t_lt hc hsh, by simp only [t_mod hc]; exact hi⟩, ?_⟩
    show F.raw k d X ((c + F.q * sh) % F.q) i ((c + F.q * sh) / F.q) % _ = C
    rw [t_mod hc, t_div hc, anc_class hF hκ hX hc hi, hs, ← e]
    exact Nat.mod_add_div C _
  · rintro X ⟨a, i⟩ ⟨a', i'⟩ hX hv hv' h
    obtain ⟨hc, hsh, hi⟩ := unpack X _ hv
    obtain ⟨hc', hsh', hi'⟩ := unpack X _ hv'
    dsimp only at hc hsh hi hc' hsh' hi'
    have h' : F.raw k d X (a % F.q) i (a / F.q) % (d * (F.q + k * F.s)) =
        F.raw k d X (a' % F.q) i' (a' / F.q) % (d * (F.q + k * F.s)) := h
    rw [anc_class hF hκ hX hc hi, anc_class hF hκ hX hc' hi'] at h'
    have l1 := chain_lt hF (by omega : X < 4) hc hi
    have l2 := chain_lt hF (by omega : X < 4) hc' hi'
    generalize hA : a % F.q + k * F.mu X (a % F.q) + i = A at h' l1
    generalize hA' : a' % F.q + k * F.mu X (a' % F.q) + i' = A' at h' l2
    have g1 := congrArg (· % (F.q + k * F.s)) h'
    have g2 := congrArg (· / (F.q + k * F.s)) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at g1
    simp only [Nat.add_mul_div_left _ _ M0, Nat.div_eq_of_lt l1, Nat.div_eq_of_lt l2,
      Nat.zero_add] at g2
    subst g1
    obtain ⟨u1, u2⟩ := chain_inj hF (by omega : X < 4) hc hc' hi hi' (hA.trans hA'.symm)
    rw [u1] at g2
    have u3 := sheet_inj dodd hsh hsh' g2
    have : a = a' := by
      rw [← Nat.mod_add_div a F.q, ← Nat.mod_add_div a' F.q, u1, u3]
    rw [this, u2]
  · rintro X Y t t' hX hY hXY hv hv' -
    obtain ⟨hc, -, hi⟩ := unpack X t hv
    obtain ⟨hc', -, hi'⟩ := unpack Y t' hv'
    obtain ⟨-, -, -, -, -, -, x1l, x2l, g1, g2⟩ := hF.shape X hX _ hc
    obtain ⟨-, -, -, -, -, -, y1l, y2l, h1, h2⟩ := hF.shape Y hY _ hc'
    rw [hE1 X t hX hv, hE2 X t hX hv, hE1 Y t' hY hv', hE2 Y t' hY hv']
    rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
    · have u1 := V_uniq hF hκ x1l (by rw [g1]; exact hi) y1l (by rw [h1]; exact hi') p1
      have u2 := V_uniq hF hκ x2l (by rw [g2]; exact hi) y2l (by rw [h2]; exact hi') p2
      exact hF.s1 X hX Y hY hXY _ hc _ hc' (Or.inl ⟨u1.1, u2.1⟩)
    · have u1 := V_uniq hF hκ x1l (by rw [g1]; exact hi) y2l (by rw [h2]; exact hi') p1
      have u2 := V_uniq hF hκ x2l (by rw [g2]; exact hi) y1l (by rw [h1]; exact hi') p2
      exact hF.s1 X hX Y hY hXY _ hc _ hc' (Or.inr ⟨u1.1, u2.1⟩)
  · intro v X hv hX
    obtain ⟨x, hx, i, hi, t, ht, rfl⟩ := V_exists hF hκ hv
    rcases hF.covr x hx X hX with hz | ⟨hc, hm⟩
    · left; rw [zn_eq hF hκ hx hi, hz]
    · right
      set c := F.cov x X
      obtain ⟨-, -, -, -, -, -, -, -, g1, g2⟩ := hF.shape X hX c hc
      have back : ∀ W, (F.sol k d).valid X (c + F.q * ((t + (d - 1) * W) % d), i) →
          F.V k d x i t = F.V k d x i ((c + F.q * ((t + (d - 1) * W) % d)) / F.q + W) := by
        intro W _
        rw [t_div hc]; unfold V; rw [sheet_back d0]
      have hsh : ∀ W, (t + (d - 1) * W) % d < d := fun W => Nat.mod_lt _ d0
      rcases hm with h | h | ⟨hk, h⟩
      · have hi' : i ≤ k * F.gI X c := by rw [← g1, ← h]; exact hi
        let W := F.w1 X c + F.s1o d X c
        have hv' : (F.sol k d).valid X (c + F.q * ((t + (d - 1) * W) % d), i) :=
          ⟨t_lt hc (hsh W), by simp only [t_mod hc]; exact hi'⟩
        refine ⟨_, hv', Or.inl ?_⟩
        rw [hE1 X _ hX hv', back W hv']
        simp only [t_mod hc, t_div hc, ← h]
        unfold V; rw [Nat.add_assoc ((t + (d - 1) * W) % d)]
      · have hi' : i ≤ k * F.gI X c := by rw [← g2, ← h]; exact hi
        let W := F.w2 X c + F.s2o d X c
        have hv' : (F.sol k d).valid X (c + F.q * ((t + (d - 1) * W) % d), i) :=
          ⟨t_lt hc (hsh W), by simp only [t_mod hc]; exact hi'⟩
        refine ⟨_, hv', Or.inr (Or.inl ?_)⟩
        rw [hE2 X _ hX hv', back W hv']
        simp only [t_mod hc, t_div hc, ← h]
        unfold V; rw [Nat.add_assoc ((t + (d - 1) * W) % d)]
      · have hi' : i ≤ k * F.gI X c := by
          rw [← (hF.apex X hX c hc hk).2.2.2, ← h]; exact hi
        let W := F.w0 X c
        have hv' : (F.sol k d).valid X (c + F.q * ((t + (d - 1) * W) % d), i) :=
          ⟨t_lt hc (hsh W), by simp only [t_mod hc]; exact hi'⟩
        refine ⟨_, hv', Or.inr (Or.inr ⟨by show F.kd X _ = 0; rw [t_mod hc]; exact hk, ?_⟩)⟩
        rw [back W hv']
        show _ = F.raw k d X ((c + F.q * _) % F.q) i ((c + F.q * _) / F.q) %
          (d * (F.q + k * F.s)) + F.raw k d X ((c + F.q * _) % F.q) i ((c + F.q * _) / F.q) %
          (4 * (d * (F.q + k * F.s))) / (d * (F.q + k * F.s)) * (d * (F.q + k * F.s))
        rw [rm_split, t_mod hc, t_div hc, item_corner hF hκ hX hc hi' _ hk, ← h]
  · intro X t hX hv hk
    obtain ⟨hc, -, hi⟩ := unpack X t hv
    have hk' : F.kd X (t.1 % F.q) = 0 := hk
    obtain ⟨-, -, -, -, -, -, x1l, x2l, g1, g2⟩ := hF.shape X hX _ hc
    obtain ⟨hcons, hl⟩ := hF.feet X hX _ hc hk'
    rw [hE1 X t hX hv, hE2 X t hX hv]
    apply cons_eq hF hκ x1l x2l (by rw [g1]; exact hi) (by rw [g2]; exact hi) hcons
    simp only [s1o, s2o, if_pos hk', d_div hF hκ, Nat.add_assoc]
    refine psh_rel hF hκ hl ?_ ?_
    · rw [tau_eq hF hκ]; ring
    · rw [tau_eq hF hκ]; ring
  · intro C hC
    have hCM : C % (F.q + k * F.s) < F.q + k * F.s := Nat.mod_lt _ M0
    obtain ⟨c, hc, i, hi, e⟩ := chain_surj hF (by omega : 3 < 4) hCM
    have hj : C / (F.q + k * F.s) < d := by
      rw [Nat.div_lt_iff_lt_mul M0]; exact hC
    obtain ⟨sh, hsh, hs⟩ := sheet_surj (h := F.hD c) dodd hj
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hF.dia c hc
    have hu : c + F.hD c * F.q < 4 * F.q := by
      have : F.hD c * F.q ≤ 3 * F.q := Nat.mul_le_mul_right _ (by omega)
      omega
    have hiu : i ≤ k * F.g (c + F.hD c * F.q) := by rw [d6]; exact hi
    have hix : i ≤ k * F.g (F.xD c) := by rw [d7]; exact hi
    have l1 := chain_lt hF (by omega : 3 < 4) hc hi
    set R := c + k * F.mu 3 c + i + F.hD c * (F.q + k * F.s) + 4 * (F.q + k * F.s) * sh with hR
    have hRm : R % (d * (F.q + k * F.s)) = C := by
      have : R = (c + k * F.mu 3 c + i) + (F.q + k * F.s) * (F.hD c + 4 * sh) := by rw [hR]; ring
      rw [this, Nat.mul_comm d, mod_split l1 d0, hs, ← e]
      exact Nat.mod_add_div C _
    refine ⟨R % (4 * (d * (F.q + k * F.s))) / (d * (F.q + k * F.s)), ?_, ?_⟩
    · apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega)
    have k1' : C + R % (4 * (d * (F.q + k * F.s))) / (d * (F.q + k * F.s)) * (d * (F.q + k * F.s))
        = R % (4 * (d * (F.q + k * F.s))) := by rw [← hRm, rm_split]
    have k1 : R % (4 * (d * (F.q + k * F.s))) = F.V k d (c + F.hD c * F.q) i sh := by
      rw [← V_mod hF hκ hu hiu]
      congr 1; rw [hR]; unfold pi; rw [← d4]; ring
    have k2 : (R + 2 * (d * (F.q + k * F.s))) % (4 * (d * (F.q + k * F.s))) =
        F.V k d (F.xD c) i (sh + F.wD c + (2 * κ + F.eps / 2)) := by
      rw [← V_mod hF hκ d2 hix]
      congr 1
      rcases hF.eps13 with he | he
      · rw [he] at hκ ⊢
        have : R + 2 * (d * (F.q + k * F.s)) = (c + (F.hD c + 2) * F.q) +
            k * (F.mu 3 c + (F.hD c + 2) * F.s) + i + 4 * (F.q + k * F.s) * (sh + 2 * κ) := by
          rw [hR, hκ]; ring
        rw [this, d3, d5]; unfold pi; norm_num; ring
      · rw [he] at hκ ⊢
        have : R + 2 * (d * (F.q + k * F.s)) = (c + (F.hD c + 2) * F.q) +
            k * (F.mu 3 c + (F.hD c + 2) * F.s) + i + 4 * (F.q + k * F.s) * (sh + 2 * κ + 1) := by
          rw [hR, hκ]; ring
        rw [this, d3, d5]; unfold pi; norm_num; ring
    rw [k1', Nat.mod_mod, Nat.mod_add_mod, k2, k1]
    apply cons_eq hF hκ hu d2 hiu hix d8
    have := psh_rel hF hκ (T := sh) (A := 0) (B := F.wD c + (2 * κ + F.eps / 2)) d9
      (by rw [tau_eq hF hκ]; ring) (by rw [tau_eq hF hκ]; ring)
    simpa [Nat.add_assoc] using this
  · intro v hv
    obtain ⟨x, hx, i, hi, t, ht, rfl⟩ := V_exists hF hκ hv
    obtain ⟨c1, c2, -⟩ := hF.code x hx
    refine ⟨by rw [zn_eq hF hκ hx hi]; exact c1, ?_⟩
    rw [sx_eq hF hκ hx hi]
    have p1 := psh_lt hF hκ (x := x) (t := t)
    have hr := pi_range hF (k := k) hx hi
    show _ < d * (4 * (F.q + k * F.s)) * (4 * F.q)
    generalize F.psh d x t = a at p1
    generalize 4 * (F.q + k * F.s) = N at hr ⊢
    have s1 : a * N + i + 1 ≤ d * N := by
      have : (a + 1) * N ≤ d * N := Nat.mul_le_mul_right _ p1
      rw [Nat.add_mul] at this; omega
    have s2 : (a * N + i + 1) * (4 * F.q) ≤ d * N * (4 * F.q) := Nat.mul_le_mul_right _ s1
    rw [Nat.add_mul, Nat.one_mul] at s2
    omega
  · intro v v' hv hv' hz hs
    obtain ⟨x, hx, i, hi, t, ht, rfl⟩ := V_exists hF hκ hv
    obtain ⟨x', hx', i', hi', t', ht', rfl⟩ := V_exists hF hκ hv'
    rw [zn_eq hF hκ hx hi, zn_eq hF hκ hx' hi'] at hz
    rw [sx_eq hF hκ hx hi, sx_eq hF hκ hx' hi'] at hs
    obtain ⟨-, c2, d1⟩ := hF.code x hx
    obtain ⟨-, c2', d1'⟩ := hF.code x' hx'
    have r1 := pi_range hF (k := k) hx hi
    have r1' := pi_range hF (k := k) hx' hi'
    have q0 : 0 < 4 * F.q := by omega
    obtain ⟨hd, hm⟩ := divmod_eq c2 c2' hs
    have : x = x' := by rw [← d1, ← d1', hz, hm]
    subst this
    have i1 : i < 4 * (F.q + k * F.s) := by omega
    have i2 : i' < 4 * (F.q + k * F.s) := by omega
    obtain ⟨e1, e2⟩ := divmod_eq i1 i2 hd
    have := psh_inj F ht ht' e1
    subst this; subst e2; rfl

/-- **Theorems G, E and A together** (generic): a twisted family whose tables satisfy `Ok`
gives, for every `k` and every `d ≥ beta` with `d % 4 = eps`, a cover of
`K_{4 d (q + k s) + 3}` by `d (q + k s) + 1` graphs with circular drawings. -/
theorem cover (hF : F.Ok) (k : ℕ) {d : ℕ} (hd : d % 4 = F.eps) (hb : F.beta ≤ d) :
    Outerthickness.CoveredByCircular (4 * (d * (F.q + k * F.s)) + 3) (d * (F.q + k * F.s) + 1) :=
  genA (F.sol k d) (sol_ok hF hd hb)

end TF

end OTG
