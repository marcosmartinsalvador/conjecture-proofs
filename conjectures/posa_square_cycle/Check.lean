import conjectures.posa_square_cycle.Long

/-!
**A checker for small sizes.** All points in a round order in which every two points one or two
places apart are joined, except one pair. `Y v` says that pair number `v` is not joined. The pairs
that touch one of the first `m` places are numbered; "no long square cycle" gives sets of pairs that
are not all joined (clauses), the degrees bound how many pairs at one place are not joined (rows).
A tree of cases, with weights at the leaves, shows that this is impossible. Sets of pairs are
packed in one number, 24 bits a pair, so that the kernel adds them in one step.
-/

namespace Posa.Cert

open Finset

inductive Ns | nz | nc (a : ℕ) (t : Ns)
  deriving DecidableEq
inductive It | z | c (i a : ℕ) (t : It)
inductive MT | ml (m : ℕ) | mn (a b : MT)
inductive T | tn (v : ℕ) (a b : T) | tl (mu : Ns) (it : It) (nu : Ns)

def dig (v : ℕ) : ℕ := Nat.pow 2 (Nat.mul 24 v)

noncomputable def get (t : MT) : ℕ → ℕ :=
  MT.rec (motive := fun _ => ℕ → ℕ) (fun m _ => m) (fun _ _ ga gb i =>
    cond (Nat.beq (Nat.mod i 2) 0) (ga (Nat.div i 2)) (gb (Nat.div i 2))) t

/-- a clause packed as the numbers of its pairs plus one, 8 bits each -/
def expd (X : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih X => cond (Nat.beq X 0) 0
    (Nat.add (dig (Nat.sub (Nat.mod X 256) 1)) (ih (Nat.div X 256)))) 10 X

/-- the clause number `i`, with `1` in the digit after the last -/
noncomputable def gm (nt : ℕ) (mt : MT) (i : ℕ) : ℕ := Nat.add (expd (get mt i)) (Nat.pow 2 nt)

noncomputable def wsum (nt : ℕ) (mt : MT) (t : It) : ℕ :=
  It.rec (motive := fun _ => ℕ) 0 (fun i a _ ih => Nat.add (Nat.mul a (gm nt mt i)) ih) t

noncomputable def sum (a : Ns) : ℕ := Ns.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x ih) a

noncomputable def dot (a : Ns) : Ns → ℕ :=
  Ns.rec (motive := fun _ => Ns → ℕ) (fun _ => 0) (fun x _ ih b =>
    Ns.casesOn (motive := fun _ => ℕ) b 0 (fun y b' => Nat.add (Nat.mul x y) (ih b'))) a

/-- the last comparison at a leaf: `W` all clauses with weights, `S` the sum of the weights -/
noncomputable def lf (Rm Cp : Ns) (nt H P d : ℕ) (mu : Ns) (W S : ℕ) : Bool :=
  cond (Nat.ble S 131072) (cond (Nat.ble (sum mu) 131072) (cond (Nat.ble d 32)
    (cond (Nat.ble (Nat.add (dot mu Cp) 1) S)
      (Nat.beq (Nat.land (Nat.sub (Nat.add (Nat.add (Nat.add (dot mu Rm) (Nat.mul 131072 P)) H)
        (Nat.mul S (Nat.pow 2 nt))) W) H) H) false) false) false) false

noncomputable def lfW (Rm Cp : Ns) (nt H P d : ℕ) (mu : Ns) (W : ℕ) : Bool :=
  lf Rm Cp nt H P d mu W (Nat.div W (Nat.pow 2 nt))

/-- the tree: at `tn v a b` pair `v` is joined in `a` and not joined in `b` -/
noncomputable def run (mt : MT) (Rm Cp : Ns) (nv nt H : ℕ) (t : T) : ℕ → ℕ → Ns → Bool :=
  T.rec (motive := fun _ => ℕ → ℕ → Ns → Bool)
    (fun v _ _ ra rb P d N => cond (Nat.ble (Nat.add v 1) nv)
      (cond (ra (Nat.add P (dig v)) (Nat.add d 1) N)
        (rb P d (Ns.nc (Nat.add (dig v) (Nat.pow 2 nt)) N)) false) false)
    (fun mu it nu P d N => lfW Rm Cp nt H P d mu (Nat.add (wsum nt mt it) (dot nu N))) t

/-! ### Packed numbers -/

def pk (n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ v ∈ range n, a v * 2 ^ (24 * v)

theorem pk_succ (n : ℕ) (a : ℕ → ℕ) : pk (n + 1) a = pk n a + a n * 2 ^ (24 * n) := sum_range_succ _ _

theorem pk_lt {a : ℕ → ℕ} (h : ∀ v, a v < 2 ^ 24) (n : ℕ) : pk n a < 2 ^ (24 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, show 24 * (n + 1) = 24 * n + 24 by ring, pow_add]
    have := h n
    have h2 : a n * 2 ^ (24 * n) ≤ (2 ^ 24 - 1) * 2 ^ (24 * n) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 0 < 2 ^ (24 * n) := by positivity
    calc _ < 2 ^ (24 * n) + (2 ^ 24 - 1) * 2 ^ (24 * n) := by omega
      _ = _ := by ring

theorem pk_dig {a : ℕ → ℕ} (h : ∀ v, a v < 2 ^ 24) (n v : ℕ) (hv : v < n) :
    pk n a / 2 ^ (24 * v) % 2 ^ 24 = a v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pk_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h1 | rfl
    · rw [show 24 * n = 24 * v + 24 + 24 * (n - v - 1) by omega, pow_add, pow_add,
        show a n * (2 ^ (24 * v) * 2 ^ 24 * 2 ^ (24 * (n - v - 1))) =
          2 ^ (24 * v) * (2 ^ 24 * (a n * 2 ^ (24 * (n - v - 1)))) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih h1
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (pk_lt h v), zero_add,
        Nat.mod_eq_of_lt (h v)]

theorem digs {n : ℕ} {a b : ℕ → ℕ} (ha : ∀ v, a v < 2 ^ 23) (hb : ∀ v, b v ≤ 2 ^ 23)
    (h : Nat.land (pk n a + pk n (fun _ => 2 ^ 23) - pk n b) (pk n fun _ => 2 ^ 23) =
      pk n fun _ => 2 ^ 23) (v : ℕ) (hv : v < n) : b v ≤ a v := by
  have e : pk n a + pk n (fun _ => 2 ^ 23) - pk n b = pk n (fun v => a v + 2 ^ 23 - b v) := by
    rw [Nat.sub_eq_iff_eq_add]
    · simp only [pk, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← add_mul, ← add_mul]
      have := hb v
      congr 1
      omega
    · calc pk n b ≤ pk n (fun _ => 2 ^ 23) := sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hb v)
        _ ≤ _ := Nat.le_add_left _ _
  rw [e] at h
  have key : ∀ c : ℕ → ℕ, (∀ v, c v < 2 ^ 24) →
      (pk n c).testBit (24 * v + 23) = (c v).testBit 23 := fun c hc => by
    rw [← pk_dig hc n v hv, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [add_comm]
  have h1 := congrArg (fun x => Nat.testBit x (24 * v + 23)) h
  simp only at h1
  change ((pk n fun v => a v + 2 ^ 23 - b v) &&& (pk n fun _ => 2 ^ 23)).testBit _ = _ at h1
  rw [Nat.testBit_and, key _ (fun v => by have := ha v; omega), key _ (fun v => by norm_num)] at h1
  have h2 : (2 ^ 23 : ℕ).testBit 23 = true := by decide
  rw [h2, Bool.and_true] at h1
  by_contra h3
  rw [Nat.testBit_lt_two_pow (by have := ha v; omega)] at h1
  exact absurd h1 (by simp)

section
open Classical
variable (Y : ℕ → Prop) (n : ℕ)

noncomputable def sy (a : ℕ → ℕ) : ℕ := ∑ v ∈ range n with Y v, a v

/-- `M` packs a set of pairs, not all of them joined (and `1` in the digit after the last) -/
def Good (M : ℕ) : Prop := ∃ a, M = pk n a + 2 ^ (24 * n) ∧ (∀ v, a v ≤ 1) ∧ 1 ≤ sy Y n a

/-- `M` packs a set of pairs of which at most `p` are not joined -/
def Row (M p : ℕ) : Prop := ∃ a, M = pk n a ∧ (∀ v, a v ≤ 1) ∧ sy Y n a ≤ p

def AllGood : Ns → Prop := Ns.rec True fun M _ ih => Good Y n M ∧ ih

def Rows : Ns → Ns → Prop := Ns.rec (fun _ => True) fun M _ ih C =>
  Ns.casesOn (motive := fun _ => Prop) C False fun p C' => Row Y n M p ∧ ih C'

def Joined (P d : ℕ) : Prop := ∃ a, P = pk n a ∧ (∀ v, a v ≤ d) ∧ sy Y n a = 0

variable {Y n}

theorem pk_add (a b : ℕ → ℕ) : pk n (fun v => a v + b v) = pk n a + pk n b := by
  simp only [pk, add_mul, sum_add_distrib]

theorem pk_mul (c : ℕ) (a : ℕ → ℕ) : pk n (fun v => c * a v) = c * pk n a := by
  simp only [pk, mul_assoc, mul_sum]

theorem sy_add (a b : ℕ → ℕ) : sy Y n (fun v => a v + b v) = sy Y n a + sy Y n b := by
  simp only [sy, sum_add_distrib]

theorem sy_mul (c : ℕ) (a : ℕ → ℕ) : sy Y n (fun v => c * a v) = c * sy Y n a := by
  simp only [sy, mul_sum]

/-- `W` packs weights, of sum `S` -/
def Wt (W S : ℕ) : Prop := ∃ a, W = pk n a + S * 2 ^ (24 * n) ∧ (∀ v, a v ≤ S) ∧ S ≤ sy Y n a

theorem Wt.zero : Wt (Y := Y) (n := n) 0 0 := ⟨fun _ => 0, by simp [pk], by simp, by simp⟩

theorem Wt.step {W S M : ℕ} (c : ℕ) (hM : Good Y n M) (h : Wt (Y := Y) (n := n) W S) :
    Wt (Y := Y) (n := n) (c * M + W) (c + S) := by
  obtain ⟨a, rfl, h2, h3⟩ := h
  obtain ⟨b, rfl, h5, h6⟩ := hM
  refine ⟨fun v => c * b v + a v, ?_, fun v => ?_, ?_⟩
  · rw [pk_add, pk_mul]; ring
  · exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left c (h5 v)) (h2 v)
  · rw [sy_add, sy_mul]
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left c h6) h3

theorem Wt.add {W S W' S' : ℕ} (h : Wt (Y := Y) (n := n) W S) (h' : Wt (Y := Y) (n := n) W' S') :
    Wt (Y := Y) (n := n) (W + W') (S + S') := by
  obtain ⟨a, rfl, h2, h3⟩ := h
  obtain ⟨b, rfl, h5, h6⟩ := h'
  refine ⟨fun v => a v + b v, ?_, fun v => Nat.add_le_add (h2 v) (h5 v), ?_⟩
  · rw [pk_add]; ring
  · rw [sy_add]; exact Nat.add_le_add h3 h6

theorem wsum_wt {mt : MT} (hm : ∀ i, Good Y n (gm (24 * n) mt i)) (t : It) :
    ∃ S, Wt (Y := Y) (n := n) (wsum (24 * n) mt t) S := by
  induction t with
  | z => exact ⟨0, Wt.zero⟩
  | c i a t ih => obtain ⟨S, h⟩ := ih; exact ⟨_, h.step a (hm i)⟩

theorem dot_wt (nu : Ns) : ∀ N, AllGood Y n N → ∃ S, Wt (Y := Y) (n := n) (dot nu N) S := by
  induction nu with
  | nz => exact fun _ _ => ⟨0, Wt.zero⟩
  | nc a t ih =>
    intro N hN
    cases N with
    | nz => exact ⟨0, Wt.zero⟩
    | nc M N => obtain ⟨S, h⟩ := ih N hN.2; exact ⟨_, h.step a hN.1⟩

theorem dot_row (mu : Ns) : ∀ R C, Rows Y n R C → ∃ a, dot mu R = pk n a ∧ (∀ v, a v ≤ sum mu) ∧
    sy Y n a ≤ dot mu C := by
  induction mu with
  | nz => exact fun _ _ _ => ⟨fun _ => 0, by simp [pk, dot], by simp, by simp [sy]⟩
  | nc x t ih =>
    intro R C h
    cases R with
    | nz => exact ⟨fun _ => 0, by simp [pk, dot], by simp, by simp [sy]⟩
    | nc M R =>
      cases C with
      | nz => exact h.elim
      | nc p C =>
        obtain ⟨⟨b, rfl, b2, b3⟩, h2⟩ := h
        obtain ⟨a, a1, a2, a3⟩ := ih R C h2
        refine ⟨fun v => x * b v + a v, ?_, fun v => ?_, ?_⟩
        · rw [pk_add, pk_mul, ← a1]; rfl
        · exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left x (b2 v)) (a2 v)
        · rw [sy_add, sy_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left x b3) a3

theorem cond_true {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a <;> simp_all

theorem lf_sound {Rm Cp : Ns} {H P d W : ℕ} {mu : Ns} (hH : H = pk n fun _ => 2 ^ 23)
    (hR : Rows Y n Rm Cp) (hP : Joined Y n P d) (hW : ∃ S, Wt (Y := Y) (n := n) W S)
    (h : lfW Rm Cp (24 * n) H P d mu W = true) : False := by
  obtain ⟨S, a, rfl, a2, a3⟩ := hW
  obtain ⟨p, rfl, p2, p3⟩ := hP
  obtain ⟨r, r1, r2, r3⟩ := dot_row mu Rm Cp hR
  obtain ⟨h1, h⟩ := cond_true h
  obtain ⟨h2, h⟩ := cond_true h
  obtain ⟨h3, h⟩ := cond_true h
  obtain ⟨h4, h⟩ := cond_true h
  have pos : 0 < 2 ^ (24 * n) := by positivity
  change Nat.ble ((pk n a + S * 2 ^ (24 * n)) / 2 ^ (24 * n)) 131072 = true at h1
  change Nat.ble (dot mu Cp + 1) ((pk n a + S * 2 ^ (24 * n)) / 2 ^ (24 * n)) = true at h4
  rw [Nat.add_mul_div_right _ _ pos] at h1 h4
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  have h3' := Nat.le_of_ble_eq_true h3
  have h4' := Nat.le_of_ble_eq_true h4
  have hS : S ≤ 131072 := le_trans (Nat.le_add_left _ _) h1'
  have hq : pk n a / 2 ^ (24 * n) = 0 :=
    Nat.div_eq_of_lt (pk_lt (fun v => by have := a2 v; omega) n)
  rw [hq, zero_add] at h4'
  have h5 := Nat.eq_of_beq_eq_true h
  change Nat.land (dot mu Rm + 131072 * pk n p + H +
    (pk n a + S * 2 ^ (24 * n)) / 2 ^ (24 * n) * 2 ^ (24 * n) - (pk n a + S * 2 ^ (24 * n))) H = H
    at h5
  rw [Nat.add_mul_div_right _ _ pos, hq, zero_add, Nat.add_sub_add_right, hH, r1, ← pk_mul,
    ← pk_add] at h5
  have key := digs (fun v => by have := r2 v; have := p2 v; omega)
    (fun v => by have := a2 v; omega) h5
  have : sy Y n a ≤ sy Y n (fun v => r v + 131072 * p v) :=
    sum_le_sum fun v hv => key v (mem_range.1 (mem_filter.1 hv).1)
  rw [sy_add, sy_mul, p3] at this
  omega

theorem pk_one {v : ℕ} (hv : v < n) : pk n (fun w => if w = v then 1 else 0) = dig v := by
  have : pk n (fun w => if w = v then 1 else 0) = 2 ^ (24 * v) := by simp [pk, ite_mul, hv]
  exact this

theorem sy_one {v : ℕ} (hv : v < n) :
    sy Y n (fun w => if w = v then 1 else 0) = if Y v then 1 else 0 := by
  unfold sy
  rw [sum_ite_eq']
  simp [hv]

theorem Good.unit {v : ℕ} (hv : v < n) (hY : Y v) : Good Y n (dig v + 2 ^ (24 * n)) :=
  ⟨fun w => if w = v then 1 else 0, by rw [pk_one hv], fun w => by dsimp only; split_ifs <;> omega,
    by rw [sy_one hv]; simp [hY]⟩

theorem Joined.step {v P d : ℕ} (hv : v < n) (hY : ¬ Y v) (hP : Joined Y n P d) :
    Joined Y n (P + dig v) (d + 1) := by
  obtain ⟨p, rfl, p2, p3⟩ := hP
  refine ⟨fun w => p w + if w = v then 1 else 0, by rw [pk_add, pk_one hv], fun w => ?_, ?_⟩
  · have := p2 w; dsimp only; split_ifs <;> omega
  · rw [sy_add, p3, sy_one hv]; simp [hY]

/-- the tree check is sound -/
theorem run_sound {mt : MT} {Rm Cp : Ns} {H : ℕ} (hH : H = pk n fun _ => 2 ^ 23)
    (hm : ∀ i, Good Y n (gm (24 * n) mt i)) (hR : Rows Y n Rm Cp) (t : T) : ∀ P d N,
    Joined Y n P d → AllGood Y n N → run mt Rm Cp n (24 * n) H t P d N = true → False := by
  induction t with
  | tl mu it nu =>
    intro P d N hP hN h
    obtain ⟨S, h1⟩ := wsum_wt hm it
    obtain ⟨S', h2⟩ := dot_wt nu N hN
    exact lf_sound hH hR hP ⟨_, h1.add h2⟩ h
  | tn v a b iha ihb =>
    intro P d N hP hN h
    obtain ⟨h1, h⟩ := cond_true h
    obtain ⟨h2, h3⟩ := cond_true h
    have hv : v < n := Nat.le_of_ble_eq_true h1
    by_cases hY : Y v
    · exact ihb P d (Ns.nc (dig v + 2 ^ (24 * n)) N) hP (And.intro (Good.unit hv hY) hN) h3
    · exact iha _ _ _ (hP.step hv hY) hN h2

/-- the statement proved by a part of the tree -/
def Ref (mt : MT) (Rm Cp : Ns) (n P d : ℕ) (N : Ns) : Prop := ∀ Y : ℕ → Prop,
  (∀ i, Good Y n (gm (24 * n) mt i)) → Rows Y n Rm Cp → Joined Y n P d → AllGood Y n N → False

theorem Ref.of_run {mt : MT} {Rm Cp : Ns} {n H P d : ℕ} {N : Ns} (hH : H = pk n fun _ => 2 ^ 23)
    (t : T) (h : run mt Rm Cp n (24 * n) H t P d N = true) : Ref mt Rm Cp n P d N :=
  fun _ hm hR hP hN => run_sound hH hm hR t P d N hP hN h

theorem Ref.node {mt : MT} {Rm Cp : Ns} {n P d : ℕ} {N : Ns} (v : ℕ) (hv : v < n)
    (h1 : Ref mt Rm Cp n (P + dig v) (d + 1) N)
    (h2 : Ref mt Rm Cp n P d (Ns.nc (dig v + 2 ^ (24 * n)) N)) : Ref mt Rm Cp n P d N := by
  intro Y hm hR hP hN
  by_cases hY : Y v
  · exact h2 Y hm hR hP (And.intro (Good.unit hv hY) hN)
  · exact h1 Y hm hR (hP.step hv hY) hN

end

end Posa.Cert
