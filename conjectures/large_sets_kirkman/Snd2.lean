import conjectures.large_sets_kirkman.Snd

/-! The checker is right, second part: from the written-out members to the whole block. -/
namespace Kirk
namespace Chk

/-- a map of the points and its inverse; groups go to groups, the stem to the stem -/
structure Pm (S : Sz) (a b : ℕ → ℕ) : Prop where
  al : ∀ {x}, x < 2 * S.v * S.k + S.s → a x < 2 * S.v * S.k + S.s
  bl : ∀ {x}, x < 2 * S.v * S.k + S.s → b x < 2 * S.v * S.k + S.s
  ba : ∀ {x}, x < 2 * S.v * S.k + S.s → b (a x) = x
  ab : ∀ {x}, x < 2 * S.v * S.k + S.s → a (b x) = x
  ag : ∀ {x y}, x < 2 * S.v * S.k + S.s → y < 2 * S.v * S.k + S.s → x / (2 * S.v) = y / (2 * S.v) → a x / (2 * S.v) = a y / (2 * S.v)
  bg : ∀ {x y}, x < 2 * S.v * S.k + S.s → y < 2 * S.v * S.k + S.s → x / (2 * S.v) = y / (2 * S.v) → b x / (2 * S.v) = b y / (2 * S.v)
  ak : ∀ {x}, x < 2 * S.v * S.k + S.s → (a x / (2 * S.v) = S.k ↔ x / (2 * S.v) = S.k)

variable {S : Sz}
namespace Pm
variable {a b : ℕ → ℕ}
theorem gi (H : Pm S a b) {x y} (hx : x < 2 * S.v * S.k + S.s) (hy : y < 2 * S.v * S.k + S.s) :
    a x / (2 * S.v) = a y / (2 * S.v) ↔ x / (2 * S.v) = y / (2 * S.v) :=
  ⟨fun h => by have := H.bg (H.al hx) (H.al hy) h; rwa [H.ba hx, H.ba hy] at this, H.ag hx hy⟩
theorem inj (H : Pm S a b) {x y} (hx : x < 2 * S.v * S.k + S.s) (hy : y < 2 * S.v * S.k + S.s) : a x = a y ↔ x = y :=
  ⟨fun h => by rw [← H.ba hx, h, H.ba hy], fun h => by rw [h]⟩
theorem symm (H : Pm S a b) : Pm S b a :=
  ⟨H.bl, H.al, H.ab, H.ba, H.bg, H.ag, fun hx => by rw [← H.ak (H.bl hx), H.ab hx]⟩

/-- the map of the classes -/
def cm (S : Sz) (a : ℕ → ℕ) (c : ℕ) : ℕ := if c < S.v * S.k then S.v * (a (2 * S.v * (c / S.v)) / (2 * S.v)) + c % S.v else c

theorem cp (h : S.Ok) {c : ℕ} (hc : c < S.v * S.k) : 2 * S.v * (c / S.v) < 2 * S.v * S.k ∧ 2 * S.v * (c / S.v) / (2 * S.v) = c / S.v := by
  have := h.v
  have h1 : c / S.v < S.k := Nat.div_lt_of_lt_mul hc
  exact ⟨Nat.mul_lt_mul_of_pos_left h1 (by omega), Nat.mul_div_cancel_left _ (by omega)⟩
theorem cm_ge {c : ℕ} (hc : S.v * S.k ≤ c) : cm S a c = c := by unfold cm; rw [ite_eq_right (by omega)]
theorem cm_div (h : S.Ok) {c : ℕ} (hc : c < S.v * S.k) : cm S a c / S.v = a (2 * S.v * (c / S.v)) / (2 * S.v) := by
  have := h.v
  unfold cm; rw [ite_eq_left hc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
theorem cm_mod (_ : S.Ok) {c : ℕ} (hc : c < S.v * S.k) : cm S a c % S.v = c % S.v := by
  unfold cm; rw [ite_eq_left hc, Nat.mul_add_mod, Nat.mod_mod]
theorem cm_lt (H : Pm S a b) (h : S.Ok) {c : ℕ} (hc : c < S.v * S.k) : cm S a c < S.v * S.k := by
  have hv := h.v
  obtain ⟨p1, p2⟩ := cp h hc
  have h2 : cm S a c / S.v < S.k := by
    rw [cm_div h hc]
    have h1 := gk h (H.al (x := 2 * S.v * (c / S.v)) (by omega))
    have h3 := H.ak (x := 2 * S.v * (c / S.v)) (by omega)
    have h4 := glt h (x := 2 * S.v * (c / S.v))
    omega
  exact (Nat.div_lt_iff_lt_mul hv).mp h2 |>.trans_eq (Nat.mul_comm _ _)
theorem cm_inv (H : Pm S a b) (h : S.Ok) (c : ℕ) : cm S b (cm S a c) = c := by
  have hv := h.v
  by_cases hc : c < S.v * S.k
  · obtain ⟨p1, p2⟩ := cp h hc
    have hc' := H.cm_lt h hc
    obtain ⟨q1, q2⟩ := cp h hc'
    have e : cm S b (cm S a c) / S.v = c / S.v := by
      rw [cm_div h hc', H.bg (y := a (2 * S.v * (c / S.v))) (by omega) (H.al (by omega)) (by rw [q2, cm_div h hc]), H.ba (by omega), p2]
    have e' : cm S b (cm S a c) % S.v = c % S.v := by rw [cm_mod h hc', cm_mod h hc]
    rw [← Nat.div_add_mod (cm S b (cm S a c)) S.v, e, e', Nat.div_add_mod]
  · rw [cm_ge (a := a) (by omega), cm_ge (by omega)]
theorem cm_Kc (H : Pm S a b) (h : S.Ok) {t : Bool} {c : ℕ} (hc : c < Kc S.v S.k t) : cm S a c < Kc S.v S.k t := by
  by_cases h' : c < S.v * S.k
  · have := H.cm_lt h h'
    unfold Kc; split <;> omega
  · rwa [cm_ge (by omega)]

/-- `r` is the group of `m`, a point -/
theorem ms (H : Pm S a b) (h : S.Ok) {t : Bool} (hs : t = true → S.s ≠ 0) {m c x : ℕ} (hm : m < 2 * S.v * S.k + S.s) (hx : x < 2 * S.v * S.k + S.s) (hc : c < Kc S.v S.k t) :
    Ms S.v S.k t (a m / (2 * S.v)) (cm S a c) (a x) ↔ Ms S.v S.k t (m / (2 * S.v)) c x := by
  by_cases h' : c < S.v * S.k
  · obtain ⟨p1, p2⟩ := cp h h'
    have h1 := H.cm_lt h h'
    have h2 := cm_div (a := a) h h'
    have e1 := H.gi hx hm
    have e2 := H.gi (x := 2 * S.v * (c / S.v)) (by omega) hm
    have e3 := H.gi (y := 2 * S.v * (c / S.v)) hx (by omega)
    rw [p2] at e2 e3
    cases t
    · simp only [Ms, Bool.false_eq_true, ite_false, h2, e1, e2, e3]
    · simp only [Ms, ite_true, h2, e2, h', h1, true_and]
      constructor <;> rintro (h | h) <;> first | exact .inl h | omega
  · have h1 : cm S a c = c := cm_ge (by omega)
    cases t
    · exact absurd hc h'
    · rw [h1]
      simp only [Ms, ite_true, H.gi hx hm, H.ak hx, h', false_and, false_or]
theorem all (H : Pm S a b) {t : Bool} {m x y : ℕ} (hm : m < 2 * S.v * S.k + S.s) (hx : x < 2 * S.v * S.k + S.s) (hy : y < 2 * S.v * S.k + S.s) :
    Al S.v S.k t (a m / (2 * S.v)) (a x) (a y) ↔ Al S.v S.k t (m / (2 * S.v)) x y := by
  cases t
  · simp only [Al, Bool.false_eq_true, ite_false, ne_eq, H.gi hx hm, H.gi hy hm, H.gi hx hy]
  · simp only [Al, ite_true, ne_eq, H.gi hx hm, H.gi hy hm, H.inj hx hy, H.ak hx, H.ak hy]

/-- a member moved by the map -/
theorem mem (H : Pm S a b) (h : S.Ok) {t : Bool} (hs : t = true → S.s ≠ 0) {m : ℕ} (hm : m < 2 * S.v * S.k + S.s) {P Z}
    (M : Mem S.v S.k S.s t (a m / (2 * S.v)) P Z) :
    Mem S.v S.k S.s t (m / (2 * S.v)) (fun c x => b (P (cm S a c) (a x))) (fun x y => b (Z (a x) (a y))) := by
  have key : ∀ {c x}, c < Kc S.v S.k t → x < 2 * S.v * S.k + S.s → ¬ Ms S.v S.k t (m / (2 * S.v)) c x →
      cm S a c < Kc S.v S.k t ∧ a x < 2 * S.v * S.k + S.s ∧ ¬ Ms S.v S.k t (a m / (2 * S.v)) (cm S a c) (a x) := fun hc hx hn =>
    ⟨H.cm_Kc h hc, H.al hx, fun h' => hn ((H.ms h hs hm hx hc).mp h')⟩
  have stp : ∀ {c x}, c < Kc S.v S.k t → x < 2 * S.v * S.k + S.s → ¬ Ms S.v S.k t (m / (2 * S.v)) c x →
      a (b (P (cm S a c) (a x))) = P (cm S a c) (a x) ∧ a (b (P (cm S a c) (P (cm S a c) (a x)))) = P (cm S a c) (P (cm S a c) (a x)) := fun hc hx hn => by
    obtain ⟨k1, k2, k3⟩ := key hc hx hn
    have l1 := M.lt k1 k2 k3
    exact ⟨H.ab l1, H.ab (M.lt k1 l1 (M.ms k1 k2 k3))⟩
  have two : ∀ {c x y}, c < Kc S.v S.k t → x < 2 * S.v * S.k + S.s → ¬ Ms S.v S.k t (m / (2 * S.v)) c x →
      (y = b (P (cm S a c) (a x)) ∨ y = b (P (cm S a c) (a (b (P (cm S a c) (a x)))))) → a y = P (cm S a c) (a x) ∨ a y = P (cm S a c) (P (cm S a c) (a x)) := by
    intro c x y hc hx hn hy
    obtain ⟨s1, s2⟩ := stp hc hx hn
    rw [s1] at hy
    rcases hy with rfl | rfl
    exacts [.inl s1, .inr s2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c x hc hx hn; obtain ⟨k1, k2, k3⟩ := key hc hx hn; exact H.bl (M.lt k1 k2 k3)
  · intro c x hc hx hn e
    obtain ⟨k1, k2, k3⟩ := key hc hx hn
    have := (stp hc hx hn).1
    exact M.ne k1 k2 k3 (by rw [← this]; exact congrArg a e)
  · intro c x hc hx hn
    obtain ⟨k1, k2, k3⟩ := key hc hx hn
    show b (P _ (a (b (P _ (a (b (P _ (a x)))))))) = x
    rw [(stp hc hx hn).1, (stp hc hx hn).2, M.cu k1 k2 k3, H.ba hx]
  · intro c x hc hx hn
    obtain ⟨k1, k2, k3⟩ := key hc hx hn
    rw [← H.ms h hs hm (H.bl (M.lt k1 k2 k3)) hc, (stp hc hx hn).1]
    exact M.ms k1 k2 k3
  · intro c x hc hx hn
    obtain ⟨k1, k2, k3⟩ := key hc hx hn
    rw [← H.all hm hx (H.bl (M.lt k1 k2 k3)), (stp hc hx hn).1]
    exact M.al k1 k2 k3
  · intro c x hc hx hn
    obtain ⟨k1, k2, k3⟩ := key hc hx hn
    have := M.z k1 k2 k3
    show b (Z (a x) (a (b (P _ (a x))))) = b (P _ (a (b (P _ (a x))))) ∧ b (Z (a x) (a (b (P _ (a (b (P _ (a x)))))))) = b (P _ (a x))
    rw [(stp hc hx hn).1, (stp hc hx hn).2, this.1, this.2]
    exact ⟨rfl, rfl⟩
  · intro x y hx hy hal
    obtain ⟨c, hc, hn, hy'⟩ := M.ex (H.al hx) (H.al hy) ((H.all hm hx hy).mpr hal)
    have e : cm S a (cm S b c) = c := H.symm.cm_inv h c
    have hc' := H.symm.cm_Kc h hc
    have hn' : ¬ Ms S.v S.k t (m / (2 * S.v)) (cm S b c) x := by rw [← H.ms h hs hm hx hc', e]; exact hn
    refine ⟨cm S b c, hc', hn', ?_⟩
    show y = b (P _ (a x)) ∨ y = b (P _ (a (b (P _ (a x)))))
    rw [(stp hc' hx hn').1, e]
    exact hy'.imp (fun h => by rw [← h, H.ba hy]) (fun h => by rw [← h, H.ba hy])
  · intro c c' x y hc hc' hx hn hn' hy hy'
    obtain ⟨k1, k2, k3⟩ := key hc hx hn
    obtain ⟨k1', -, k3'⟩ := key hc' hx hn'
    have := M.un k1 k1' k2 k3 k3' (two hc hx hn hy) (two hc' hx hn' hy')
    rw [← H.cm_inv h c, this, H.cm_inv h c']
end Pm

theorem prm_iff {a b : ℕ} (h : prm S a b = true) {x : ℕ} (hx : x < 2 * S.v * S.k + S.s) :
    E a x < 2 * S.v * S.k + S.s ∧ E b (E a x) = x ∧ E a (2 * S.v * (x / (2 * S.v))) / (2 * S.v) = E a x / (2 * S.v) := by
  have := al_iff.mp h x hx
  rw [an_iff, an_iff, blt_iff, beq_iff, beq_iff] at this
  exact this
theorem n0_div (h : S.Ok) : 2 * S.v * S.k / (2 * S.v) = S.k := Nat.mul_div_cancel_left _ (by have := h.v; omega)
theorem prm2_ok (h : S.Ok) {a b : ℕ} (H : prm2 S a b = true) : Pm S (E a) (E b) := by
  unfold prm2 at H
  rw [an_iff, an_iff, or_iff, beq_iff, beq_iff] at H
  obtain ⟨h1, h2, h3⟩ := H
  have p1 := fun {x} hx => prm_iff h1 (x := x) hx
  have p2 := fun {x} hx => prm_iff h2 (x := x) hx
  have ag : ∀ {x y}, x < 2 * S.v * S.k + S.s → y < 2 * S.v * S.k + S.s → x / (2 * S.v) = y / (2 * S.v) → E a x / (2 * S.v) = E a y / (2 * S.v) :=
    fun hx hy e => by rw [← (p1 hx).2.2, e, (p1 hy).2.2]
  have bg : ∀ {x y}, x < 2 * S.v * S.k + S.s → y < 2 * S.v * S.k + S.s → x / (2 * S.v) = y / (2 * S.v) → E b x / (2 * S.v) = E b y / (2 * S.v) :=
    fun hx hy e => by rw [← (p2 hx).2.2, e, (p2 hy).2.2]
  refine ⟨fun hx => (p1 hx).1, fun hx => (p2 hx).1, fun hx => (p1 hx).2.1, fun hx => (p2 hx).2.1, ag, bg, ?_⟩
  intro x hx
  by_cases hs : S.s = 0
  · have g1 := glt h (x := x); have g2 := glt h (x := E a x); have := (p1 hx).1
    constructor <;> intro <;> omega
  · have h3 : E a (2 * S.v * S.k) / (2 * S.v) = S.k := h3.resolve_left hs
    have h0 : 2 * S.v * S.k < 2 * S.v * S.k + S.s := by omega
    constructor
    · intro e
      have := bg (p1 hx).1 (p1 h0).1 (e.trans h3.symm)
      rwa [(p1 hx).2.1, (p1 h0).2.1, n0_div h] at this
    · intro e
      rw [ag hx h0 (e.trans (n0_div h).symm), h3]

/-- everything about the members -/
structure Dat (S : Sz) (R : T Rp) (B : T Mb) : Prop where
  ok : S.Ok
  r : ∀ j, (R.get j).ok S = true ∧ (R.get j).auts S = true
  b : B.all S.M (Mb.ok S R) = true

variable {R : T Rp} {B : T Mb}
/-- the maps of the member `m`, and its third points -/
noncomputable def pa (B : T Mb) (m : ℕ) : ℕ → ℕ := E (B.get m).a
noncomputable def pb (B : T Mb) (m : ℕ) : ℕ → ℕ := E (B.get m).b
noncomputable def zr (R : T Rp) (B : T Mb) (m : ℕ) (x y : ℕ) : ℕ := E ((R.get (B.get m).j).z.get x) y
noncomputable def Pf (S : Sz) (R : T Rp) (B : T Mb) (m c x : ℕ) : ℕ := pb B m (cl (R.get (B.get m).j).p (Pm.cm S (pa B m) c) (pa B m x))
noncomputable def Zf (R : T Rp) (B : T Mb) (m x y : ℕ) : ℕ := pb B m (zr R B m (pa B m x) (pa B m y))

theorem M_eq (S : Sz) : S.M = 2 * S.v * S.k + (if S.s = 0 then 0 else 1) := by
  unfold Sz.M nm
  by_cases h : S.s = 0
  · have : Nat.beq S.s 0 = true := beq_iff.mpr h
    rw [this, ite_eq_left h]; rfl
  · have : Nat.beq S.s 0 = false := beq_ff.mpr h
    rw [this, ite_eq_right h]; rfl
theorem M_lt {m : ℕ} (hm : m < S.M) : m < 2 * S.v * S.k + S.s := by
  rw [M_eq] at hm; split at hm <;> omega

namespace Dat
variable (D : Dat S R B)
include D
theorem mb {m : ℕ} (hm : m < S.M) : Pm S (pa B m) (pb B m) ∧ pa B m m / (2 * S.v) = (R.get (B.get m).j).r ∧
    ty S.v S.k S.s m = (R.get (B.get m).j).t ∧ Typ S (R.get (B.get m).j).t (R.get (B.get m).j).r := by
  have H := T.all_get D.b hm
  unfold Mb.ok at H
  rw [an_iff, an_iff, beq_iff] at H
  obtain ⟨h1, h2, h3⟩ := H
  have h1 := prm2_ok D.ok h1
  have h2 : E (B.get m).a m / (2 * S.v) = (R.get (B.get m).j).r := h2
  have hm' := M_lt hm
  have g1 := glt D.ok (x := m)
  have g2 := h1.ak hm'
  have g3 := gk D.ok (h1.al hm')
  refine ⟨h1, h2, ?_⟩
  rw [← h2]
  unfold ty
  generalize (R.get (B.get m).j).t = t at h3
  rw [br_iff] at h3
  rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
  · rw [br_ff, beq_ff, blt_iff, S.n0_eq] at h3
    exact ⟨decide_eq_true ⟨h3.1, by omega⟩, .inl ⟨rfl, h3.1, by omega⟩⟩
  · rw [or_iff, beq_iff, beq_iff, S.n0_eq] at h3
    have e := n0_div D.ok
    refine ⟨decide_eq_false ?_, .inr ⟨rfl, ?_⟩⟩
    · rintro ⟨h4, h5⟩; rcases h3 with h3 | rfl
      exacts [h4 h3, h5 e]
    · rcases h3 with h3 | rfl
      · exact .inl ⟨h3, by omega⟩
      · rw [M_eq] at hm
        by_cases h0 : S.s = 0
        · rw [ite_eq_left h0] at hm; omega
        · exact .inr ⟨h0, g2.mpr e⟩
theorem mem {m : ℕ} (hm : m < S.M) : Mem S.v S.k S.s (ty S.v S.k S.s m) (m / (2 * S.v)) (Pf S R B m) (Zf R B m) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.mb hm
  have := Rp.mem D.ok h4 (D.r _).1
  rw [← h2] at this
  rw [h3]
  refine h1.mem D.ok ?_ (M_lt hm) this
  intro h; rcases h4 with h4 | h4
  · exact h4.2.1
  · rw [h] at h4; cases h4.1
/-- third points of the written-out member -/
theorem zlt {m x y : ℕ} (hm : m < S.M) (hx : x < 2 * S.v * S.k + S.s) (hy : y < 2 * S.v * S.k + S.s) (h : Al S.v S.k (ty S.v S.k S.s m) (m / (2 * S.v)) x y) :
    zr R B m (pa B m x) (pa B m y) < 2 * S.v * S.k + S.s := by
  obtain ⟨h1, h2, h3, h4⟩ := D.mb hm
  have M := Rp.mem D.ok h4 (D.r _).1
  have hm' := M_lt hm
  rw [h3] at h
  have := (h1.all hm' hx hy).mpr h
  rw [h2] at this
  obtain ⟨c, hc⟩ := M.ex' (h1.al hx) (h1.al hy) this
  exact hc.ltz M
theorem zfl {m x y : ℕ} (hm : m < S.M) (hx : x < 2 * S.v * S.k + S.s) (hy : y < 2 * S.v * S.k + S.s) (h : Al S.v S.k (ty S.v S.k S.s m) (m / (2 * S.v)) x y) :
    Zf R B m x y < 2 * S.v * S.k + S.s := (D.mb hm).1.bl (D.zlt hm hx hy h)
end Dat

/-- the third point determines the member, for pairs with `x` -/
def Good (S : Sz) (R : T Rp) (B : T Mb) (x : ℕ) : Prop := ∀ y m m', y < 2 * S.v * S.k + S.s → m < S.M → m' < S.M →
  Al S.v S.k (ty S.v S.k S.s m) (m / (2 * S.v)) x y → Al S.v S.k (ty S.v S.k S.s m') (m' / (2 * S.v)) x y → Zf R B m x y = Zf R B m' x y → m = m'

theorem Dat.sep (D : Dat S R B) {x : ℕ} {W : T ℕ} (hx : x < 2 * S.v * S.k + S.s) (h : sep S R B x W = true) : Good S R B x := by
  have key : ∀ {y m}, y < 2 * S.v * S.k + S.s → m < S.M → Al S.v S.k (ty S.v S.k S.s m) (m / (2 * S.v)) x y → E (W.get y) (Zf R B m x y) = m := by
    intro y m hy hm ha
    have h1 := T.all_get h hm
    have h2 := T.all_get h1 hy
    have h3 : br (Nat.beq (zr R B m (pa B m x) (pa B m y)) 511) true (Nat.beq (E (W.get y) (Zf R B m x y)) m) = true := h2
    rw [or_iff, beq_iff, beq_iff] at h3
    have := D.zlt hm hx hy ha
    have := D.ok.N
    exact h3.resolve_left (by omega)
  intro y m m' hy hm hm' h1 h2 e
  rw [← key hy hm h1, e, key hy hm' h2]

theorem Dat.gen (D : Dat S R B) {g : Gn} (h : g.ok S R B = true) {x : ℕ} (hx : x < 2 * S.v * S.k + S.s) (H : Good S R B x) :
    E g.a x < 2 * S.v * S.k + S.s ∧ Good S R B (E g.a x) := by
  unfold Gn.ok at h
  rw [an_iff, an_iff, al_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have A := prm2_ok D.ok h1
  have h2 : ∀ {m}, m < S.M → E g.c m < S.M ∧ E g.d (E g.c m) = m ∧ E g.d m < S.M ∧ E g.c (E g.d m) = m ∧ E g.c m / (2 * S.v) = E g.a m / (2 * S.v) := by
    intro m hm
    have := h2 m hm
    rw [an_iff, an_iff, an_iff, an_iff, blt_iff, beq_iff, blt_iff, beq_iff, beq_iff] at this
    refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.trans ?_⟩
    have := h1; unfold prm2 at this; rw [an_iff] at this
    exact (prm_iff this.1 (M_lt hm)).2.2
  -- the maps fit
  have ty_c : ∀ {m}, m < S.M → ty S.v S.k S.s (E g.c m) = ty S.v S.k S.s m := by
    intro m hm
    have := A.ak (M_lt hm)
    unfold ty; rw [(h2 hm).2.2.2.2]
    simp only [ne_eq, this]
  have alc : ∀ {m y}, m < S.M → y < 2 * S.v * S.k + S.s →
      (Al S.v S.k (ty S.v S.k S.s (E g.c m)) (E g.c m / (2 * S.v)) (E g.a x) (E g.a y) ↔ Al S.v S.k (ty S.v S.k S.s m) (m / (2 * S.v)) x y) := by
    intro m y hm hy
    rw [ty_c hm, (h2 hm).2.2.2.2]; exact A.all (M_lt hm) hx hy
  have inv : ∀ {m y}, m < S.M → y < 2 * S.v * S.k + S.s → Al S.v S.k (ty S.v S.k S.s m) (m / (2 * S.v)) x y →
      Zf R B (E g.c m) (E g.a x) (E g.a y) = E g.a (Zf R B m x y) := by
    intro m y hm hy ha
    have c1 := T.all_get h3 hm
    have c1 : an (Nat.beq (B.get (E g.c m)).j (B.get m).j) (br (Nat.beq (E g.e m) 511) (Chk.al S.N fun x => Nat.beq (E (B.get (E g.c m)).a (E g.a x)) (E (B.get m).a x))
      (an (Nat.blt (E g.e m) (R.get (B.get m).j).n) (Chk.al S.N fun x => Nat.beq (E (B.get (E g.c m)).a (E g.a x)) (E ((R.get (B.get m).j).h.get (E g.e m)) (E (B.get m).a x))))) = true := c1
    rw [an_iff, beq_iff, br_iff, beq_iff, an_iff, blt_iff, al_iff, al_iff] at c1
    obtain ⟨c1, c2⟩ := c1
    have hz := D.zlt hm hx hy ha
    have hzf := D.zfl hm hx hy ha
    have p := (D.mb hm).1
    have p' := (D.mb (h2 hm).1).1
    have zz : ∀ u w, zr R B (E g.c m) u w = zr R B m u w := fun u w => by unfold zr; rw [c1]
    -- in both cases there is a map `f` with these two properties
    have key : ∃ f : ℕ → ℕ, (∀ u < 2 * S.v * S.k + S.s, pa B (E g.c m) (E g.a u) = f (pa B m u)) ∧
        zr R B m (f (pa B m x)) (f (pa B m y)) = f (zr R B m (pa B m x) (pa B m y)) := by
      rcases c2 with ⟨-, c2⟩ | ⟨-, c2, c3⟩
      · exact ⟨id, fun u hu => beq_iff.mp (c2 u hu), rfl⟩
      · refine ⟨E ((R.get (B.get m).j).h.get (E g.e m)), fun u hu => beq_iff.mp (c3 u hu), ?_⟩
        have d := (D.r (B.get m).j).2
        unfold Rp.auts at d
        rw [or_iff, beq_iff] at d
        have d := T.all_get (d.resolve_left (by omega)) c2
        have d := T.all_get d (p.al hx)
        have d := al_iff.mp d _ (p.al hy)
        rw [or_iff, beq_iff, beq_iff] at d
        exact d.resolve_left (fun e => by have : zr R B m (pa B m x) (pa B m y) = 511 := e; have := D.ok.N; omega)
    obtain ⟨f, f1, f2⟩ := key
    have e1 : pa B (E g.c m) (E g.a (Zf R B m x y)) = f (zr R B m (pa B m x) (pa B m y)) := by
      rw [f1 _ hzf]; unfold Zf; rw [p.ab hz]
    show pb B (E g.c m) (zr R B (E g.c m) (pa B (E g.c m) (E g.a x)) (pa B (E g.c m) (E g.a y))) = _
    rw [zz, f1 x hx, f1 y hy, f2, ← e1, p'.ba (A.al hzf)]
  refine ⟨A.al hx, ?_⟩
  intro y m m' hy hm hm' h4 h5 e
  obtain ⟨y, hy1, rfl⟩ : ∃ y' < 2 * S.v * S.k + S.s, E g.a y' = y := ⟨_, A.bl hy, A.ab hy⟩
  obtain ⟨m, hm1, rfl⟩ : ∃ m' < S.M, E g.c m' = m := ⟨_, (h2 hm).2.2.1, (h2 hm).2.2.2.1⟩
  obtain ⟨m', hm2, rfl⟩ : ∃ m1 < S.M, E g.c m1 = m' := ⟨_, (h2 hm').2.2.1, (h2 hm').2.2.2.1⟩
  have h4 := (alc hm1 hy1).mp h4
  have h5 := (alc hm2 hy1).mp h5
  rw [inv hm1 hy1 h4, inv hm2 hy1 h5, A.inj (D.zfl hm1 hx hy1 h4) (D.zfl hm2 hx hy1 h5)] at e
  rw [H y m m' hy1 hm1 hm2 h4 h5 e]

theorem Dat.orb (D : Dat S R B) {gs : T Gn} (hg : ∀ i, (gs.get i).ok S R B = true) (st : List (ℕ × ℕ)) : ∀ {acc : ℕ},
    (∀ x, acc.testBit x = true → x < 2 * S.v * S.k + S.s ∧ Good S R B x) → orb S gs st acc = true → ∀ x < 2 * S.v * S.k + S.s, Good S R B x := by
  induction st with
  | nil =>
    intro acc h h' x hx
    have h' : Nat.beq acc (full S.N) = true := h'
    rw [beq_iff] at h'
    exact (h x (by rw [h', tb_full]; exact decide_eq_true hx)).2
  | cons p st ih =>
    intro acc h h'
    have h' : an (Nat.testBit acc p.2) (Chk.orb S gs st (Nat.lor acc (Nat.shiftLeft 1 (E (gs.get p.1).a p.2)))) = true := h'
    rw [an_iff] at h'
    refine ih ?_ h'.2
    intro x hx
    have e : Nat.lor acc (Nat.shiftLeft 1 (E (gs.get p.1).a p.2)) = acc ||| Nat.shiftLeft 1 (E (gs.get p.1).a p.2) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, tb_one, decide_eq_true_eq] at hx
    rcases hx with hx | rfl
    · exact h x hx
    · exact D.gen (hg _) (h _ h'.1).1 (h _ h'.1).2

theorem Dat.fam (D : Dat S R B) {gs : T Gn} (hg : ∀ i, (gs.get i).ok S R B = true) {st : List (ℕ × ℕ)} {xs : List ℕ}
    (hx : ∀ x ∈ xs, ∃ W, Chk.sep S R B x W = true) (hs : Chk.orb S gs st (xs.foldr (fun x a => a ||| 1 <<< x) 0) = true) (hl : ∀ x ∈ xs, x < 2 * S.v * S.k + S.s) :
    Fam S.v S.k S.s (Pf S R B) (Zf R B) := by
  have h0 : ∀ x, (xs.foldr (fun x a => a ||| 1 <<< x) 0).testBit x = true → x ∈ xs := by
    intro x; clear hs hx hl
    induction xs with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact List.mem_cons_of_mem _ (ih h)
      · have : (Nat.shiftLeft 1 a).testBit x = true := h
        rw [tb_one, decide_eq_true_eq] at this
        rw [this]; exact List.mem_cons_self
  have H := D.orb hg st (fun x h => ⟨hl x (h0 x h), by obtain ⟨W, hW⟩ := hx x (h0 x h); exact D.sep (hl x (h0 x h)) hW⟩) hs
  refine ⟨fun hm => D.mem (by rw [M_eq]; exact hm), ?_⟩
  intro x y m m' hx hy hm hm' h1 h2 e
  exact H x hx y m m' hy (by rw [M_eq]; exact hm) (by rw [M_eq]; exact hm') h1 h2 e
end Chk
end Kirk
