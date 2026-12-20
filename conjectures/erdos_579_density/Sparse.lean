import conjectures.erdos_579_density.Plane
import conjectures.erdos_579_density.Template

open Finset SimpleGraph Classical
noncomputable section
namespace Oct

variable {p M : ℕ} [Fact p.Prime] {X : Type}

/-- First M positive residues. Their squares are distinct for 2M < p. -/
def res (p : ℕ) (j : Fin M) : ZMod p := ((j.val + 1 : ℕ) : ZMod p)

lemma res_nz (b : 2 * M < p) (j : Fin M) : res p j ≠ 0 := by
  intro eq
  have v := congrArg ZMod.val eq
  rw [res, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at v
  omega

lemma res_sq (b : 2 * M < p) (i j : Fin M) (eq : res p i ^ 2 = res p j ^ 2) :
    i = j := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
  · have v := congrArg ZMod.val e
    unfold res at v
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at v
    exact Fin.ext (by omega)
  · have e' : res p i + res p j = 0 := by rw [e, neg_add_cancel]
    unfold res at e'
    rw [← Nat.cast_add] at e'
    have v := congrArg ZMod.val e'
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at v
    omega

lemma params (m N h : ℕ) :
    ∃ p M : ℕ, p.Prime ∧ 2 < p ∧ 2 * M < p ∧ N ≤ 3 * M * M ∧
      m * (3 * M * M) ≤ p * M ∧ h ^ 2 * p ^ 3 ≤ (3 * M * M)^2 := by
  let D := 3 * (m + 1)
  let W := N + 1 + h ^ 2 * (2 * D)^3
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (D * W)
  let M := p / D
  have d : 3 ≤ D := by unfold D; omega
  have w : W ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by rwa [mul_comm])
  have wm : h ^ 2 * (2 * D)^3 ≤ M := by unfold W at w; omega
  have mn : N + 1 ≤ M := by unfold W at w; omega
  have dm : D * M ≤ p := Nat.mul_div_le p D
  have pos : 1 ≤ M := by omega
  have pm : 3 * M ≤ p := (Nat.mul_le_mul_right M d).trans dm
  have up : p ≤ 2 * D * M := by
    have e : D * M + p % D = p := Nat.div_add_mod p D
    have := Nat.mod_lt p (by omega : 0 < D)
    have := Nat.le_mul_of_pos_right D pos
    rw [mul_assoc]
    omega
  refine ⟨p,M,pr,by omega,by omega,?_,?_,?_⟩
  · nlinarith
  · have hdm : (3*m)*M ≤ p := (Nat.mul_le_mul_right M (show 3*m ≤ D by unfold D; omega)).trans dm
    nlinarith only [Nat.mul_le_mul_right M hdm]
  calc
    _ ≤ h ^ 2 * (2 * D * M)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = h ^ 2 * (2 * D)^3 * M^3 := by ring
    _ ≤ M * M^3 := Nat.mul_le_mul_right _ wm
    _ ≤ _ := by nlinarith [show 0 ≤ M^4 from Nat.zero_le _]

def pt (e : X ↪ ZMod p × Fin M) (c : ZMod p) (x : X) : ZMod p × ZMod p :=
  ((e x).1, -c * res p (e x).2 ^ 2)

lemma pt_inj (e : X ↪ ZMod p × Fin M) {c : ZMod p} (ns : ¬IsSquare c)
    (b : 2 * M < p) : Function.Injective (pt e c) := by
  intro x y he
  have nc : -c ≠ 0 := neg_ne_zero.mpr (fun z => ns (by rw [z]; exact ⟨0, by simp⟩))
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  exact e.injective (Prod.ext hx (res_sq b _ _ (mul_left_cancel₀ nc hy)))

variable {L : ℕ}

def thin (T : SimpleGraph X) (f : X × Fin L → ZMod p × ZMod p) :
    SimpleGraph (X × Fin L) where
  Adj x y := T.Adj x.1 y.1 ∧ link (f x) (f y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, reverse_link h.2⟩⟩
  loopless := ⟨fun x h => T.loopless.irrefl x.1 h.1⟩

lemma thin_short (T : SimpleGraph X) (e : (X × Fin L) ↪ ZMod p × Fin M)
    {c : ZMod p} (ns : ¬IsSquare c) (b : 2 * M < p) (two : (2 : ZMod p) ≠ 0) :
    ShortFree (thin T (pt e c)) := by
  constructor
  · intro x y z xy xz yz
    exact triangle two ns (res_nz b (e x).2) (res_nz b (e y).2) (res_nz b (e z).2)
      rfl rfl rfl xy.2 xz.2 yz.2
  intro x y u v ne a b' c' d
  have inj := pt_inj e ns b
  exact inj (unique_link two (fun he => ne (inj he)) a.2 b'.2 c'.2 d.2)

lemma thin_small [Fintype X] {T : SimpleGraph X} {h r : ℕ} (st : Small T h r)
    {f : X × Fin L → ZMod p × ZMod p} (inj : Function.Injective f)
    (two : (2 : ZMod p) ≠ 0) (enough : h^2 * p^3 ≤ L^2) :
    Small (thin T f) h (r+1) := by
  intro g hg
  let fib (x : X) := univ.filter (fun i : Fin L => g (x,i))
  let big (x : X) := L < h * (fib x).card
  let pts (x : X) := (fib x).image (fun i => f (x,i))
  have card (x : X) : (pts x).card = (fib x).card :=
    card_image_of_injective _ (fun i j e => congrArg Prod.snd (inj e))
  have disjoint : ∀ x y, big x → big y → ¬T.Adj x y := by
    intro x y hx hy he
    have hu := hole two (pts x) (pts y) (by
      intro u h1 v h2 huv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h2
      exact hg (x,i) (y,j) (mem_filter.mp hi).2 (mem_filter.mp hj).2 ⟨he,huv⟩)
    rw [card, card, ZMod.card] at hu
    have a : L^2 < h^2 * ((fib x).card * (fib y).card) := by
      rw [sq, sq, mul_mul_mul_comm h]
      exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    exact a.not_ge ((Nat.mul_le_mul_left _ hu).trans enough)
  have bd := st big disjoint
  rw [count_sum] at bd
  have bnd (x : X) : h * countP (fun i : Fin L => g (x,i)) ≤
      L + (if big x then 1 else 0) * (h * L) := by
    split
    · have hL : countP (fun i : Fin L => g (x,i)) ≤ L :=
        (count_le _).trans (Fintype.card_fin _).le
      rw [one_mul]
      exact (Nat.mul_le_mul_left h hL).trans (Nat.le_add_left _ _)
    · rw [zero_mul, add_zero]
      exact le_of_not_gt (show ¬big x by assumption)
  rw [count_prod, mul_sum, Fintype.card_prod, Fintype.card_fin]
  apply le_trans (sum_le_sum (fun x _ => bnd x))
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right L bd]

theorem sparse_proved : Sparsify := by
  intro X fx T h r N _ _ st
  obtain ⟨p,M,pr,p2,b,mn,em,enough⟩ := params (Fintype.card X) N h
  have : Fact p.Prime := ⟨pr⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro eq
    have e : ((2 : ℕ) : ZMod p) = 0 := by simpa using eq
    have v := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt p2, ZMod.val_zero] at v
    contradiction
  obtain ⟨c,ns⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)
  let L := 3 * M * M
  obtain ⟨e⟩ : Nonempty ((X × Fin L) ↪ ZMod p × Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa [L, ZMod.card] using em)
  exact ⟨L, mn, dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    thin T (pt e c), thin_short T e ns b two, thin_small st (pt_inj e ns b) two enough,
    fun _ _ he => he.1⟩
end Oct
