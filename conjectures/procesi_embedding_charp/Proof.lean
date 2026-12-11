import Mathlib
import conjectures.procesi_embedding_charp.Statement

namespace ProcesiEmbedding

open Polynomial

section Aux

variable (B : Type) [CommRing B] [Algebra A B]

lemma two_eq_zero_B : (2 : B) = 0 := by
  have h : (2 : A) = 0 := by
    have : (2 : ZMod 2) = 0 := rfl
    have h2 : (2 : A) = algebraMap (ZMod 2) A 2 := (map_ofNat _ 2).symm
    rw [h2, this, map_zero]
  have : (2 : B) = algebraMap A B 2 := (map_ofNat _ 2).symm
  rw [this, h, map_zero]

lemma t_mul_t : algebraMap A B θ * algebraMap A B θ = 0 := by
  rw [← map_mul]
  have : θ * θ = 0 := DualNumber.eps_mul_eps
  rw [this, map_zero]

/-- squaring as a ring hom -/
def sq : B →+* B where
  toFun x := x ^ 2
  map_one' := by simp
  map_mul' x y := by ring
  map_zero' := by simp
  map_add' x y := by
    have h := two_eq_zero_B B
    linear_combination (x * y) * h

def L : (B ⧸ Ideal.span {algebraMap A B θ}) →+* B :=
  Ideal.Quotient.lift _ (sq B) (by
    intro a ha
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show (u * algebraMap A B θ) ^ 2 = 0
    have := t_mul_t B
    linear_combination u ^ 2 * this)

lemma L_mk (x : B) : L B (Ideal.Quotient.mk _ x) = x ^ 2 := rfl

end Aux

def Nfam : NormFamily := fun B _ _ r => L B r.1 * r.2

lemma isNorm : IsTheNorm Nfam := by
  intro B _ _ x b
  rfl


lemma isMult : IsMultiplicative Nfam := by
  intro B _ _
  refine ⟨?_, ?_⟩
  · show L B 1 * 1 = 1
    simp
  · intro r s
    show L B (r.1 * s.1) * (r.2 * s.2) = (L B r.1 * r.2) * (L B s.1 * s.2)
    rw [map_mul]
    ring

lemma isHom : IsHomogeneousOfDegreeThree Nfam := by
  intro B _ _ c r
  show L B (Ideal.Quotient.mk _ c * r.1) * (c * r.2) = c ^ 3 * (L B r.1 * r.2)
  rw [map_mul, L_mk]
  ring

lemma isNat : IsNatural Nfam := by
  intro B B' _ _ _ _ f x b
  show L B' (Ideal.Quotient.mk _ (f x)) * f b = f (L B (Ideal.Quotient.mk _ x) * b)
  rw [L_mk, L_mk, map_mul, map_pow]

lemma isCH : IsCayleyHamilton Nfam := by
  intro B _ _ x b
  rw [show Nfam B[X] (pt B[X] (X - C x) (X - C b)) = (X - C x) ^ 2 * (X - C b) from
    isNorm B[X] _ _]
  apply Prod.ext
  · have h := Polynomial.aeval_algHom_apply
      (AlgHom.fst B (B ⧸ Ideal.span {algebraMap A B θ}) B) (pt B x b) ((X - C x) ^ 2 * (X - C b))
    calc _ = aeval (pt B x b).1 ((X - C x) ^ 2 * (X - C b)) := h.symm
      _ = _ := ?_
    simp [pt, Ideal.Quotient.algebraMap_eq]
  · have h := Polynomial.aeval_algHom_apply
      (AlgHom.snd B (B ⧸ Ideal.span {algebraMap A B θ}) B) (pt B x b) ((X - C x) ^ 2 * (X - C b))
    calc _ = aeval (pt B x b).2 ((X - C x) ^ 2 * (X - C b)) := h.symm
      _ = _ := ?_
    simp [pt]

lemma scalars_inj : Function.Injective (scalars A) := by
  intro a b h
  exact congrArg Prod.snd h

lemma θ_ne : (θ : A) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp [θ] at this

lemma scalars_θ_ne : scalars A θ ≠ 0 := by
  intro h
  exact θ_ne (congrArg Prod.snd h)

lemma mk_θ_zero :
    Ideal.Quotient.mk (Ideal.span {algebraMap A A θ}) (algebraMap A A θ) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

lemma scalars_θ_eq : scalars A θ = (0, θ) := by
  apply Prod.ext
  · exact mk_θ_zero
  · rfl

lemma det_key {B : Type} [CommRing B] (E : Matrix (Fin 3) (Fin 3) B) (c : B)
    (hE : ∀ i j, E i j * c = 0) (hcc : c * c = 0) (hdet : E.det = 0)
    (hc : c = (E + Matrix.scalar (Fin 3) c).det) : c = 0 := by
  rw [Matrix.det_fin_three] at hdet hc
  simp [Matrix.scalar_apply] at hc
  have h00 := hE 0 0
  have h01 := hE 0 1
  have h02 := hE 0 2
  have h10 := hE 1 0
  have h11 := hE 1 1
  have h12 := hE 1 2
  have h20 := hE 2 0
  have h21 := hE 2 1
  have h22 := hE 2 2
  linear_combination hc + hdet + E 1 1 * h00 - E 1 0 * h01 + E 2 2 * h00 - E 2 0 * h02
    + E 2 2 * h11 - E 2 1 * h12 + c * h00 + c * h11 + c * h22 + c * hcc

lemma noEmb : NoEmbedding Nfam := by
  intro B _ ρ H
  set e : RB A := pt A 1 0 with he
  set w : RB A := scalars A θ with hw
  set E := ρ e
  set T := ρ w
  set c := (E + T).det with hcdef
  have hew : e + w = pt A 1 θ := by
    rw [hw, scalars_θ_eq]
    apply Prod.ext
    · simp [he, pt]
    · simp [he, pt]
  have hNew : Nfam A (e + w) = θ := by
    rw [hew, isNorm]
    simp
  have hT : Matrix.scalar (Fin 3) c = T := by
    have := H (e + w)
    rw [hNew, map_add] at this
    exact this
  have hmul : e * w = 0 := by
    rw [hw, scalars_θ_eq]
    apply Prod.ext
    · simp [he, pt]
    · simp [he, pt]
  have hET : E * Matrix.scalar (Fin 3) c = 0 := by
    rw [hT]
    show ρ e * ρ w = 0
    rw [← map_mul, hmul, map_zero]
  have hE : ∀ i j, E i j * c = 0 := by
    intro i j
    have := congrFun (congrFun hET i) j
    simpa [Matrix.scalar_apply, Matrix.mul_diagonal] using this
  have hww : w * w = 0 := by
    rw [hw, ← map_mul]
    have : θ * θ = 0 := DualNumber.eps_mul_eps
    rw [this, map_zero]
  have hcc : c * c = 0 := by
    have h1 : Matrix.scalar (Fin 3) (c * c) = 0 := by
      rw [map_mul, hT]
      show ρ w * ρ w = 0
      rw [← map_mul, hww, map_zero]
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.scalar_apply] using this
  have hNe : Nfam A e = 0 := by
    rw [he, isNorm]
    simp
  have hdet : E.det = 0 := by
    have h1 := H e
    rw [hNe, map_zero, map_zero] at h1
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.scalar_apply] using this
  have hc0 : c = 0 := det_key E c hE hcc hdet (by rw [hT])
  have hT0 : T = 0 := by rw [← hT, hc0, map_zero]
  refine ⟨hT0, ?_⟩
  intro hinj
  apply scalars_θ_ne
  apply hinj
  rw [map_zero]
  exact hT0

theorem result' : Claim :=
  ⟨Nfam, isNorm, isMult, isHom, isNat, isCH, scalars_inj, scalars_θ_ne, noEmb⟩

end ProcesiEmbedding

namespace ProcesiEmbeddingFamily

open Polynomial

def annIdeal {B : Type} [CommRing B] (c : B) : Ideal B where
  carrier := {x | x * c = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [add_mul, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [mul_assoc, hb, mul_zero]

theorem key_det {B : Type} [CommRing B] (m : ℕ) (hm : 2 ≤ m) (E : Matrix (Fin m) (Fin m) B)
    (c : B) (hE : ∀ i j, E i j * c = 0) (hc : c * c = 0) (hd : E.det = 0) :
    (E + Matrix.scalar (Fin m) c).det = 0 := by
  set q := (-E).charpoly with hq
  have h1 : q.eval c = (E + Matrix.scalar (Fin m) c).det := by
    rw [hq, Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
  have h0 : q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hq, Matrix.eval_charpoly]
    simp [hd]
  have hc1 : q.coeff 1 * c = 0 := by
    have hmap : ((-E).map (Ideal.Quotient.mk (annIdeal c))) = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.neg_apply, map_neg, Matrix.zero_apply, neg_eq_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hE i j
    have h2 := Matrix.charpoly_map (-E) (Ideal.Quotient.mk (annIdeal c))
    rw [hmap, Matrix.charpoly_zero, Fintype.card_fin] at h2
    have h3 := congrArg (fun r : (B ⧸ annIdeal c)[X] => r.coeff 1) h2
    have hm1 : (1 = m) = False := by simp only [eq_iff_iff, iff_false]; omega
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, hm1, ite_false] at h3
    have h4 : (Ideal.Quotient.mk (annIdeal c)) (q.coeff 1) = 0 := h3.symm
    rw [Ideal.Quotient.eq_zero_iff_mem] at h4
    exact h4
  rw [← h1]
  have hsplit : q = (q.divX.divX * X + C (q.divX.coeff 0)) * X + C (q.coeff 0) := by
    rw [Polynomial.divX_mul_X_add, Polynomial.divX_mul_X_add]
  have hcd : q.divX.coeff 0 = q.coeff 1 := by rw [Polynomial.coeff_divX]
  have he : q.eval c = (q.divX.divX.eval c * c + q.divX.coeff 0) * c + q.coeff 0 := by
    conv_lhs => rw [hsplit]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [he, hcd, h0]
  linear_combination (eval c q.divX.divX) * hc + hc1

section General

variable {p : ℕ} {B : Type} [CommRing B] [Algebra (A p) B]

theorem natCast_p_eq_zero : (p : B) = 0 := by
  have h : (p : A p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (A p)), ZMod.natCast_self, map_zero]
  rw [← map_natCast (algebraMap (A p) B), h, map_zero]

theorem t_sq : algebraMap (A p) B (θ p) * algebraMap (A p) B (θ p) = 0 := by
  rw [← map_mul]
  simp [θ, DualNumber.eps_mul_eps]

theorem pow_add_sq_zero (x a : B) (ha : a * a = 0) (m : ℕ) :
    (x + a) ^ (m + 1) = x ^ (m + 1) + ((m : B) + 1) * x ^ m * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((m : B) + 1) * x ^ m * ha

theorem pow_const (k : ℕ) (x y : B)
    (h : Ideal.Quotient.mk (Ideal.span {algebraMap (A p) B (θ p)}) x =
      Ideal.Quotient.mk (Ideal.span {algebraMap (A p) B (θ p)}) y) :
    x ^ (p * k) = y ^ (p * k) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨u, hu⟩ := h
  have hx : x = y + u * algebraMap (A p) B (θ p) := by rw [hu]; ring
  have ha : (u * algebraMap (A p) B (θ p)) * (u * algebraMap (A p) B (θ p)) = 0 := by
    linear_combination (u * u) * (t_sq (p := p) (B := B))
  rcases Nat.eq_zero_or_pos (p * k) with h0 | hpos
  · rw [h0, pow_zero, pow_zero]
  · obtain ⟨m, hm⟩ : ∃ m, p * k = m + 1 := ⟨p * k - 1, by omega⟩
    have hc : ((m : B) + 1) = 0 := by
      have : ((m + 1 : ℕ) : B) = 0 := by
        rw [← hm, Nat.cast_mul, natCast_p_eq_zero, zero_mul]
      exact_mod_cast this
    rw [hx, hm, pow_add_sq_zero _ _ ha, hc]
    ring

end General

/-- The `n`-th power map, read on `B / θB`. -/
noncomputable def L (p k : ℕ) (B : Type) [CommRing B] [Algebra (A p) B]
    (u : B ⧸ Ideal.span {algebraMap (A p) B (θ p)}) : B :=
  (Classical.choose (Ideal.Quotient.mk_surjective u)) ^ (p * k)

theorem L_mk (p k : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] (x : B) :
    L p k B (Ideal.Quotient.mk _ x) = x ^ (p * k) := by
  unfold L
  apply pow_const
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span {algebraMap (A p) B (θ p)}) x))

/-- The norm family. -/
noncomputable def Nf (p k : ℕ) : NormFamily p :=
  fun B _ _ r => L p k B r.1 * r.2

theorem Nf_pt (p k : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] (x b : B) :
    Nf p k B (pt p B x b) = x ^ (p * k) * b := by
  show L p k B (Ideal.Quotient.mk _ x) * b = _
  rw [L_mk]

theorem pt_surj (p : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] (r : RB p B) :
    ∃ x b, r = pt p B x b := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective r.1
  exact ⟨x, r.2, by rw [pt, hx]⟩

theorem pt_mul (p : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] (x b y c : B) :
    pt p B x b * pt p B y c = pt p B (x * y) (b * c) := by
  simp [pt, Prod.mk_mul_mk, map_mul]

theorem scalars_mul_pt (p : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] (c x b : B) :
    scalars p B c * pt p B x b = pt p B (c * x) (c * b) := by
  simp [scalars, pt, Prod.mk_mul_mk, map_mul]

theorem one_eq_pt (p : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] :
    (1 : RB p B) = pt p B 1 1 := by
  simp [pt]; rfl

theorem theta_ne (p : ℕ) (hp : p.Prime) : scalars p (A p) (θ p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h2 := congrArg (fun r : RB p (A p) => TrivSqZeroExt.snd r.2) h
  change TrivSqZeroExt.snd (DualNumber.eps : A p) = TrivSqZeroExt.snd (0 : A p) at h2
  simp at h2

theorem theta_mem (p : ℕ) :
    θ p ∈ Ideal.span {algebraMap (A p) (A p) (θ p)} :=
  Ideal.mem_span_singleton_self _

theorem cayley (p k : ℕ) (hn : p * k ≠ 0) : IsCayleyHamilton p (Nf p k) := by
  intro B _ _ x b
  rw [Nf_pt]
  apply Prod.ext
  · have h := Polynomial.aeval_algHom_apply
      (AlgHom.fst B (B ⧸ Ideal.span {algebraMap (A p) B (θ p)}) B) (pt p B x b)
      ((X - C x) ^ (p * k) * (X - C b))
    simp only [AlgHom.fst_apply] at h
    rw [Prod.fst_zero, ← h]
    simp [pt, map_mul, map_pow, map_sub, Ideal.Quotient.algebraMap_eq, zero_pow hn]
  · have h := Polynomial.aeval_algHom_apply
      (AlgHom.snd B (B ⧸ Ideal.span {algebraMap (A p) B (θ p)}) B) (pt p B x b)
      ((X - C x) ^ (p * k) * (X - C b))
    simp only [AlgHom.snd_apply] at h
    rw [Prod.snd_zero, ← h]
    simp [pt]

theorem no_embedding (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    NoEmbedding p (p * k + 1) (Nf p k) := by
  intro B _ ρ H
  have hn : 1 ≤ p * k := Nat.mul_pos hp.pos hk
  set I := Ideal.span {algebraMap (A p) (A p) (θ p)} with hI
  set w := scalars p (A p) (θ p) with hw
  have hwpt : w = pt p (A p) (θ p) (θ p) := rfl
  set e := pt p (A p) 1 0 with he
  set E := ρ e with hE
  set T := ρ w with hT
  set c := (E + T).det with hc
  have hθθ : θ p * θ p = 0 := by simp [θ, DualNumber.eps_mul_eps]
  -- (a)
  have hsum : e + w = pt p (A p) (1 + θ p) (θ p) := by
    rw [he, hwpt]; simp [pt]
  have hNsum : Nf p k (A p) (e + w) = θ p := by
    rw [hsum, Nf_pt]
    have : (1 + θ p) ^ (p * k) = (1 : A p) ^ (p * k) := by
      apply pow_const
      rw [Ideal.Quotient.eq]
      simp
    rw [this, one_pow, one_mul]
  have hTc : Matrix.scalar (Fin (p * k + 1)) c = T := by
    have := H (e + w)
    rw [hNsum, map_add] at this
    exact this
  -- (b)
  have hew : e * w = 0 := by
    rw [he, hwpt, pt_mul, one_mul, zero_mul]
    simp [pt]
  have hET : E * T = 0 := by rw [hE, hT, ← map_mul, hew, map_zero]
  have hEc : ∀ i j, E i j * c = 0 := by
    intro i j
    have h := congrFun (congrFun hET i) j
    rw [← hTc, Matrix.scalar_apply, Matrix.mul_diagonal] at h
    exact h
  -- (c)
  have hww : w * w = 0 := by
    rw [hw, ← map_mul, hθθ, map_zero]
  have hcc : c * c = 0 := by
    have h1 : T * T = 0 := by rw [hT, ← map_mul, hww, map_zero]
    have h := congrFun (congrFun h1 0) 0
    rw [← hTc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal] at h
    simpa using h
  -- (d)
  have hdet : E.det = 0 := by
    have h1 := H e
    have hNe : Nf p k (A p) e = 0 := by rw [he, Nf_pt, mul_zero]
    rw [hNe, map_zero, map_zero] at h1
    have h := congrFun (congrFun h1 0) 0
    rw [Matrix.scalar_apply] at h
    simpa using h
  -- (e)
  have hkey := key_det (p * k + 1) (by omega) E c hEc hcc hdet
  rw [hTc] at hkey
  have hc0 : c = 0 := by rw [hc]; exact hkey
  have hT0 : T = 0 := by rw [← hTc, hc0, map_zero]
  refine ⟨hT0, ?_⟩
  intro hinj
  apply theta_ne p hp
  apply hinj
  rw [map_zero]
  exact hT0

theorem main_result : ProcesiEmbeddingFamily.Claim := by
  intro p k hp hk
  have hn : p * k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hp.pos hk)
  refine ⟨Nf p k, ?_, ?_, ?_, ?_, cayley p k hn, ?_, theta_ne p hp, no_embedding p k hp hk⟩
  · intro B _ _ x b
    exact Nf_pt p k B x b
  · intro B _ _
    refine ⟨?_, ?_⟩
    · rw [one_eq_pt, Nf_pt, one_pow, one_mul]
    · intro r s
      obtain ⟨x, b, rfl⟩ := pt_surj p B r
      obtain ⟨y, c, rfl⟩ := pt_surj p B s
      rw [pt_mul, Nf_pt, Nf_pt, Nf_pt]
      ring
  · intro B _ _ c r
    obtain ⟨x, b, rfl⟩ := pt_surj p B r
    rw [scalars_mul_pt, Nf_pt, Nf_pt]
    ring
  · intro B B' _ _ _ _ f x b
    rw [Nf_pt, Nf_pt, map_mul, map_pow]
  · intro a b h
    exact congrArg Prod.snd h

end ProcesiEmbeddingFamily

namespace LuoGroupTrace

section Aux

variable {B : Type} [CommRing B]

/-- Cayley–Hamilton for `2 × 2` matrices. -/
lemma cayley2 (M : Matrix (Fin 2) (Fin 2) B) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- For an involution `g`, `(1 + det g) • g` is the scalar matrix `tr g • 1`. -/
lemma invol_scalar (g : Matrix (Fin 2) (Fin 2) B) (hg : g * g = 1) :
    (1 + g.det) • g = g.trace • (1 : Matrix (Fin 2) (Fin 2) B) := by
  have h := cayley2 g
  rw [hg] at h
  -- h : 1 = tr g • g - det g • 1 ; multiply on the right by g
  have h2 : g = g.trace • (1 : Matrix (Fin 2) (Fin 2) B) - g.det • g := by
    have := congrArg (· * g) h
    simp only [one_mul, Matrix.sub_mul, Matrix.smul_mul, hg] at this
    exact this
  rw [add_smul, one_smul]
  nth_rewrite 1 [h2]
  abel

lemma invol_comm (g m : Matrix (Fin 2) (Fin 2) B) (hg : g * g = 1) :
    (1 + g.det) • (m * g) = (1 + g.det) • (g * m) := by
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, invol_scalar g hg]
  simp

lemma cancel_left (s : B) (X Y w : Matrix (Fin 2) (Fin 2) B) (hXY : X * Y = 1)
    (h : s • (Y * w) = 0) : s • w = 0 := by
  have : s • w = X * (s • (Y * w)) := by
    rw [Matrix.mul_smul, ← mul_assoc, hXY, one_mul]
  rw [this, h, mul_zero]

lemma cancel_right (s : B) (X Y w : Matrix (Fin 2) (Fin 2) B) (hYX : Y * X = 1)
    (h : s • (w * Y) = 0) : s • w = 0 := by
  have : s • w = (s • (w * Y)) * X := by
    rw [Matrix.smul_mul, mul_assoc, hYX, mul_one]
  rw [this, h, zero_mul]

end Aux

theorem result' : Claim := by
  intro B _ a b c d h
  obtain ⟨ha4, hb2, hd2, hc2, hbaba, hac, had, hbc, hbd, hdcd⟩ := h
  set z := a ^ 2 with hz
  have hbb : b * b = 1 := by rw [← sq]; exact hb2
  have hdd : d * d = 1 := by rw [← sq]; exact hd2
  have hzz : z * z = 1 := by rw [hz, ← pow_add]; exact ha4
  -- a b a = b
  have haba : a * b * a = b := by
    calc a * b * a = (b * b) * (a * b * a) := by rw [hbb, one_mul]
      _ = b * (b * a * b * a) := by simp only [mul_assoc]
      _ = b := by rw [hbaba, mul_one]
  -- a b = b a z
  have hab : a * b = b * a * z := by
    calc a * b = a * b * a ^ 4 := by rw [ha4, mul_one]
      _ = (a * b * a) * (a * a ^ 2) := by
          rw [show (4:ℕ) = 3 + 1 from rfl, pow_succ', show (3:ℕ) = 2 + 1 from rfl, pow_succ']
          simp only [mul_assoc]
      _ = b * a * z := by rw [haba, hz, mul_assoc]
  -- d c = z c d
  have hdc : d * c = z * c * d := by
    calc d * c = d * c * (d * d) := by rw [hdd, mul_one]
      _ = (d * c * d) * d := by simp only [mul_assoc]
      _ = z * c * d := by rw [hdcd]
  have hzd : z * d = d * z := by
    rw [hz, sq, mul_assoc, had, ← mul_assoc, had, mul_assoc]
  -- step for b
  have hB : (1 + b.det) • (a ^ 2 - 1) = 0 := by
    have e := invol_comm b a hbb
    rw [hab] at e
    apply cancel_left _ (b * a) (b * a) _ (by rw [← mul_assoc]; exact hbaba)
    rw [Matrix.mul_sub, mul_one, smul_sub, ← hz, e, sub_self]
  -- step for d
  have hD : (1 + d.det) • (a ^ 2 - 1) = 0 := by
    have e := invol_comm d c hdd
    rw [hdc] at e
    have hcY : (c * d) * (d * c * z) = 1 := by
      calc (c * d) * (d * c * z) = c * (d * d) * c * z := by simp only [mul_assoc]
        _ = (c * c) * z := by rw [hdd, mul_one]
        _ = 1 := by rw [← sq, hc2, hzz]
    apply cancel_right _ (d * c * z) (c * d) _ hcY
    rw [Matrix.sub_mul, one_mul, smul_sub, ← hz, ← mul_assoc, ← e, sub_self]
  -- step for b d
  have hBD : (1 + (b * d).det) • (a ^ 2 - 1) = 0 := by
    have hg : (b * d) * (b * d) = 1 := by
      calc (b * d) * (b * d) = b * (d * b) * d := by simp only [mul_assoc]
        _ = (b * b) * (d * d) := by rw [← hbd]; simp only [mul_assoc]
        _ = 1 := by rw [hbb, hdd, one_mul]
    have e := invol_comm (b * d) a hg
    have had' : a * (b * d) = b * d * a * z := by
      calc a * (b * d) = (a * b) * d := by rw [mul_assoc]
        _ = b * a * (z * d) := by rw [hab]; simp only [mul_assoc]
        _ = b * (a * d) * z := by rw [hzd]; simp only [mul_assoc]
        _ = b * d * a * z := by rw [had]; simp only [mul_assoc]
    rw [had'] at e
    have hXY : (b * a * d) * (b * d * a) = 1 := by
      calc (b * a * d) * (b * d * a) = b * a * (d * b) * d * a := by simp only [mul_assoc]
        _ = b * a * b * (d * d) * a := by rw [← hbd]; simp only [mul_assoc]
        _ = 1 := by rw [hdd, mul_one]; exact hbaba
    apply cancel_left _ (b * a * d) (b * d * a) _ hXY
    rw [Matrix.mul_sub, mul_one, smul_sub, ← hz, e, sub_self]
  rw [Matrix.det_mul] at hBD
  have h2 : (2 : B) • (a ^ 2 - 1) = 0 := by
    ext i j
    have e1 := congrFun (congrFun hB i) j
    have e2 := congrFun (congrFun hD i) j
    have e3 := congrFun (congrFun hBD i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e1 e2 e3 ⊢
    linear_combination e3 - b.det * e2 + e1
  refine ⟨h2, ?_⟩
  -- trace
  have hdeta : a.det ^ 2 = 1 := by
    have e1 : b.det * a.det * b.det * a.det = 1 := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, ← Matrix.det_mul, hbaba, Matrix.det_one]
    have e2 : b.det ^ 2 = 1 := by rw [← Matrix.det_pow, hb2, Matrix.det_one]
    linear_combination e1 - a.det ^ 2 * e2
  have hdetz : z.det = 1 := by rw [hz, Matrix.det_pow, hdeta]
  have hch := cayley2 z
  rw [hzz, hdetz, one_smul] at hch
  -- hch : 1 = tr z • z - 1
  have hm : z.trace • z = (2 : B) • (1 : Matrix (Fin 2) (Fin 2) B) := by
    rw [two_smul]
    nth_rewrite 1 [hch]
    abel
  have ht : z.trace • (1 : Matrix (Fin 2) (Fin 2) B) = (2 : B) • z := by
    calc z.trace • (1 : Matrix (Fin 2) (Fin 2) B) = z * (z.trace • z) := by
          rw [Matrix.mul_smul, hzz]
      _ = (2 : B) • z := by rw [hm, Matrix.mul_smul, mul_one]
  have h00 := congrFun (congrFun ht 0) 0
  have h200 := congrFun (congrFun h2 0) 0
  rw [← hz] at h200
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.zero_apply, mul_one] at h00 h200
  linear_combination h00 + h200

end LuoGroupTrace

theorem result : Claim :=
  ⟨ProcesiEmbedding.result', ProcesiEmbeddingFamily.main_result, LuoGroupTrace.result'⟩
