import conjectures.heawood_empire.HeadStar

/-! # Tables for one-sided surfaces: a head with rows of flips and stars, with all checks -/

open Function

namespace HeawoodEmpire
open Lin
namespace Head

def scnt {H : Head} (W : Sew H.k) : ℕ × ℕ := ((W.ss.map fun u => u.q.1).sum, (W.ss.map fun u => u.q.2).sum)

theorem scnt_eq {k : ℕ} (t : ℕ) : ∀ l : List (Sta k), (l.map fun u => ln t u.q).sum =
    (l.map fun u => u.q.1).sum * t + (l.map fun u => u.q.2).sum
  | [] => by simp
  | u :: l => by
    have := scnt_eq t l
    simp only [ln, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; ring

/-- The head itself: sides fit, pieces are counted right, and it hangs together. -/
def BaseOk (H : Head) (D : List P) : Prop :=
  (∃ (_r0 : 0 < H.r) (k0 : 0 < H.k),
    (∀ s, eqv H.r (H.cu s + H.cu (hnx s) + H.cu (hnx (hnx s))) 0) ∧ (∀ s, H.Fit k0 s) ∧
    ∀ j, H.hg (H.hl k0 j) = .inr j ∧
      eqv H.r (H.cu (H.hl k0 j)) (if H.tw (H.hl k0 j) then H.lcs j else -H.lcs j)) ∧
  ((∀ a, H.kapN a < H.hc) ∧ (∀ b c, H.kapN (H.link b c) = H.kapN (nd b)) ∧
    (∀ a, H.rkN a = 0 ∨ H.Down a) ∧ (∀ a, H.rkN a = 0 → H.roots.getD (H.kapN a) 0 = a.1) ∧
    ∀ c : Fin H.hc, ∃ h : H.roots.getD c 0 < 3 * H.k + 4, H.kapN ⟨_, h⟩ = c) ∧
  ((∀ c : Fin H.k, ∃ h : H.ent.getD c 0 < 3 * H.k, H.ent.getD c 0 / 3 = c ∧
    eqv H.r (H.hol ⟨_, h⟩) 0 ∧ H.Up ⟨_, h⟩) ∧
    comb H H.cmb + (12 * H.cmn.2, 12 * H.cmn.1 + H.r * H.cmn.2, H.r * H.cmn.1) = (0, 0, 1)) ∧
  H.Covered D
instance (H : Head) (D) : Decidable (BaseOk H D) := by unfold BaseOk; infer_instance

/-- What the rows make. -/
def RowOk (H : Head) (W : Sew H.k) : Prop :=
  0 < W.T ∧ (∀ f ∈ W.fs, H.tw f.s = false) ∧ (∀ f ∈ W.fs, (H.hg f.s).isLeft) ∧
    (∀ u ∈ W.ss, ∀ l, (H.hg (Sew.hx u.s l)).isLeft) ∧
    (∀ f ∈ W.fs, W.toTwo.Src W.gs f) ∧ (∀ d ∈ W.D, W.toTwo.Back W.gs d.1 d.2) ∧ (∃ u ∈ W.ss, 0 < u.q.2) ∧
  6 * ((scnt W).1 : ℤ) ≤ 12 * W.T * (H.r - 1 - 6 * H.Na - 3 * H.k) ∧
  6 * ((scnt W).2 : ℤ) < (12 * W.τ + H.r) * (H.r - 1 - 6 * H.Na - 3 * H.k) + 6
instance (H : Head) (W : Sew H.k) : Decidable (RowOk H W) := by unfold RowOk; infer_instance

/-- No triangle is used twice. -/
def SepOk (H : Head) (W : Sew H.k) : Prop :=
  (W.fs.Pairwise fun x y => ∀ b b', Sep (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' y)) ∧
    (∀ x ∈ W.fs, ∀ b, Self (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) ∧
      ∀ b', b ≠ b' → Sep (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' x)) ∧
    (W.ss.Pairwise fun x y => ∀ b b', Sep (W.toTwo.N (H := H)) W.t0 W.B (W.so b x) (W.so b' y)) ∧
    (∀ x ∈ W.ss, ∀ b, Self (W.toTwo.N (H := H)) W.t0 W.B (W.so b x) ∧
      ∀ b', b ≠ b' → Sep (W.toTwo.N (H := H)) W.t0 W.B (W.so b x) (W.so b' x)) ∧
    ∀ x ∈ W.fs, ∀ y ∈ W.ss, ∀ b b', Sep (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) (W.so b' y)
instance (H : Head) (W : Sew H.k) : Decidable (SepOk H W) := by unfold SepOk; infer_instance

/-- Everything to be checked about a head with its rows of flips and stars. -/
def StarOk (H : Head) (W : Sew H.k) : Prop := BaseOk H (W.D.map Prod.fst) ∧ RowOk H W ∧ SepOk H W
instance (H : Head) (W : Sew H.k) : Decidable (StarOk H W) := by unfold StarOk; infer_instance

/-- What a table gives: one-sided maps with `n = 12 s + r` empires of `m = hc + (N - 1 - 2 J)`
countries, for every `s = T t + τ`. -/
theorem StarOk.maps {H : Head} {W : Sew H.k} (h : StarOk H W) {t s N J : ℕ} (hs : s = W.T * t + W.τ)
    (ht : W.t0 ≤ t) (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hJ : 2 * J < N) {n m : ℕ}
    (hn : n = 12 * s + H.r) (hm : m = H.hc + (N - 1 - 2 * J)) :
    ∃ χ : ℤ, Possible false χ m n ∧ 6 * ((m * n : ℤ) - χ) < (n * (n - 1) : ℤ) + 6 := by
  subst hn hm
  obtain ⟨⟨⟨r0, k0, a1, a2, a3⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d⟩, ⟨e1, e2, e3, e4, e5, e6, e7, g1, g2⟩,
    ⟨f1, f2, f3, f4, f5⟩⟩ := h
  obtain ⟨χ, h1, h2⟩ := Sew.Ok.possible (W := W) ⟨e1, e2, e3, e4, e5, e6, f1, f2, f3, f4, f5, e7⟩ ⟨r0, k0, a1, a2, a3⟩
    ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2⟩ d hs ht hN h0 hJ
  refine ⟨χ, h2, ?_⟩
  have hc : (W.cnt t : ℤ) = (scnt W).1 * t + (scnt W).2 := by exact_mod_cast scnt_eq t W.ss
  push_cast at h1 ⊢
  rw [hc, hN] at h1
  have h3 := mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.2 g1)
  have h4 : (s : ℤ) = W.T * t + W.τ := by exact_mod_cast hs
  have h5 : (12 * (s : ℤ) + H.r) * (H.r - 1 - 6 * H.Na - 3 * H.k) =
      t * (12 * W.T * (H.r - 1 - 6 * H.Na - 3 * H.k)) + (12 * W.τ + H.r) * (H.r - 1 - 6 * H.Na - 3 * H.k) := by
    rw [h4]; ring
  linarith

end Head
end HeawoodEmpire
