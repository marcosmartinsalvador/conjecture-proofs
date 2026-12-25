import conjectures.heawood_empire.HeadTwo

/-! # Tables for the two-sided surfaces: a head and rows of flips and tubes, with all checks -/

open Function

namespace HeawoodEmpire
open Lin
namespace Head

/-- Everything to be checked about a head with its rows of flips and tubes. -/
def TabOk (H : Head) (W : Two H.k) : Prop :=
  (∃ (_r0 : 0 < H.r) (k0 : 0 < H.k),
    (∀ s, eqv H.r (H.cu s + H.cu (hnx s) + H.cu (hnx (hnx s))) 0) ∧ (∀ s, H.Fit k0 s) ∧
    ∀ j, H.hg (H.hl k0 j) = .inr j ∧
      eqv H.r (H.cu (H.hl k0 j)) (if H.tw (H.hl k0 j) then H.lcs j else -H.lcs j)) ∧
  ((∀ a, H.kapN a < H.hc) ∧ (∀ b c, H.kapN (H.link b c) = H.kapN (nd b)) ∧
    (∀ a, H.rkN a = 0 ∨ H.Down a) ∧ (∀ a, H.rkN a = 0 → H.roots.getD (H.kapN a) 0 = a.1) ∧
    ∀ c : Fin H.hc, ∃ h : H.roots.getD c 0 < 3 * H.k + 4, H.kapN ⟨_, h⟩ = c) ∧
  ((∀ c : Fin H.k, ∃ h : H.ent.getD c 0 < 3 * H.k, H.ent.getD c 0 / 3 = c ∧
    eqv H.r (H.hol ⟨_, h⟩) 0 ∧ H.Up ⟨_, h⟩) ∧
    H.combT W.T W.τ H.cmb + (12 * W.T * H.cmn.2, 12 * W.T * H.cmn.1 + (12 * W.τ + H.r) * H.cmn.2,
      (12 * W.τ + H.r) * H.cmn.1) = (0, 0, 1)) ∧
  H.Covered (W.D.map Prod.fst) ∧
  (0 < W.T ∧ (∀ s : HS H.k, H.tw s = false) ∧ (∀ f ∈ W.fs, (H.hg f.s).isLeft) ∧
    (∀ f ∈ W.fs, W.Src W.gvs f) ∧ ∀ d ∈ W.D, W.Back W.gvs d.1 d.2) ∧
  ((W.fs.Pairwise fun x y => ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' y)) ∧
    (∀ x ∈ W.fs, (∀ b, Self (W.N (H := H)) W.t0 W.B (W.fo b x)) ∧
      Sep (W.N (H := H)) W.t0 W.B (W.fo false x) (W.fo true x)) ∧
    (W.ts.Pairwise fun x y => ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.uo b x) (W.uo b' y)) ∧
    (∀ x ∈ W.ts, (∀ b, Self (W.N (H := H)) W.t0 W.B (W.uo b x)) ∧
      Sep (W.N (H := H)) W.t0 W.B (W.uo false x) (W.uo true x)) ∧
    ∀ x ∈ W.fs, ∀ y ∈ W.ts, ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.fo b x) (W.uo b' y))

instance (H : Head) (W : Two H.k) : Decidable (TabOk H W) := by unfold TabOk; infer_instance

/-- What a table gives: two-sided maps with `n = 12 s + r` empires of `m = hc + (N - 1 - 2 J)`
countries, for every `s = T t + τ`. -/
theorem TabOk.tp {H : Head} {W : Two H.k} (h : TabOk H W) {t s N J : ℕ} (hs : s = W.T * t + W.τ)
    (ht : W.t0 ≤ t) (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hJ : 2 * J < N) :
    Tp ((12 * s + H.r) * (6 * N + 3 * H.k) + 12 * W.cnt t) (H.hc + (N - 1 - 2 * J))
      (12 * s + H.r) := by
  obtain ⟨⟨r0, k0, a1, a2, a3⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d, ⟨e1, e2, e3, e4, e5⟩,
    ⟨f1, f2, f3, f4, f5⟩⟩ := h
  exact Two.Ok.tp ⟨e1, e2, e3, e4, e5, f1, f2, f3, f4, f5⟩ ⟨r0, k0, a1, a2, a3⟩
    ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2⟩ d hs ht hN h0 hJ

end Head
end HeawoodEmpire
