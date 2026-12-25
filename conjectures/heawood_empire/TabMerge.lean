import conjectures.heawood_empire.HeadMerge
import conjectures.heawood_empire.TabTwo

/-! # Tables for the two-sided surfaces, with the row that takes a country from every empire -/

open Function

namespace HeawoodEmpire
open Lin Head

/-- The table `W` with more flips and a row of glueings.  The sources of `gs` and `M` are counted in the new list. -/
def Two.ext {k : ℕ} (W : Two k) (gs : List (Fl k)) (M : Mg k) : TwoM k where
  toTwo := { W with
    fs := W.fs.map (fun f => { f with j := if f.j < W.fs.length then f.j else f.j + gs.length }) ++ gs }
  M := M

/-- What has to be checked about the glueings. -/
def MgOk (H : Head) (W : Two H.k) (gs : List (Fl H.k)) (M : Mg H.k) : Prop :=
  ((∀ f ∈ gs, (H.hg f.s).isLeft) ∧ (∀ f ∈ gs, (W.ext gs M).Src (W.ext gs M).gvsM f)) ∧
  ((gs.Pairwise fun x y => ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' y)) ∧
    (∀ x ∈ gs, (∀ b, Self (W.N (H := H)) W.t0 W.B (W.fo b x)) ∧
      Sep (W.N (H := H)) W.t0 W.B (W.fo false x) (W.fo true x)) ∧
    (∀ x ∈ W.fs, ∀ y ∈ gs, ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' y)) ∧
    ∀ x ∈ gs, ∀ y ∈ W.ts, ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.fo b x) (W.uo b' y)) ∧
  ((H.hg M.sW).isLeft ∧ (H.hg M.sE).isLeft ∧ (W.ext gs M).SrcM ∧
    (∀ l, Self (W.N (H := H)) W.t0 W.B ((W.ext gs M).wo l)) ∧
    (∀ l l', l ≠ l' → Sep (W.N (H := H)) W.t0 W.B ((W.ext gs M).wo l) ((W.ext gs M).wo l')) ∧
    (∀ x ∈ W.fs, ∀ l b, Sep (W.N (H := H)) W.t0 W.B ((W.ext gs M).wo l) (W.fo b x)) ∧
    (∀ x ∈ gs, ∀ l b, Sep (W.N (H := H)) W.t0 W.B ((W.ext gs M).wo l) (W.fo b x)) ∧
    ∀ x ∈ W.ts, ∀ l b, Sep (W.N (H := H)) W.t0 W.B ((W.ext gs M).wo l) (W.uo b x)) ∧
  ((∀ l, Self (W.N (H := H)) W.t0 W.B ((W.ext gs M).vo l)) ∧
    (∀ l l', l ≠ l' → Sep (W.N (H := H)) W.t0 W.B ((W.ext gs M).vo l) ((W.ext gs M).vo l')) ∧
    Eq0 (W.N (H := H)) (M.oE - (M.oW - W.C (hnx (hnx M.sW)))) ∧
    Eq0 (W.N (H := H)) (M.oE + W.C M.sE - (M.oW + W.C M.sW - W.C (hnx (hnx (H.nb M.sW))))) ∧
    (W.ext gs M).Cov)

instance (H : Head) (W : Two H.k) (gs) (M) : Decidable (MgOk H W gs M) := by unfold MgOk; infer_instance

theorem MgOk.ok {H : Head} {W : Two H.k} (O : W.Ok) {gs M} (h : MgOk H W gs M) : (W.ext gs M).Ok := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩, ⟨d1, d2, d3, d4, d5⟩⟩ := h
  let σ : Fl H.k → Fl H.k := fun f => { f with j := if f.j < W.fs.length then f.j else f.j + gs.length }
  have hfs : (W.ext gs M).fs = W.fs.map σ ++ gs := rfl
  let G1 := W.fs.map fun f => (⟨W.fA f, W.fB f, f.a, f.q⟩ : Gv)
  let G2 := gs.map fun f => (⟨W.fA f, W.fB f, f.a, f.q⟩ : Gv)
  let G3 := W.ts.flatMap fun u => (List.finRange 6).map fun k =>
    (⟨W.pt u (TubeTab.cA u.sh k), W.pt u (TubeTab.cB u.sh k), u.a, u.q⟩ : Gv)
  have g1 : W.gvs = G1 ++ G3 := rfl
  have g2 : ∃ G4, (W.ext gs M).gvsM = G1 ++ (G2 ++ (G3 ++ G4)) := by
    refine ⟨[⟨M.oE - W.C (hnx (hnx M.sE)), M.oW, M.a, M.q⟩], ?_⟩
    change (List.map _ (W.fs.map σ ++ gs) ++ G3) ++ _ = _
    rw [List.map_append, List.map_map, List.append_assoc, List.append_assoc]
    rfl
  obtain ⟨G4, g2⟩ := g2
  have look : ∀ f ∈ W.fs, ∀ g, W.gvs[f.j]? = some g → (W.ext gs M).gvsM[(σ f).j]? = some g := by
    intro f _ g hg
    rw [g1] at hg
    rw [g2]
    have l1 : G1.length = W.fs.length := by simp [G1]
    have l2 : G2.length = gs.length := by simp [G2]
    change (G1 ++ (G2 ++ (G3 ++ G4)))[if f.j < W.fs.length then f.j else f.j + gs.length]? = _
    split_ifs with h
    · rw [List.getElem?_append_left (by omega)] at hg ⊢
      exact hg
    · rw [List.getElem?_append_right (by omega)] at hg
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show f.j + gs.length - G1.length - G2.length = f.j - G1.length by omega,
        List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1]
      exact hg
  have mem : ∀ {P : Fl H.k → Prop}, (∀ f ∈ W.fs, P (σ f)) → (∀ f ∈ gs, P f) → ∀ f ∈ (W.ext gs M).fs, P f := by
    intro P h1 h2 f hf
    rw [hfs] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
      exact h1 f' hf'
    · exact h2 f hf
  refine ⟨O.T0, O.tw, mem O.lft a1, mem ?_ a2, ?_, ?_, mem O.f1 b2, O.tt, O.t1, mem O.ft b4, c1, c2, c3, c4, c5,
    mem c6 c7, c8, d1, d2, d3, d4, d5⟩
  · intro f hf
    have h1 := O.src f hf
    unfold Two.Src at h1 ⊢
    rcases h2 : (W.gvs)[f.j]? with _ | g <;> rw [h2] at h1
    · exact h1.elim
    · rw [look f hf g h2]; exact h1
  · intro d hd
    obtain ⟨h1, h2⟩ := O.back d hd
    refine ⟨h1, fun c hc R hR => ?_⟩
    obtain ⟨g, hg, h3⟩ := h2 c hc R hR
    refine ⟨g, ?_, h3⟩
    rw [g2]
    rw [g1] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact List.mem_append_left _ hg
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hg))
  · rw [hfs, List.pairwise_append]
    refine ⟨List.pairwise_map.2 O.ff, b1, ?_⟩
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    exact b3 x' hx' y hy

namespace Head

/-- What a table gives with the glueings: one country less for every empire. -/
theorem TabOk.tq {H : Head} {W : Two H.k} (h : TabOk H W) {gs M} (h' : MgOk H W gs M) {t s N J m : ℕ}
    (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t) (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hJ : 2 * J < N)
    (hm : H.hc + (N - 1 - 2 * J) = m + 1) :
    Tq ((12 * s + H.r) * (6 * N + 3 * H.k) + 12 * W.cnt t) m (12 * s + H.r)
      ((12 * s + H.r) * (m + 1) - 2 * ln t M.q) := by
  obtain ⟨⟨r0, k0, a1, a2, a3⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d, ⟨e1, e2, e3, e4, e5⟩,
    ⟨f1, f2, f3, f4, f5⟩⟩ := h
  exact TwoM.Ok.tq (h'.ok ⟨e1, e2, e3, e4, e5, f1, f2, f3, f4, f5⟩) ⟨r0, k0, a1, a2, a3⟩
    ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2⟩ d hs ht hN h0 hJ hm

end Head
end HeawoodEmpire
