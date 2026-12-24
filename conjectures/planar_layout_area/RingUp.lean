import conjectures.planar_layout_area.Shell
import conjectures.planar_layout_area.Wrap

/-! A ring around a set that fits: all wires with the same label are joined in the ring. -/

noncomputable section

namespace PlanarLayout

open Reg Classical

/-- one track for every label -/
theorem tracks {β γ E : Type*} (Bo : Finset β) (lo : β → E) (ro : β → ℕ) (h2 : ∀ x ∈ Bo, ∀ y ∈ Bo, ro x = ro y → x = y) (h3 : ∀ x ∈ Bo, ro x < Bo.card) (Bi : Finset γ) (li : γ → E) :
    ∃ T : E → ℕ, (∀ e ∈ Bo.image lo ∪ Bi.image li, ∀ e' ∈ Bo.image lo ∪ Bi.image li, T e = T e' → e = e') ∧ (∀ e ∈ Bo.image lo ∪ Bi.image li, T e < Bo.card + Bi.card) ∧ ∀ x ∈ Bo, T (lo x) ≤ ro x := by
  obtain ⟨f, f1, f2⟩ := numb (Bi.image li)
  have ex : ∀ e ∈ Bo.image lo, ∃ x ∈ Bo, lo x = e ∧ ∀ y ∈ Bo, lo y = e → ro x ≤ ro y := by
    intro e he
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 he
    obtain ⟨m, hm, hm'⟩ := Finset.exists_min_image (Bo.filter fun y => lo y = e) ro ⟨x, by simp [hx, hxe]⟩
    simp only [Finset.mem_filter] at hm hm'
    exact ⟨m, hm.1, hm.2, fun y hy hy' => hm' y ⟨hy, hy'⟩⟩
  choose g g1 g2 g3 using ex
  refine ⟨fun e => if h : e ∈ Bo.image lo then ro (g e h) else Bo.card + f e, ?_, ?_, ?_⟩
  · intro e he e' he' h
    by_cases k1 : e ∈ Bo.image lo <;> by_cases k1' : e' ∈ Bo.image lo
    · simp only [dif_pos k1, dif_pos k1'] at h
      rw [← g2 e k1, ← g2 e' k1', h2 _ (g1 e k1) _ (g1 e' k1') h]
    · simp only [dif_pos k1, dif_neg k1'] at h
      have := h3 _ (g1 e k1); omega
    · simp only [dif_neg k1, dif_pos k1'] at h
      have := h3 _ (g1 e' k1'); omega
    · simp only [dif_neg k1, dif_neg k1'] at h
      exact f2 e ((Finset.mem_union.1 he).resolve_left k1) e' ((Finset.mem_union.1 he').resolve_left k1') (by omega)
  · intro e he
    by_cases k1 : e ∈ Bo.image lo
    · simp only [dif_pos k1]; have := h3 _ (g1 e k1); omega
    · simp only [dif_neg k1]
      have := f1 e ((Finset.mem_union.1 he).resolve_left k1)
      have := Finset.card_image_le (s := Bi) (f := li); omega
  · intro x hx
    have k1 : lo x ∈ Bo.image lo := Finset.mem_image_of_mem _ hx
    simp only [dif_pos k1]
    exact g3 _ k1 x hx rfl

variable {N' E β : Type*} [Fintype N'] [Fintype E] {G' : Net N' E}

theorem ring_up {c r s r' s' a b : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb' : b ≤ c ^ 2 / 2000 * √a) (e1 : r * (1 + c) ≤ r') (e2 : s * (1 + c) ≤ s') (hr' : r' ≤ 100) (hs' : s' ≤ 100)
    {S' : Finset N'} (F : Fits G' c r' s' ∅ S' a) {V : Reg} (hV : NR c r s V) (hX : a + cutCost c b a ≤ V.area)
    (Bo : Finset β) (lo : β → E) (πo : β → Pin) (ro : β → ℕ) (h1 : ∀ x ∈ Bo, ∀ y ∈ Bo, πo x = πo y → x = y) (h2 : ∀ x ∈ Bo, ∀ y ∈ Bo, ro x = ro y → x = y)
    (h3 : ∀ x ∈ Bo, ro x < Bo.card ∧ V.Far (πo x) (6 * ro x + 10)) (hb : (Bo.card : ℝ) + (cut G' S').card + 1 ≤ b) :
    ∃ (pos : N' → ℤ × ℤ) (U : E → Set (ℤ × ℤ)) (p0 : E → ℤ × ℤ), (∀ l, U l ⊆ V.lat) ∧ (∀ p, {l | p ∈ U l}.ncard ≤ Load) ∧
      (∀ u ∈ S', ∀ v ∈ S', G'.Adj u v → Joined (U (G'.lab s(u, v))) (pos u) (pos v)) ∧
      (∀ u ∈ S', ∀ v ∉ S', G'.Adj u v → Joined (U (G'.lab s(u, v))) (pos u) (p0 (G'.lab s(u, v)))) ∧
      ∀ x ∈ Bo, Joined (U (lo x)) (p0 (lo x)) (V.pt (πo x)) := by
  have cb : (0 : ℝ) ≤ Bo.card := Nat.cast_nonneg _
  have ci : (0 : ℝ) ≤ (cut G' S').card := Nat.cast_nonneg _
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨W, x0, x1, y0, y1, η, H⟩ := hV.shell hc hc' hr hs ha hb1 hb' hX e1 e2 hr' hs'
  obtain ⟨f, f1, f2⟩ := numb (cut G' S')
  obtain ⟨T, t1, t2, t3⟩ := tracks Bo lo ro h2 (fun x hx => (h3 x hx).1) (cut G' S') G'.lab
  -- inner pins
  obtain ⟨πi, hπi⟩ : ∃ πi : Sym2 N' → Pin, ∀ e, πi e = (.L, ⌈(y0 + y1) / 2⌉ + f e) := ⟨_, fun _ => rfl⟩
  have fb : ∀ e ∈ cut G' S', (f e : ℝ) ≤ b := fun e he => by
    have : (f e : ℝ) ≤ (cut G' S').card := by exact_mod_cast (f1 e he).le
    linarith
  have far : ∀ e ∈ cut G' S', W.Far (πi e) (30 * b) ∧ (W.shrink (6 * b)).Far (πi e) (30 * b) := fun e he => by rw [hπi]; exact H.rows hb1 (fb e he)
  have inj : ∀ e ∈ cut G' S', ∀ e' ∈ cut G' S', πi e = πi e' → e = e' := by
    intro e he e' he' h
    rw [hπi, hπi, Prod.mk.injEq] at h
    exact f2 e he e' he' (by have := h.2; omega)
  have gp : GoodPins (W.shrink (6 * b)) (cut G' S') πi := by
    refine ⟨inj, f, f2, fun e he => ⟨f1 e he, (far e he).2.mono ?_⟩⟩
    linarith [fb e he]
  obtain ⟨pos, U', a1, a2, a3, a4⟩ := F _ H.nr (by simp) H.ar πi gp
  -- the ring
  let A := Bo.image lo ∪ (cut G' S').image G'.lab
  let O : E → Pin → Prop := fun e q => ∃ x ∈ Bo, lo x = e ∧ πo x = q
  let I : E → Pin → Prop := fun e q => ∃ x ∈ cut G' S', G'.lab x = e ∧ πi x = q
  have Tb : ∀ e ∈ A, (T e : ℝ) + 1 ≤ b := by
    intro e he
    have : (T e : ℝ) + 1 ≤ Bo.card + (cut G' S').card := by exact_mod_cast t2 e he
    linarith
  have hη : 0 ≤ η := by have := H.T.hB.hl 0; linarith
  have R : RingHyp W (6 * b) A T O I (lamOf c) x0 x1 y0 y1 η :=
    { hB := H.T.hB, h0 := lamOf_nonneg hc
      h1 := by
        unfold lamOf
        have : c ^ 3 ≤ 1 := by
          calc c ^ 3 ≤ 1 ^ 3 := by gcongr; linarith
            _ = 1 := by norm_num
        linarith
      hw := by linarith [H.hw], hh := by linarith [H.hh], hT := t1
      hrho := fun e he => by linarith [Tb e he]
      hO := by
        rintro e he q ⟨x, hx, rfl, rfl⟩
        have : (T (lo x) : ℝ) ≤ ro x := by exact_mod_cast t3 x hx
        exact (H.T.far _ _ (by positivity) ((h3 x hx).2.mono (by linarith))).1
      hI := by
        rintro e he q ⟨x, hx, rfl, rfl⟩
        have := Tb _ he
        exact ⟨(far x hx).1.mono (by linarith), (far x hx).1.mono (by linarith)⟩ }
  obtain ⟨U, u1, u2, u3, u4⟩ := wrap R (by linarith) id a1 a2 (by
      rintro e he q ⟨x, hx, rfl, rfl⟩
      exact Emb.pin_mem a4 x hx) (by
      intro q
      rw [Set.ncard_le_one (Set.toFinite _)]
      rintro e ⟨_, x, hx, rfl, h⟩ e' ⟨_, y, hy, rfl, h'⟩
      rw [h1 x hx y hy (h.trans h'.symm)]) (by
      intro q
      rw [Set.ncard_le_one (Set.toFinite _)]
      rintro e ⟨_, x, hx, rfl, h⟩ e' ⟨_, y, hy, rfl, h'⟩
      rw [inj x hx y hy (h.trans h'.symm)])
  choose! p0 o i using u4
  refine ⟨pos, U, p0, fun l => by rw [← H.T.lat]; exact u1 l, u2, fun u hu v hv huv => (a3 u hu v hv huv).mono (u3 _), fun u hu v hv huv => ?_, fun x hx => ?_⟩
  · have hm : s(u, v) ∈ cut G' S' := mem_cut.2 ⟨huv, Or.inl ⟨hu, hv⟩⟩
    have hA : G'.lab s(u, v) ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    exact ((a4 u hu v hv huv).mono (u3 _)).trans (i _ hA _ ⟨_, hm, rfl, rfl⟩).symm
  · have hA : lo x ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
    have := o _ hA _ ⟨x, hx, rfl, rfl⟩
    rwa [(H.T.far _ _ (by positivity) (h3 x hx).2).2] at this

end PlanarLayout
