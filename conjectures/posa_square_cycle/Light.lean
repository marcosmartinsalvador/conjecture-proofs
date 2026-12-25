import conjectures.posa_square_cycle.T1b

/-!
`H` is not complete and has no triangle of heavy points: contradiction.
A point `s` of `H` is heavy when `3 mu(s) >= h - 5`, tight when `3 mu(s) = h - 2`.
-/

namespace Posa

open Finset Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k c : ℕ} {f : ℕ → V} {H : Finset V}

omit [Fintype V] in
/-- a joined point outside a small set -/
theorem exists_nbr {v : V} (hv : v ∈ H) (F : Finset V) (hF : #F + mu G H v + 1 < #H) :
    ∃ w ∈ H, G.Adj v w ∧ w ∉ F := by
  by_contra hcon
  push Not at hcon
  have h1 := Ctx.mu_split (G := G) hv
  have : ({y ∈ H | G.Adj v y} : Finset V) ⊆ F := by
    intro y hy; rw [mem_filter] at hy; exact hcon y hy.1 hy.2
  have := card_le_card this
  omega

omit [Fintype V] in
/-- a missed point outside a small set -/
theorem exists_miss {v : V} (F : Finset V) (hF : #F < mu G H v) :
    ∃ w ∈ H, w ≠ v ∧ ¬ G.Adj v w ∧ w ∉ F := by
  by_contra hcon
  push Not at hcon
  have : ({y ∈ H | y ≠ v ∧ ¬ G.Adj v y} : Finset V) ⊆ F := by
    intro y hy; rw [mem_filter] at hy; exact hcon y hy.1 hy.2.1 hy.2.2
  have := card_le_card this
  rw [mu] at hF
  omega

/-- No tight points. -/
theorem Ctx.light (h : Ctx G k c f H) (h6 : 6 ≤ #H)
    (hnt : ∀ s ∈ H, 3 * mu G H s + 3 ≤ #H)
    (hT : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, #H ≤ 3 * mu G H x + 5 → #H ≤ 3 * mu G H y + 5 →
      #H ≤ 3 * mu G H z + 5 → G.Adj x y → G.Adj x z → G.Adj y z → False)
    {z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (hne : z ≠ z') (hzz : ¬ G.Adj z z') : False := by
  -- the final step
  have fin : ∀ x y x' y' : V, x ∈ H → y ∈ H → x' ∈ H → y' ∈ H → G.Adj x y → G.Adj x' y' →
      ¬ G.Adj x x' → x ≠ x' → x ≠ y' → y ≠ x' → y ≠ y' →
      (∀ s ∈ H, #H ≤ 3 * mu G H s + 5 → 1 ≤ mu G ({x, y, x', y'} : Finset V) s) → False := by
    intro x y x' y' m1 m2 m3 m4 a1 a2 a3 n1 n2 n3 n4 hs
    refine h.t1 (D := ∅) m1 m2 m3 m4 (empty_subset _) a1 a2 a3 n1 n2 n3 n4 (notMem_empty _)
      (notMem_empty _) (notMem_empty _) (notMem_empty _) (fun d hd => absurd hd (notMem_empty _))
      (by simpa using h6) (fun s hs' _ => ?_)
    rw [union_empty, card_empty]
    have := hnt s hs'
    by_cases h1 : #H ≤ 3 * mu G H s + 5
    · have := hs s hs' h1; omega
    · omega
  by_cases hab : ∃ a ∈ H, ∃ b ∈ H, G.Adj a b ∧ #H ≤ 3 * mu G H a + 5 ∧ #H ≤ 3 * mu G H b + 5
  · obtain ⟨a, ha, b, hb, hadj, wa, wb⟩ := hab
    have key : ∀ s ∈ H, #H ≤ 3 * mu G H s + 5 → s ≠ a → s ≠ b → ¬ G.Adj s a ∨ ¬ G.Adj s b := by
      intro s hs hw _ _
      by_contra hcon; push Not at hcon
      exact hT s hs a ha b hb hw wa wb hcon.1 hcon.2 hadj
    by_cases hw : ∃ w ∈ H, w ≠ a ∧ w ≠ b ∧ ¬ G.Adj a w ∧ ¬ G.Adj b w
    · obtain ⟨w, hw, wa', wb', q1, q2⟩ := hw
      have := hnt w hw
      obtain ⟨y, hy, hwy, hyn⟩ := exists_nbr (G := G) hw {a, b} (by
        have := card_le_two (a := a) (b := b); omega)
      simp only [mem_insert, mem_singleton, not_or] at hyn
      refine fin a b w y ha hb hw hy hadj hwy q1 wa'.symm (Ne.symm hyn.1) wb'.symm
        (Ne.symm hyn.2) (fun s hs hsw => ?_)
      by_cases e1 : s = a
      · subst e1; exact mu_pos (y := w) (by simp) wa' q1
      by_cases e2 : s = b
      · subst e2; exact mu_pos (y := w) (by simp) wb' q2
      rcases key s hs hsw e1 e2 with h1 | h1
      · exact mu_pos (y := a) (by simp) (Ne.symm e1) h1
      · exact mu_pos (y := b) (by simp) (Ne.symm e2) h1
    · push Not at hw
      obtain ⟨p, hp, p1, p2, _⟩ := exists_miss (G := G) (H := H) (v := a) ∅ (by simp; omega)
      obtain ⟨q, hq, q1, q2, _⟩ := exists_miss (G := G) (H := H) (v := b) ∅ (by simp; omega)
      have pb : p ≠ b := fun e => p2 (e ▸ hadj)
      have qa : q ≠ a := fun e => q2 (e ▸ hadj.symm)
      have bp : G.Adj b p := hw p hp p1 pb p2
      have aq : G.Adj a q := by by_contra h1; exact q2 (hw q hq qa q1 h1)
      have pq : p ≠ q := fun e => p2 (e ▸ aq)
      refine fin a q p b ha hq hp hb aq bp.symm p2 p1.symm hadj.ne pq.symm q1 (fun s hs hsw => ?_)
      by_cases e1 : s = a
      · subst e1; exact mu_pos (y := p) (by simp) p1 p2
      by_cases e2 : s = b
      · subst e2; exact mu_pos (y := q) (by simp) q1 q2
      rcases key s hs hsw e1 e2 with h1 | h1
      · exact mu_pos (y := a) (by simp) (Ne.symm e1) h1
      · exact mu_pos (y := b) (by simp) (Ne.symm e2) h1
  · push Not at hab
    have ⟨a, ha, p, hp, hpa, hap, hs⟩ : ∃ a ∈ H, ∃ p ∈ H, p ≠ a ∧ ¬ G.Adj a p ∧
        ∀ s ∈ H, #H ≤ 3 * mu G H s + 5 → s ≠ a → ¬ G.Adj s a := by
      by_cases h1 : ∃ a ∈ H, #H ≤ 3 * mu G H a + 5
      · obtain ⟨a, ha, wa⟩ := h1
        obtain ⟨p, hp, p1, p2, _⟩ := exists_miss (G := G) (H := H) (v := a) ∅ (by simp; omega)
        exact ⟨a, ha, p, hp, p1, p2, fun s hs hw _ hadj => by
          have := hab s hs a ha hadj hw; omega⟩
      · push Not at h1
        exact ⟨z, hz, z', hz', hne.symm, hzz, fun s hs hw => by have := h1 s hs; omega⟩
    have := hnt a ha
    have := hnt p hp
    obtain ⟨y, hy, hay, _⟩ := exists_nbr (G := G) ha ∅ (by simp; omega)
    obtain ⟨y', hy', hpy, hyn⟩ := exists_nbr (G := G) hp {y} (by simp; omega)
    refine fin a y p y' ha hy hp hy' hay hpy hap hpa.symm (fun e => hap (e ▸ hpy.symm))
      (fun e => hap (e ▸ hay)) (fun e => hyn (by simp [e])) (fun s hs' hsw => ?_)
    by_cases e1 : s = a
    · subst e1; exact mu_pos (y := p) (by simp) hpa hap
    · exact mu_pos (y := a) (by simp) (Ne.symm e1) (hs s hs' hsw e1)

/-- There is a tight point. -/
theorem Ctx.tight (h : Ctx G k c f H) (h6 : 6 ≤ #H)
    (hT : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, #H ≤ 3 * mu G H x + 5 → #H ≤ 3 * mu G H y + 5 →
      #H ≤ 3 * mu G H z + 5 → G.Adj x y → G.Adj x z → G.Adj y z → False)
    {t : V} (ht : t ∈ H) (htt : 3 * mu G H t + 2 = #H) : False := by
  have hmu : ∀ s ∈ H, 3 * mu G H s + 2 ≤ #H := fun s hs => h.mu_le hs
  -- the final step
  have fin : ∀ x y x' y' s₁ s₂ : V, x ∈ H → y ∈ H → x' ∈ H → y' ∈ H → s₁ ∈ H → s₂ ∈ H →
      G.Adj x y → G.Adj x' y' → ¬ G.Adj x x' → x ≠ x' → x ≠ y' → y ≠ x' → y ≠ y' →
      (∀ w ∈ ({x, y, x', y'} : Finset V), w ≠ s₁ ∧ w ≠ s₂) →
      (∃ w ∈ ({x, y, x', y'} : Finset V), ¬ G.Adj w s₁) →
      (∃ w ∈ ({x, y, x', y'} : Finset V), ¬ G.Adj w s₂) →
      (∀ s ∈ H, s ≠ s₁ → s ≠ s₂ → #H ≤ 3 * mu G H s + 5 →
        1 ≤ mu G ({x, y, x', y'} ∪ {s₁, s₂} : Finset V) s ∧ (3 * mu G H s + 2 = #H →
        2 ≤ mu G ({x, y, x', y'} ∪ {s₁, s₂} : Finset V) s)) → False := by
    intro x y x' y' s₁ s₂ m1 m2 m3 m4 m5 m6 a1 a2 a3 n1 n2 n3 n4 hd e1 e2 hs
    have hD := card_le_two (a := s₁) (b := s₂)
    have hn : ∀ w ∈ ({x, y, x', y'} : Finset V), w ∉ ({s₁, s₂} : Finset V) := by
      intro w hw; have := hd w hw; simp [this.1, this.2]
    refine h.t1 (D := {s₁, s₂}) m1 m2 m3 m4 ?_ a1 a2 a3 n1 n2 n3 n4 (hn _ (by simp))
      (hn _ (by simp)) (hn _ (by simp)) (hn _ (by simp)) ?_ (by omega) (fun s hs' hsD => ?_)
    · intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · intro d hd
      have : ∃ w ∈ ({x, y, x', y'} : Finset V), ¬ G.Adj w d := by
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption
      obtain ⟨w, hw, hwd⟩ := this
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> tauto
    · simp only [mem_insert, mem_singleton, not_or] at hsD
      have h1 := hmu s hs'
      by_cases h2 : #H ≤ 3 * mu G H s + 5
      · have h3 := hs s hs' hsD.1 hsD.2 h2
        by_cases h4 : 3 * mu G H s + 2 = #H
        · have := h3.2 h4; omega
        · have := h3.1; omega
      · omega
  by_cases hB : ∃ a ∈ H, 3 * mu G H a + 2 = #H ∧ ∃ b ∈ H, #H ≤ 3 * mu G H b + 5 ∧ G.Adj a b
  · obtain ⟨a, ha, ta, b₀, hb₀, wb₀, hab₀⟩ := hB
    obtain ⟨b, hb, wb, hab, hbt⟩ : ∃ b ∈ H, #H ≤ 3 * mu G H b + 5 ∧ G.Adj a b ∧
        (3 * mu G H b + 2 = #H ∨ ∀ s ∈ H, 3 * mu G H s + 2 = #H → ¬ G.Adj a s) := by
      by_cases h1 : ∃ b ∈ H, 3 * mu G H b + 2 = #H ∧ G.Adj a b
      · obtain ⟨b, hb, tb, hab⟩ := h1; exact ⟨b, hb, by omega, hab, Or.inl tb⟩
      · push Not at h1; exact ⟨b₀, hb₀, wb₀, hab₀, Or.inr h1⟩
    have key : ∀ s ∈ H, #H ≤ 3 * mu G H s + 5 → ¬ G.Adj s a ∨ ¬ G.Adj s b := by
      intro s hs hw
      by_contra hcon; push Not at hcon
      exact hT s hs a ha b hb hw (by omega) wb hcon.1 hcon.2 hab
    -- the point `s₁`, avoiding a common missed point `w`
    have get1 : ∀ w, (¬ G.Adj b w) → ∃ s₁ ∈ H, s₁ ≠ a ∧ ¬ G.Adj a s₁ ∧ s₁ ≠ w ∧
        ∀ s ∈ H, 3 * mu G H s + 2 = #H → s ≠ s₁ → G.Adj s b → ¬ G.Adj s s₁ := by
      intro w hw
      by_cases h1 : ∃ s ∈ H, 3 * mu G H s + 2 = #H ∧ s ≠ a ∧ G.Adj s b
      · obtain ⟨s₁, hs₁, t1, n1, a1⟩ := h1
        refine ⟨s₁, hs₁, n1, fun h2 => (key s₁ hs₁ (by omega)).elim (fun h => h h2.symm)
          (fun h => h a1), fun e => hw (e ▸ a1.symm), fun s hs ts _ hsb hss => ?_⟩
        exact hT s hs s₁ hs₁ b hb (by omega) (by omega) wb hss hsb a1
      · push Not at h1
        obtain ⟨s₁, hs₁, n1, a1, n2⟩ := exists_miss (G := G) (H := H) (v := a) {w} (by simp; omega)
        refine ⟨s₁, hs₁, n1, a1, by simpa using n2, fun s hs ts _ hsb hss => ?_⟩
        by_cases e : s = a
        · exact a1 (e ▸ hss)
        · exact h1 s hs ts e hsb
    have get2 : ∀ w, (¬ G.Adj a w) → ∀ s₁ ∈ H, s₁ ≠ w → s₁ ≠ a → ¬ G.Adj a s₁ → ∃ s₂ ∈ H, s₂ ≠ a ∧
        s₂ ≠ b ∧ (¬ G.Adj a s₂ ∨ ¬ G.Adj b s₂) ∧ s₂ ≠ w ∧ (3 * mu G H b + 2 = #H → ¬ G.Adj b s₂) ∧ (3 * mu G H b + 2 ≠ #H → s₂ = s₁) ∧
        ∀ s ∈ H, 3 * mu G H s + 2 = #H → s ≠ b → s ≠ s₂ → G.Adj s a → ¬ G.Adj s s₂ := by
      intro w hw s₁ hs₁ n0 n1 a1
      by_cases tb : 3 * mu G H b + 2 = #H
      · by_cases h1 : ∃ s ∈ H, 3 * mu G H s + 2 = #H ∧ s ≠ b ∧ G.Adj s a
        · obtain ⟨s₂, hs₂, t1, n1, a1⟩ := h1
          have h3 : ¬ G.Adj b s₂ := fun h2 => (key s₂ hs₂ (by omega)).elim (fun h => h a1)
            (fun h => h h2.symm)
          refine ⟨s₂, hs₂, a1.ne, n1, Or.inr h3, fun e => hw (e ▸ a1.symm), fun _ => h3, fun h => absurd tb h,
            fun s hs ts _ _ hsa hss => ?_⟩
          exact hT s hs s₂ hs₂ a ha (by omega) (by omega) (by omega) hss hsa a1
        · push Not at h1
          obtain ⟨s₂, hs₂, n1, a1, n2⟩ := exists_miss (G := G) (H := H) (v := b) {w}
            (by simp; omega)
          exact ⟨s₂, hs₂, fun e => a1 (e ▸ hab.symm), n1, Or.inr a1, by simpa using n2,
            fun _ => a1, fun h => absurd tb h, fun s hs ts e _ hsa _ => h1 s hs ts e hsa⟩
      · have h1 := hbt.resolve_left tb
        exact ⟨s₁, hs₁, n1, fun e => a1 (e ▸ hab), Or.inl a1, n0, fun h => absurd h tb, fun _ => rfl,
          fun s hs ts _ _ hsa _ => h1 s hs ts hsa.symm⟩
    -- the check at every point
    have chk : ∀ (R : Finset V) (s₁ s₂ : V), a ∈ R → b ∈ R → s₁ ∈ R → s₂ ∈ R →
        s₁ ≠ a → ¬ G.Adj a s₁ →
        (∀ s ∈ H, 3 * mu G H s + 2 = #H → s ≠ s₁ → G.Adj s b → ¬ G.Adj s s₁) →
        (∀ s ∈ H, 3 * mu G H s + 2 = #H → s ≠ b → s ≠ s₂ → G.Adj s a → ¬ G.Adj s s₂) →
        s₂ ≠ a → s₂ ≠ b →
        (2 ≤ mu G R a) → (1 ≤ mu G R b) → (3 * mu G H b + 2 = #H → 2 ≤ mu G R b) →
        ∀ s ∈ H, s ≠ s₁ → s ≠ s₂ → #H ≤ 3 * mu G H s + 5 →
          1 ≤ mu G R s ∧ (3 * mu G H s + 2 = #H → 2 ≤ mu G R s) := by
      intro R s₁ s₂ r1 r2 r3 r4 q1 q2 q3 q4 q5 q6 ba bb bb' s hs e1 e2 hw
      by_cases ea : s = a
      · subst ea; exact ⟨by omega, fun _ => ba⟩
      by_cases eb : s = b
      · subst eb; exact ⟨bb, bb'⟩
      by_cases ca : G.Adj s a
      · have cb := (key s hs hw).resolve_left (fun h => h ca)
        exact ⟨mu_pos r2 (Ne.symm eb) cb, fun ts => mu_two r2 r4 (Ne.symm q6) (Ne.symm eb)
          (Ne.symm e2) cb (q4 s hs ts eb e2 ca)⟩
      · refine ⟨mu_pos r1 (Ne.symm ea) ca, fun ts => ?_⟩
        by_cases cb : G.Adj s b
        · exact mu_two r1 r3 (Ne.symm q1) (Ne.symm ea) (Ne.symm e1) ca (q3 s hs ts e1 cb)
        · exact mu_two r1 r2 hab.ne (Ne.symm ea) (Ne.symm eb) ca cb
    by_cases hw : ∃ w ∈ H, w ≠ a ∧ w ≠ b ∧ ¬ G.Adj a w ∧ ¬ G.Adj b w
    · obtain ⟨w, hw, wa, wb', aw, bw⟩ := hw
      obtain ⟨s₁, hs₁, p1, p2, p3, p4⟩ := get1 w bw
      obtain ⟨s₂, hs₂, q1, q2, q3, q4, q5, _, q6⟩ := get2 w aw s₁ hs₁ p3 p1 p2
      have hww := hmu w hw
      obtain ⟨y, hy, hwy, hyn⟩ := exists_nbr (G := G) hw {a, b, s₁, s₂} (by
        have := card_le_four (a := a) (b := b) (c := s₁) (d := s₂); omega)
      simp only [mem_insert, mem_singleton, not_or] at hyn
      refine fin a b w y s₁ s₂ ha hb hw hy hs₁ hs₂ hab hwy aw wa.symm (Ne.symm hyn.1) wb'.symm
        (Ne.symm hyn.2.1) ?_ ⟨a, by simp, p2⟩ ?_ ?_
      · intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨p1.symm, q1.symm⟩
        · exact ⟨fun e => p2 (e ▸ hab), q2.symm⟩
        · exact ⟨p3.symm, q4.symm⟩
        · exact ⟨hyn.2.2.1, hyn.2.2.2⟩
      · rcases q3 with h1 | h1
        · exact ⟨a, by simp, h1⟩
        · exact ⟨b, by simp, h1⟩
      · exact chk _ s₁ s₂ (by simp) (by simp) (by simp) (by simp) p1 p2 p4 q6 q1 q2
          (mu_two (y := w) (z := s₁) (by simp) (by simp) p3.symm wa p1 aw p2)
          (mu_pos (y := w) (by simp) wb' bw)
          (fun tb => mu_two (y := w) (z := s₂) (by simp) (by simp) q4.symm wb' q2 bw (q5 tb))
    · push Not at hw
      obtain ⟨s₁, hs₁, p1, p2, _, p4⟩ := get1 b (G.loopless.irrefl b)
      have s1b : s₁ ≠ b := fun e => p2 (e ▸ hab)
      obtain ⟨s₂, hs₂, q1, q2, q3, _, q5, q7, q6⟩ := get2 a (G.loopless.irrefl a) s₁ hs₁ p1 p1 p2
      obtain ⟨p, hp, u1, u2, u3⟩ := exists_miss (G := G) (H := H) (v := a) {s₁} (by simp; omega)
      obtain ⟨q, hq, v1, v2, v3⟩ : ∃ q ∈ H, q ≠ b ∧ ¬ G.Adj b q ∧
          (3 * mu G H b + 2 = #H → q ≠ s₂) := by
        by_cases tb : 3 * mu G H b + 2 = #H
        · obtain ⟨q, hq, v1, v2, v3⟩ := exists_miss (G := G) (H := H) (v := b) {s₂}
            (by simp; omega)
          exact ⟨q, hq, v1, v2, fun _ => by simpa using v3⟩
        · obtain ⟨q, hq, v1, v2, v3⟩ := exists_miss (G := G) (H := H) (v := b) ∅ (by simp; omega)
          exact ⟨q, hq, v1, v2, fun h => absurd h tb⟩
      have pb : p ≠ b := fun e => u2 (e ▸ hab)
      have qa : q ≠ a := fun e => v2 (e ▸ hab.symm)
      have bp : G.Adj b p := hw p hp u1 pb u2
      have aq : G.Adj a q := by by_contra h1; exact v2 (hw q hq qa v1 h1)
      have pq : p ≠ q := fun e => u2 (e ▸ aq)
      have ps1 : p ≠ s₁ := by simpa using u3
      have qs1 : q ≠ s₁ := fun e => p2 (e ▸ aq)
      -- `s₂` is `s₁` or missed by `b` only
      have ps2 : p ≠ s₂ ∧ q ≠ s₂ := by
        by_cases tb : 3 * mu G H b + 2 = #H
        · exact ⟨fun e => q5 tb (e ▸ bp), v3 tb⟩
        · rw [q7 tb]; exact ⟨ps1, qs1⟩
      refine fin a q p b s₁ s₂ ha hq hp hb hs₁ hs₂ aq bp.symm u2 u1.symm hab.ne pq.symm v1 ?_
        ⟨a, by simp, p2⟩ ?_ ?_
      · intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨p1.symm, q1.symm⟩
        · exact ⟨qs1, ps2.2⟩
        · exact ⟨ps1, ps2.1⟩
        · exact ⟨s1b.symm, q2.symm⟩
      · rcases q3 with h1 | h1
        · exact ⟨a, by simp, h1⟩
        · exact ⟨b, by simp, h1⟩
      · exact chk _ s₁ s₂ (by simp) (by simp) (by simp) (by simp) p1 p2 p4 q6 q1 q2
          (mu_two (y := p) (z := s₁) (by simp) (by simp) ps1 u1 p1 u2 p2)
          (mu_pos (y := q) (by simp) v1 v2)
          (fun tb => mu_two (y := q) (z := s₂) (by simp) (by simp) ps2.2 v1 q2 v2 (q5 tb))
  · push Not at hB
    have key : ∀ a ∈ H, 3 * mu G H a + 2 = #H → ∀ s ∈ H, #H ≤ 3 * mu G H s + 5 → ¬ G.Adj s a :=
      fun a ha ta s hs hw hadj => hB a ha ta s hs hw hadj.symm
    -- a second point, tight if possible
    obtain ⟨a', ha', n1, m1, hts⟩ : ∃ a' ∈ H, a' ≠ t ∧ ¬ G.Adj t a' ∧
        ∀ s ∈ H, 3 * mu G H s + 2 = #H → s ≠ t → 3 * mu G H a' + 2 = #H := by
      by_cases h1 : ∃ s ∈ H, 3 * mu G H s + 2 = #H ∧ s ≠ t
      · obtain ⟨a', ha', t1, n1⟩ := h1
        exact ⟨a', ha', n1, fun h => key t ht htt a' ha' (by omega) h.symm, fun _ _ _ _ => t1⟩
      · push Not at h1
        obtain ⟨a', ha', n1, m1, _⟩ := exists_miss (G := G) (H := H) (v := t) ∅ (by simp; omega)
        exact ⟨a', ha', n1, m1, fun s hs ts e => absurd (h1 s hs ts) e⟩
    obtain ⟨s₁, hs₁, n2, m2, n3⟩ := exists_miss (G := G) (H := H) (v := t) {a'} (by simp; omega)
    have n3 : s₁ ≠ a' := by simpa using n3
    obtain ⟨s₂, hs₂, n4, n5, m3, m4⟩ : ∃ s₂ ∈ H, s₂ ≠ t ∧ s₂ ≠ a' ∧
        (¬ G.Adj t s₂ ∨ ¬ G.Adj a' s₂) ∧ (3 * mu G H a' + 2 = #H → ¬ G.Adj a' s₂) := by
      by_cases ta : 3 * mu G H a' + 2 = #H
      · obtain ⟨s₂, hs₂, n4, m3, n5⟩ := exists_miss (G := G) (H := H) (v := a') {t}
          (by simp; omega)
        exact ⟨s₂, hs₂, by simpa using n5, n4, Or.inr m3, fun _ => m3⟩
      · exact ⟨s₁, hs₁, n2, n3, Or.inl m2, fun h => absurd h ta⟩
    have ha2 := hmu a' ha'
    obtain ⟨y, hy, hty, hyn⟩ := exists_nbr (G := G) ht {s₁, s₂} (by
      have := card_le_two (a := s₁) (b := s₂); omega)
    obtain ⟨y', hy', hay, hyn'⟩ := exists_nbr (G := G) ha' {y, s₁, s₂} (by
      have := card_le_three (a := y) (b := s₁) (c := s₂); omega)
    simp only [mem_insert, mem_singleton, not_or] at hyn hyn'
    refine fin t y a' y' s₁ s₂ ht hy ha' hy' hs₁ hs₂ hty hay m1 n1.symm
      (fun e => m1 (e ▸ hay.symm)) (fun e => m1 (e ▸ hty)) (Ne.symm hyn'.1) ?_ ⟨t, by simp, m2⟩ ?_
      (fun s hs e1 e2 hw => ?_)
    · intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨n2.symm, n4.symm⟩
      · exact hyn
      · exact ⟨n3.symm, n5.symm⟩
      · exact hyn'.2
    · rcases m3 with h1 | h1
      · exact ⟨t, by simp, h1⟩
      · exact ⟨a', by simp, h1⟩
    · by_cases et : s = t
      · subst et
        have : 2 ≤ mu G ({s, y, a', y'} ∪ {s₁, s₂} : Finset V) s :=
          mu_two (y := a') (z := s₁) (by simp) (by simp) n3.symm n1 n2 m1 m2
        exact ⟨by omega, fun _ => this⟩
      · have h1 := key t ht htt s hs hw
        refine ⟨mu_pos (y := t) (by simp) (Ne.symm et) h1, fun ts => ?_⟩
        have ta := hts s hs ts et
        by_cases ea : s = a'
        · subst ea
          exact mu_two (y := t) (z := s₂) (by simp) (by simp) n4.symm (Ne.symm et) n5 h1 (m4 ta)
        · exact mu_two (y := t) (z := a') (by simp) (by simp) n1.symm (Ne.symm et) (Ne.symm ea) h1
            (key a' ha' ta s hs hw)

end Posa
