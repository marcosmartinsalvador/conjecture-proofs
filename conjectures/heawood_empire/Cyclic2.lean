import conjectures.heawood_empire.Cyclic

/-!
# Triangulations with fewer symmetries

As in `Cyclic.lean`, but only the shifts by multiples of `M` keep the triangulation: a side `s` is there
only at the places `x` with `x = par s` modulo `M`.  We use `M = 1` and `M = 2`.
-/

open Function

namespace HeawoodEmpire
namespace Cyc
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- The places of the sides modulo `M`. -/
structure Par (M : ℕ) (par : S → ZMod M) : Prop where
  dvd : M ∣ n
  nx : ∀ s, par (E.nx s) = par s + ZMod.castHom dvd (ZMod M) (E.c s)
  g : ∀ s, par (E.g s) = par s + ZMod.castHom dvd (ZMod M) (E.sh s)
  root : par E.root = 0

namespace Par
variable {E} {M : ℕ} {par : S → ZMod M} (Q : E.Par M par)

/-- The place of `x` modulo `M`. -/
def red (x : ZMod n) : ZMod M := ZMod.castHom Q.dvd (ZMod M) x

theorem red_add (x y : ZMod n) : Q.red (x + y) = Q.red x + Q.red y := map_add _ x y
theorem red_neg (x : ZMod n) : Q.red (-x) = -Q.red x := map_neg _ x
theorem red_sub (x y : ZMod n) : Q.red (x - y) = Q.red x - Q.red y := map_sub _ x y
theorem red_zero : Q.red 0 = 0 := map_zero _

/-- The sides that are there. -/
def On (d : ZMod n × S) : Prop := Q.red d.1 = par d.2

def Joined (w : S → Bool) (F : ZMod n × S → Bool) : Prop :=
  (∀ x s, Q.On (x, s) → F (x + E.c s, E.nx s) = F (x, s)) ∧
    ∀ x s, Q.On (x, s) → F (x + E.sh s, E.g s) = xor (w s) (F (x, s))

theorem on_nx {x s} (h : Q.On (x, s)) : Q.On (x + E.c s, E.nx s) := by
  simp only [On] at h ⊢; rw [red_add, h, Q.nx]; rfl
theorem on_g {x s} (h : Q.On (x, s)) : Q.On (x + E.sh s, E.g s) := by
  simp only [On] at h ⊢; rw [red_add, h, Q.g]; rfl
theorem on_nx_iff {x s} : Q.On (x + E.c s, E.nx s) ↔ Q.On (x, s) := by
  refine ⟨fun h => ?_, Q.on_nx⟩
  simp only [On] at h ⊢; rw [red_add, Q.nx] at h; exact add_right_cancel h
theorem on_g_iff {x s} : Q.On (x + E.sh s, E.g s) ↔ Q.On (x, s) := by
  refine ⟨fun h => ?_, Q.on_g⟩
  simp only [On] at h ⊢; rw [red_add, Q.g] at h; exact add_right_cancel h
theorem on_root : Q.On (0, E.root) := by simp only [On]; rw [Q.red_zero, Q.root]

def toDarts (hconn : ∀ F, Q.Joined (fun _ => false) F → ∀ d, Q.On d → F d = F (0, E.root)) :
    Darts {d // Q.On d} where
  nxt := fun d => ⟨(d.1.1 + E.c d.1.2, E.nx d.1.2), Q.on_nx d.2⟩
  nxt3 := fun ⟨⟨x, s⟩, h⟩ => by
    simp only [E.nx3, Subtype.mk.injEq, Prod.mk.injEq, and_true]
    linear_combination E.sum s
  nxt_ne := fun ⟨⟨x, s⟩, _⟩ h => E.nx_ne s (congrArg (fun d => d.1.2) h)
  rev := fun d => ⟨(d.1.1 + E.sh d.1.2, E.g d.1.2), Q.on_g d.2⟩
  rev_rev := fun ⟨⟨x, s⟩, h⟩ => by simp [E.sh_g, E.g_g]
  rev_ne := fun ⟨⟨x, s⟩, _⟩ h => by
    obtain ⟨h1, h2⟩ := E.g_ne s (congrArg (fun d => d.1.2) h)
    have h3 := congrArg (fun d => d.1.1) h
    simp [sh, h1] at h3
    exact h2 h3
  tw := fun d => E.tw d.1.2
  tw_rev := fun d => E.tw_g d.1.2
  root := ⟨(0, E.root), Q.on_root⟩
  conn := by
    classical
    intro G h1 h2 d
    have := hconn (fun d => decide (∃ h, G ⟨d, h⟩)) ⟨fun x s hx => ?_, fun x s hx => ?_⟩ d.1 d.2
    · simpa [d.2, Q.on_root] using this
    · have := h1 ⟨(x, s), hx⟩; simp only at this
      simp only [Q.on_nx hx, hx, exists_true_left, this]
    · have := h2 ⟨(x, s), hx⟩; simp only at this
      simp only [Q.on_g hx, hx, exists_true_left, this, Bool.false_xor]

theorem card_on [NeZero n] [Fintype S] [Fintype {d // Q.On d}] :
    M * Fintype.card {d // Q.On d} = n * Fintype.card S := by
  classical
  haveI : NeZero M := ⟨fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ Q.dvd))⟩
  have hf : ∀ p : ZMod M, Fintype.card {x : ZMod n // Q.red x = p} =
      Fintype.card {x : ZMod n // Q.red x = 0} := by
    intro p
    obtain ⟨y, hy⟩ := ZMod.castHom_surjective Q.dvd p
    exact Fintype.card_congr ⟨fun x => ⟨x.1 - y, by rw [red_sub, x.2]; exact sub_eq_zero.2 hy.symm⟩,
      fun x => ⟨x.1 + y, by rw [red_add, x.2, zero_add]; exact hy⟩, fun x => by simp, fun x => by simp⟩
  have h1 : Fintype.card {d // Q.On d} = Fintype.card S * Fintype.card {x : ZMod n // Q.red x = 0} := by
    let e : {d // Q.On d} ≃ Σ s : S, {x : ZMod n // Q.red x = par s} :=
      ⟨fun d => ⟨d.1.2, d.1.1, d.2⟩, fun d => ⟨(d.2.1, d.1), d.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sigma, Finset.sum_congr rfl fun s _ => hf (par s)]
    simp
  have h2 : n = M * Fintype.card {x : ZMod n // Q.red x = 0} := by
    let e : ZMod n ≃ Σ p : ZMod M, {x : ZMod n // Q.red x = p} :=
      ⟨fun x => ⟨Q.red x, x, rfl⟩, fun d => d.2.1, fun _ => rfl, fun ⟨p, x, h⟩ => by subst h; rfl⟩
    have := Fintype.card_congr e
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun p _ => hf p] at this
    simpa [ZMod.card] using this
  rw [h1]; conv_rhs => rw [h2]
  ring

/-- From the data of one empire to a map. -/
theorem possible [NeZero n] [Fintype S] {m : ℕ} {K : Type} (k : S → K) (hk : ∀ s, k (E.nx s) = k s)
    (hconn : ∀ F, Q.Joined (fun _ => false) F → ∀ d, Q.On d → F d = F (0, E.root))
    (κ : S → Fin m)
    (hv0 : ∀ s, E.tw s = false → κ (E.g s) = κ (E.nx s))
    (hv1 : ∀ s, E.tw s = true → κ (E.g s) = κ s)
    (hv2 : ∀ s, E.tw s = true → κ (E.nx (E.g s)) = κ (E.nx s))
    (hsur : ∀ j p, ∃ s, κ s = j ∧ par s = p)
    (hsep : ∀ G : S → Prop, (∀ s, E.tw s = false → G (E.g s) = G (E.nx s)) →
      (∀ s, E.tw s = true → G (E.g s) = G s) →
      (∀ s, E.tw s = true → G (E.nx (E.g s)) = G (E.nx s)) → ∀ s s', κ s = κ s' → par s = par s' →
        G s = G s')
    (L : List (ZMod n × S)) (h0 : ∀ a ∈ L, Q.On a)
    (h1 : ∀ a ∈ L, ((E.four a.2).map k).Nodup)
    (h2 : L.Pairwise fun a b => a.2 = b.2 ∧ a.1 ≠ b.1 ∨
      ∀ x ∈ E.four a.2, ∀ y ∈ E.four b.2, k x ≠ k y)
    (h3 : L ≠ [] ∨ ∀ F, ¬ Q.Joined E.tw F)
    (h4 : ∀ x : ZMod n, x ≠ 0 → ∀ y, (∃ s, E.c s = x ∧ par s = Q.red y) ∨
      (∃ s, E.c s = -x ∧ par s = Q.red (y + x)) ∨
      ∃ a ∈ L, ∃ i, (a.1 + E.jA a.2 i = y ∧ a.1 + E.jB a.2 i = y + x) ∨
        (a.1 + E.jB a.2 i = y ∧ a.1 + E.jA a.2 i = y + x)) :
    ∃ χ : ℤ, 12 * M * χ = 12 * M * (m * n) - (2 * (n * Fintype.card S) + 12 * M * L.length) ∧
      Possible false χ m n := by
  classical
  let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let D := Q.toDarts hconn
  let τ : {d // Q.On d} → ZMod n × K := fun d => (d.1.1 - E.pos d.1.2, k d.1.2)
  have hτ : ∀ d, τ (D.nxt d) = τ d := fun ⟨⟨x, s⟩, h⟩ => by
    simp only [τ, D, toDarts, hk, E.pos_nx]; congr 1; ring
  -- the four triangles of a star
  have hfour : ∀ a : {d // Q.On d}, ∃ p : Fin 4 → ZMod n,
      [a, D.rev a, D.rev (D.nxt (D.nxt a)), D.rev (D.nxt a)].map Subtype.val =
        List.ofFn (fun i => (a.1.1 + p i, (E.four a.1.2).get i)) ∧
      ∀ b : {d // Q.On d}, b.1.2 = a.1.2 →
        [b, D.rev b, D.rev (D.nxt (D.nxt b)), D.rev (D.nxt b)].map Subtype.val =
        List.ofFn (fun i => (b.1.1 + p i, (E.four a.1.2).get i)) := by
    intro a
    refine ⟨![0, E.sh a.1.2, E.c a.1.2 + E.c (E.nx a.1.2) + E.sh (E.nx (E.nx a.1.2)),
      E.c a.1.2 + E.sh (E.nx a.1.2)], ?_, ?_⟩
    · simp [D, toDarts, Cyc.four, List.ofFn_succ, add_assoc]
    · obtain ⟨⟨x', s'⟩, hx'⟩ := a
      rintro ⟨⟨x, s⟩, hx⟩ h
      obtain rfl : s = s' := h
      simp [D, toDarts, Cyc.four, List.ofFn_succ, add_assoc]
  have hc := D.possible τ hτ (n := n) (m := m) (fun d => (e d.1.1, κ d.1.2))
    (fun ⟨⟨x, s⟩, hx⟩ h => ?_) (fun ⟨⟨x, s⟩, hx⟩ h => ?_) (fun ⟨⟨x, s⟩, hx⟩ h => ?_) ?_ ?_
    (L.pmap Subtype.mk h0) ?_ ?_ ?_ ?_
  · obtain ⟨χ, h, h'⟩ := hc
    refine ⟨χ, ?_, h'⟩
    have hq : (M : ℤ) * Fintype.card {d // Q.On d} = n * Fintype.card S := by exact_mod_cast Q.card_on
    rw [List.length_pmap] at h
    linear_combination (M : ℤ) * h - 2 * hq
  · replace h : E.tw s = false := h
    simp only [D, toDarts, hv0 s h, Cyc.sh, h]; simp
  · replace h : E.tw s = true := h
    simp only [D, toDarts, hv1 s h, Cyc.sh, h]; simp
  · replace h : E.tw s = true := h
    simp only [D, toDarts, hv2 s h, Cyc.sh, h, E.c_g1 s h]; simp
  · rintro ⟨i, j⟩
    obtain ⟨s, hs, hp⟩ := hsur j (Q.red (e.symm i))
    exact ⟨⟨(e.symm i, s), hp.symm⟩, by simp [hs]⟩
  · intro G g0 g1 g2 ⟨⟨x, s⟩, hx⟩ ⟨⟨x', s'⟩, hx'⟩ h
    simp only [Prod.mk.injEq, e.injective.eq_iff] at h
    obtain ⟨rfl, h⟩ := h
    let G2 : ZMod n × S → Prop := fun d => ∀ h : Q.On d, G ⟨d, h⟩
    have e2 : ∀ d (h : Q.On d), G2 d = G ⟨d, h⟩ := fun d h => by simp [G2, h]
    have e3 : ∀ d, ¬ Q.On d → G2 d = True := fun d h => by simp [G2, h]
    have k0 : ∀ y s, E.tw s = false → G2 (y + E.sh s, E.g s) = G2 (y + E.c s, E.nx s) := by
      intro y s hs
      by_cases ho : Q.On (y, s)
      · rw [e2 _ (Q.on_g ho), e2 _ (Q.on_nx ho)]; exact g0 ⟨(y, s), ho⟩ hs
      · rw [e3 _ (mt Q.on_g_iff.1 ho), e3 _ (mt Q.on_nx_iff.1 ho)]
    have k1 : ∀ y s, E.tw s = true → G2 (y + E.sh s, E.g s) = G2 (y, s) := by
      intro y s hs
      by_cases ho : Q.On (y, s)
      · rw [e2 _ (Q.on_g ho), e2 _ ho]; exact g1 ⟨(y, s), ho⟩ hs
      · rw [e3 _ (mt Q.on_g_iff.1 ho), e3 _ ho]
    have k2 : ∀ y s, E.tw s = true →
        G2 (y + E.sh s + E.c (E.g s), E.nx (E.g s)) = G2 (y + E.c s, E.nx s) := by
      intro y s hs
      by_cases ho : Q.On (y, s)
      · rw [e2 _ (Q.on_nx (Q.on_g ho)), e2 _ (Q.on_nx ho)]; exact g2 ⟨(y, s), ho⟩ hs
      · rw [e3 _ (mt (fun h => Q.on_g_iff.1 (Q.on_nx_iff.1 h)) ho), e3 _ (mt Q.on_nx_iff.1 ho)]
    have h5 := hsep (fun s => G2 (x, s)) (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs => ?_) s s' h (hx.symm.trans hx')
    · rw [← e2 _ hx, ← e2 _ hx']; exact h5
    · have := k0 (x - E.c s) s hs
      simpa [Cyc.sh, hs] using this
    · have := k1 x s hs
      simpa [Cyc.sh, hs] using this
    · have := k2 (x - E.c s) s hs
      simpa [Cyc.sh, hs, E.c_g1 s hs] using this
  · intro a ha
    obtain ⟨⟨x, s⟩, ha', rfl⟩ := List.mem_pmap.1 ha
    obtain ⟨p, hp, -⟩ := hfour ⟨(x, s), h0 _ ha'⟩
    have e1 : ([(⟨(x, s), h0 _ ha'⟩ : {d // Q.On d}), D.rev ⟨(x, s), h0 _ ha'⟩,
        D.rev (D.nxt (D.nxt ⟨(x, s), h0 _ ha'⟩)), D.rev (D.nxt ⟨(x, s), h0 _ ha'⟩)].map τ).map Prod.snd =
        (E.four s).map k := by simp [D, toDarts, Cyc.four, τ]
    exact List.Nodup.of_map Prod.snd (e1 ▸ h1 _ ha')
  · rw [List.pairwise_pmap]
    refine h2.imp_of_mem fun {a b} ha hb h oa ob => ?_
    have mem : ∀ (w : {d // Q.On d}) (p : Fin 4 → ZMod n),
        [w, D.rev w, D.rev (D.nxt (D.nxt w)), D.rev (D.nxt w)].map Subtype.val =
          List.ofFn (fun i => (w.1.1 + p i, (E.four w.1.2).get i)) →
        ∀ x ∈ [w, D.rev w, D.rev (D.nxt (D.nxt w)), D.rev (D.nxt w)],
          ∃ i, x.1 = (w.1.1 + p i, (E.four w.1.2).get i) := by
      intro w p hp x hx
      have := List.mem_map_of_mem (f := Subtype.val) hx
      rw [hp] at this
      obtain ⟨i, h⟩ := (List.mem_ofFn' _ _).1 this
      exact ⟨i, h.symm⟩
    rcases h with ⟨h, h'⟩ | h
    · obtain ⟨p, hp, hp'⟩ := hfour ⟨a, oa⟩
      have hp2 := hp' ⟨b, ob⟩ h.symm
      intro x hx y hy
      obtain ⟨i, hi⟩ := mem _ _ hp x hx
      obtain ⟨j, hj⟩ : ∃ i, y.1 = (b.1 + p i, (E.four a.2).get i) := by
        have := List.mem_map_of_mem (f := Subtype.val) hy
        rw [hp2] at this
        obtain ⟨i, h⟩ := (List.mem_ofFn' _ _).1 this
        exact ⟨i, h.symm⟩
      intro hxy
      simp only [τ, Prod.mk.injEq, hi, hj] at hxy
      have hij : i = j := by
        have h5 := h1 a ha
        have h6 := List.nodup_iff_injective_get.1 h5
          (a₁ := i.cast (by simp [Cyc.four])) (a₂ := j.cast (by simp [Cyc.four])) (by
            simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]; exact hxy.2)
        simpa [Fin.ext_iff] using h6
      subst hij
      apply h'
      linear_combination hxy.1
    · obtain ⟨p, hp, -⟩ := hfour ⟨a, oa⟩
      obtain ⟨p', hp', -⟩ := hfour ⟨b, ob⟩
      intro x hx y hy
      obtain ⟨i, hi⟩ := mem _ _ hp x hx
      obtain ⟨j, hj⟩ := mem _ _ hp' y hy
      intro hxy
      have := congrArg Prod.snd hxy
      simp only [τ, hi, hj] at this
      exact h _ (List.get_mem _ _) _ (List.get_mem _ _) this
  · refine h3.imp (fun h => ?_) fun h ⟨F, f1, f2⟩ => ?_
    · simpa [List.pmap_eq_nil_iff] using h
    · refine h (fun d => decide (∃ h, F ⟨d, h⟩ = true)) ⟨fun x s hx => ?_, fun x s hx => ?_⟩
      · have := f1 ⟨(x, s), hx⟩
        have e1 := Q.on_nx hx
        simp only [e1, hx, exists_true_left]
        exact congrArg (fun b : Bool => decide (b = true)) this
      · have := f2 ⟨(x, s), hx⟩
        have e1 := Q.on_g hx
        simp only [e1, hx, exists_true_left]
        refine (congrArg (fun b : Bool => decide (b = true)) this).trans ?_
        change decide (xor (E.tw s) (F ⟨(x, s), hx⟩) = true) = _
        cases E.tw s <;> cases F ⟨(x, s), hx⟩ <;> rfl
  · intro i j hij
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    have hxy : y - x ≠ 0 := fun h => hij (by rw [sub_eq_zero.1 h])
    simp only [e.injective.eq_iff]
    rcases h4 (y - x) hxy x with ⟨s, hs, hp⟩ | ⟨s, hs, hp⟩ | ⟨⟨z, s⟩, ha, i, h⟩
    · exact .inl ⟨⟨(x, s), hp.symm⟩, rfl, by simp [D, toDarts, hs]⟩
    · rw [add_sub_cancel] at hp
      exact .inr (.inl ⟨⟨(y, s), hp.symm⟩, rfl, by simp [D, toDarts, hs]⟩)
    · have hz := h0 _ ha
      refine .inr (.inr ⟨⟨(z, s), hz⟩, List.mem_pmap.2 ⟨_, ha, rfl⟩, ?_⟩)
      generalize hw : (⟨(z, s), hz⟩ : {d // Q.On d}) = w
      have w1 : w.1.1 = z := by rw [← hw]
      have w2 : w.1.2 = s := by rw [← hw]
      rw [add_sub_cancel] at h
      have a0 : (D.nxt (D.nxt w)).1.1 = z + E.jA s 0 := by
        subst hw
        simp only [D, toDarts, Cyc.jA, Matrix.cons_val_zero]; linear_combination E.c2 s
      have a1 : (D.nxt (D.nxt (D.nxt w))).1.1 = z + E.jA s 1 := by
        rw [D.nxt3, w1]; simp [Cyc.jA]
      have a2 : (D.nxt (D.nxt (D.nxt (D.nxt w)))).1.1 = z + E.jA s 2 := by
        rw [D.nxt3]; subst hw; simp [Cyc.jA, D, toDarts]
      have b0 : (D.nxt (D.nxt (D.rev w))).1.1 = z + E.jB s 0 := by
        subst hw
        simp only [D, toDarts, Cyc.jB, Matrix.cons_val_zero]; linear_combination E.c2 (E.g s)
      have b1 : (D.nxt (D.nxt (D.rev (D.nxt w)))).1.1 = z + E.jB s 1 := by
        subst hw
        simp only [D, toDarts, Cyc.jB, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination E.c2 (E.g (E.nx s))
      have b2 : (D.nxt (D.nxt (D.rev (D.nxt (D.nxt w))))).1.1 = z + E.jB s 2 := by
        subst hw
        simp only [D, toDarts, Cyc.jB, Matrix.cons_val]
        linear_combination E.c2 (E.g (E.nx (E.nx s))) + E.c2 s
      fin_cases i
      · refine ⟨w, by simp, ?_⟩
        rw [a0, b0]; tauto
      · refine ⟨D.nxt w, by simp, ?_⟩
        rw [a1, b1]; tauto
      · refine ⟨D.nxt (D.nxt w), by simp, ?_⟩
        rw [a2, b2]; tauto

end Par
end Cyc
end HeawoodEmpire
