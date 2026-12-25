import conjectures.heawood_empire.Glue

/-!
# One country less for every empire: flips, crosswise glueing, flips
-/

open Function

namespace HeawoodEmpire
namespace Darts

variable {D Q K L ι : Type}

/-- Flips in different triangles, one after another; what does not tell
the two triangles of a flip apart does not notice. -/
theorem flips2 [DecidableEq ι] {E : Darts D} {vt : D → K} (T : Tw E vt) (τ : D → Q)
    (hτ : ∀ d, τ (E.nxt d) = τ d) (a : ι → D)
    (ha : Injective fun p : ι × Bool => τ (if p.2 then E.rev (a p.1) else a p.1)) (S : Finset ι) :
    ∃ (E' : Darts D) (vt' : D → K), Tw E' vt' ∧ E'.rev = E.rev ∧ E'.root = E.root ∧
      (∀ x, (∀ i ∈ S, τ x ≠ τ (a i) ∧ τ x ≠ τ (E.rev (a i))) → E'.nxt x = E.nxt x ∧ vt' x = vt x) ∧
      (∀ i ∈ S, ends E' vt' (a i) =
        (vt (E.nxt (E.nxt (a i))), vt (E.nxt (E.nxt (E.rev (a i)))))) ∧
      (∀ x, (∀ i ∈ S, x ≠ a i ∧ x ≠ E.rev (a i)) → ends E' vt' x = ends E vt x) ∧
      (∀ i ∈ S, E'.nxt (E'.nxt (E.rev (a i))) = E.nxt (E.rev (a i))) ∧
      ∀ c : D → Q, (∀ d, c (E.nxt d) = c d) → (∀ i ∈ S, c (E.rev (a i)) = c (a i)) → ∀ d, c (E'.nxt d) = c d := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨E, vt, T, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ _ => rfl, by simp, fun _ h _ => h⟩
  | insert i S hi ih =>
    obtain ⟨E1, v1, T1, r1, ro1, n1, s1, o1, p1, c1⟩ := ih
    have d00 : ∀ j, j ≠ i → τ (a i) ≠ τ (a j) := fun j hj h => hj (congrArg Prod.fst (@ha (i, false) (j, false) h)).symm
    have d01 : ∀ j, τ (a i) ≠ τ (E.rev (a j)) := fun j h => by simpa using congrArg Prod.snd (@ha (i, false) (j, true) h)
    have d10 : ∀ j, τ (E.rev (a i)) ≠ τ (a j) := fun j h => by simpa using congrArg Prod.snd (@ha (i, true) (j, false) h)
    have d11 : ∀ j, j ≠ i → τ (E.rev (a i)) ≠ τ (E.rev (a j)) := fun j hj h =>
      hj (congrArg Prod.fst (@ha (i, true) (j, true) h)).symm
    have ne : ∀ j ∈ S, j ≠ i := fun j hj e => hi (e ▸ hj)
    have k0 : ∀ x, τ x = τ (a i) → E1.nxt x = E.nxt x ∧ v1 x = vt x := fun x hx =>
      n1 x fun j hj => ⟨by rw [hx]; exact d00 j (ne j hj), by rw [hx]; exact d01 j⟩
    have k1 : ∀ x, τ x = τ (E.rev (a i)) → E1.nxt x = E.nxt x ∧ v1 x = vt x := fun x hx =>
      n1 x fun j hj => ⟨by rw [hx]; exact d10 j, by rw [hx]; exact d11 j (ne j hj)⟩
    have e1 : E1.nxt (a i) = E.nxt (a i) := (k0 _ rfl).1
    have e2 : E1.nxt (E.nxt (a i)) = E.nxt (E.nxt (a i)) := (k0 _ (hτ _)).1
    have f1 : E1.nxt (E.rev (a i)) = E.nxt (E.rev (a i)) := (k1 _ rfl).1
    have f2 : E1.nxt (E.nxt (E.rev (a i))) = E.nxt (E.nxt (E.rev (a i))) := (k1 _ (hτ _)).1
    have q : E1.Quad (a i) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [r1]; exact E.rev_ne _
      · rw [r1, e1]; exact fun h => d10 i (by rw [h, hτ])
      · rw [r1, e1, e2]; exact fun h => d10 i (by rw [h, hτ, hτ])
    refine ⟨flip q, E1.fvt v1 (a i), flip_tw q T1, r1, ro1, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hxi := hx i (Finset.mem_insert_self _ _)
      obtain ⟨g1, g2⟩ := n1 x fun j hj => hx j (Finset.mem_insert_of_mem hj)
      constructor
      · rw [flip_nxt, fnxt_out, g1]
        simp only [r1, e1, e2, f1, f2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
        · exact hxi.1 rfl
        · exact hxi.1 (hτ _)
        · exact hxi.1 (by rw [hτ, hτ])
        · exact hxi.2 rfl
        · exact hxi.2 (hτ _)
        · exact hxi.2 (by rw [hτ, hτ])
      · rw [fvt_out, g2]
        · rintro rfl; exact hxi.1 rfl
        · rw [r1]; rintro rfl; exact hxi.2 rfl
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [flip_ends q T1, r1, e1, e2, f1, f2, (k0 _ (by rw [hτ, hτ])).2, (k1 _ (by rw [hτ, hτ])).2]
      · rw [flip_ends_out q T1, s1 j hj]
        · exact fun h => d00 j (ne j hj) (by rw [h])
        · rw [r1]; exact fun h => d10 j (by rw [h])
    · intro x hx
      have hxi := hx i (Finset.mem_insert_self _ _)
      rw [flip_ends_out q T1 hxi.1 (by rw [r1]; exact hxi.2)]
      exact o1 x fun j hj => hx j (Finset.mem_insert_of_mem hj)
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have h1 : (flip q).nxt (E.rev (a j)) = E.nxt (E.nxt (a j)) := by
          rw [← r1, flip_nxt, fnxt_4 q, e1, e2]
        have h2 : (flip q).nxt (E.nxt (E.nxt (a j))) = E.nxt (E.rev (a j)) := by
          rw [← e2, ← e1, flip_nxt, fnxt_5 q, r1, f1]
        rw [h1, h2]
      · have h0 : ∀ y ∈ [a i, E1.nxt (a i), E1.nxt (E1.nxt (a i)), E1.rev (a i), E1.nxt (E1.rev (a i)),
            E1.nxt (E1.nxt (E1.rev (a i)))], E.rev (a j) ≠ y := by
          simp only [r1, e1, e2, f1, f2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          have g0 := d01 j
          have g1 := d11 j (ne j hj)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
          · exact g0 (by rw [h])
          · exact g0 (by rw [h, hτ])
          · exact g0 (by rw [h, hτ, hτ])
          · exact g1 (by rw [h])
          · exact g1 (by rw [h, hτ])
          · exact g1 (by rw [h, hτ, hτ])
        rw [flip_nxt, flip_nxt, fnxt_out h0, fnxt_out (out_nxt h0), p1 j hj]
    · intro c hc ha d
      have h1 := c1 c hc fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have h2 := ha i (Finset.mem_insert_self _ _)
      rw [← r1] at h2
      rw [flip_nxt]
      rcases six_cases (E := E1) (a i) d with (rfl | rfl | rfl | rfl | rfl | rfl) | h
      · rw [fnxt_1, h1, h1, h2]
      · rw [fnxt_3 q, h1]
      · rw [fnxt_5 q, h1, h1, h1, h2]
      · rw [fnxt_4 q, h1, h1, h2]
      · rw [fnxt_6 q, h1]
      · rw [fnxt_2 q, h1, h1, h1, h2]
      · rw [fnxt_out h, h1]

/-- `w i` is flipped, so that it runs between the empires of `e i`; the two are glued crosswise; then `e i`
is flipped. -/
theorem merge [Fintype ι] [Fintype D] {E : Darts D} {vt : D → K} (T : Tw E vt) (τ : D → Q)
    (hτ : ∀ d, τ (E.nxt d) = τ d) (w e : ι → D)
    (ht : Injective fun p : ι × Fin 3 => τ (![w p.1, E.rev (w p.1), e p.1] p.2))
    (hv : Injective fun p : ι × Fin 4 => vt (![e p.1, E.nxt (E.nxt (w p.1)), E.rev (e p.1),
      E.nxt (E.nxt (E.rev (w p.1)))] p.2))
    (π : K → L) (hs : Surjective π)
    (h0 : ∀ i, π (vt (e i)) = π (vt (E.nxt (E.nxt (w i)))) ∧
      π (vt (E.rev (e i))) = π (vt (E.nxt (E.nxt (E.rev (w i))))))
    (h1 : ∀ x y, π x = π y → x = y ∨ ∃ i, (x = vt (e i) ∧ y = vt (E.nxt (E.nxt (w i)))) ∨
      (y = vt (e i) ∧ x = vt (E.nxt (E.nxt (w i)))) ∨
      (x = vt (E.rev (e i)) ∧ y = vt (E.nxt (E.nxt (E.rev (w i))))) ∨
      (y = vt (E.rev (e i)) ∧ x = vt (E.nxt (E.nxt (E.rev (w i)))))) :
    ∃ (E' : Darts D) (vt' : D → L), Tw E' vt' ∧
      (∀ x, (∀ i, τ x ≠ τ (w i) ∧ τ x ≠ τ (E.rev (w i)) ∧ τ x ≠ τ (e i)) →
        E'.nxt x = E.nxt x ∧ vt' x = π (vt x)) ∧
      (∀ x, (∀ i, x ≠ w i ∧ x ≠ E.rev (w i) ∧ x ≠ e i ∧ x ≠ E.rev (e i)) → E'.rev x = E.rev x) ∧
      (∀ x, (∀ i, x ≠ w i ∧ x ≠ E.rev (w i) ∧ x ≠ e i) → ends E' vt' x = (π (vt x), π (vt (E.nxt x)))) ∧
      (∀ i, ends E' vt' (e i) = (π (vt (E.nxt (E.nxt (e i)))), π (vt (w i)))) ∧
      (∀ i, ends E' vt' (w i) = (π (vt (E.nxt (E.nxt (w i)))), π (vt (E.nxt (E.nxt (E.rev (w i))))))) ∧
      ∀ c : D → Q, (∀ d, c (E.nxt d) = c d) → (∀ i, c (E.rev (w i)) = c (w i) ∧ c (e i) = c (w i)) →
        ∀ d, c (E'.nxt d) = c d := by
  classical
  have t01 : ∀ i j, τ (w i) ≠ τ (E.rev (w j)) := fun i j h => by
    simpa using congrArg Prod.snd (@ht (i, 0) (j, 1) h)
  have t02 : ∀ i j, τ (w i) ≠ τ (e j) := fun i j h => by
    simpa using congrArg Prod.snd (@ht (i, 0) (j, 2) h)
  have t12 : ∀ i j, τ (E.rev (w i)) ≠ τ (e j) := fun i j h => by
    simpa using congrArg Prod.snd (@ht (i, 1) (j, 2) h)
  have t00 : ∀ i j, τ (w i) = τ (w j) → i = j := fun i j h => congrArg Prod.fst (@ht (i, 0) (j, 0) h)
  have t11 : ∀ i j, τ (E.rev (w i)) = τ (E.rev (w j)) → i = j := fun i j h =>
    congrArg Prod.fst (@ht (i, 1) (j, 1) h)
  have t22 : ∀ i j, τ (e i) = τ (e j) → i = j := fun i j h => congrArg Prod.fst (@ht (i, 2) (j, 2) h)
  -- first the flips of `w`
  obtain ⟨E1, v1, T1, r1, -, n1, s1, o1, p1, c1⟩ := flips2 T τ hτ w (by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_true, if_false] at h
    · rw [t00 _ _ h]
    · exact (t01 _ _ h).elim
    · exact (t01 _ _ h.symm).elim
    · rw [t11 _ _ h]) Finset.univ
  have ew : ∀ i j, e i ≠ w j := fun i j h => t02 j i (by rw [h])
  have erw : ∀ i j, e i ≠ E.rev (w j) := fun i j h => t12 j i (by rw [h])
  have rew : ∀ i j, E.rev (e i) ≠ w j := fun i j h => erw i j (by rw [← h, E.rev_rev])
  have rerw : ∀ i j, E.rev (e i) ≠ E.rev (w j) := fun i j h => ew i j (by rw [← E.rev_rev (e i), h, E.rev_rev])
  have o1' : ∀ x, (∀ i, x ≠ w i ∧ x ≠ E.rev (w i)) → v1 x = vt x ∧ v1 (E1.nxt x) = vt (E.nxt x) := fun x hx => by
    have := o1 x fun i _ => hx i
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have we : ∀ i, v1 (e i) = vt (e i) := fun i => (o1' _ fun j => ⟨ew i j, erw i j⟩).1
  have wre : ∀ i, v1 (E.rev (e i)) = vt (E.rev (e i)) := fun i => (o1' _ fun j => ⟨rew i j, rerw i j⟩).1
  have ww : ∀ i, v1 (w i) = vt (E.nxt (E.nxt (w i))) := fun i => congrArg Prod.fst (s1 i (Finset.mem_univ _))
  have ww' : ∀ i, v1 (E1.nxt (w i)) = vt (E.nxt (E.nxt (E.rev (w i)))) := fun i =>
    congrArg Prod.snd (s1 i (Finset.mem_univ _))
  have wrw : ∀ i, v1 (E.rev (w i)) = vt (E.nxt (E.nxt (E.rev (w i)))) := fun i => by
    rw [← ww', ← T1.hv, r1]
  have sp : ∀ p : ι × Fin 4, v1 (spec E1 e w p) = vt (![e p.1, E.nxt (E.nxt (w p.1)), E.rev (e p.1),
      E.nxt (E.nxt (E.rev (w p.1)))] p.2) := by
    rintro ⟨i, k⟩
    fin_cases k
    · exact we i
    · exact ww i
    · simp only [spec, r1]; exact wre i
    · simp only [spec, r1]; exact wrw i
  -- then the glueing
  have hi : Injective fun p : ι × Fin 4 => v1 (spec E1 e w p) := by
    simp only [sp]; exact hv
  have T2 := glue_tw T1 hi π hs (fun i => by
      rw [r1, we, ww, wre, wrw]; exact h0 i) (by
      intro x y h
      rcases h1 x y h with h | ⟨i, h⟩
      · exact .inl h
      · right
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact ⟨i, 0, by rw [h, sp]; rfl, by rw [h', sp]; rfl⟩
        · exact ⟨i, 1, by rw [h', sp]; rfl, by rw [h, sp]; rfl⟩
        · exact ⟨i, 2, by rw [h, sp]; rfl, by rw [h', sp]; rfl⟩
        · exact ⟨i, 3, by rw [h', sp]; rfl, by rw [h, sp]; rfl⟩)
  set E2 := glue T1 hi with hE2
  have n2 : ∀ x, E2.nxt x = E1.nxt x := fun _ => rfl
  have r2 : ∀ i, E2.rev (e i) = E.rev (w i) := fun i => by
    change E1.rev (swp E1 e w (spec E1 e w (i, 0))) = _
    rw [swp_spec hi, r1]; rfl
  have r2' : ∀ x, (∀ i, x ≠ w i ∧ x ≠ E.rev (w i) ∧ x ≠ e i ∧ x ≠ E.rev (e i)) → E2.rev x = E.rev x := fun x hx => by
    change E1.rev (swp E1 e w x) = _
    rw [swp_out, r1]
    rintro ⟨i, k⟩ h
    obtain ⟨a1, a2, a3, a4⟩ := hx i
    fin_cases k
    · exact a3 h.symm
    · exact a1 h.symm
    · simp only [spec, r1] at h; exact a4 h.symm
    · simp only [spec, r1] at h; exact a2 h.symm
  -- the classes that see the two flipped triangles as one
  let cl : Q → Q := fun q => if h : ∃ i, q = τ (E.rev (w i)) then τ (w h.choose) else q
  have cl1 : ∀ i, cl (τ (E.rev (w i))) = τ (w i) := fun i => by
    have h : ∃ j, τ (E.rev (w i)) = τ (E.rev (w j)) := ⟨i, rfl⟩
    simp only [cl, h, dite_true]
    rw [← t11 _ _ h.choose_spec]
  have cl2 : ∀ q, (∀ i, q ≠ τ (E.rev (w i))) → cl q = q := fun q h => by
    simp only [cl]; rw [dite_eq_right (by push Not; exact h)]
  have cw : ∀ i, cl (τ (w i)) = τ (w i) := fun i => cl2 _ fun j => t01 i j
  have ce : ∀ i, cl (τ (e i)) = τ (e i) := fun i => cl2 _ fun j h => t12 j i h.symm
  have hτ2 : ∀ d, cl (τ (E2.nxt d)) = cl (τ d) :=
    c1 (fun d => cl (τ d)) (fun d => by rw [hτ]) fun i _ => by rw [cl1, cw]
  -- and the last flips
  obtain ⟨E3, v3, T3, r3, -, n3, s3, o3, -, c3⟩ := flips2 T2 (fun d => cl (τ d)) hτ2 e (by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_true, if_false, r2, cl1, ce] at h
    · rw [t22 _ _ h]
    · exact (t02 _ _ h.symm).elim
    · exact (t02 _ _ h).elim
    · rw [t00 _ _ h]) Finset.univ
  have k0 : ∀ i, E2.nxt (e i) = E.nxt (e i) ∧ E2.nxt (E.nxt (e i)) = E.nxt (E.nxt (e i)) := fun i =>
    ⟨(n1 _ fun j _ => ⟨fun h => t02 j i h.symm, fun h => t12 j i h.symm⟩).1,
      (n1 _ fun j _ => ⟨fun h => t02 j i (by rw [← h, hτ]), fun h => t12 j i (by rw [← h, hτ])⟩).1⟩
  have k1 : ∀ i, v1 (E.nxt (E.nxt (e i))) = vt (E.nxt (E.nxt (e i))) := fun i =>
    (n1 _ fun j _ => ⟨fun h => t02 j i (by rw [← h, hτ, hτ]), fun h => t12 j i (by rw [← h, hτ, hτ])⟩).2
  have k2 : ∀ i, v1 (E.nxt (E.rev (w i))) = vt (w i) := fun i => by
    rw [(o1' _ fun j => ⟨fun h => t01 j i (by rw [← h, hτ]), fun h => ?_⟩).1, ← T.hv, E.rev_rev]
    have := t11 j i (by rw [← h, hτ])
    subst this
    exact E.nxt_ne _ h
  refine ⟨E3, v3, T3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have a1 := n1 x fun i _ => ⟨(hx i).1, (hx i).2.1⟩
    have a2 := n3 x fun i _ => by
      rw [r2, cl1, ce, cl2 _ fun j => (hx j).2.1]; exact ⟨(hx i).2.2, (hx i).1⟩
    exact ⟨a2.1.trans a1.1, a2.2.trans (congrArg π a1.2)⟩
  · intro x hx
    rw [r3, r2' x hx]
  · intro x hx
    rw [o3 x fun i _ => ⟨(hx i).2.2, by rw [r2]; exact (hx i).2.1⟩]
    have := o1' x fun i => ⟨(hx i).1, (hx i).2.1⟩
    simp only [ends, n2, this]
  · intro i
    rw [s3 i (Finset.mem_univ _), r2, (k0 i).1, (k0 i).2, k1]
    have := p1 i (Finset.mem_univ _)
    rw [n2, n2, this, k2]
  · intro i
    rw [o3 _ fun j _ => ⟨(ew j i).symm, by rw [r2]; exact fun h => t01 i j (by rw [← h])⟩]
    simp only [ends, n2, ww, ww']
  · intro c hc hh
    exact c3 c (c1 c hc fun i _ => (hh i).1) fun i _ => by rw [r2, (hh i).1, (hh i).2]

end Darts
end HeawoodEmpire
