import conjectures.heawood_empire.Surg

/-!
# Flips on any triangulated map, one-sided or not

As in `Flip.lean`, but triangles may be glued with opposite senses.  The border that is flipped must
be glued with the same sense.
-/

open Function

namespace HeawoodEmpire

/-- What the ends of a directed border become on the other side. -/
def ov {K : Type} (b : Bool) (p : K × K) : K × K := if b then p else (p.2, p.1)

/-- Names for the countries, given at the starts of the directed borders. -/
def Resp {D K : Type} (E : Darts D) (g : D → K) : Prop := ∀ d, ends E g (E.rev d) = ov (E.tw d) (ends E g d)

structure Tg {D K : Type} (E : Darts D) (vt : D → K) : Prop where
  hv : Resp E vt
  sur : Surjective vt
  sep : ∀ g : D → Prop, Resp E g → ∀ d d', vt d = vt d' → g d = g d'

namespace Darts
variable {D K : Type} {E : Darts D} [DecidableEq D] {d : D} (q : E.Quad d) (h0 : E.tw d = false)

@[simp] theorem flip_twist (x) : (flip q).tw x = E.tw x := rfl

include h0 in
/-- The ends after a flip, for any names that fit. -/
theorem ends_flip {g : D → K} (hg : Resp E g) (x : D) :
    ends (flip q) (E.fvt g d) x = if x = d then (g (E.nxt (E.nxt d)), g (E.nxt (E.nxt (E.rev d)))) else
      if x = E.rev d then (g (E.nxt (E.nxt (E.rev d))), g (E.nxt (E.nxt d))) else ends E g x := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  have rd : E.rev (E.rev d) = d := E.rev_rev d
  have h := hg d
  simp only [ends, ov, h0, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
  obtain ⟨v1, v2⟩ := h
  simp only [ends, flip_nxt]
  rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | k
  · rw [if_pos rfl, fnxt_1, fvt_1, fvt_out c3.symm b2.symm]
  · rw [if_neg a1.symm, if_neg d1, fvt_out a1.symm d1, fnxt_3 q, fvt_1]
  · rw [if_neg a2.symm, if_neg e1, fvt_out a2.symm e1, fnxt_5 q, fvt_out c2.symm b1.symm, E.nxt3, v2]
  · rw [if_neg c1.symm, if_pos rfl, fvt_2 q, fnxt_4 q, fvt_out a2.symm e1]
  · rw [if_neg c2.symm, if_neg b1.symm, fvt_out c2.symm b1.symm, fnxt_6 q, fvt_2 q]
  · rw [if_neg c3.symm, if_neg b2.symm, fvt_out c3.symm b2.symm, fnxt_2 q, fvt_out a1.symm d1, E.nxt3, v1]
  · have k' := out_nxt k
    rw [if_neg (k _ (by simp)), if_neg (k _ (by simp)), fnxt_out k, fvt_out (k _ (by simp)) (k _ (by simp)),
      fvt_out (k' _ (by simp)) (k' _ (by simp))]

include h0 in
theorem resp_flip {g : D → K} (hg : Resp E g) : Resp (flip q) (E.fvt g d) := by
  have rd : E.rev (E.rev d) = d := E.rev_rev d
  have h0' : E.tw (E.rev d) = false := by rw [E.tw_rev, h0]
  intro x
  rw [flip_rev, flip_twist, ends_flip q h0 hg, ends_flip q h0 hg]
  by_cases h : x = d
  · subst h
    rw [if_neg q.h1, if_pos rfl, if_pos rfl, h0]; rfl
  by_cases h' : x = E.rev d
  · subst h'
    rw [rd, if_pos rfl, if_neg q.h1, if_pos rfl, h0']; rfl
  · rw [if_neg (fun e => h' (by rw [← e, E.rev_rev])), if_neg (fun e => h (by rw [← E.rev_rev x, e, rd])),
      if_neg h, if_neg h', hg]

/-- The names before the flip. -/
def unf (d : D) (g : D → K) (x : D) : K :=
  if x = d then g (E.nxt (E.rev d)) else if x = E.rev d then g (E.nxt d) else g x

include h0 in
theorem unf_ends {g : D → K} (hg : Resp (flip q) g) (x : D) (h : x ≠ d) (h' : x ≠ E.rev d) :
    ends E (unf (E := E) d g) x = ends (flip q) g x := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  have k := hg d
  simp only [ends, flip_nxt, flip_rev, flip_twist, h0, ov, Bool.false_eq_true, if_false, Prod.mk.injEq] at k
  rw [fnxt_1, fnxt_4 q] at k
  obtain ⟨k1, k2⟩ := k
  have uo : ∀ x, x ≠ d → x ≠ E.rev d → unf (E := E) d g x = g x := fun x k k' => by simp [unf, k, k']
  have u1 : unf (E := E) d g d = g (E.nxt (E.rev d)) := by simp [unf]
  have u2 : unf (E := E) d g (E.rev d) = g (E.nxt d) := by simp [unf, q.h1]
  simp only [ends, flip_nxt]
  rw [uo x h h']
  rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | m
  · exact absurd rfl h
  · rw [fnxt_3 q, uo _ a2.symm e1, k2]
  · rw [fnxt_5 q, E.nxt3, u1]
  · exact absurd rfl h'
  · rw [fnxt_6 q, uo _ c3.symm b2.symm, k1]
  · rw [fnxt_2 q, E.nxt3, u2]
  · have m' := out_nxt m
    rw [fnxt_out m, uo _ (m' _ (by simp)) (m' _ (by simp))]

include h0 in
theorem unf_resp {g : D → K} (hg : Resp (flip q) g) : Resp E (unf (E := E) d g) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  have rd : E.rev (E.rev d) = d := E.rev_rev d
  have h0' : E.tw (E.rev d) = false := by rw [E.tw_rev, h0]
  have uo : ∀ x, x ≠ d → x ≠ E.rev d → unf (E := E) d g x = g x := fun x k k' => by simp [unf, k, k']
  have u1 : unf (E := E) d g d = g (E.nxt (E.rev d)) := by simp [unf]
  have u2 : unf (E := E) d g (E.rev d) = g (E.nxt d) := by simp [unf, q.h1]
  have E1 : ends E (unf (E := E) d g) d = (g (E.nxt (E.rev d)), g (E.nxt d)) := by
    simp only [ends]; rw [u1, uo _ a1.symm d1]
  have E2 : ends E (unf (E := E) d g) (E.rev d) = (g (E.nxt d), g (E.nxt (E.rev d))) := by
    simp only [ends]; rw [u2, uo _ c2.symm b1.symm]
  intro x
  by_cases h : x = d
  · subst h; rw [E1, E2, h0]; rfl
  by_cases h' : x = E.rev d
  · subst h'; rw [rd, E1, E2, h0']; rfl
  · rw [unf_ends q h0 hg x h h', unf_ends q h0 hg (E.rev x) (fun e => h' (by rw [← e, E.rev_rev]))
      (fun e => h (by rw [← E.rev_rev x, e, rd]))]
    exact hg x

include h0 in
theorem flip_tg {vt : D → K} (T : Tg E vt) : Tg (flip q) (E.fvt vt d) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  have h := T.hv d
  simp only [ends, ov, h0, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
  obtain ⟨v1, v2⟩ := h
  refine ⟨resp_flip q h0 T.hv, fun k => ?_, fun g hg => ?_⟩
  · obtain ⟨x, rfl⟩ := T.sur k
    by_cases h : x = d
    · subst h; exact ⟨E.nxt (E.rev x), by rw [fvt_out c2.symm b1.symm, v2]⟩
    by_cases h' : x = E.rev d
    · subst h'; exact ⟨E.nxt d, by rw [fvt_out a1.symm d1, v1]⟩
    · exact ⟨x, fvt_out h h'⟩
  · have uo : ∀ x, x ≠ d → x ≠ E.rev d → unf (E := E) d g x = g x := fun x k k' => by simp [unf, k, k']
    have k := hg d
    simp only [ends, flip_nxt, flip_rev, flip_twist, h0, ov, Bool.false_eq_true, if_false, Prod.mk.injEq] at k
    rw [fnxt_1, fnxt_4 q] at k
    obtain ⟨k1, k2⟩ := k
    have star : ∀ x, ∃ y, E.fvt vt d x = vt y ∧ g x = unf (E := E) d g y := by
      intro x
      by_cases k : x = d
      · subst k; exact ⟨_, fvt_1, by rw [uo _ a2.symm e1, k2]⟩
      by_cases k' : x = E.rev d
      · subst k'; exact ⟨_, fvt_2 q, by rw [uo _ c3.symm b2.symm, k1]⟩
      · exact ⟨x, fvt_out k k', (uo x k k').symm⟩
    intro x x' e
    obtain ⟨y, e1, e2⟩ := star x
    obtain ⟨y', e1', e2'⟩ := star x'
    rw [e2, e2']
    exact T.sep _ (unf_resp q h0 hg) y y' (by rw [← e1, ← e1', e])

/-- Flips in different triangles, one after another. -/
theorem flipsG {Q ι : Type} [DecidableEq ι] {E : Darts D} {vt : D → K} (T : Tg E vt) (τ : D → Q)
    (hτ : ∀ d, τ (E.nxt d) = τ d) (a : ι → D) (ht : ∀ i, E.tw (a i) = false)
    (ha : Injective fun p : ι × Bool => τ (if p.2 then E.rev (a p.1) else a p.1)) (S : Finset ι) :
    ∃ (E' : Darts D) (vt' : D → K), Tg E' vt' ∧ E'.rev = E.rev ∧ E'.root = E.root ∧ E'.tw = E.tw ∧
      (∀ x, (∀ i ∈ S, τ x ≠ τ (a i) ∧ τ x ≠ τ (E.rev (a i))) → E'.nxt x = E.nxt x ∧ vt' x = vt x) ∧
      (∀ i ∈ S, ends E' vt' (a i) =
        (vt (E.nxt (E.nxt (a i))), vt (E.nxt (E.nxt (E.rev (a i)))))) ∧
      ∀ x, (∀ i ∈ S, x ≠ a i ∧ x ≠ E.rev (a i)) → ends E' vt' x = ends E vt x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨E, vt, T, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨E1, v1, T1, r1, ro1, t1, n1, s1, o1⟩ := ih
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
    have h0 : E1.tw (a i) = false := by rw [t1]; exact ht i
    refine ⟨flip q, E1.fvt v1 (a i), flip_tg q h0 T1, r1, ro1, t1, ?_, ?_, ?_⟩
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
      rw [ends_flip q h0 T1.hv]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [if_pos rfl, r1, e1, e2, f1, f2, (k0 _ (by rw [hτ, hτ])).2, (k1 _ (by rw [hτ, hτ])).2]
      · rw [if_neg (fun h => d00 j (ne j hj) (by rw [h])), if_neg, s1 j hj]
        rw [r1]; exact fun h => d10 j (by rw [h])
    · intro x hx
      have hxi := hx i (Finset.mem_insert_self _ _)
      rw [ends_flip q h0 T1.hv, if_neg hxi.1, if_neg (by rw [r1]; exact hxi.2)]
      exact o1 x fun j hj => hx j (Finset.mem_insert_of_mem hj)

end Darts
end HeawoodEmpire
