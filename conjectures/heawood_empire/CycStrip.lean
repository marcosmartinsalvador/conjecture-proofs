import conjectures.heawood_empire.Strip
import conjectures.heawood_empire.CycCut
import conjectures.heawood_empire.DropCount

/-!
# A map on the sphere from a map that looks the same from every empire

A map of `n` empires that looks the same from each of them is cut along a strip that starts and ends
at one country of the empire `0`.  Flips bring back the joins that were lost, as far as they do not
belong to the empire `0`, and then that empire is taken away.
-/

open Function

namespace HeawoodEmpire
namespace Cyc
open TubeTab StripTab Darts Patch
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- One step round the triangle, and to the other side of the border. -/
def Nx (d : ZMod n × S) : ZMod n × S := (d.1 + E.c d.2, E.nx d.2)
def Rv (d : ZMod n × S) : ZMod n × S := (d.1 + E.c d.2, E.g d.2)

/-- The empire of a country after the cut. -/
def labS {m : ℕ} : Option (ZMod n × Fin m) → ZMod n
  | none => 0
  | some k => k.1

set_option maxHeartbeats 1000000 in
theorem strip [NeZero n] [Fintype S] {m : ℕ} (hS : Fintype.card S = 6 * m) (hn : n = 6 * m + 1)
    (htw : ∀ s, E.tw s = false)
    (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (kap : S → Fin m) (hv : ∀ s, kap (E.g s) = kap (E.nx s)) (hsur : Surjective kap)
    (hsep : ∀ G : S → Prop, (∀ s, G (E.g s) = G (E.nx s)) → ∀ s s', kap s = kap s' → G s = G s')
    (hc : ∀ s, E.c s ≠ 0) (hdeg : ∀ s, E.nx (E.g (E.nx (E.g s))) ≠ s)
    -- the strip
    (ρ : Fin 12 → ZMod n × S) (ri : Injective ρ) (rn : ∀ k, E.Nx (ρ k) = ρ (n4 k))
    (rr : ∀ i, E.Rv (ρ (g6 i)) = ρ (g6 (r6 i)))
    (r0 : (ρ (o6 3)).1 = 0) (r1 : (ρ (o6 0)).1 = 0) (r2 : ∀ i, i ≠ 0 → i ≠ 3 → (ρ (o6 i)).1 ≠ 0)
    (r3 : kap (ρ (o6 0)).2 = kap (ρ (o6 3)).2)
    (al : S → Prop) (a0 : al (ρ (o6 0)).2) (a3 : ¬ al (ρ (o6 3)).2)
    (a1 : ∀ s, kap (E.nx s) = kap (ρ (o6 3)).2 → s ≠ (ρ (o6 2)).2 → s ≠ (ρ (o6 5)).2 → (al (E.g s) ↔ al (E.nx s)))
    (a2 : al (E.g (ρ (o6 2)).2)) (a5 : ¬ al (E.g (ρ (o6 5)).2))
    (w : S → ℤ) (w1 : ∀ s, w (E.g s) = -w s) (w2 : ∀ s, w s + w (E.nx s) + w (E.nx (E.nx s)) = 0)
    (w3 : w (ρ (o6 0)).2 + w (ρ (o6 1)).2 + w (ρ (o6 2)).2 ≠ 0)
    -- the names
    {A : Type} [DecidableEq A] (ι : A → ZMod n × S) (hi : Injective ι) (hk : ∀ a k, ρ (g6 k) ≠ ι a)
    (oi : Fin 6 → A) (ho : ∀ i, ι (oi i) = ρ (o6 i)) (nx0 : A → A)
    (h0 : ∀ a, (∃ i, a = oi i ∧ nx0 a = oi (su i)) ∨ ((∀ i, a ≠ oi i) ∧ E.Nx (ι a) = ι (nx0 a)))
    (rv : A → A → Prop) (hr : ∀ a b, rv a b → E.Rv (ι a) = ι b)
    (l : List (F6 A)) (hl : OkL nx0 rv l)
    (lost : ∀ k, Again ι rv l (ρ (g6 k)).1 (ρ (g6 (r6 k))).1)
    (gone : ∀ f ∈ l, (ι f.d).1 = 0 ∨ (ι f.r).1 = 0 ∨ Again ι rv l (ι f.d).1 (ι f.r).1)
    (fne : ∀ f ∈ l, (ι (orL l f.d)).1 ≠ (ι (orL l f.r)).1)
    (h2 : ∀ a, (ι (orL l (nxL nx0 l a))).1 = 0 →
      (∃ b, rv (nxL nx0 l a) b ∧ E.Rv (ι a) ≠ ι (nxL nx0 l b)) ∨
      ((∀ b, E.Rv (ι (nxL nx0 l a)) ≠ ι b) ∧ E.Nx (E.Rv (ι (nxL nx0 l a))) ≠ E.Rv (ι a)))
    (cov : ∀ x : ZMod n, x ≠ 0 → (∃ s, E.c s = x) ∨ (∃ s, E.c s = -x)) :
    Possible true 2 m (6 * m) := by
  classical
  let D := E.toDarts hconn
  let vt : ZMod n × S → ZMod n × Fin m := fun d => (d.1, kap d.2)
  have hsh : ∀ s, E.sh s = E.c s := fun s => by simp [sh, htw]
  have hrev : ∀ d, D.rev d = E.Rv d := fun d => by
    simp only [D, toDarts, hsh, Rv]
  have hnxt : ∀ d, D.nxt d = E.Nx d := fun d => rfl
  have T : Tw D vt := by
    refine ⟨fun d => htw d.2, fun d => ?_, ?_, ?_⟩
    · simp only [vt, hrev, hnxt, Rv, Nx, hv]
    · rintro ⟨i, j⟩
      obtain ⟨s, hs⟩ := hsur j
      exact ⟨(i, s), by simp [vt, hs]⟩
    · intro G g0 ⟨x, s⟩ ⟨x', s'⟩ h
      simp only [vt, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      refine hsep (fun s => G (x, s)) (fun s => ?_) s s' h
      have := g0 (x - E.c s, s)
      simpa [hrev, hnxt, Rv, Nx] using this
  -- the cut
  have R : D.Strip ρ := ⟨ri, fun k => by rw [hnxt, rn], fun i => by rw [hrev, rr]⟩
  have C : Strip.Cur D ρ (fun d => w d.2) := ⟨fun d => by rw [hrev]; exact w1 _, fun d => w2 _, w3⟩
  have Sd : Strip.Side D ρ vt fun d => al d.2 := by
    refine ⟨Prod.ext (r1.trans r0.symm) r3, fun i q q' h => r2 i q q' ((congrArg Prod.fst h).trans r0), a0, a3,
      fun d h q q' => ?_, by rw [hrev]; exact a2, by rw [hrev]; exact a5⟩
    have q1 : d.1 + E.c d.2 = 0 := (congrArg Prod.fst h).trans r0
    have back : ∀ i, i = 2 ∨ i = 5 → d.2 = (ρ (o6 i)).2 → d = ρ (o6 i) := by
      intro i hi' e
      refine Prod.ext ?_ e
      have : (E.Nx (ρ (o6 i))).1 = 0 := by
        rw [rn]; rcases hi' with rfl | rfl
        · exact r0
        · exact r1
      rw [Nx, ← e] at this
      exact add_right_cancel (q1.trans this.symm)
    rw [hrev, hnxt]
    exact a1 d.2 (congrArg Prod.snd h) (fun e => q (back 2 (.inl rfl) e)) (fun e => q' (back 5 (.inr rfl) e))
  let ι' : A → Strip.Kept ρ := fun a => ⟨ι a, hk a⟩
  have hi' : Injective ι' := fun a b h => hi (congrArg Subtype.val h)
  have out : ∀ d : Strip.Kept ρ, (∀ a, d ≠ ι' a) → ¬ ∃ i, ρ (o6 i) = d.1 := by
    rintro d h ⟨i, e⟩
    exact h (oi i) (Subtype.ext (e.symm.trans (ho i).symm))
  have h0' : ∀ a, (Strip.cut R C).nxt (ι' a) = ι' (nx0 a) := by
    intro a
    rw [Strip.cut_nxt]
    rcases h0 a with ⟨i, rfl, h2⟩ | ⟨h1, h2⟩
    · have : ι' (oi i) = ⟨ρ (o6 i), R.kept i⟩ := Subtype.ext (ho i)
      rw [this, Strip.cnxt_old, h2]
      exact Subtype.ext (ho _).symm
    · rw [Strip.cnxt_out R _ (by
        rintro ⟨i, h⟩
        exact h1 i (hi (by rw [ho]; exact h.symm)))]
      exact Subtype.ext h2
  have hr' : ∀ a b, rv a b → (Strip.cut R C).rev (ι' a) = ι' b := fun a b h =>
    Subtype.ext ((hrev _).trans (hr a b h))
  have T1 := Strip.cut_tw R C T Sd
  obtain ⟨E', vt', T', r', n', o', u'⟩ := flips T1 ι' hi' h0' hr' l hl
  have rev1 : ∀ d, (E'.rev d).1 = E.Rv d.1 := fun d => by rw [r', Strip.cut_rev]; exact hrev _
  have nxt1 : ∀ d, (∀ a, d ≠ ι' a) → (E'.nxt d).1 = E.Nx d.1 := fun d h => by
    rw [(u' d h).2, Strip.cut_nxt, Strip.cnxt_out R d (out d h)]; rfl
  -- the empires
  have lb : ∀ d, labS (Strip.vS ρ vt (fun d => al d.2) d) = d.1 := by
    intro d
    unfold Strip.vS
    split_ifs with h
    · exact ((congrArg Prod.fst h.1).trans r0).symm
    · rfl
  have en : ∀ d, vt' (E'.nxt d) = vt' (E'.rev d) := fun d => (T'.hv d).symm
  have li : ∀ a, labS (vt' (ι' a)) = (ι (orL l a)).1 := fun a => by rw [o', lb]
  have again : ∀ x y, Again ι rv l x y → (∃ d, labS (vt' d) = x ∧ labS (vt' (E'.nxt d)) = y) ∨
      ∃ d, labS (vt' d) = y ∧ labS (vt' (E'.nxt d)) = x := by
    rintro x y ⟨a, b, h, h1⟩
    have e2 : labS (vt' (E'.nxt (ι' a))) = (ι (orL l b)).1 := by rw [en, r', hr' a b h, li]
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨ι' a, by rw [li, h1], by rw [e2, h2]⟩
    · exact .inr ⟨ι' a, by rw [li, h1], by rw [e2, h2]⟩
  have symm : ∀ x y, Again ι rv l x y → Again ι rv l y x := fun x y ⟨a, b, h, h1⟩ => ⟨a, b, h, h1.symm⟩
  have okrv : ∀ (l : List (F6 A)), OkL nx0 rv l → ∀ f ∈ l, rv f.d f.r := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      intro h f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.1
      · exact ih h.2 f hf
  have rdr : ∀ f ∈ l, E'.rev (ι' f.d) = ι' f.r := fun f hf => by rw [r']; exact hr' _ _ (okrv l hl f hf)
  have rrd : ∀ f ∈ l, E'.rev (ι' f.r) = ι' f.d := fun f hf => by rw [← rdr f hf, E'.rev_rev]
  -- a side that was not flipped starts where it did
  have stay : ∀ d : Strip.Kept ρ, (∀ f ∈ l, d ≠ ι' f.d ∧ d ≠ ι' f.r) → labS (vt' d) = d.1.1 := by
    intro d hd
    by_cases h : ∃ a, d = ι' a
    · obtain ⟨a, rfl⟩ := h
      rw [li, orL_out l a fun f hf => ⟨fun e => (hd f hf).1 (by rw [e]), fun e => (hd f hf).2 (by rw [e])⟩]
    · rw [(u' d fun a h' => h ⟨a, h'⟩).1, lb]
  have rstay : ∀ d : Strip.Kept ρ, (∀ f ∈ l, d ≠ ι' f.d ∧ d ≠ ι' f.r) →
      ∀ f ∈ l, E'.rev d ≠ ι' f.d ∧ E'.rev d ≠ ι' f.r := fun d hd f hf =>
    ⟨fun h => (hd f hf).2 (by rw [← rdr f hf, ← h, E'.rev_rev]),
      fun h => (hd f hf).1 (by rw [← rrd f hf, ← h, E'.rev_rev])⟩
  -- no border has the same empire on both sides
  have ne : ∀ d, labS (vt' d) ≠ labS (vt' (E'.nxt d)) := by
    intro d
    rw [en]
    by_cases h' : ∃ f ∈ l, d = ι' f.d ∨ d = ι' f.r
    · obtain ⟨f, hf, rfl | rfl⟩ := h'
      · rw [rdr f hf, li, li]; exact fne f hf
      · rw [rrd f hf, li, li]; exact (fne f hf).symm
    · push Not at h'
      rw [stay d h', stay _ (rstay d h'), rev1]
      intro h
      exact hc d.1.2 (by simpa [Rv] using h.symm)
  have base : ∀ x s, x ≠ 0 → x + E.c s ≠ 0 → (∃ d, labS (vt' d) = x ∧ labS (vt' (E'.nxt d)) = x + E.c s) ∨
      ∃ d, labS (vt' d) = x + E.c s ∧ labS (vt' (E'.nxt d)) = x := by
    intro x s hx hy
    by_cases h : ∀ k, ρ (g6 k) ≠ (x, s)
    · let d : Strip.Kept ρ := ⟨(x, s), h⟩
      have hd : (E'.rev d).1 = (x + E.c s, E.g s) := rev1 d
      by_cases h' : ∃ f ∈ l, d = ι' f.d ∨ d = ι' f.r
      · obtain ⟨f, hf, h1 | h1⟩ := h'
        · have h3 : E'.rev d = ι' f.r := by rw [h1, rdr f hf]
          have e1 : (ι f.d).1 = x := by rw [show ι f.d = (x, s) from (congrArg Subtype.val h1).symm]
          have e2 : (ι f.r).1 = x + E.c s := by rw [show ι f.r = _ from (congrArg Subtype.val h3).symm, hd]
          have h2 := gone f hf
          rw [e1, e2] at h2
          exact again _ _ ((h2.resolve_left hx).resolve_left hy)
        · have h3 : E'.rev d = ι' f.d := by rw [h1, rrd f hf]
          have e1 : (ι f.r).1 = x := by rw [show ι f.r = (x, s) from (congrArg Subtype.val h1).symm]
          have e2 : (ι f.d).1 = x + E.c s := by rw [show ι f.d = _ from (congrArg Subtype.val h3).symm, hd]
          have h2 := gone f hf
          rw [e1, e2] at h2
          exact again _ _ (symm _ _ ((h2.resolve_left hy).resolve_left hx))
      · push Not at h'
        refine .inl ⟨d, by rw [stay d h'], ?_⟩
        rw [en, stay _ (rstay d h'), hd]
    · push Not at h
      obtain ⟨k, hk'⟩ := h
      have h1 := lost k
      rw [← rr, hk'] at h1
      exact again _ _ h1
  -- at every country of the empire `0` at least three borders meet
  have two : ∀ d, labS (vt' d) = 0 → E'.nxt (E'.rev (E'.nxt (E'.rev d))) ≠ d := by
    intro d hd e
    set e1 := E'.nxt (E'.rev d) with he1
    have named : ∀ a, E'.nxt (ι' a) = ι' (nxL nx0 l a) := n'
    by_cases c1 : ∃ a, E'.rev d = ι' a
    · obtain ⟨a, ha⟩ := c1
      have q1 : e1 = ι' (nxL nx0 l a) := by rw [he1, ha, named]
      have q2 : (E'.rev (ι' a)) = d := by rw [← ha, E'.rev_rev]
      have q3 : labS (vt' (ι' (nxL nx0 l a))) = 0 := by rw [← q1, he1, en, E'.rev_rev]; exact hd
      rw [li] at q3
      have q4 : E.Rv (ι a) = d.1 := by rw [← q2, rev1]
      rcases h2 a q3 with ⟨b, hb, hb'⟩ | ⟨hb, hb'⟩
      · have q5 : E'.rev e1 = ι' b := by rw [q1, r']; exact hr' _ _ hb
        rw [q5, named] at e
        exact hb' (q4.trans (congrArg Subtype.val e).symm)
      · have q5 : (E'.rev e1).1 = E.Rv (ι (nxL nx0 l a)) := by rw [q1, rev1]
        have q6 := nxt1 (E'.rev e1) (fun b h => hb b (q5.symm.trans (congrArg Subtype.val h)))
        rw [e, q5] at q6
        exact hb' (q6.symm.trans q4.symm)
    · push Not at c1
      have q1 : e1.1 = E.Nx (E.Rv d.1) := by rw [he1, nxt1 _ c1, rev1]
      by_cases c2 : ∃ b, E'.rev e1 = ι' b
      · obtain ⟨b, hb⟩ := c2
        have q2 : d = ι' (nxL nx0 l b) := by rw [← e, hb, named]
        have q3 : (ι (orL l (nxL nx0 l b))).1 = 0 := by rw [← li, ← q2]; exact hd
        have q4 : (E'.rev d).1 = E.Rv (ι (nxL nx0 l b)) := by rw [rev1, q2]
        have q5 : e1.1 = E.Rv (ι b) := by rw [← E'.rev_rev e1, hb, rev1]
        rcases h2 b q3 with ⟨a, ha, -⟩ | ⟨-, ha⟩
        · exact c1 a (Subtype.ext (q4.trans (hr _ _ ha)))
        · exact ha (by rw [← q5, q1, q2])
      · push Not at c2
        have q2 := nxt1 _ c2
        rw [e, rev1, q1] at q2
        exact hdeg d.1.2 (congrArg Prod.snd q2).symm
  have one : ∀ d, labS (vt' d) = 0 → E'.nxt (E'.rev d) ≠ d := by
    intro d _ e
    have q : E'.nxt (E'.nxt d) = E'.rev d := E'.nxt_inj (by rw [E'.nxt3, e])
    refine ne (E'.nxt d) ?_
    rw [q, ← en]
  have m0 : n = 6 * m + 1 := hn
  -- the empires that stay
  have cn : Fintype.card {x : ZMod n // x ≠ 0} = Fintype.card (Fin (6 * m)) := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq, Fintype.card_fin, hn]; rfl
  obtain ⟨χ, h1, h3⟩ := T'.drop labS 0 (fun d h h' => ne d (h.trans h'.symm)) one two (Fintype.equivOfCardEq cn)
    (m := m)
    (by
      intro x hx
      refine (Nat.card_le_card_of_injective (fun k : {k // labS k = x} => (match k with
        | ⟨some k, _⟩ => k.2
        | ⟨none, h⟩ => (hx h.symm).elim : Fin m)) ?_).trans (by simp)
      rintro ⟨_ | ⟨a, b⟩, h⟩ ⟨_ | ⟨a', b'⟩, h'⟩ e
      · exact (hx h.symm).elim
      · exact (hx h.symm).elim
      · exact (hx h'.symm).elim
      · have e : b = b' := e
        have h : a = x := h
        have h' : a' = x := h'
        subst e h h'; rfl)
    (by
      intro x y hx hy hxy
      rcases cov (y - x) (sub_ne_zero.2 hxy.symm) with ⟨s, hs⟩ | ⟨s, hs⟩
      · have := base x s hx (by rw [hs, add_sub_cancel]; exact hy)
        rwa [hs, add_sub_cancel] at this
      · have q : y + E.c s = x := by rw [hs]; ring
        have := base y s hy (by rw [q]; exact hx)
        rw [q] at this
        exact this.symm)
  have h4 := Strip.cut_card R
  rw [Fintype.card_prod, ZMod.card, hS] at h4
  rw [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin] at h1
  have h5 : χ = 2 := by
    have h6 : n * (6 * m) = 6 * (n * m) := by ring
    rw [h6] at h4
    push_cast at h1
    have h7 : (Fintype.card (Strip.Kept ρ) : ℤ) + 6 = 6 * (n * m : ℤ) := by exact_mod_cast h4
    linarith
  rwa [h5] at h3

end Cyc
end HeawoodEmpire
