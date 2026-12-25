import conjectures.heawood_empire.Cut
import conjectures.heawood_empire.Patch
import conjectures.heawood_empire.Surg
import conjectures.heawood_empire.Cyclic

/-!
# A two-sided map that looks the same from every empire, minus one handle

One ring of six triangles is cut, and then flips, one after another, bring back the joins that were lost.
-/

open Function

namespace HeawoodEmpire
namespace Cyc
open TubeTab Darts Patch
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- Two empires that are joined at the end: by a named side. -/
def Again {A : Type} [DecidableEq A] (ι : A → ZMod n × S) (rv : A → A → Prop) (l : List (F6 A)) (x y : ZMod n) : Prop :=
  ∃ a b, rv a b ∧ (((ι (orL l a)).1 = x ∧ (ι (orL l b)).1 = y) ∨ ((ι (orL l a)).1 = y ∧ (ι (orL l b)).1 = x))

theorem cutflip [NeZero n] [Fintype S] {m : ℕ}
    (htw : ∀ s, E.tw s = false)
    (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (kap : S → Fin m) (hv : ∀ s, kap (E.g s) = kap (E.nx s)) (hsur : Surjective kap)
    (hsep : ∀ G : S → Prop, (∀ s, G (E.g s) = G (E.nx s)) → ∀ s s', kap s = kap s' → G s = G s')
    -- the ring
    (q : Fin 3) (ρ : Fin 18 → ZMod n × S) (ri : Injective ρ)
    (rn : ∀ k, ((ρ k).1 + E.c (ρ k).2, E.nx (ρ k).2) = ρ (nT q k))
    (rr : ∀ k, ((ρ (new k)).1 + E.c (ρ (new k)).2, E.g (ρ (new k)).2) = ρ (rT (new k)))
    (w : S → ℤ) (w1 : ∀ s, w (E.g s) = -w s) (w2 : ∀ s, w s + w (E.nx s) + w (E.nx (E.nx s)) = 0)
    (w3 : w (ρ (old 0)).2 + w (ρ (old 1)).2 + w (ρ (old 2)).2 ≠ 0)
    -- the names
    {A : Type} [DecidableEq A] (ι : A → ZMod n × S) (hi : Injective ι) (hk : ∀ a k, ρ (new k) ≠ ι a)
    (oi : Fin 6 → A) (ho : ∀ i, ι (oi i) = ρ (old i)) (nx0 : A → A)
    (h0 : ∀ a, (∃ i, a = oi i ∧ nx0 a = oi (su i)) ∨
      ((∀ i, a ≠ oi i) ∧ ((ι a).1 + E.c (ι a).2, E.nx (ι a).2) = ι (nx0 a)))
    (rv : A → A → Prop) (hr : ∀ a b, rv a b → ((ι a).1 + E.c (ι a).2, E.g (ι a).2) = ι b)
    (l : List (F6 A)) (hl : OkL nx0 rv l)
    (lost : ∀ k, Again ι rv l (ρ (new k)).1 (ρ (rT (new k))).1)
    (gone : ∀ f ∈ l, Again ι rv l (ι f.d).1 (ι f.r).1)
    (cov : ∀ x y, x ≠ y → (∃ s, E.c s = y - x) ∨ (∃ s, E.c s = x - y)) :
    Tp (n * Fintype.card S - 12) m n := by
  classical
  let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let D := E.toDarts hconn
  let vt : ZMod n × S → Fin n × Fin m := fun d => (e d.1, kap d.2)
  have hsh : ∀ s, E.sh s = E.c s := fun s => by simp [sh, htw]
  have hrev : ∀ d, D.rev d = (d.1 + E.c d.2, E.g d.2) := fun d => by
    simp only [D, toDarts, hsh]
  have hnxt : ∀ d, D.nxt d = (d.1 + E.c d.2, E.nx d.2) := fun d => rfl
  have T : Tw D vt := by
    refine ⟨fun d => htw d.2, fun d => ?_, ?_, ?_⟩
    · simp only [vt, hrev, hnxt, hv]
    · rintro ⟨i, j⟩
      obtain ⟨s, hs⟩ := hsur j
      exact ⟨(e.symm i, s), by simp [vt, hs]⟩
    · intro G g0 ⟨x, s⟩ ⟨x', s'⟩ h
      simp only [vt, Prod.mk.injEq, e.injective.eq_iff] at h
      obtain ⟨rfl, h⟩ := h
      refine hsep (fun s => G (x, s)) (fun s => ?_) s s' h
      have := g0 (x - E.c s, s)
      simpa [hrev, hnxt] using this
  -- the cut
  have R : D.Ring q ρ := ⟨ri, fun k => by rw [hnxt, rn], fun k => by rw [hrev, rr]⟩
  have C : Cur D ρ (fun d => w d.2) := ⟨fun d => by rw [hrev]; exact w1 _, fun d => w2 _, w3⟩
  let ι' : A → Kept ρ := fun a => ⟨ι a, hk a⟩
  have hi' : Injective ι' := fun a b h => hi (congrArg Subtype.val h)
  have h0' : ∀ a, (cut R C).nxt (ι' a) = ι' (nx0 a) := by
    intro a
    rw [cut_nxt]
    rcases h0 a with ⟨i, rfl, h2⟩ | ⟨h1, h2⟩
    · have : ι' (oi i) = ⟨ρ (old i), R.kept i⟩ := Subtype.ext (ho i)
      rw [this, cnxt_old, h2]
      exact Subtype.ext (ho _).symm
    · rw [cnxt_out R _ (by
        rintro ⟨i, h⟩
        exact h1 i (hi (by rw [ho]; exact h.symm)))]
      exact Subtype.ext h2
  have hr' : ∀ a b, rv a b → (cut R C).rev (ι' a) = ι' b := fun a b h =>
    Subtype.ext ((hrev _).trans (hr a b h))
  have T1 := cut_tw R C T
  obtain ⟨E', vt', T', r', n', o', u'⟩ := flips T1 ι' hi' h0' hr' l hl
  refine ⟨Kept ρ, inferInstance, E', vt', T', ?_, ?_⟩
  · have := cut_card R
    rw [Fintype.card_prod, ZMod.card] at this
    omega
  -- the two ends of a border
  have en : ∀ d, vt' (E'.nxt d) = vt' (E'.rev d) := fun d => (T'.hv d).symm
  have again : ∀ x y, Again ι rv l x y → (∃ d, (vt' d).1 = e x ∧ (vt' (E'.nxt d)).1 = e y) ∨
      ∃ d, (vt' d).1 = e y ∧ (vt' (E'.nxt d)).1 = e x := by
    rintro x y ⟨a, b, h, h1⟩
    have e1 : (vt' (ι' a)).1 = e (ι (orL l a)).1 := by rw [o']
    have e2 : (vt' (E'.nxt (ι' a))).1 = e (ι (orL l b)).1 := by rw [en, r', hr' a b h, o']
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨ι' a, by rw [e1, h1], by rw [e2, h2]⟩
    · exact .inr ⟨ι' a, by rw [e1, h1], by rw [e2, h2]⟩
  have symm : ∀ x y, Again ι rv l x y → Again ι rv l y x := fun x y ⟨a, b, h, h1⟩ => ⟨a, b, h, h1.symm⟩
  -- a side that was not flipped starts where it did
  have stay : ∀ d : Kept ρ, (∀ f ∈ l, d ≠ ι' f.d ∧ d ≠ ι' f.r) → vt' d = vt d.1 := by
    intro d hd
    by_cases h : ∃ a, d = ι' a
    · obtain ⟨a, rfl⟩ := h
      rw [o', orL_out l a fun f hf => ⟨fun e => (hd f hf).1 (by rw [e]), fun e => (hd f hf).2 (by rw [e])⟩]
    · exact (u' d fun a h' => h ⟨a, h'⟩).1
  have okrv : ∀ (l : List (F6 A)), OkL nx0 rv l → ∀ f ∈ l, rv f.d f.r := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      intro h f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.1
      · exact ih h.2 f hf
  have base : ∀ x s, (∃ d, (vt' d).1 = e x ∧ (vt' (E'.nxt d)).1 = e (x + E.c s)) ∨
      ∃ d, (vt' d).1 = e (x + E.c s) ∧ (vt' (E'.nxt d)).1 = e x := by
    intro x s
    by_cases h : ∀ k, ρ (new k) ≠ (x, s)
    · let d : Kept ρ := ⟨(x, s), h⟩
      have hd : (E'.rev d).1 = (x + E.c s, E.g s) := by rw [r', cut_rev]; exact hrev _
      by_cases h' : ∃ f ∈ l, d = ι' f.d ∨ d = ι' f.r
      · obtain ⟨f, hf, h1 | h1⟩ := h'
        · have h2 := gone f hf
          have h3 : E'.rev d = ι' f.r := by rw [r', h1]; exact hr' _ _ (okrv l hl f hf)
          have e1 : (ι f.d).1 = x := by rw [show ι f.d = (x, s) from (congrArg Subtype.val h1).symm]
          have e2 : (ι f.r).1 = x + E.c s := by rw [show ι f.r = _ from (congrArg Subtype.val h3).symm, hd]
          rw [e1, e2] at h2
          exact again _ _ h2
        · have h2 := gone f hf
          have h3 : E'.rev d = ι' f.d := by
            have := hr' _ _ (okrv l hl f hf)
            rw [r', h1, ← this]; exact (cut R C).rev_rev _
          have e1 : (ι f.r).1 = x := by rw [show ι f.r = (x, s) from (congrArg Subtype.val h1).symm]
          have e2 : (ι f.d).1 = x + E.c s := by rw [show ι f.d = _ from (congrArg Subtype.val h3).symm, hd]
          rw [e1, e2] at h2
          exact again _ _ (symm _ _ h2)
      · push Not at h'
        refine .inl ⟨d, by rw [stay d h'], ?_⟩
        rw [en, stay (E'.rev d) fun f hf => ?_, hd]
        have h3 := hr' _ _ (okrv l hl f hf)
        constructor
        · intro h4
          refine (h' f hf).2 ?_
          rw [← h3, ← h4, r']; exact ((cut R C).rev_rev _).symm
        · intro h4
          refine (h' f hf).1 ?_
          have : (cut R C).rev (ι' f.r) = ι' f.d := by rw [← h3]; exact (cut R C).rev_rev _
          rw [← this, ← h4, r']; exact ((cut R C).rev_rev _).symm
    · push Not at h
      obtain ⟨k, hk'⟩ := h
      have h1 := lost k
      rw [← rr, hk'] at h1
      exact again _ _ h1
  intro i j hij
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rcases cov x y (fun h => hij (by rw [h])) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have := base x s
    rwa [hs, add_sub_cancel] at this
  · have := base y s
    rw [hs, add_sub_cancel] at this
    exact this.symm

end Cyc
end HeawoodEmpire
