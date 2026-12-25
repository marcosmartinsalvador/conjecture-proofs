import conjectures.heawood_empire.Surg
import conjectures.heawood_empire.Cyclic

/-!
# Two-sided maps that look the same from every empire, with flips and tubes
-/

open Function

namespace HeawoodEmpire
namespace Cyc
open TubeTab
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- Where the tip over a side is, and the six corner points of two triangles. -/
def tipA (d : ZMod n × S) : ZMod n := d.1 - E.c (E.nx (E.nx d.2))
def tipB (d : ZMod n × S) : ZMod n := d.1 + E.c d.2 - E.c (E.nx (E.nx (E.g d.2)))
def pt (a b : ZMod n × S) : Fin 6 → ZMod n :=
  ![a.1, a.1 + E.c a.2, E.tipA a, b.1, b.1 + E.c b.2, E.tipA b]

/-- The joins made by flips and tubes. -/
def Made {ι κ : Type} (f : ι → ZMod n × S) (a b : κ → ZMod n × S) (s : κ → Fin 3) (x y : ZMod n) : Prop :=
  (∃ i, (E.tipA (f i) = x ∧ E.tipB (f i) = y) ∨ (E.tipA (f i) = y ∧ E.tipB (f i) = x)) ∨
  ∃ j k, (E.pt (a j) (b j) (cA (s j) k) = x ∧ E.pt (a j) (b j) (cB (s j) k) = y) ∨
    (E.pt (a j) (b j) (cA (s j) k) = y ∧ E.pt (a j) (b j) (cB (s j) k) = x)

theorem Made.symm {ι κ : Type} {f : ι → ZMod n × S} {a b : κ → ZMod n × S} {s : κ → Fin 3} {x y : ZMod n}
    (h : E.Made f a b s x y) : E.Made f a b s y x :=
  h.imp (fun ⟨i, h⟩ => ⟨i, h.symm⟩) fun ⟨j, k, h⟩ => ⟨j, k, h.symm⟩

/-- The triangle of a directed border. -/
def tri {K : Type} (k : S → K) (d : ZMod n × S) : ZMod n × K := (d.1 - E.pos d.2, k d.2)

theorem two [NeZero n] [Fintype S] {m : ℕ} {K : Type} (k : S → K) (hk : ∀ s, k (E.nx s) = k s)
    (htw : ∀ s, E.tw s = false)
    (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (kap : S → Fin m) (hv : ∀ s, kap (E.g s) = kap (E.nx s)) (hsur : Surjective kap)
    (hsep : ∀ G : S → Prop, (∀ s, G (E.g s) = G (E.nx s)) → ∀ s s', kap s = kap s' → G s = G s')
    {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ZMod n × S) (a b : κ → ZMod n × S) (s : κ → Fin 3)
    (hf : Injective fun p : ι × Bool =>
      E.tri k (if p.2 then ((f p.1).1 + E.c (f p.1).2, E.g (f p.1).2) else f p.1))
    (ht : Injective fun p : κ × Bool => E.tri k (if p.2 then b p.1 else a p.1))
    (hd : ∀ i j, E.tri k (f i) ≠ E.tri k (a j) ∧ E.tri k (f i) ≠ E.tri k (b j) ∧
      E.tri k ((f i).1 + E.c (f i).2, E.g (f i).2) ≠ E.tri k (a j) ∧
      E.tri k ((f i).1 + E.c (f i).2, E.g (f i).2) ≠ E.tri k (b j))
    (src : ∀ i, E.Made f a b s (f i).1 ((f i).1 + E.c (f i).2))
    (cov : ∀ x y, x ≠ y → (∃ s, E.c s = y - x) ∨ (∃ s, E.c s = x - y) ∨ E.Made f a b s x y) :
    Tp (n * Fintype.card S + 12 * Fintype.card κ) m n := by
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
  have hτ : ∀ d, E.tri k (D.nxt d) = E.tri k d := fun ⟨x, s⟩ => by
    simp only [tri, hnxt, hk, E.pos_nx]; congr 1; ring
  -- places of tips and corner points
  have n2 : ∀ d, D.nxt (D.nxt d) = (E.tipA d, E.nx (E.nx d.2)) := fun d => by
    simp only [hnxt, tipA]; congr 1; linear_combination E.sum d.2
  have n2r : ∀ d, D.nxt (D.nxt (D.rev d)) = (E.tipB d, E.nx (E.nx (E.g d.2))) := fun d => by
    rw [n2, hrev]; rfl
  have hpt : ∀ a b k, (D.osix a b k).1 = E.pt a b k := by
    intro a b k
    fin_cases k <;> first | rfl | simp only [Darts.osix, pt, n2] <;> rfl
  obtain ⟨D', F', E', vt', T', hc, o1, o2, o3⟩ := Darts.surgery T (E.tri k) hτ f a b s
    (by simpa only [hrev] using hf) ht (by simpa only [hrev] using hd)
  refine ⟨D', F', E', vt', T', by rw [hc, Fintype.card_prod, ZMod.card], ?_⟩
  -- joins that were made
  have made : ∀ x y, E.Made f a b s x y → (∃ d, (vt' d).1 = e x ∧ (vt' (E'.nxt d)).1 = e y) ∨
      ∃ d, (vt' d).1 = e y ∧ (vt' (E'.nxt d)).1 = e x := by
    rintro x y (⟨i, h⟩ | ⟨j, l, h⟩)
    · obtain ⟨d, hd⟩ := o2 i
      have h1 : (vt' d).1 = e (E.tipA (f i)) := by
        rw [show vt' d = _ from congrArg Prod.fst hd, n2]
      have h2 : (vt' (E'.nxt d)).1 = e (E.tipB (f i)) := by
        rw [show vt' (E'.nxt d) = _ from congrArg Prod.snd hd, n2r]
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact .inl ⟨d, by rw [h1, h3], by rw [h2, h4]⟩
      · exact .inr ⟨d, by rw [h1, h3], by rw [h2, h4]⟩
    · obtain ⟨d, hd⟩ := o3 j l
      have h1 : (vt' d).1 = e (E.pt (a j) (b j) (cA (s j) l)) := by
        rw [show vt' d = _ from congrArg Prod.fst hd, ← hpt]
      have h2 : (vt' (E'.nxt d)).1 = e (E.pt (a j) (b j) (cB (s j) l)) := by
        rw [show vt' (E'.nxt d) = _ from congrArg Prod.snd hd, ← hpt]
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact .inl ⟨d, by rw [h1, h3], by rw [h2, h4]⟩
      · exact .inr ⟨d, by rw [h1, h3], by rw [h2, h4]⟩
  -- joins of the base drawing
  have base : ∀ x s, (∃ d, (vt' d).1 = e x ∧ (vt' (E'.nxt d)).1 = e (x + E.c s)) ∨
      ∃ d, (vt' d).1 = e (x + E.c s) ∧ (vt' (E'.nxt d)).1 = e x := by
    intro x s
    by_cases h : ∃ i, (x, s) = f i ∨ (x, s) = D.rev (f i)
    · obtain ⟨i, h | h⟩ := h
      · have := src i
        rw [← h] at this
        exact made _ _ this
      · have h1 := src i
        rw [hrev] at h
        have hx : x = (f i).1 + E.c (f i).2 := congrArg Prod.fst h
        have hs : s = E.g (f i).2 := congrArg Prod.snd h
        have hy : x + E.c s = (f i).1 := by rw [hx, hs, E.c_g0 _ (htw _)]; ring
        rw [hy, hx]
        exact made _ _ (Made.symm E h1)
    · push_neg at h
      obtain ⟨y, hy⟩ := o1 (x, s) h
      exact .inl ⟨y, congrArg Prod.fst (congrArg Prod.fst hy), congrArg Prod.fst (congrArg Prod.snd hy)⟩
  intro i j hij
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rcases cov x y (fun h => hij (by rw [h])) with ⟨s, hs⟩ | ⟨s, hs⟩ | h
  · have := base x s
    rwa [hs, add_sub_cancel] at this
  · have := base y s
    rw [hs, add_sub_cancel] at this
    exact this.symm
  · exact made x y h

end Cyc
end HeawoodEmpire
