import conjectures.planar_layout_area.Flag
import conjectures.planar_layout_area.Pict
import conjectures.planar_layout_area.Statement

/-! Every planar graph with at most four edges at each node has a picture of size `O(n)`. -/

noncomputable section

namespace PlanarLayout

open Classical SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- **The picture of a planar graph.** -/
theorem planar_pic [DecidableRel G.Adj] (hG : IsPlanar G) (hd : ∀ v, G.degree v ≤ 4) :
    ∃ (P : Pic G 8) (R : Rct), R.Ok ∧ (∀ v, P.loc v ∈ R.cells) ∧ P.X R.cells = 0 ∧ ∀ Z, P.n Z ≤ 49 * n := by
  obtain ⟨σ, hσ, euler⟩ := hG
  let α : Equiv.Perm G.Dart := Function.Involutive.toPerm Dart.symm Dart.symm_involutive
  have hα : ∀ d, α (α d) = d := fun d => Dart.symm_involutive d
  have hα' : ∀ d, α d ≠ d := fun d => Dart.symm_ne d
  have eu : orb (Subgroup.zpowers σ) + orb (Subgroup.zpowers α) + orb (Subgroup.zpowers (σ * α)) = Fintype.card G.Dart + 2 * orb (Subgroup.closure {σ, α}) := by
    rw [orb_two hα hα']
    have : orb (Subgroup.zpowers σ) + orb (Subgroup.zpowers (σ * α)) = orb (Subgroup.zpowers α) + 2 * orb (Subgroup.closure {σ, α}) := euler
    omega
  obtain ⟨H, E, T⟩ := flag_tlx hα eu
  obtain ⟨S, hS⟩ : ∃ S, S = flag σ α hα := ⟨_, rfl⟩
  have m0 : ∀ d b, S.m 0 (d, b) = (d, !b) := fun d b => by rw [hS]; rfl
  have m1t : ∀ d, S.m 1 (d, true) = (σ d, false) := fun d => by rw [hS]; rfl
  have m2 : ∀ d b, S.m 2 (d, b) = (α d, !b) := fun d b => by rw [hS]; rfl
  rw [← hS] at T
  have fs : ∀ d, (σ d).fst = d.fst := fun d => ((hσ d (σ d)).1 ⟨1, by simp⟩).symm
  let r : Fin n → Option (G.Dart × Bool) := fun u => if h : ∃ d : G.Dart, d.fst = u then some (h.choose, true) else none
  have hr : ∀ u x, r u = some x → x.1.fst = u := by
    intro u x h
    by_cases h1 : ∃ d : G.Dart, d.fst = u
    · simp only [r, dif_pos h1, Option.some.injEq] at h
      rw [← h]; exact h1.choose_spec
    · simp only [r, dif_neg h1] at h; exact absurd h (by simp)
  have hr2 : ∀ d : G.Dart, ∃ d' : G.Dart, r d.fst = some (d', true) ∧ d'.fst = d.fst := by
    intro d
    have h1 : ∃ d' : G.Dart, d'.fst = d.fst := ⟨d, rfl⟩
    exact ⟨h1.choose, by simp only [r, dif_pos h1], h1.choose_spec⟩
  obtain ⟨reg, hreg⟩ : ∃ reg : Sym2 (Fin n) → G.Dart × Bool → Prop, ∀ e x, reg e x ↔ (e ∈ G.edgeSet ∧ x.1.fst ∈ e) := ⟨fun e x => e ∈ G.edgeSet ∧ x.1.fst ∈ e, fun _ _ => Iff.rfl⟩
  obtain ⟨P, R, h1, h2, h3, h4⟩ := T.pic G r reg (fun u v x hu hv => by rw [← hr u x hu, ← hr v x hv]) (fun x => by
      refine le_trans (Finset.card_le_card ?_) ((G.card_incidenceFinset_eq_degree x.1.fst).le.trans (hd _))
      intro e he
      obtain ⟨-, h0⟩ := Finset.mem_filter.1 he
      exact (mem_incidenceFinset).2 ((hreg _ _).1 h0)) (fun u v huv => by
    let d : G.Dart := ⟨(u, v), huv⟩
    obtain ⟨du, u1, u2⟩ := hr2 d
    obtain ⟨dv, v1, v2⟩ := hr2 (α d)
    refine ⟨(du, true), (dv, true), u1, v1, ?_⟩
    have he : s(u, v) ∈ G.edgeSet := huv
    have reg1 : ∀ (d' : G.Dart) b, d'.fst = u → reg s(u, v) (d', b) := fun d' b h => (hreg _ _).2 ⟨he, by simp only [h]; exact Sym2.mem_mk_left _ _⟩
    have reg2 : ∀ (d' : G.Dart) b, d'.fst = v → reg s(u, v) (d', b) := fun d' b h => (hreg _ _).2 ⟨he, by simp only [h]; exact Sym2.mem_mk_right _ _⟩
    have one : ∀ (k : Fin 3) (x y : G.Dart × Bool), ¬(k = 2 ∧ S.bat x) → y = S.m k x → reg s(u, v) x → reg s(u, v) y →
        Relation.ReflTransGen (fun x y => ∃ k, ¬(k = 2 ∧ S.bat x) ∧ y = S.m k x ∧ reg s(u, v) x ∧ reg s(u, v) y) x y := fun k x y a1 a2 a3 a4 => Relation.ReflTransGen.single ⟨k, a1, a2, a3, a4⟩
    -- around a node
    have turn : ∀ w, (∀ (d' : G.Dart) b, d'.fst = w → reg s(u, v) (d', b)) → ∀ a b : G.Dart, a.fst = w → b.fst = w →
        Relation.ReflTransGen (fun x y => ∃ k, ¬(k = 2 ∧ S.bat x) ∧ y = S.m k x ∧ reg s(u, v) x ∧ reg s(u, v) y) (a, true) (b, true) := by
      intro w hw a b ha hb
      obtain ⟨i, hi⟩ := ((hσ a b).2 (ha.trans hb.symm)).exists_nat_pow_eq
      have : ∀ i : ℕ, ((σ ^ i) a).fst = w ∧ Relation.ReflTransGen (fun x y => ∃ k, ¬(k = 2 ∧ S.bat x) ∧ y = S.m k x ∧ reg s(u, v) x ∧ reg s(u, v) y) (a, true) ((σ ^ i) a, true) := by
        intro i
        induction i with
        | zero => exact ⟨ha, .refl⟩
        | succ i ih =>
          obtain ⟨i1, i2⟩ := ih
          rw [pow_succ', Equiv.Perm.mul_apply]
          generalize (σ ^ i) a = c at i1 i2
          have c1 : (σ c).fst = w := (fs c).trans i1
          exact ⟨c1, (i2.trans (one 1 (c, true) (σ c, false) (by simp) (m1t c).symm (hw _ _ i1) (hw _ _ c1))).trans (one 0 (σ c, false) (σ c, true) (by simp) (m0 _ false).symm (hw _ _ c1) (hw _ _ c1))⟩
      rw [← hi]; exact (this i).2
    have ad : (α d).fst = v := rfl
    have dd : d.fst = u := rfl
    have cross : Relation.ReflTransGen (fun x y => ∃ k, ¬(k = 2 ∧ S.bat x) ∧ y = S.m k x ∧ reg s(u, v) x ∧ reg s(u, v) y) (d, true) (α d, true) := by
      by_cases hb : S.bat (d, true)
      · have hb' : ¬S.bat (d, false) := by
          intro hb2
          have e : S.rp (d, false) = S.rp (d, true) := by
            have := S.rp_m 0 (d, true)
            rw [m0] at this; exact this
          unfold Gem.bat at hb hb2
          rw [e] at hb2
          generalize S.rp (d, true) = x at hb hb2
          rcases hb with hb | hb <;> rcases hb2 with hb2 | hb2
          · rw [← hb] at hb2; simp at hb2
          · rw [← hb, m2] at hb2; exact hα' d (congrArg Prod.fst hb2).symm
          · rw [← hb2, m2] at hb; exact hα' d (congrArg Prod.fst hb).symm
          · rw [← hb] at hb2; simp at hb2
        exact (one 0 (d, true) (d, false) (by simp) (m0 _ true).symm (reg1 _ _ dd) (reg1 _ _ dd)).trans (one 2 (d, false) (α d, true) (fun h => hb' h.2) (m2 _ false).symm (reg1 _ _ dd) (reg2 _ _ ad))
      · exact (one 2 (d, true) (α d, false) (fun h => hb h.2) (m2 _ true).symm (reg1 _ _ dd) (reg2 _ _ ad)).trans (one 0 (α d, false) (α d, true) (by simp) (m0 _ false).symm (reg2 _ _ ad) (reg2 _ _ ad))
    exact ((turn u reg1 du d u2 rfl).trans cross).trans (turn v reg2 (α d) dv ad (v2.trans ad)))
  refine ⟨P, R, h1, h2, h3, fun Z => (h4 Z).trans ?_⟩
  have c1 : Fintype.card G.Dart ≤ n * 4 := by
    rw [G.dart_card_eq_sum_degrees]
    refine (Finset.sum_le_card_nsmul _ _ 4 fun v _ => hd v).trans ?_
    simp
  have c2 : (Fintype.card G.Dart : ℝ) ≤ n * 4 := by exact_mod_cast c1
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast; linarith

end PlanarLayout
