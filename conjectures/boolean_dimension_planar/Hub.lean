import conjectures.boolean_dimension_planar.PMap

/-!
A new vertex, joined to one chosen vertex of every component.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V]

def hadj (P : PMap V) (rt : V → V) : Option V → Option V → Prop
  | none, some z => rt z = z
  | some z, none => rt z = z
  | some u, some v => P.adj u v
  | none, none => False

noncomputable def hpos (P : PMap V) : Option V → Option V → ℕ
  | none, some z => (Fintype.equivFin V z : ℕ) + 1
  | some _, none => 1
  | some u, some v => P.pos u v + 1
  | none, none => 0

/-- a symmetric array with zero diagonal has sum zero -/
theorem sum_symm {ι : Type*} (s : Finset ι) (f : ι → ι → ZMod 2) (h : ∀ a b, f a b = f b a) (h0 : ∀ a, f a a = 0) :
    ∑ a ∈ s, ∑ b ∈ s, f a b = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x _
    rw [h x.2 x.1]; exact CharTwo.add_self_eq_zero _
  · rintro ⟨a, b⟩ _ hne e
    have : b = a := (Prod.ext_iff.1 e).1
    subst this; exact hne (h0 _)
  · intro x hx
    simp only [Finset.mem_product] at hx ⊢; exact hx.symm
  · intro x _; rfl

noncomputable def PMap.hub (P : PMap V) (irr : ∀ v, ¬ P.adj v v) (rt : V → V)
    (h : ∀ u v, P.adj u v → rt u = rt v) : PMap (Option V) where
  adj := hadj P rt
  symm := by
    rintro (_ | u) (_ | v) q
    · exact q
    · exact q
    · exact q
    · exact P.symm _ _ q
  M := P.M + Fintype.card V + 2
  pos := hpos P
  pos_lt := by
    rintro (_ | u) (_ | v) q
    · exact q.elim
    · have := (Fintype.equivFin V v).2
      show 0 < (Fintype.equivFin V v : ℕ) + 1 ∧ (Fintype.equivFin V v : ℕ) + 1 < _
      omega
    · show 0 < 1 ∧ 1 < _
      omega
    · have := P.pos_lt u v q
      show 0 < P.pos u v + 1 ∧ P.pos u v + 1 < _
      omega
  pos_inj := by
    rintro (_ | u) (_ | v) (_ | w) q q' e
    · rfl
    · exact q.elim
    · exact q'.elim
    · have e : (Fintype.equivFin V v : ℕ) + 1 = (Fintype.equivFin V w : ℕ) + 1 := e
      have : v = w := (Fintype.equivFin V).injective (Fin.ext (by omega))
      rw [this]
    · rfl
    · have e : 1 = P.pos u w + 1 := e
      have := P.pos_lt u w q'; omega
    · have e : P.pos u v + 1 = 1 := e
      have := P.pos_lt u v q; omega
    · have e : P.pos u v + 1 = P.pos u w + 1 := e
      rw [P.pos_inj u v w q q' (by omega)]
  planar := by
    intro F h1 h2 h3
    have n0 : F none none = 0 := h2 _ _ (fun q => q)
    have fl : ∀ u, F (some u) (some u) = 0 := fun u => h2 _ _ (irr u)
    have sm : ∀ u, F (some u) none + ∑ v, F (some u) (some v) = 0 := fun u => by
      rw [← Fintype.sum_option (fun c => F (some u) c)]; exact h3 (some u)
    -- the new edges carry nothing
    have hz : ∀ z, F (some z) none = 0 := by
      intro z
      by_cases q : rt z = z
      swap
      · exact h2 _ _ q
      have h4 : ∑ u ∈ Finset.univ.filter (fun u => rt u = z), ∑ v ∈ Finset.univ.filter (fun u => rt u = z),
          F (some u) (some v) = 0 := sum_symm _ (fun u v => F (some u) (some v)) (fun a b => h1 _ _) fl
      have h5 : ∀ u ∈ Finset.univ.filter (fun u => rt u = z),
          ∑ v ∈ Finset.univ.filter (fun u => rt u = z), F (some u) (some v) = F (some u) none := by
        intro u hu
        have hu : rt u = z := (Finset.mem_filter.1 hu).2
        have h6 : ∑ v ∈ Finset.univ.filter (fun u => rt u = z), F (some u) (some v) =
            ∑ v, F (some u) (some v) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hv
          refine h2 _ _ fun k => hv ?_
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← h u v k]; exact hu⟩
        rw [h6]
        have := sm u
        have t : F (some u) none + F (some u) none = 0 := CharTwo.add_self_eq_zero _
        exact (add_left_cancel (t.trans this.symm)).symm
      rw [Finset.sum_congr rfl h5, Finset.sum_eq_single z] at h4
      · exact h4
      · intro u hu hne
        refine h2 _ _ fun k => hne ?_
        have hu : rt u = z := (Finset.mem_filter.1 hu).2
        have k : rt u = u := k
        rw [← k, hu]
      · intro k; exact (k (by simp [q])).elim
    have hz' : ∀ z, F none z = 0 := by
      rintro (_ | z)
      · exact n0
      · rw [h1]; exact hz z
    obtain ⟨base, hb⟩ := P.planar (fun u v => F (some u) (some v)) (fun _ _ => h1 _ _)
      (fun u v q => h2 _ _ q) (fun u => by have := sm u; rwa [hz, zero_add] at this)
    have s0 : ∀ (C : Option V → Prop) [DecidablePred C], ∑ d, (if C d then F none d else 0) = 0 := fun C _ =>
      Finset.sum_eq_zero fun d _ => by rw [hz']; simp
    have s1 : ∀ u (C : Option V → Prop) [DecidablePred C], ∑ d, (if C d then F (some u) d else 0) =
        ∑ v, (if C (some v) then F (some u) (some v) else 0) := by
      intro u C _
      rw [Fintype.sum_option, hz]; simp
    refine ⟨fun o => match o with | none => 0 | some v => base v + base (rt v), ?_⟩
    have two : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
    have low : ∀ u, ∑ v, (if hpos P (some u) (some v) ≤ 1 then F (some u) (some v) else 0) = 0 := by
      intro u
      apply Finset.sum_eq_zero
      intro v _
      split_ifs with k
      · have k : P.pos u v + 1 ≤ 1 := k
        refine h2 _ _ fun q => ?_
        have := P.pos_lt u v q; omega
      · rfl
    have low' : ∀ u, ∑ v, (if hpos P (some u) (some v) < 1 then F (some u) (some v) else 0) = 0 := by
      intro u
      apply Finset.sum_eq_zero
      intro v _
      rw [ite_eq_right]
      show ¬ P.pos u v + 1 < 1
      omega
    rintro (_ | u) (_ | v) q
    · exact q.elim
    · have q : rt v = v := q
      show (0 : ZMod 2) + ∑ d, (if hpos P none d < hpos P none (some v) then F none d else 0) =
        base v + base (rt v) + ∑ d, (if hpos P (some v) d ≤ 1 then F (some v) d else 0)
      rw [s0 (fun d => hpos P none d < hpos P none (some v)), s1 v (fun d => hpos P (some v) d ≤ 1), low, q,
        two (base v)]
    · have q : rt u = u := q
      show base u + base (rt u) + ∑ d, (if hpos P (some u) d < 1 then F (some u) d else 0) =
        (0 : ZMod 2) + ∑ d, (if hpos P none d ≤ hpos P none (some u) then F none d else 0)
      rw [s0 (fun d => hpos P none d ≤ hpos P none (some u)), s1 u (fun d => hpos P (some u) d < 1), low', q, two,
        add_zero]
    · have q : P.adj u v := q
      show base u + base (rt u) + ∑ d, (if hpos P (some u) d < P.pos u v + 1 then F (some u) d else 0) =
        base v + base (rt v) + ∑ d, (if hpos P (some v) d ≤ P.pos v u + 1 then F (some v) d else 0)
      rw [s1 u (fun d => hpos P (some u) d < P.pos u v + 1), s1 v (fun d => hpos P (some v) d ≤ P.pos v u + 1)]
      have e1 : ∀ d, (hpos P (some u) (some d) < P.pos u v + 1) = (P.pos u d < P.pos u v) := fun d => by
        show (P.pos u d + 1 < P.pos u v + 1) = _
        exact propext (by omega)
      have e2 : ∀ d, (hpos P (some v) (some d) ≤ P.pos v u + 1) = (P.pos v d ≤ P.pos v u) := fun d => by
        show (P.pos v d + 1 ≤ P.pos v u + 1) = _
        exact propext (by omega)
      simp only [e1, e2]
      have := hb u v q
      rw [h u v q]
      linear_combination this

end BDP
