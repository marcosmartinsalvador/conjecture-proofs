import conjectures.heawood_empire.CycStrip

/-! # The same map, turned over -/

open Function

namespace HeawoodEmpire
namespace Cyc
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- Every triangle is gone round the other way: side `s` now runs from its old end to its old start. -/
def op : Cyc n S where
  c := fun s => -E.c s
  nx := fun s => E.nx (E.nx s)
  nx3 := fun s => by simp only [E.nx3]
  nx_ne := fun s h => E.nx_ne s (by have := congrArg E.nx h; rw [E.nx3] at this; exact this.symm)
  sum := fun s => by simp only [E.nx3]; linear_combination -E.sum s
  g := E.g
  g_g := E.g_g
  tw := E.tw
  tw_g := E.tw_g
  c_g0 := fun s h => by rw [E.c_g0 s h]
  c_g1 := fun s h => by rw [E.c_g1 s h]
  g_ne := fun s h => ⟨(E.g_ne s h).1, fun e => (E.g_ne s h).2 (neg_eq_zero.1 e)⟩
  root := E.root
  pos := fun s => E.pos (E.nx s)
  pos_nx := fun s => by simp only [E.nx3, E.pos_nx]; ring

variable {E}

theorem op_conn (htw : ∀ s, E.tw s = false)
    (h : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root)) :
    ∀ F, E.op.Joined (fun _ => false) F → ∀ d, F d = F (0, E.op.root) := by
  intro F ⟨h1, h2⟩
  have e1 : ∀ x s, F (x - E.c s, E.nx (E.nx s)) = F (x, s) := fun x s => by
    have := h1 x s; rwa [show E.op.c s = -E.c s from rfl, ← sub_eq_add_neg] at this
  have e2 : ∀ x s, F (x - E.c s, E.g s) = F (x, s) := fun x s => by
    have := h2 x s
    rw [show E.op.sh s = -E.c s by simp [sh, op, htw], ← sub_eq_add_neg, Bool.false_xor] at this
    exact this
  have key := h (fun d => F (d.1 + E.c d.2, d.2)) ⟨fun x s => ?_, fun x s => ?_⟩
  · have k2 : ∀ d, F d = F (0 + E.c E.root, E.root) := fun d => by
      have := key (d.1 - E.c d.2, d.2)
      simpa using this
    intro d
    rw [k2 d, ← k2 (0, E.op.root)]
  · have := e1 (x + E.c s + E.c (E.nx s)) (E.nx s)
    simp only [E.nx3, add_sub_cancel_right] at this
    exact this.symm
  · have := e2 (x + E.c s) s
    simp only [add_sub_cancel_right] at this
    simp [sh, htw, E.c_g0, this]

theorem op_cov (h : ∀ x : ZMod n, x ≠ 0 → (∃ s, E.c s = x) ∨ (∃ s, E.c s = -x)) :
    ∀ x : ZMod n, x ≠ 0 → (∃ s, E.op.c s = x) ∨ (∃ s, E.op.c s = -x) := fun x hx =>
  (h x hx).symm.imp (fun ⟨s, e⟩ => ⟨s, by change -E.c s = x; rw [e, neg_neg]⟩)
    fun ⟨s, e⟩ => ⟨s, by change -E.c s = -x; rw [e]⟩

theorem op_v {K : Type*} {kap : S → K} (hv : ∀ s, kap (E.g s) = kap (E.nx s)) (s) :
    kap (E.nx (E.op.g s)) = kap (E.nx (E.op.nx s)) := by
  change kap (E.nx (E.g s)) = kap (E.nx (E.nx (E.nx s)))
  rw [← hv, E.g_g, E.nx3]

theorem op_sep {K : Type*} {kap : S → K}
    (h : ∀ G : S → Prop, (∀ s, G (E.g s) = G (E.nx s)) → ∀ s s', kap s = kap s' → G s = G s') :
    ∀ G : S → Prop, (∀ s, G (E.op.g s) = G (E.op.nx s)) → ∀ s s', kap (E.nx s) = kap (E.nx s') → G s = G s' := by
  intro G hG s s' e
  have hG : ∀ s, G (E.g s) = G (E.nx (E.nx s)) := hG
  have := h (fun s => G (E.nx (E.nx s))) (fun s => by
    simp only [E.nx3]; rw [← hG, E.g_g]) _ _ e
  simpa only [E.nx3] using this

theorem op_sur {K : Type*} {kap : S → K} (h : Surjective kap) : Surjective fun s => kap (E.nx s) := fun c => by
  obtain ⟨s, rfl⟩ := h c
  exact ⟨E.nx (E.nx s), by simp only [E.nx3]⟩

end Cyc
end HeawoodEmpire
