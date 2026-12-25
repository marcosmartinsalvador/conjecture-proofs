import conjectures.posa_square_cycle.LkU
import conjectures.posa_square_cycle.Whole

/-!
**The linking fact**, and with it the whole argument from `k = 11` on.
-/

namespace Posa

open Finset Classical

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

/-- **The linking fact.** -/
theorem lk (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c)
    (hF : ∀ x y x' y' : V, Two G H x y x' y' → u ≤ mu G H x + mu G H y →
      mu G H x' + mu G H y' + 2 ≤ u) :
    ∀ x ∈ H, ∀ y ∈ H, ∀ x' ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x' y' → Apart x y x' y' →
      #(nonN G H x) ≤ u → #(nonN G H x') ≤ u → ∀ t t', t + 2 ≤ t' → t' ≤ t + 1 + c / 2 →
      InE (Pl G f H) (Fu G c f) x y t → OutE (Pl G f H) (Fu G c f) x' y' t' → False := by
  intro x hx y hy x' hx' y' hy' xy xy' ha h1 h2 t t' t1 t2 i o
  rw [card_nonN hx] at h1
  rw [card_nonN hx'] at h2
  obtain ⟨P, hP, hL⟩ := h.far hk hc ⟨hx, hy, hx', hy', xy, xy', ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩ h1 h2 hF
  obtain ⟨i1, i2, i3⟩ := i
  obtain ⟨o1, o2, o3⟩ := o
  have := h.opt.link_swap hP t1 (by omega) (mem_Pl.1 i1).2 (mem_Pl.1 i2).2
    (i3.imp (fun g => (mem_Pl.1 g).2) fun g => ⟨(mem_Pl.1 g.1).2, fun i j1 j2 => g.2.adj j1 j2⟩)
    (mem_Pl.1 o1).2 (mem_Pl.1 o2).2
    (o3.imp (fun g => (mem_Pl.1 g).2) fun g => ⟨(mem_Pl.1 g.1).2, fun i j1 j2 => g.2.adj j1 j2⟩)
  omega

/-- the lemma on two heavy edges in both forms -/
theorem two_heavy_any (h : Side G k u c f H) (hk : 11 ≤ k ∨ 10 ≤ k ∧ 17 ≤ c) {x y x' y' : V}
    (w : Two G H x y x' y') (h1 : c + 2 ≤ deg G c f x + deg G c f y)
    (h2 : c + 2 ≤ deg G c f x' + deg G c f y') :
    deg G c f x + deg G c f y = c + 2 ∧ deg G c f x' + deg G c f y' = c + 2 ∧
      ∃ o, Meet G f x y o ∧ Meet G f x' y' o := by
  rcases hk with hk | ⟨hk, hc⟩
  · exact h.two_heavy' hk w.hx w.hy w.hx' w.hy' w.xy w.xy' w.xx w.xz w.yx w.yy h1 h2
  · exact h.two_heavy hk hc w.hx w.hy w.hx' w.hy' w.xy w.xy' w.xx w.xz w.yx w.yy h1 h2

/-- two disjoint edges are light enough together -/
theorem light_pair (h : Side G k u c f H) (hk : 11 ≤ k ∨ 10 ≤ k ∧ 17 ≤ c) {x y x' y' : V}
    (w : Two G H x y x' y') (hu : u ≤ mu G H x + mu G H y) : mu G H x' + mu G H y' + 2 ≤ u := by
  by_contra hcon
  have hcu := h.cu
  have d1 := h.sur_eq w.hx
  have d2 := h.sur_eq w.hy
  have d3 := h.sur_eq w.hx'
  have d4 := h.sur_eq w.hy'
  have m1 := h.mu_le_sur w.hx
  have m2 := h.mu_le_sur w.hy
  have m3 := h.mu_le_sur w.hx'
  have m4 := h.mu_le_sur w.hy'
  have := h.two_heavy_any hk w (by omega) (by omega)
  omega

/-- **From `k = 11` on there is no counterexample.** -/
theorem false_big (h : Side G k u c f H) (hk : 11 ≤ k) : False := by
  have hcu := h.cu
  have gap := h.two_u
  exact h.false_of_lk hk (h.lk (by omega) (by omega) fun _ _ _ _ w hu => h.light_pair (Or.inl hk) w hu)

/-- **At `k = 10` there is no counterexample whose longest square cycle has 17 points or more.** -/
theorem false_ten (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 17 ≤ c) : False := by
  have hcu := h.cu
  have s := h.sys hk (L := c / 2) (by omega) (fun x hx y hy x' hx' y' hy' g g' ha h1 h2 => by
    obtain ⟨e1, e2, o, m1, m2⟩ := h.two_heavy_any (Or.inr ⟨hk, hc⟩)
      ⟨hx, hy, hx', hy', g, g', ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩ h1 h2
    exact ⟨e1, e2, o, meet_at hx hy m1, meet_at hx' hy' m2⟩)
    (h.lk hk (by omega) fun _ _ _ _ w hu => h.light_pair (Or.inr ⟨hk, hc⟩) w hu)
  exact s.false_of hc

end Side

end Posa
