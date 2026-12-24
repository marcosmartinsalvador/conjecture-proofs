import conjectures.planar_layout_area.Gem

/-! Conductances for which no edge is without current. -/

noncomputable section

namespace PlanarLayout

open Classical Finset

variable {X : Type*} [Fintype X] {S : Gem X} {c : Fin 3 → X → ℚ}

namespace Gem

/-- pairs of edges that do not feel each other -/
def zs (S : Gem X) (c : Fin 3 → X → ℚ) : Finset ((Fin 3 × X) × (Fin 3 × X)) := Finset.univ.filter fun p => S.yy c p.1 p.2 = 0

/-- **For the best conductances, "to feel each other" is transitive.** -/
theorem trans_ex (S : Gem X) : ∃ c, S.Cd c ∧ ∀ e f r, S.yy c e f ≠ 0 → S.yy c f r ≠ 0 → S.yy c e r ≠ 0 := by
  have h0 : ({c | S.Cd c} : Set (Fin 3 → X → ℚ)).Nonempty := ⟨fun _ _ => 1, ⟨fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ => by norm_num⟩⟩
  obtain ⟨c, hc, hmin⟩ := (measure fun c : Fin 3 → X → ℚ => (S.zs c).card).wf.has_min _ h0
  change S.Cd c at hc
  refine ⟨c, hc, fun e f r h1 h2 h3 => ?_⟩
  -- a small change of the conductance of `f`
  let bad : Finset ℚ := insert 0 (insert (-1 / S.yy c f f) ((Finset.univ : Finset ((Fin 3 × X) × (Fin 3 × X))).image fun p => -S.yy c p.1 p.2 / (S.yy c p.1 p.2 * S.yy c f f - S.yy c p.1 f * S.yy c f p.2)))
  obtain ⟨t, ht, htb⟩ := (Set.Ioo_infinite (show 1 - c f.1 f.2 < 2 - c f.1 f.2 by linarith)).exists_notMem_finset bad
  simp only [bad, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at htb
  obtain ⟨t0, t1, t2⟩ := htb
  have a1 : 1 ≤ c f.1 f.2 + t := by linarith [ht.1]
  have a2 : c f.1 f.2 + t ≤ 2 := by linarith [ht.2]
  have R0 := yy_self hc f
  have a3 : 1 + t * S.yy c f f ≠ 0 := fun h => t1 (by rw [eq_div_iff R0.ne']; linarith)
  have hY := fun p q => up_yy hc a1 a2 a3 p q
  have keep : ∀ p q, S.yy c p q ≠ 0 → S.yy (S.up c f t) p q ≠ 0 := by
    intro p q hp h
    rw [hY] at h
    have h' : S.yy c p q + t * (S.yy c p q * S.yy c f f - S.yy c p f * S.yy c f q) = 0 := by
      have e1 : (1 + t * S.yy c f f) * (S.yy c p q - t * S.yy c p f / (1 + t * S.yy c f f) * S.yy c f q) = S.yy c p q + t * (S.yy c p q * S.yy c f f - S.yy c p f * S.yy c f q) := by field_simp; ring
      rw [← e1, h, mul_zero]
    by_cases hb : S.yy c p q * S.yy c f f - S.yy c p f * S.yy c f q = 0
    · rw [hb, mul_zero, add_zero] at h'; exact hp h'
    · exact t2 (p, q) (by rw [div_eq_iff hb]; linarith)
  refine hmin (S.up c f t) (up_cd hc a1 a2) (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨(e, r), ?_, ?_⟩))
  · intro p hp
    simp only [zs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra h; exact keep _ _ h hp
  · simp [zs, h3]
  · simp only [zs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hY, h3, zero_sub, neg_eq_zero]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero t0 h1) a3) h2

/-- the source has the highest potential, among all nodes that current can reach -/
theorem high (hc : S.Cd c) (e : Fin 3 × X) (f : Fin 3 × X) : S.df f (fun x => max (S.gr c e x - S.gr c e e.2) 0) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = S.gr c e := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : X → ℚ, a = fun x => max (g x - g e.2) 0 := ⟨_, rfl⟩
  rw [← hg, ← ha]
  have h1 : ∑ x, a x * S.lap c g x ≤ 0 := by
    rw [hg, gr_lap hc, sum_dl]
    unfold df
    have : a e.2 = 0 := by rw [ha]; simp
    rw [this]
    have : 0 ≤ a (S.m e.1 e.2) := by rw [ha]; exact le_max_right _ _
    linarith
  refine flat hc (le_trans ?_ h1) f
  rw [energy hc.sym, energy hc.sym]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by linarith [hc.lo k x])) (by norm_num)
  unfold df
  simp only [ha]
  rcases max_cases (g x - g e.2) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases max_cases (g (S.m k x) - g e.2) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> nlinarith

/-- the source is not lower than its neighbours -/
theorem src (hc : S.Cd c) (e : Fin 3 × X) (k : Fin 3) : 0 ≤ S.yy c e (k, e.2) := by
  have h := high hc e (k, e.2)
  unfold df at h
  simp only [sub_self, max_self, zero_sub, neg_eq_zero] at h
  unfold yy df
  have := le_max_left (S.gr c e (S.m k e.2) - S.gr c e e.2) 0
  rw [h] at this
  simp only
  linarith

/-- an edge feels one of its neighbours -/
theorem nbr (hc : S.Cd c) (p : Fin 3) (x : X) {q r : Fin 3} (hq : q ≠ p) (hr : r ≠ p) (hqr : q ≠ r) : S.yy c (p, x) (q, x) ≠ 0 ∨ S.yy c (p, x) (r, x) ≠ 0 := by
  by_contra hh
  push_neg at hh
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨g, hg⟩ : ∃ g, g = S.gr c (p, x) := ⟨_, rfl⟩
  have hL : S.lap c g = S.dl (p, x) := by rw [hg]; exact gr_lap hc _
  have hi := high hc (p, x)
  rw [← hg] at hi
  simp only at hi
  have h3 : ∀ k, k = p ∨ k = q ∨ k = r := by intro k; fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases k <;> simp_all
  -- closed under steps away from the source
  have step : ∀ v, g v = g x → v ≠ x → v ≠ S.m p x → ∀ k, g (S.m k v) = g x := by
    intro v hv v1 v2 k
    have l1 : S.lap c g v = 0 := by rw [hL]; unfold dl; simp [v1, v2]
    have l2 : ∀ k, 0 ≤ g v - g (S.m k v) := by
      intro k
      have := hi (k, v)
      unfold df at this
      simp only [hv, sub_self, max_self, zero_sub, neg_eq_zero] at this
      have h' := le_max_left (g (S.m k v) - g x) 0
      rw [this] at h'; linarith
    unfold lap at l1
    have l3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (by linarith [hc.lo k v]) (l2 k)).1 l1 k (Finset.mem_univ _)
    have : c k v ≠ 0 := by linarith [hc.lo k v]
    have := (mul_eq_zero.1 l3).resolve_left this
    linarith
  have hy : g (S.m p x) ≠ g x := by
    have := yy_self hc (p, x)
    unfold yy df at this
    rw [← hg] at this
    simp only at this
    intro h; rw [h, sub_self] at this; exact lt_irrefl _ this
  have hx : g (S.m q x) = g x := by
    unfold yy df at h1; rw [← hg] at h1; simp only at h1; linarith
  have key : ∀ n : ℕ, g ((fun v => S.m p (S.m q v))^[n] x) = g x ∧ S.sg ((fun v => S.m p (S.m q v))^[n] x) = S.sg x := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨i1, i2⟩ := ih
      generalize (fun v => S.m p (S.m q v))^[n] x = v at i1 i2
      have s0 := S.s1 x
      have a1 : g (S.m q v) = g x := by
        by_cases hvx : v = x
        · rw [hvx, hx]
        · exact step v i1 hvx (fun h => hy (by rw [← h]; exact i1)) q
      have a2 : S.m q v ≠ x := fun h => by
        have := S.sm q v
        rw [h, i2] at this
        rcases s0 with h | h <;> omega
      exact ⟨step _ a1 a2 (fun h => hy (by rw [← h]; exact a1)) p, by simp only [S.sm, neg_neg]; exact i2⟩
  -- the walk closes
  have bij : Function.Bijective (fun v => S.m p (S.m q v)) := (inv_bij p).comp (inv_bij q)
  obtain ⟨n, n0, hn⟩ := (Function.Injective.mem_periodicPts bij.1 x)
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn : (fun v => S.m p (S.m q v))^[n + 1] x = x := hn
  rw [Function.iterate_succ_apply'] at hn
  obtain ⟨k1, k2⟩ := key n
  generalize (fun v => S.m p (S.m q v))^[n] x = v at hn k1 k2
  have e1 : S.m q v = S.m p x := by rw [← hn, S.mm]; 
  apply hy
  rw [← e1]
  by_cases hvx : v = x
  · rw [hvx, hx]
  · exact step v k1 hvx (fun h => hy (by rw [← h]; exact k1)) q

/-- **No edge is dead.** For good conductances, all edges in a connected part feel each other. -/
theorem live_ex (S : Gem X) : ∃ c, S.Cd c ∧ ∀ x y, Relation.ReflTransGen (fun x y => ∃ k, y = S.m k x) x y → ∀ k k', S.yy c (k, x) (k', y) ≠ 0 := by
  obtain ⟨c, hc, ht⟩ := trans_ex S
  have hs : ∀ e f, S.yy c e f ≠ 0 → S.yy c f e ≠ 0 := fun e f h => by rwa [yy_comm hc]
  have node : ∀ x k k', S.yy c (k, x) (k', x) ≠ 0 := by
    intro x
    have h0 := nbr hc 0 x (q := 1) (r := 2) (by decide) (by decide) (by decide)
    have h1 := nbr hc 1 x (q := 0) (r := 2) (by decide) (by decide) (by decide)
    have h2 := nbr hc 2 x (q := 0) (r := 1) (by decide) (by decide) (by decide)
    have r := fun k => (yy_self hc (k, x)).ne'
    have t := fun a b d => ht (a, x) (b, x) (d, x)
    have s := fun a b => hs (a, x) (b, x)
    have h01 : S.yy c (0, x) (1, x) ≠ 0 := by
      rcases h0 with h | h
      · exact h
      · rcases h1 with h' | h'
        · exact s _ _ h'
        · exact t _ _ _ h (s _ _ h')
    have h02 : S.yy c (0, x) (2, x) ≠ 0 := by
      rcases h2 with h | h
      · exact s _ _ h
      · exact t _ _ _ h01 (s _ _ h)
    have h12 := t _ _ _ (s _ _ h01) h02
    intro k k'
    fin_cases k <;> fin_cases k'
    exacts [r 0, h01, h02, s _ _ h01, r 1, h12, s _ _ h02, s _ _ h12, r 2]
  refine ⟨c, hc, fun x y h => ?_⟩
  induction h with
  | refl => exact node x
  | tail _ hyz ih =>
    obtain ⟨l, rfl⟩ := hyz
    rename_i y _
    intro k k'
    refine ht _ (l, S.m l y) _ ?_ (node _ _ _)
    unfold yy
    rw [show ((l, S.m l y) : Fin 3 × X) = ((l, y) : Fin 3 × X).map id (S.m l) from rfl]
    have := df_swap (S := S) (l, y) (S.gr c (k, x))
    simp only at this
    change S.df (l, S.m l y) (S.gr c (k, x)) ≠ 0
    rw [this, neg_ne_zero]
    exact ih k l

end Gem

end PlanarLayout
