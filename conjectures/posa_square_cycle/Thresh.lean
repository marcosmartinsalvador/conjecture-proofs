import conjectures.posa_square_cycle.Reduce

/-!
**Small sizes from the cases, with a shorter bound.** As in `Case.lean` and `Reduce.lean`, but the cases
only have to exclude graphs without a square cycle on more than `L` points; graphs that have one, and
none on more than `2k`, are left to another argument (`big`).
-/

namespace Posa

open Finset Classical

namespace Cert

/-- like `NoRound`, with the bound `L` in place of `2k` -/
def NoRoundL (L k s t : ℕ) : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : ℕ → V),
  Fintype.card V = 3 * k → (∀ v, 2 * k ≤ #{y | G.Adj v y}) →
  (∀ x y, x < 3 * k → y < 3 * k → f x = f y → x = y) → Round G (3 * k) s t f →
  ¬ G.Adj (f s) (f t) → (∀ l, SqCyc G l → l.length ≤ L) → False

open Ns It T MT

theorem noRoundL {L : ℕ} {al : Bool} {k m s t : ℕ} (hk : 2 ≤ k) (hm : m ≤ 3 * k) (hs : s < m) (ht : t < 3 * k)
    {mt ct : MT} {Rm Cp : Ns} (hR : Rm = rws (3 * k) s t m 0) (hC : Cp = cps (k - 1) m)
    (hck : ckT al (3 * k) m s t L (rep (3 * k * m) 1) (rep (3 * k * m) 8388608) mt ct
      = true)
    (href : Ref mt Rm Cp (3 * k * m) 0 0
      (Ns.nc (dig (3 * k * s + t) + 2 ^ (24 * (3 * k * m))) Ns.nz))
    (hlo : 2 ≤ L) (hln : L < 3 * k)
    (hal : al = true → NoRoundL L k 1 3) : NoRoundL L k s t := by
  intro V _ G f hV hdeg hinj hG hst hlong
  have hbij : ∀ r < 3 * k, #{y ∈ range (3 * k) | y ≠ r ∧ ¬ G.Adj (f r) (f y)} ≤ k - 1 := by
    intro r hr
    have h1 := hdeg (f r)
    have h2 : #({y ∈ range (3 * k) | y ≠ r ∧ ¬ G.Adj (f r) (f y)}.image f) +
        #{y | G.Adj (f r) y} + #{f r} ≤ Fintype.card V := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · exact card_le_univ _
      · rw [disjoint_singleton_right, mem_union, not_or]
        refine ⟨fun h => ?_, fun h => G.irrefl (mem_filter.1 h).2⟩
        obtain ⟨y, hy, e⟩ := mem_image.1 h
        rw [mem_filter, mem_range] at hy
        exact hy.2.1 (hinj _ _ hy.1 hr e)
      · rw [disjoint_left]
        intro z hz h
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        exact (mem_filter.1 hy).2.2 (mem_filter.1 h).2
    rw [card_image_of_injOn (fun x hx y hy e => hinj x y
      (mem_range.1 (mem_filter.1 hx).1) (mem_range.1 (mem_filter.1 hy).1) e), hV,
      card_singleton] at h2
    omega
  refine href (Cert.Y G (3 * k) f) ?_ ?_ ?_ ?_
  · exact ckT_sound (rep_eq _ _) (rep_eq _ _) (by omega) (by omega) (by omega) hG hinj hlong
      (fun h g h1 h2 => by_contra fun h3 => hal h V G g hV hdeg h1 h2 h3 hlong) mt ct hck
  · rw [hR, hC]; exact rows_sound hm (fun r hr => hbij r (by omega)) m 0 (by omega)
  · exact ⟨fun _ => 0, by simp [pk], by simp, by simp [sy]⟩
  · refine And.intro (Good.unit ?_ ((Y_code ht).2 hst)) trivial
    calc 3 * k * s + t < 3 * k * (s + 1) := by rw [mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hs

end Cert

theorem small_of_noRoundL {L k s1 s2 : ℕ} (hk : 2 ≤ k) (hs1 : s1 + 1 < 3 * k) (hs2 : s2 + 2 < 3 * k)
    (h1 : Cert.NoRoundL L k s1 (s1 + 1)) (h2 : Cert.NoRoundL L k s2 (s2 + 2))
    (big : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = 3 * k →
      (∀ v, 2 * k ≤ #{y | G.Adj v y}) → (∀ l, SqCyc G l → l.length ≤ 2 * k) →
      (∃ l, SqCyc G l ∧ L < l.length) → False)
    (IH : ∀ m, 3 ≤ m → m < 3 * k → Span m) (V : Type) [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 3 * k) (hdeg : ∀ v, 2 * k ≤ #{y | G.Adj v y}) :
    ∃ l, SqCyc G l ∧ 2 * k < l.length := by
  by_contra hno
  push Not at hno
  obtain ⟨G', hG', hmax⟩ := (Set.toFinite {G' : SimpleGraph V | G ≤ G' ∧ ∀ l, SqCyc G' l →
    l.length ≤ 2 * k}).exists_maximal ⟨G, le_refl _, hno⟩
  obtain ⟨hle, hno'⟩ := hG'
  have hdeg' : ∀ G'' : SimpleGraph V, G ≤ G'' → ∀ v, 2 * k ≤ #{y | G''.Adj v y} := fun G'' h v =>
    le_trans (hdeg v) (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hy).2⟩)
  -- with a cycle on more than `L` points the other argument applies
  have hL : ∀ l, SqCyc G' l → l.length ≤ L := by
    by_contra hc
    push Not at hc
    exact big V G' hV (hdeg' G' hle) hno' hc
  -- a graph above `G` with a round of all points has a long cycle
  have hfull : ∀ g, ¬ CycF G' (3 * k) g := fun g hg => by
    have := hno' _ (hg.toList 0)
    rw [seg_length] at this
    omega
  obtain ⟨x, y, hxy, hadj⟩ : ∃ x y, x ≠ y ∧ ¬ G'.Adj x y := by
    by_contra hc
    push Not at hc
    let e := (Fintype.equivFinOfCardEq hV).symm
    have hn : ∀ s t, s < t → t < s + 3 * k →
        e ⟨s % (3 * k), Nat.mod_lt _ (by omega)⟩ ≠ e ⟨t % (3 * k), Nat.mod_lt _ (by omega)⟩ :=
      fun s t h h' h'' => Cert.mod_ne' h h' (Fin.mk.inj_iff.1 (e.injective h''))
    exact hfull (fun i => e ⟨i % (3 * k), Nat.mod_lt _ (by omega)⟩)
      ⟨by omega, fun t => by simp, hn, fun t => hc _ _ (hn _ _ (by omega) (by omega)),
        fun t => hc _ _ (hn _ _ (by omega) (by omega))⟩
  -- add the pair `{x, y}`
  set G'' := G' ⊔ SimpleGraph.edge x y with hG''
  have hle'' : G' ≤ G'' := le_sup_left
  have hadj'' : ∀ a b, G''.Adj a b → G'.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b h
    rw [hG'', SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
    rcases h with h | ⟨h, -⟩
    · exact Or.inl h
    · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  obtain ⟨l, hl, hll⟩ : ∃ l, SqCyc G'' l ∧ 2 * k < l.length := by
    by_contra hc
    push Not at hc
    have := hmax ⟨le_trans hle hle'', hc⟩ hle''
    refine hadj (this ?_)
    rw [hG'', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
  obtain ⟨g, hg⟩ := full_of_long IH G'' hV (hdeg' G'' (le_trans hle hle'')) hl hll
  -- the missing pair is one or two places apart
  have key : ∀ t d s, (d = 1 ∨ d = 2) → s + d < 3 * k → ¬ G'.Adj (g t) (g (t + d)) →
      ¬ Cert.NoRoundL L k s (s + d) := by
    intro t d s hd hs hnot hR
    have hgt : G''.Adj (g t) (g (t + d)) := by
      rcases hd with rfl | rfl
      · exact hg.adj1 t
      · exact hg.adj2 t
    have hxyt := (hadj'' _ _ hgt).resolve_left hnot
    set t0 := t + 3 * k - s with ht0
    have e1 : g (s + t0) = g t := by rw [show s + t0 = t + 3 * k by omega, hg.per]
    have e2 : g (s + d + t0) = g (t + d) := by
      rw [show s + d + t0 = t + d + 3 * k by omega, hg.per]
    have hinj : ∀ p q, p < 3 * k → q < 3 * k → g (p + t0) = g (q + t0) → p = q := by
      intro p q hp hq h
      rcases lt_trichotomy p q with h1 | h1 | h1
      · exact absurd h (hg.inj _ _ (by omega) (by omega))
      · exact h1
      · exact absurd h.symm (hg.inj _ _ (by omega) (by omega))
    refine hR V G' (fun i => g (i + t0)) hV (hdeg' G' hle) hinj ?_ ?_ hL
    · intro p q hp hq hnear
      obtain ⟨n1, n2, n3⟩ := Cert.near_true hnear
      have hG2 : G''.Adj (g (p + t0)) (g (q + t0)) := by
        have a1 : ∀ a b, (b = a + 1 ∨ b = a + 2) → G''.Adj (g a) (g b) := by
          rintro a b (rfl | rfl)
          · exact hg.adj1 a
          · exact hg.adj2 a
        rcases le_or_gt p q with h | h
        · rw [show q + 3 * k - p = q - p + 3 * k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at n1
          by_cases h3 : q = p + 1 ∨ q = p + 2
          · exact a1 _ _ (by omega)
          · rw [← hg.per (p + t0)]
            exact (a1 _ _ (by omega)).symm
        · rw [Nat.mod_eq_of_lt (by omega)] at n1
          by_cases h3 : p = q + 1 ∨ p = q + 2
          · exact (a1 _ _ (by omega)).symm
          · rw [← hg.per (q + t0)]
            exact a1 _ _ (by omega)
      refine (hadj'' _ _ hG2).resolve_right fun h => ?_
      have h' : (g (p + t0) = g (s + t0) ∧ g (q + t0) = g (s + d + t0)) ∨
          (g (p + t0) = g (s + d + t0) ∧ g (q + t0) = g (s + t0)) := by
        rw [e1, e2]
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hxyt with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
          rw [a, b, a', b'] <;> simp
      rcases h' with ⟨a, b⟩ | ⟨a, b⟩
      · exact n2 ⟨hinj _ _ hp (by omega) a, hinj _ _ hq (by omega) b⟩
      · exact n3 ⟨hinj _ _ hp (by omega) a, hinj _ _ hq (by omega) b⟩
    · rw [e1, e2]; exact hnot
  refine hfull g ⟨hg.three, hg.per, hg.inj, fun t => ?_, fun t => ?_⟩
  · by_contra h; exact key t 1 s1 (Or.inl rfl) hs1 h h1
  · by_contra h; exact key t 2 s2 (Or.inr rfl) hs2 h h2

end Posa
