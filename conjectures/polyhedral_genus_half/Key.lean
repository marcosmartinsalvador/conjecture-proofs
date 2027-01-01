import conjectures.polyhedral_genus_half.Five

/-! # No dependence has the signs of two crossing triangles -/

namespace AlmostDisjoint

open Finset

variable {q : ℝ} {L : ℕ}

/-- all indices in `S` are allowed -/
def Ok (L : ℕ) (S : Finset ℕ) : Prop := ∀ x ∈ S, Nice L x

/-- The triangle `A` and the segment `e` do not cross. -/
def Free (L : ℕ) (A e : Finset ℕ) : Prop := ∃ t₁ t₂ t₃ e₁ e₂, t₁ < t₂ ∧ t₂ < t₃ ∧ e₁ < e₂ ∧
  A = {t₁, t₂, t₃} ∧ e = {e₁, e₂} ∧ ¬ Crossing L t₁ t₂ t₃ e₁ e₂

theorem Dep.neg {S : Finset ℕ} {c : ℕ → ℝ} (h : Dep q L S c) : Dep q L S (fun x => -c x) := by
  constructor <;> simp only [neg_mul, sum_neg_distrib, h.one, h.idx, h.fst, h.snd, neg_zero]

theorem Dep.add {S : Finset ℕ} {c d : ℕ → ℝ} (h : Dep q L S c) (h' : Dep q L S d) (t : ℝ) :
    Dep q L S (fun x => c x + t * d x) := by
  constructor <;>
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, h.one, h.idx, h.fst, h.snd,
      h'.one, h'.idx, h'.fst, h'.snd, mul_zero, add_zero]

theorem Dep.mono {S S' : Finset ℕ} {c : ℕ → ℝ} (h : Dep q L S c) (hs : S ⊆ S')
    (h0 : ∀ x ∈ S', x ∉ S → c x = 0) : Dep q L S' c := by
  constructor
  · rw [← sum_subset hs h0]; exact h.one
  · rw [← sum_subset hs fun x h1 h2 => by rw [h0 x h1 h2, zero_mul]]; exact h.idx
  · rw [← sum_subset hs fun x h1 h2 => by rw [h0 x h1 h2, zero_mul]]; exact h.fst
  · rw [← sum_subset hs fun x h1 h2 => by rw [h0 x h1 h2, zero_mul]]; exact h.snd

theorem Dep.anti {S S' : Finset ℕ} {c : ℕ → ℝ} (h : Dep q L S' c) (hs : S ⊆ S')
    (h0 : ∀ x ∈ S', x ∉ S → c x = 0) : Dep q L S c := by
  constructor
  · rw [sum_subset hs h0]; exact h.one
  · rw [sum_subset hs fun x h1 h2 => by rw [h0 x h1 h2, zero_mul]]; exact h.idx
  · rw [sum_subset hs fun x h1 h2 => by rw [h0 x h1 h2, zero_mul]]; exact h.fst
  · rw [sum_subset hs fun x h1 h2 => by rw [h0 x h1 h2, zero_mul]]; exact h.snd

/-- list a set of four numbers in order -/
theorem list4 {S : Finset ℕ} (h : S.card = 4) : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧
    (a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S) ∧ (∀ x ∈ S, x = a ∨ x = b ∨ x = c ∨ x = d) ∧
    ∀ f : ℕ → ℝ, ∑ x ∈ S, f x = f a + f b + f c + f d := by
  let e := S.orderEmbOfFin h
  have hm : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem h i
  have lt : ∀ {i j : Fin 4}, i < j → e i < e j := fun hij => e.strictMono hij
  refine ⟨e 0, e 1, e 2, e 3, lt (by decide), lt (by decide), lt (by decide),
    ⟨hm 0, hm 1, hm 2, hm 3⟩, ?_, ?_⟩
  · intro x hx
    have : x ∈ Set.range e := by rw [S.range_orderEmbOfFin h]; exact hx
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  · intro f
    conv_lhs => rw [← S.map_orderEmbOfFin_univ h]
    rw [sum_map]
    simp only [Fin.sum_univ_four]
    rfl

/-- list a set of five numbers in order -/
theorem list5 {S : Finset ℕ} (h : S.card = 5) : ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    (a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ e ∈ S) ∧
    (∀ x ∈ S, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
    (∀ f : ℕ → ℝ, ∑ x ∈ S, f x = f a + f b + f c + f d + f e) ∧
    ∀ f : ℕ → ℕ, ∑ x ∈ S, f x = f a + f b + f c + f d + f e := by
  let e := S.orderEmbOfFin h
  have hm : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem h i
  have lt : ∀ {i j : Fin 5}, i < j → e i < e j := fun hij => e.strictMono hij
  refine ⟨e 0, e 1, e 2, e 3, e 4, lt (by decide), lt (by decide), lt (by decide), lt (by decide),
    ⟨hm 0, hm 1, hm 2, hm 3, hm 4⟩, ?_, ?_, ?_⟩
  · intro x hx
    have : x ∈ Set.range e := by rw [S.range_orderEmbOfFin h]; exact hx
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  · intro f
    conv_lhs => rw [← S.map_orderEmbOfFin_univ h]
    rw [sum_map]
    simp only [Fin.sum_univ_five]
    rfl
  · intro f
    conv_lhs => rw [← S.map_orderEmbOfFin_univ h]
    rw [sum_map]
    simp only [Fin.sum_univ_five]
    rfl

theorem D_ne {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hq : 24 * (L : ℝ) < q) (hL : L % 8 = 0) (oa : Nice L a) (ob : Nice L b) (oc : Nice L c)
    (od : Nice L d) : D q L a b c d ≠ 0 := by
  have hd : d < L := by unfold Nice at od; omega
  have h2 : a + c + d < 2 * L := by unfold Nice at oa oc od; omega
  rcases D_sign hab hbc hcd hd hq (no_tie hL oa ob od) (by omega) with h | h
  · exact h.1.ne'
  · exact h.1.ne

/-- four points are never dependent -/
theorem dep4 {S : Finset ℕ} {c : ℕ → ℝ} (h : S.card = 4) (hS : Ok L S) (hq : 24 * (L : ℝ) < q)
    (hL : L % 8 = 0) (hc : Dep q L S c) : ∀ x ∈ S, c x = 0 := by
  obtain ⟨a, b, x, d, hab, hbx, hxd, ⟨ha, hb, hx, hd⟩, hall, hsum⟩ := list4 h
  have hD := D_ne hab hbx hxd hq hL (hS a ha) (hS b hb) (hS x hx) (hS d hd)
  have e1 := hc.one
  have e2 := hc.idx
  have e3 := hc.fst
  have e4 := hc.snd
  rw [hsum] at e1 e2 e3 e4
  have key : ∀ (y z w : ℕ), c a * D q L a y z w + c b * D q L b y z w + c x * D q L x y z w
      + c d * D q L d y z w = 0 := by
    intro y z w
    unfold D M
    linear_combination
      ((U q L y * V q L z - U q L z * V q L y) * (w : ℝ)
        - (U q L y * V q L w - U q L w * V q L y) * (z : ℝ)
        + (U q L z * V q L w - U q L w * V q L z) * (y : ℝ)) * e1
      - ((U q L y * V q L z - U q L z * V q L y) - (U q L y * V q L w - U q L w * V q L y)
        + (U q L z * V q L w - U q L w * V q L z)) * e2
      + (V q L y * ((w : ℝ) - z) - V q L z * ((w : ℝ) - y) + V q L w * ((z : ℝ) - y)) * e3
      - (U q L y * ((w : ℝ) - z) - U q L z * ((w : ℝ) - y) + U q L w * ((z : ℝ) - y)) * e4
  have ka : c a * D q L a b x d = 0 := by
    have := key b x d; unfold D M at this ⊢; linarith
  have kb : c b * D q L a b x d = 0 := by
    have := key a x d; unfold D M at this ⊢; linarith
  have kx : c x * D q L a b x d = 0 := by
    have := key a b d; unfold D M at this ⊢; linarith
  have kd : c d * D q L a b x d = 0 := by
    have := key a b x; unfold D M at this ⊢; linarith
  intro y hy
  rcases hall y hy with rfl | rfl | rfl | rfl
  · exact (mul_eq_zero.1 ka).resolve_right hD
  · exact (mul_eq_zero.1 kb).resolve_right hD
  · exact (mul_eq_zero.1 kx).resolve_right hD
  · exact (mul_eq_zero.1 kd).resolve_right hD

/-- a dependence of five points with one zero is zero -/
theorem dep5_zero {S : Finset ℕ} {c : ℕ → ℝ} (h : S.card = 5) (hS : Ok L S)
    (hq : 24 * (L : ℝ) < q) (hL : L % 8 = 0) (hc : Dep q L S c) {x : ℕ} (hx : x ∈ S)
    (h0 : c x = 0) : ∀ y ∈ S, c y = 0 := by
  have hc' : Dep q L (S.erase x) c := hc.anti (erase_subset x S) fun y hy hy' => by
    have : y = x := by
      by_contra hne
      exact hy' (mem_erase.2 ⟨hne, hy⟩)
    rw [this, h0]
  have := dep4 (by rw [card_erase_of_mem hx, h]) (fun y hy => hS y (mem_of_mem_erase hy)) hq hL hc'
  intro y hy
  by_cases hyx : y = x
  · rw [hyx, h0]
  · exact this y (mem_erase.2 ⟨hyx, hy⟩)

/-- five points have a dependence without zeros -/
theorem exists_dep5 {S : Finset ℕ} (h : S.card = 5) (hS : Ok L S) (hq : 24 * (L : ℝ) < q)
    (hL : L % 8 = 0) : ∃ m : ℕ → ℝ, Dep q L S m ∧ ∀ x ∈ S, m x ≠ 0 := by
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, ⟨ha, hb, hc, hd, he⟩, hall, hsum, -⟩ := list5 h
  have oa := hS a ha
  have ob := hS b hb
  have oc := hS c hc
  have od := hS d hd
  have oe := hS e he
  let m : ℕ → ℝ := fun x => if x = a then D q L b c d e else if x = b then -D q L a c d e
    else if x = c then D q L a b d e else if x = d then -D q L a b c e else D q L a b c d
  have ma : m a = D q L b c d e := by simp [m]
  have mb : m b = -D q L a c d e := by simp [m, hab.ne']
  have mc : m c = D q L a b d e := by simp [m, hbc.ne', (hab.trans hbc).ne']
  have md : m d = -D q L a b c e := by
    simp [m, hcd.ne', (hbc.trans hcd).ne', (hab.trans (hbc.trans hcd)).ne']
  have me : m e = D q L a b c d := by
    simp [m, hde.ne', (hcd.trans hde).ne', (hbc.trans (hcd.trans hde)).ne',
      (hab.trans (hbc.trans (hcd.trans hde))).ne']
  refine ⟨m, ?_, ?_⟩
  · constructor <;> rw [hsum, ma, mb, mc, md, me] <;> unfold D M <;> ring
  · intro x hx
    rcases hall x hx with rfl | rfl | rfl | rfl | rfl
    · rw [ma]; exact D_ne hbc hcd hde hq hL ob oc od oe
    · rw [mb]; exact neg_ne_zero.2 (D_ne (hab.trans hbc) hcd hde hq hL oa oc od oe)
    · rw [mc]; exact D_ne hab (hbc.trans hcd) hde hq hL oa ob od oe
    · rw [md]; exact neg_ne_zero.2 (D_ne hab hbc (hcd.trans hde) hq hL oa ob oc oe)
    · rw [me]; exact D_ne hab hbc hcd hq hL oa ob oc od

/-- five points: a triangle is not crossed by the other two points -/
theorem key5 {S A : Finset ℕ} {c : ℕ → ℝ} (hS : Ok L S) (hq : 24 * (L : ℝ) < q)
    (hL : L % 8 = 0) (hc : Dep q L S c) (hA : A ⊆ S)
    (hg : Free L A (S \ A)) (hp : ∀ x ∈ A, 0 < c x) (hn : ∀ x ∈ S, x ∉ A → c x < 0) :
    False := by
  obtain ⟨t₁, t₂, t₃, e₁, e₂, h12, h23, h, hA', he, hcr⟩ := hg
  have mA : ∀ x, x ∈ A ↔ x = t₁ ∨ x = t₂ ∨ x = t₃ := fun x => by rw [hA']; simp
  have me : ∀ x, x ∈ S \ A ↔ x = e₁ ∨ x = e₂ := fun x => by rw [he]; simp
  have hsum : ∀ f : ℕ → ℝ, ∑ x ∈ S, f x = f t₁ + f t₂ + f t₃ + f e₁ + f e₂ := by
    intro f
    rw [← sum_sdiff hA, he, hA', sum_pair h.ne, sum_insert (by simp; omega), sum_pair h23.ne]
    ring
  have i1 := (mA t₁).2 (by simp)
  have i2 := (mA t₂).2 (by simp)
  have i3 := (mA t₃).2 (by simp)
  have j1 := mem_sdiff.1 ((me e₁).2 (by simp))
  have j2 := mem_sdiff.1 ((me e₂).2 (by simp))
  have ne : ∀ {x y}, x ∉ A → y ∈ A → x ≠ y := fun h h' e => h (e ▸ h')
  have e1 := hc.one
  have e2 := hc.idx
  have e3 := hc.fst
  have e4 := hc.snd
  rw [hsum] at e1 e2 e3 e4
  exact no_dep h12 h23 h (ne j1.2 i1) (ne j1.2 i2) (ne j1.2 i3) (ne j2.2 i1) (ne j2.2 i2)
    (ne j2.2 i3) hq hL (hS _ (hA i1)) (hS _ (hA i2)) (hS _ (hA i3)) (hS _ j1.1) (hS _ j2.1) hcr
    (hp _ i1) (hp _ i2) (hp _ i3) (hn _ j1.1 j1.2) (hn _ j2.1 j2.2) e1 e2 e3 e4

end AlmostDisjoint
