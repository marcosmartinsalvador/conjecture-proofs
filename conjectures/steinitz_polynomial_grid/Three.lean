import conjectures.steinitz_polynomial_grid.Order

/-! Section 3 of `PROOF.md`: three orders. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V}

theorem exists_just_above (f : V → ℝ) (c : ℝ) : ∃ t, c < t ∧ ∀ w, c < f w → t < f w := by
  have h : ∀ s : Finset V, ∃ t, c < t ∧ ∀ w ∈ s, c < f w → t < f w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨c + 1, by linarith, by simp⟩
    | insert a s _ ih =>
      obtain ⟨t, h1, h2⟩ := ih
      by_cases h : c < f a
      · obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min h1 h)
        refine ⟨u, hu1, fun w hw hcw => ?_⟩
        rcases mem_insert.1 hw with rfl | hw
        · exact hu2.trans_le (min_le_right _ _)
        · exact (hu2.trans_le (min_le_left _ _)).trans (h2 w hw hcw)
      · refine ⟨t, h1, fun w hw hcw => ?_⟩
        rcases mem_insert.1 hw with rfl | hw
        · exact absurd hcw h
        · exact h2 w hw hcw
  obtain ⟨t, h1, h2⟩ := h univ
  exact ⟨t, h1, fun w => h2 w (mem_univ w)⟩

theorem s_dual (r : V → ℕ) (v : V) : S.s (fun w => OrderDual.toDual (r w)) v = S.s' r v := by
  unfold s s'; congr 1; ext p
  simp only [mem_filter, mem_univ, true_and, OrderDual.toDual_lt_toDual]; tauto

/-- the properties of the order from section 2 -/
structure Good (S : Sphere V) (a b c : V) (r : V → ℕ) : Prop where
  hT : S.T a b c
  inj : Function.Injective r
  lowA : ∀ v, v ≠ a → r a < r v
  lowB : ∀ v, v ≠ a → v ≠ b → r b < r v
  topC : ∀ v, v ≠ c → r v < r c
  two : ∀ v, v ≠ a → v ≠ b → ∃ y y', y ≠ y' ∧ S.Adj v y ∧ S.Adj v y' ∧ r y < r v ∧ r y' < r v
  up : ∀ v, v ≠ c → ∃ y, S.Adj v y ∧ r v < r y

variable {a b c : V} {r : V → ℕ}

namespace Good

variable (G : Good S a b c r)
include G

theorem s_one {v : V} (ha : v ≠ a) (hb : v ≠ b) (hc : v ≠ c) : S.s r v = 1 := by
  refine s_eq_one_of_inner G.inj G.hT (fun v ha hb hc => ?_) v ha hb hc
  obtain ⟨y, _, _, h1, _, h2, _⟩ := G.two v ha hb
  obtain ⟨z, h3, h4⟩ := G.up v hc
  obtain ⟨p, q, h5, h6, h7⟩ := s_pos G.inj h1 h2 h3 h4
  exact one_le_s h5 h6 h7

/-- the lower part of a link is connected -/
theorem arc {v : V} (ha : v ≠ a) (hb : v ≠ b) (hc : v ≠ c) {A : Set V} (hA : ∀ y ∈ A, S.Adj v y ∧ r y < r v)
    (h1 : ∀ y y', S.T v y y' → r y < r v → r y' < r v → (y ∈ A ↔ y' ∈ A)) (hne : A.Nonempty)
    {y : V} (hy : S.Adj v y) (hyv : r y < r v) : y ∈ A := by
  by_contra hyA
  have key : ∀ D : Set V, (∀ y ∈ D, S.Adj v y ∧ r y < r v) → D.Nonempty →
      (∀ y y', S.T v y y' → y ∈ D → r y' < r v → y' ∈ D) → (∃ y, S.Adj v y ∧ y ∉ D) →
      ∃ y h, S.T v y h ∧ y ∈ D ∧ r v < r h := by
    rintro D hD ⟨d, hd⟩ hcl ⟨y, ⟨w, hw⟩, hyD⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := (hD d hd).1
    refine hyD (S.link v D ⟨d, z, hd, hz⟩ (fun p q hpq hp => hcl p q hpq hp ?_) y w hw)
    exact lt_of_le_of_ne (hcon p q hpq hp) (G.inj.ne (irr₃ hpq))
  obtain ⟨p, h, h2, h3, h4⟩ := key A hA hne (fun y y' hT hy hy' => (h1 y y' hT (hA y hy).2 hy').1 hy) ⟨y, hy, hyA⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p', h', h2', h3', h4'⟩ := key {y | S.Adj v y ∧ r y < r v ∧ y ∉ A} (fun y hy => ⟨hy.1, hy.2.1⟩)
    ⟨y, hy, hyv, hyA⟩ (fun y y' hT hy hy' => ⟨T.adj₃ hT, hy', fun h => hy.2.2 ((h1 y y' hT hy.2.1 hy').2 h)⟩)
    ⟨x, (hA x hx).1, fun h => h.2.2 hx⟩
  have := (s_eq_one_uniq (G.s_one ha hb hc) ⟨h2, (hA p h3).2, h4⟩ ⟨h2', h3'.2.1, h4'⟩).1
  exact h3'.2.2 (this ▸ h3)

/-- a corner whose two link neighbours along `v` are below `v` and which is not `a`, `b` -/
theorem only_above {x v z z' : V} (hxa : x ≠ a) (hxb : x ≠ b) (hv : v ≠ c) (hxv : r x < r v)
    (h1 : S.T v x z) (h2 : S.T v z' x) (hz : r z < r v) (hz' : r z' < r v) {y : V} (hy : S.Adj x y)
    (hyv : r v ≤ r y) : y = v := by
  have hvc := G.topC v hv
  have hxc : x ≠ c := by rintro rfl; omega
  let q : V → ℕ := fun w => if w = x then 2 * r v - 1 else 2 * r w
  have qx : q x = 2 * r v - 1 := by simp [q]
  have qw : ∀ w, w ≠ x → q w = 2 * r w := by intro w hw; simp [q, hw]
  have hq : Function.Injective q := by
    intro u w h
    by_cases hu : u = x <;> by_cases hw : w = x
    · rw [hu, hw]
    · rw [hu, qx, qw w hw] at h; omega
    · rw [hw, qx, qw u hu] at h; omega
    · rw [qw u hu, qw w hw] at h; exact G.inj (by omega)
  have hs : S.s q x = 1 := by
    refine s_eq_one_of_inner hq G.hT (fun w ha hb hc => ?_) x hxa hxb hxc
    obtain ⟨y1, y2, h12, h3, h4, h5, h6⟩ := G.two w ha hb
    obtain ⟨y3, h7, h8⟩ := G.up w hc
    by_cases hwx : w = x
    · subst hwx
      have e1 := qw y1 h3.ne.symm
      have e2 := qw v (by rintro rfl; omega)
      obtain ⟨p, q', h5, h6, h7⟩ := s_pos hq h3 (by omega) (T.adj h1).symm (by omega)
      exact one_le_s h5 h6 h7
    · have e := qw w hwx
      have hup : q w < q y3 := by
        by_cases h : y3 = x
        · rw [h, qx, e]; rw [h] at h8; omega
        · rw [qw y3 h, e]; omega
      have : ∃ y, S.Adj w y ∧ q y < q w := by
        by_cases h : y1 = x
        · exact ⟨y2, h4, by rw [qw y2 (h ▸ h12.symm), e]; omega⟩
        · exact ⟨y1, h3, by rw [qw y1 h, e]; omega⟩
      obtain ⟨y, hy1, hy2⟩ := this
      obtain ⟨p, q', h5, h6, h7⟩ := s_pos hq hy1 hy2 h7 hup
      exact one_le_s h5 h6 h7
  have hzx := qw z (irr₂ h1).symm
  have hz'x := qw z' (irr₂ h2)
  have hvx := qw v (S.irr h1)
  have hyx := qw y hy.ne.symm
  refine s_two (S := S) (r := fun w => OrderDual.toDual (q w)) (w := z') (w' := z)
    (fun _ _ h => hq (OrderDual.toDual.injective h)) ?_ (cyc' h2) (S.cyc h1) ?_ ?_ ?_ hy ?_
  · rw [s_dual, ← s_eq_s' hq, hs]
  all_goals simp only [OrderDual.toDual_lt_toDual]; omega

end Good

/-- the invariants of the insertion -/
structure Ins (S : Sphere V) (a b : V) (r : V → ℕ) (m : ℕ) (f g : V → ℝ) : Prop where
  injf : ∀ x y, r x < m → r y < m → f x = f y → x = y
  injg : ∀ x y, r x < m → r y < m → g x = g y → x = y
  dom : ∀ x y, r y < m → r x < r y → f y < f x ∨ g y < g x
  ga : ∀ x, r x < m → x ≠ a → g a < g x
  gb : ∀ x, r x < m → x ≠ b → g x < g b
  fa : ∀ x, r x < m → x ≠ a → f x < f a
  fb : ∀ x, r x < m → x ≠ b → f b < f x
  K1 : ∀ x, r x < m → (∃ y, S.Adj x y ∧ m ≤ r y) → ∀ u, r u < m → u ≠ x → f x < f u ∨ g x < g u
  K2 : ∀ x y z, S.T x y z → r x < m → r y < m → m ≤ r z → ¬(x = a ∧ y = b) →
    ∀ w, r w < m → (∃ y, S.Adj w y ∧ m ≤ r y) → ¬(g x < g w ∧ g w < g y) ∧ ¬(g y < g w ∧ g w < g x)
  par : ∀ x y, S.Adj x y → r x < r y → r y < m → ¬(x = a ∧ y = b) →
    ((f y < f x ∧ g x < g y) ∧ ∀ z, r z < r y → f y < f z → g z < g y → f x ≤ f z) ∨
    ((g y < g x ∧ f x < f y) ∧ ∀ z, r z < r y → g y < g z → f z < f y → g x ≤ g z) ∨
    ((f y < f x ∧ g y < g x) ∧ ∀ z, r z < m → r x < r z → f z < f x → g z < g x → r y ≤ r z)

theorem Good.ins_base (G : Good S a b c r) : ∃ f g, Ins S a b r (r b + 1) f g := by
  have hab := S.irr G.hT
  have h : ∀ x, r x < r b + 1 → x = a ∨ x = b := by
    intro x hx; by_contra hcon; push Not at hcon
    have := G.lowB x hcon.1 hcon.2; omega
  have hr := G.lowA b hab.symm
  refine ⟨fun x => if x = a then 1 else 0, fun x => if x = b then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    rcases h x hx with rfl | rfl <;> rcases h y hy with rfl | rfl <;> simp [hab, hab.symm]
  · intro x y hx hy
    rcases h x hx with rfl | rfl <;> rcases h y hy with rfl | rfl <;> simp [hab, hab.symm]
  · intro x y hy hxy
    rcases h x (by omega) with rfl | rfl <;> rcases h y hy with rfl | rfl <;> simp [hab.symm] <;> omega
  · intro x hx; rcases h x hx with rfl | rfl <;> simp [hab]
  · intro x hx; rcases h x hx with rfl | rfl <;> simp [hab]
  · intro x hx; rcases h x hx with rfl | rfl <;> simp [hab.symm]
  · intro x hx; rcases h x hx with rfl | rfl <;> simp [hab.symm]
  · intro x hx _ u hu
    rcases h x hx with rfl | rfl <;> rcases h u hu with rfl | rfl <;> simp [hab, hab.symm]
  · intro x y z hT hx hy _ _ w hw _
    rcases h x hx with rfl | rfl <;> rcases h y hy with rfl | rfl <;> rcases h w hw with rfl | rfl <;> simp [hab]
  · intro x y hxy hr hy hn
    exfalso
    rcases h x (by omega) with rfl | rfl <;> rcases h y hy with rfl | rfl
    · omega
    · exact hn ⟨rfl, rfl⟩
    · omega
    · omega

theorem Good.ins_step (G : Good S a b c r) {m : ℕ} (hm : r b < m) {f g : V → ℝ} (I : Ins S a b r m f g)
    {v : V} (hv : r v = m) : ∃ f g, Ins S a b r (m + 1) f g := by
  have hab := S.irr G.hT
  have hrab := G.lowA b hab.symm
  have hva : v ≠ a := by rintro rfl; omega
  have hvb : v ≠ b := by rintro rfl; omega
  let L : Finset V := {y | S.Adj v y ∧ r y < r v}
  have hL : ∀ y, y ∈ L ↔ S.Adj v y ∧ r y < r v := by simp [L]
  obtain ⟨y1, y2, h12, hy1, hy2, hy1v, hy2v⟩ := G.two v hva hvb
  have hLne : L.Nonempty := ⟨y1, (hL y1).2 ⟨hy1, hy1v⟩⟩
  obtain ⟨p, hpL, hpmin⟩ := exists_min_image L g hLne
  obtain ⟨q, hqL, hqmax⟩ := exists_max_image L g hLne
  have hp := (hL p).1 hpL; have hq := (hL q).1 hqL
  have hLB : ∀ y ∈ L, r y < m ∧ ∃ z, S.Adj y z ∧ m ≤ r z := fun y hy =>
    ⟨hv ▸ ((hL y).1 hy).2, v, ((hL y).1 hy).1.symm, hv.ge⟩
  have hpq : g p < g q := by
    refine lt_of_le_of_ne (hpmin q hqL) fun h => h12 ?_
    have e1 := hpmin y1 ((hL y1).2 ⟨hy1, hy1v⟩); have e2 := hqmax y1 ((hL y1).2 ⟨hy1, hy1v⟩)
    have e3 := hpmin y2 ((hL y2).2 ⟨hy2, hy2v⟩); have e4 := hqmax y2 ((hL y2).2 ⟨hy2, hy2v⟩)
    exact I.injg y1 y2 (by omega) (by omega) (by linarith)
  -- on the border the two orders are opposite
  have hopp : ∀ x y, (r x < m ∧ ∃ z, S.Adj x z ∧ m ≤ r z) → (r y < m ∧ ∃ z, S.Adj y z ∧ m ≤ r z) →
      g x < g y → f y < f x := by
    intro x y hx hy h
    rcases I.K1 y hy.1 hy.2 x hx.1 (by rintro rfl; exact lt_irrefl _ h) with h' | h'
    · exact h'
    · exact absurd h (lt_asymm h')
  have hfpq : f q < f p := hopp p q (hLB p hpL) (hLB q hqL) hpq
  obtain ⟨t, ht, ht'⟩ := exists_just_above g (g p)
  obtain ⟨t', hs, hs'⟩ := exists_just_above f (f q)
  have hgt : ∀ w, g w < t → g w ≤ g p := fun w h => not_lt.1 fun h' => lt_asymm h (ht' w h')
  have hft : ∀ w, f w < t' → f w ≤ f q := fun w h => not_lt.1 fun h' => lt_asymm h (hs' w h')
  have hgne : ∀ w, g w ≠ t := fun w h => absurd (ht' w (h ▸ ht)) (by simp [h])
  have hfne : ∀ w, f w ≠ t' := fun w h => absurd (hs' w (h ▸ hs)) (by simp [h])
  let g' : V → ℝ := fun w => if w = v then t else g w
  let f' : V → ℝ := fun w => if w = v then t' else f w
  have gv : g' v = t := by simp [g']
  have fv : f' v = t' := by simp [f']
  have gw : ∀ w, r w < m → g' w = g w := by
    intro w hw; have : w ≠ v := by rintro rfl; omega
    simp [g', this]
  have fw : ∀ w, r w < m → f' w = f w := by
    intro w hw; have : w ≠ v := by rintro rfl; omega
    simp [f', this]
  have split : ∀ w, r w < m + 1 → r w < m ∨ w = v := by
    intro w hw
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with h | h
    · exact Or.inl h
    · exact Or.inr (G.inj (h.trans hv.symm))
  have hdom : ∀ x, r x < m → t' < f x ∨ t < g x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h1 := hft x (lt_of_le_of_ne hcon.1 (hfne x))
    have h2 := hgt x (lt_of_le_of_ne hcon.2 (hgne x))
    by_cases hxp : x = p
    · subst hxp; linarith
    · rcases I.K1 p (hLB p hpL).1 (hLB p hpL).2 x hx hxp with h | h <;> linarith
  have hpa : g a ≤ g p := by
    by_cases h : p = a
    · rw [h]
    · exact (I.ga p (hLB p hpL).1 h).le
  have hqb : g q ≤ g b := by
    by_cases h : q = b
    · rw [h]
    · exact (I.gb q (hLB q hqL).1 h).le
  have hfqb : f b ≤ f q := by
    by_cases h : q = b
    · rw [h]
    · exact (I.fb q (hLB q hqL).1 h).le
  have hfpa : f p ≤ f a := by
    by_cases h : p = a
    · rw [h]
    · exact (I.fa p (hLB p hpL).1 h).le
  -- the facts that need `v ≠ c`
  have hno : v = c → ∀ y, m + 1 ≤ r y → False := by
    rintro rfl y hy
    have := G.topC y (by rintro rfl; omega); omega
  have F2 : v ≠ c → ∀ y y', S.T v y y' → y ∈ L → y' ∈ L → ∀ w, r w < m → (∃ y, S.Adj w y ∧ m ≤ r y) →
      ¬(g y < g w ∧ g w < g y') ∧ ¬(g y' < g w ∧ g w < g y) := by
    intro hvc y y' hT hy hy'
    refine I.K2 y y' v (S.cyc hT) (hLB y hy).1 (hLB y' hy').1 hv.ge ?_
    rintro ⟨rfl, rfl⟩; exact hvc (S.uniq (S.cyc hT) G.hT)
  have F3 : v ≠ c → ∀ w, r w < m → (∃ y, S.Adj w y ∧ m ≤ r y) → g p < g w → g w < g q → w ∈ L := by
    intro hvc w hw hwB h1 h2
    by_contra hwL
    have := G.arc hva hvb hvc (A := {y | y ∈ L ∧ g y < g w}) (fun y hy => (hL y).1 hy.1) (by
      intro y y' hT hy hy'
      have hyL := (hL y).2 ⟨T.adj hT, hy⟩
      have hyL' := (hL y').2 ⟨T.adj₃ hT, hy'⟩
      have hF := F2 hvc y y' hT hyL hyL' w hw hwB
      have n1 : g y ≠ g w := fun h => hwL (I.injg y w (hLB y hyL).1 hw h ▸ hyL)
      have n2 : g y' ≠ g w := fun h => hwL (I.injg y' w (hLB y' hyL').1 hw h ▸ hyL')
      constructor
      · rintro ⟨_, h⟩
        exact ⟨hyL', lt_of_le_of_ne (not_lt.1 fun h' => hF.1 ⟨h, h'⟩) n2⟩
      · rintro ⟨_, h⟩
        exact ⟨hyL, lt_of_le_of_ne (not_lt.1 fun h' => hF.2 ⟨h, h'⟩) n1⟩)
      ⟨p, hpL, h1⟩ hq.1 hq.2
    exact lt_asymm h2 this.2
  -- a middle element of `L` has both link neighbours in `L`
  have F4 : v ≠ c → ∀ y ∈ L, g p < g y → g y < g q → (∀ z, S.T v y z → z ∈ L) ∧ (∀ z, S.T v z y → z ∈ L) := by
    intro hvc y hy h1 h2
    have hs1 := G.s_one hva hvb hvc
    have hyv := ((hL y).1 hy).2
    -- a step inside `L` does not jump over `y`
    have hjump : ∀ u u', S.T v u u' → u ∈ L → u' ∈ L → ¬(g u < g y ∧ g y < g u') ∧ ¬(g u' < g y ∧ g y < g u) :=
      fun u u' hT hu hu' => F2 hvc u u' hT hu hu' y (hLB y hy).1 (hLB y hy).2
    have hcase : ∀ u ∈ L, u = y ∨ g u < g y ∨ g y < g u := by
      intro u hu
      rcases lt_trichotomy (g u) (g y) with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (I.injg u y (hLB u hu).1 (hLB y hy).1 h)
      · exact Or.inr (Or.inr h)
    have hhigh : ∀ z, S.Adj v z → z ∉ L → r v < r z := fun z hz h =>
      lt_of_le_of_ne (not_lt.1 fun h' => h ((hL z).2 ⟨hz, h'⟩)) (G.inj.ne hz.ne)
    have hlow : ∀ z, z ∈ L → r z < r v := fun z hz => ((hL z).1 hz).2
    constructor
    · intro z hz
      by_contra hzL
      have hz' := hhigh z (T.adj₃ hz) hzL
      have key : ∀ D : Set V, (∀ u ∈ D, u ∈ L ∧ u ≠ y) → D.Nonempty → (∃ w, S.Adj v w ∧ w ∉ D) →
          (∀ u u', S.T v u u' → u ∈ D → u' ∈ L → u' ≠ y → u' ∈ D) → ∃ u ∈ D, S.T v u y := by
        rintro D hD ⟨d, hd⟩ ⟨w, ⟨w', hw⟩, hwD⟩ hcl
        by_contra hcon; push Not at hcon
        obtain ⟨d', hd'⟩ := ((hL d).1 (hD d hd).1).1
        refine hwD (S.link v D ⟨d, d', hd, hd'⟩ (fun u u' hT hu => hcl u u' hT hu ?_ ?_) w w' hw)
        · by_contra h
          exact (hD u hu).2 (s_eq_one_uniq hs1 ⟨hT, hlow u (hD u hu).1, hhigh u' (T.adj₃ hT) h⟩ ⟨hz, hyv, hz'⟩).1
        · rintro rfl; exact hcon u hu hT
      obtain ⟨u, hu, hT⟩ := key {u | u ∈ L ∧ g u < g y} (fun u hu => ⟨hu.1, by rintro rfl; exact lt_irrefl _ hu.2⟩)
        ⟨p, hpL, h1⟩ ⟨q, hq.1, fun h => lt_asymm h.2 h2⟩ (fun u u' hT hu hu' hne =>
          ⟨hu', ((hcase u' hu').resolve_left hne).resolve_right fun h => (hjump u u' hT hu.1 hu').1 ⟨hu.2, h⟩⟩)
      obtain ⟨u', hu', hT'⟩ := key {u | u ∈ L ∧ g y < g u} (fun u hu => ⟨hu.1, by rintro rfl; exact lt_irrefl _ hu.2⟩)
        ⟨q, hqL, h2⟩ ⟨p, hp.1, fun h => lt_asymm h.2 h1⟩ (fun u u' hT hu hu' hne =>
          ⟨hu', ((hcase u' hu').resolve_left hne).resolve_left fun h => (hjump u u' hT hu.1 hu').2 ⟨h, hu.2⟩⟩)
      obtain rfl := uniq' hT hT'
      exact lt_asymm hu.2 hu'.2
    · intro z hz
      by_contra hzL
      have hz' := hhigh z (T.adj hz) hzL
      have hs1' : S.s (fun w => OrderDual.toDual (r w)) v = 1 := by rw [s_dual, ← s_eq_s' G.inj, hs1]
      have key : ∀ D : Set V, (∀ u ∈ D, u ∈ L ∧ u ≠ y) → D.Nonempty → (∃ w, S.Adj v w ∧ w ∉ D) →
          (∀ u u', S.T v u' u → u ∈ D → u' ∈ L → u' ≠ y → u' ∈ D) → ∃ u ∈ D, S.T v y u := by
        rintro D hD ⟨d, hd⟩ ⟨w, ⟨w', hw⟩, hwD⟩ hcl
        by_contra hcon; push Not at hcon
        obtain ⟨d', hd'⟩ := ((hL d).1 (hD d hd).1).1
        refine S.link v Dᶜ ⟨w, w', hwD, hw⟩ (fun u u' hT hu hu' => hu (hcl u' u hT hu' ?_ ?_)) d d' hd' hd
        · by_contra h
          exact (hD u' hu').2 (s_eq_one_uniq hs1' ⟨hT, OrderDual.toDual_lt_toDual.2 (hhigh u (T.adj hT) h),
            OrderDual.toDual_lt_toDual.2 (hlow u' (hD u' hu').1)⟩ ⟨hz, OrderDual.toDual_lt_toDual.2 hz',
            OrderDual.toDual_lt_toDual.2 hyv⟩).2
        · rintro rfl; exact hcon u' hu' hT
      obtain ⟨u, hu, hT⟩ := key {u | u ∈ L ∧ g u < g y} (fun u hu => ⟨hu.1, by rintro rfl; exact lt_irrefl _ hu.2⟩)
        ⟨p, hpL, h1⟩ ⟨q, hq.1, fun h => lt_asymm h.2 h2⟩ (fun u u' hT hu hu' hne =>
          ⟨hu', ((hcase u' hu').resolve_left hne).resolve_right fun h => (hjump u' u hT hu' hu.1).2 ⟨hu.2, h⟩⟩)
      obtain ⟨u', hu', hT'⟩ := key {u | u ∈ L ∧ g y < g u} (fun u hu => ⟨hu.1, by rintro rfl; exact lt_irrefl _ hu.2⟩)
        ⟨q, hqL, h2⟩ ⟨p, hp.1, fun h => lt_asymm h.2 h1⟩ (fun u u' hT hu hu' hne =>
          ⟨hu', ((hcase u' hu').resolve_left hne).resolve_left fun h => (hjump u' u hT hu' hu.1).1 ⟨h, hu.2⟩⟩)
      obtain rfl := S.uniq hT hT'
      exact lt_asymm hu.2 hu'.2
  have hextr : ∀ y ∈ L, y ≠ p → y ≠ q → g p < g y ∧ g y < g q := by
    intro y hy h1 h2
    exact ⟨lt_of_le_of_ne (hpmin y hy) fun h => h1 (I.injg _ _ (hLB y hy).1 (hLB p hpL).1 h.symm),
      lt_of_le_of_ne (hqmax y hy) fun h => h2 (I.injg _ _ (hLB y hy).1 (hLB q hqL).1 h)⟩
  have ha_ne : ∀ y, r y < m → g p < g y → y ≠ a := by rintro y _ h rfl; linarith
  have hb_ne : ∀ y, r y < m → g y < g q → y ≠ b := by rintro y _ h rfl; linarith
  -- a middle element of `L` leaves the border
  have F5 : ∀ y ∈ L, y ≠ p → y ≠ q → ∀ z, S.Adj y z → ¬ m + 1 ≤ r z := by
    intro y hy h1 h2 z hyz hz
    have hvc : v ≠ c := fun h => hno h z hz
    obtain ⟨e1, e2⟩ := hextr y hy h1 h2
    obtain ⟨⟨w, hw⟩, hyv⟩ := (hL y).1 hy
    obtain ⟨w', hw'⟩ := ((hL y).1 hy).1.pred
    have k := F4 hvc y hy e1 e2
    have := G.only_above (ha_ne y (hLB y hy).1 e1) (hb_ne y (hLB y hy).1 e2) hvc hyv hw hw'
      ((hL w).1 (k.1 w hw)).2 ((hL w').1 (k.2 w' hw')).2 hyz (by omega)
    subst this; omega
  -- where the border elements are
  have F6 : ∀ x, r x < m → (∃ y, S.Adj x y ∧ m + 1 ≤ r y) → g x ≤ g p ∨ g q ≤ g x := by
    rintro x hx ⟨y, hxy, hy⟩
    have hvc : v ≠ c := fun h => hno h y hy
    by_contra hcon
    push Not at hcon
    have hxL := F3 hvc x hx ⟨y, hxy, by omega⟩ hcon.1 hcon.2
    exact F5 x hxL (by rintro rfl; exact lt_irrefl _ hcon.1) (by rintro rfl; exact lt_irrefl _ hcon.2) y hxy hy
  refine ⟨f', g', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy h
    rcases split x hx with hx | rfl <;> rcases split y hy with hy | rfl
    · rw [fw x hx, fw y hy] at h; exact I.injf x y hx hy h
    · rw [fw x hx, fv] at h; exact absurd h (hfne x)
    · rw [fw y hy, fv] at h; exact absurd h.symm (hfne y)
    · rfl
  · intro x y hx hy h
    rcases split x hx with hx | rfl <;> rcases split y hy with hy | rfl
    · rw [gw x hx, gw y hy] at h; exact I.injg x y hx hy h
    · rw [gw x hx, gv] at h; exact absurd h (hgne x)
    · rw [gw y hy, gv] at h; exact absurd h.symm (hgne y)
    · rfl
  · intro x y hy hxy
    rcases split y hy with hy | rfl
    · rw [fw y hy, gw y hy, fw x (by omega), gw x (by omega)]; exact I.dom x y hy hxy
    · rw [fv, gv, fw x (by omega), gw x (by omega)]; exact hdom x (by omega)
  · intro x hx hxa
    rw [gw a (by omega)]
    rcases split x hx with hx | rfl
    · rw [gw x hx]; exact I.ga x hx hxa
    · rw [gv]; linarith
  · intro x hx hxb
    rw [gw b hm]
    rcases split x hx with hx | rfl
    · rw [gw x hx]; exact I.gb x hx hxb
    · rw [gv]; exact ht' b (by linarith)
  · intro x hx hxa
    rw [fw a (by omega)]
    rcases split x hx with hx | rfl
    · rw [fw x hx]; exact I.fa x hx hxa
    · rw [fv]; exact hs' a (by linarith)
  · intro x hx hxb
    rw [fw b hm]
    rcases split x hx with hx | rfl
    · rw [fw x hx]; exact I.fb x hx hxb
    · rw [fv]; linarith
  · -- K1
    intro x hx hxB u hu hux
    rcases split x hx with hx | rfl
    · have hxB' : ∃ y, S.Adj x y ∧ m ≤ r y := by obtain ⟨y, h1, h2⟩ := hxB; exact ⟨y, h1, by omega⟩
      rcases split u hu with hu | rfl
      · rw [fw x hx, gw x hx, fw u hu, gw u hu]; exact I.K1 x hx hxB' u hu hux
      · rw [fw x hx, gw x hx, fv, gv]
        rcases F6 x hx hxB with h | h
        · right; linarith
        · left
          rcases h.lt_or_eq with h | h
          · have := hopp q x (hLB q hqL) ⟨hx, hxB'⟩ h; linarith
          · rw [← I.injg q x (hLB q hqL).1 hx h]; exact hs
    · rcases split u hu with hu | rfl
      · rw [fv, gv, fw u hu, gw u hu]; exact hdom u hu
      · exact absurd rfl hux
  · -- K2
    intro x y z hT hx hy hz hne w hw hwB
    have hvc : v ≠ c := fun h => hno h z hz
    have hcm : m < r c := hv ▸ G.topC v hvc
    have hwB' : ∃ y, S.Adj w y ∧ m ≤ r y := by obtain ⟨y, h1, h2⟩ := hwB; exact ⟨y, h1, by omega⟩
    -- an old edge at `p` that `v` would separate has `v` on one of its sides
    have hside : ∀ y, r y < m → (∃ z, S.Adj y z ∧ m ≤ r z) → g p < g y →
        (∀ w, r w < m → (∃ y, S.Adj w y ∧ m ≤ r y) → ¬ (g p < g w ∧ g w < g y)) →
        S.T v p y ∨ S.T v y p := by
      intro y hy hyB hpy hbet
      by_contra hcon
      push Not at hcon
      have := G.arc hva hvb hvc (A := {p}) (by rintro u rfl; exact hp) (by
        intro u u' hT hu hu'
        have huL := (hL u).2 ⟨T.adj hT, hu⟩
        have huL' := (hL u').2 ⟨T.adj₃ hT, hu'⟩
        have hF := F2 hvc u u' hT huL huL' y hy hyB
        have aux : ∀ u' ∈ L, u' ≠ p → u' ≠ y → ¬ (g p < g y ∧ g y < g u') → False := by
          intro u' hu' h1 h2 h3
          have e1 : g p < g u' := lt_of_le_of_ne (hpmin u' hu')
            fun h => h1 (I.injg _ _ (hLB u' hu').1 (hLB p hpL).1 h.symm)
          have e2 := hbet u' (hLB u' hu').1 (hLB u' hu').2
          have e3 : g u' ≠ g y := fun h => h2 (I.injg _ _ (hLB u' hu').1 hy h)
          rcases lt_or_gt_of_ne e3 with h | h
          · exact e2 ⟨e1, h⟩
          · exact h3 ⟨hpy, h⟩
        constructor
        · intro h
          obtain rfl : u = p := h
          by_contra h1
          exact aux u' huL' h1 (by rintro rfl; exact hcon.1 hT) hF.1
        · intro h
          obtain rfl : u' = p := h
          by_contra h1
          exact aux u huL h1 (by rintro rfl; exact hcon.2 hT) hF.2) ⟨p, rfl⟩ hq.1 hq.2
      obtain rfl : q = p := this
      exact lt_irrefl _ hpq
    -- an edge other than `ab` cannot have both facets above
    have htwo : ∀ x y z z', S.T x y z → S.T y x z' → r x < m → r y < m → m ≤ r z → m ≤ r z' →
        r x < r y → y = b := by
      intro x y z z' h1 h2 hx hy hz hz' hxy
      by_contra hyb
      have hya : y ≠ a := by
        rintro rfl
        have := G.lowA x (S.irr h1); omega
      have hyc : y ≠ c := by rintro rfl; omega
      obtain ⟨u, u', huu, h3, h4, h5, h6⟩ := G.two y hya hyb
      have k := fun {t} h h' => s_two (x := t) G.inj (G.s_one hya hyb hyc) h2 (S.cyc h1) hxy
        (by omega) (by omega) h h'
      exact huu ((k h3 h5).trans (k h4 h6).symm)
    have hbad : ∀ y z z', S.T p y z → S.T y p z' → r y < m → m ≤ r z → m ≤ r z' → g p < g y → p = a ∧ y = b := by
      intro y z z' h1 h2 hy hz hz' hpy
      have hpm := (hLB p hpL).1
      have hpb : p ≠ b := by rintro rfl; linarith
      rcases lt_or_gt_of_ne (G.inj.ne (S.irr h1)) with h | h
      · have := htwo p y z z' h1 h2 hpm hy hz hz' h
        refine ⟨?_, this⟩
        by_contra hpa'
        have := G.lowB p hpa' hpb
        rw [htwo p y z z' h1 h2 hpm hy hz hz' h] at h; omega
      · exact absurd (htwo y p z' z h2 h1 hy hpm hz' hz h) hpb
    rcases split x hx with hx | rfl
    · rcases split y hy with hy | rfl
      · have hK := I.K2 x y z hT hx hy (by omega) hne
        rcases split w hw with hw | rfl
        · rw [gw x hx, gw y hy, gw w hw]; exact hK w hw hwB'
        · rw [gw x hx, gw y hy, gv]
          have hxB : ∃ z, S.Adj x z ∧ m ≤ r z := ⟨z, T.adj₃ hT, by omega⟩
          have hyB : ∃ z, S.Adj y z ∧ m ≤ r z := ⟨z, T.adj₂ hT, by omega⟩
          have hKp := hK p (hLB p hpL).1 (hLB p hpL).2
          constructor
          · rintro ⟨h1, h2⟩
            have h1' := hgt x h1
            have hxp : x = p := by
              refine I.injg _ _ hx (hLB p hpL).1 (le_antisymm h1' (not_lt.1 fun h => hKp.1 ⟨h, by linarith⟩))
            subst hxp
            rcases hside y hy hyB (by linarith) (fun w hw hwB => (hK w hw hwB).1) with h | h
            · have := S.uniq hT (S.cyc h); subst this; omega
            · exact hne (hbad y z _ hT (S.cyc h) hy (by omega) hv.ge (by linarith))
          · rintro ⟨h1, h2⟩
            have h1' := hgt y h1
            have hxp : y = p := by
              refine I.injg _ _ hy (hLB p hpL).1 (le_antisymm h1' (not_lt.1 fun h => hKp.2 ⟨h, by linarith⟩))
            subst hxp
            rcases hside x hx hxB (by linarith) (fun w hw hwB => (hK w hw hwB).2) with h | h
            · obtain ⟨h3, h4⟩ := hbad x _ z (S.cyc h) hT hx hv.ge (by omega) (by linarith)
              rw [h3, h4] at h; exact hvc (S.uniq (S.cyc h) G.hT)
            · have := S.uniq hT (S.cyc h); subst this; omega
      · -- `y = v`
        have hxL : x ∈ L := (hL x).2 ⟨(T.adj hT).symm, by omega⟩
        rw [gw x hx, gv]
        have hx' : x = p ∨ x = q := by
          by_contra hcon; push Not at hcon
          obtain ⟨e1, e2⟩ := hextr x hxL hcon.1 hcon.2
          have := ((hL z).1 ((F4 hvc x hxL e1 e2).2 z (S.cyc hT))).2; omega
        rcases split w hw with hw | rfl
        · rw [gw w hw]
          rcases hx' with rfl | rfl
          · exact ⟨fun h => by have := hgt w h.2; linarith, fun h => by linarith⟩
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · have := hgt w h.2; linarith
            · have := F6 w hw hwB
              rcases this with h' | h' <;> linarith
        · rw [gv]; exact ⟨fun h => lt_irrefl _ h.2, fun h => lt_irrefl _ h.1⟩
    · -- `x = v`
      have hy : r y < m := (split y hy).resolve_right (S.irr hT).symm
      have hyL : y ∈ L := (hL y).2 ⟨T.adj hT, by omega⟩
      rw [gw y hy, gv]
      have hy' : y = p ∨ y = q := by
        by_contra hcon; push Not at hcon
        obtain ⟨e1, e2⟩ := hextr y hyL hcon.1 hcon.2
        have := ((hL z).1 ((F4 hvc y hyL e1 e2).1 z hT)).2; omega
      rcases split w hw with hw | rfl
      · rw [gw w hw]
        rcases hy' with rfl | rfl
        · exact ⟨fun h => by linarith, fun h => by have := hgt w h.2; linarith⟩
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases F6 w hw hwB with h' | h' <;> linarith
          · have := hgt w h.2; linarith
      · rw [gv]; exact ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.2⟩
  · -- parents
    intro x y hxy hrxy hy hne
    have hx : r x < m := by omega
    rcases split y hy with hy | rfl
    · rw [fw y hy, gw y hy, fw x hx, gw x hx]
      rcases I.par x y hxy hrxy hy hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨h1, fun z hz => ?_⟩
        rw [fw z (by omega), gw z (by omega)]; exact h2 z hz
      · refine Or.inr (Or.inl ⟨h1, fun z hz => ?_⟩)
        rw [fw z (by omega), gw z (by omega)]; exact h2 z hz
      · refine Or.inr (Or.inr ⟨h1, fun z hz => ?_⟩)
        rcases split z hz with hz | rfl
        · rw [fw z hz, gw z hz]; exact h2 z hz
        · intros; omega
    · have hxL : x ∈ L := (hL x).2 ⟨hxy.symm, hrxy⟩
      rw [fv, gv, fw x hx, gw x hx]
      by_cases hxp : x = p
      · subst hxp
        refine Or.inl ⟨⟨hs' x hfpq, ht⟩, fun z hz h1 h2 => ?_⟩
        rw [fw z (by omega)] at h1 ⊢; rw [gw z (by omega)] at h2
        by_cases hzx : z = x
        · rw [hzx]
        · rcases I.K1 x hx (hLB x hxL).2 z (by omega) hzx with h | h
          · exact h.le
          · have := hgt z h2; linarith
      · by_cases hxq : x = q
        · subst hxq
          refine Or.inr (Or.inl ⟨⟨ht' x hpq, hs⟩, fun z hz h1 h2 => ?_⟩)
          rw [gw z (by omega)] at h1 ⊢; rw [fw z (by omega)] at h2
          by_cases hzx : z = x
          · rw [hzx]
          · rcases I.K1 x hx (hLB x hxL).2 z (by omega) hzx with h | h
            · have := hft z h2; linarith
            · exact h.le
        · obtain ⟨e1, e2⟩ := hextr x hxL hxp hxq
          refine Or.inr (Or.inr ⟨⟨hs' x (hopp x q (hLB x hxL) (hLB q hqL) e2), ht' x e1⟩, fun z hz h1 h2 h3 => ?_⟩)
          rcases split z hz with hz | rfl
          · rw [fw z hz] at h2; rw [gw z hz] at h3
            rcases I.K1 x hx (hLB x hxL).2 z hz (by rintro rfl; omega) with h | h <;> linarith
          · exact le_rfl

/-- `y` lies in the cone of colour `i` at `x`. -/
def Cone (ρ : Fin 3 → V → ℝ) (i : Fin 3) (x y : V) : Prop := ρ i x < ρ i y ∧ ∀ j, j ≠ i → ρ j y < ρ j x

/-- `y` is the parent of colour `i` of `x`. -/
def Par (ρ : Fin 3 → V → ℝ) (i : Fin 3) (x y : V) : Prop := Cone ρ i x y ∧ ∀ z, Cone ρ i x z → ρ i y ≤ ρ i z

/-- Section 3: the three orders, with `a 0, a 1, a 2` the outer corners. -/
structure Wood (S : Sphere V) (a : Fin 3 → V) (ρ : Fin 3 → V → ℝ) : Prop where
  outer : S.T (a 0) (a 1) (a 2)
  inj : ∀ i, Function.Injective (ρ i)
  top : ∀ i v, v ≠ a i → ρ i v < ρ i (a i)
  low : ∀ i j v, i ≠ j → (∀ k, v ≠ a k) → ρ j (a i) < ρ j v
  nodom : ∀ x y, x ≠ y → ∃ i, ρ i y < ρ i x
  edge : ∀ x y, S.Adj x y → (∀ i j, ¬(x = a i ∧ y = a j)) → ∃ i, Par ρ i x y ∨ Par ρ i y x

theorem Good.ins_all (G : Good S a b c r) : ∀ m, ∃ f g, Ins S a b r (r b + 1 + m) f g := by
  intro m
  induction m with
  | zero => exact G.ins_base
  | succ m ih =>
    obtain ⟨f, g, I⟩ := ih
    by_cases h : ∃ v, r v = r b + 1 + m
    · obtain ⟨v, hv⟩ := h
      exact G.ins_step (m := r b + 1 + m) (by omega) I hv
    · push Not at h
      have e : ∀ v, r v < r b + 1 + (m + 1) ↔ r v < r b + 1 + m := fun v => by have := h v; omega
      have e' : ∀ v, r b + 1 + (m + 1) ≤ r v ↔ r b + 1 + m ≤ r v := fun v => by have := h v; omega
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e, e']
      exacts [I.injf, I.injg, I.dom, I.ga, I.gb, I.fa, I.fb, I.K1, I.K2, I.par]

theorem exists_wood (a : Fin 3 → V) (hT : S.T (a 0) (a 1) (a 2)) : ∃ ρ, Wood S a ρ := by
  obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := exists_order hT
  have G : Good S (a 0) (a 1) (a 2) r := ⟨hT, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨f, g, I⟩ := G.ins_all (r (a 2))
  have hab := S.irr hT; have hbc := irr₂ hT; have hca := irr₃ hT
  have hlt : ∀ v, r v < r (a 1) + 1 + r (a 2) := by
    intro v
    by_cases h : v = a 2
    · rw [h]; omega
    · have := h4 v h; omega
  have dom : ∀ x y, r x < r y → f y < f x ∨ g y < g x := fun x y => I.dom x y (hlt y)
  have par := fun x y (h : S.Adj x y) (h' : r x < r y) => I.par x y h h' (hlt y)
  have ga := fun x => I.ga x (hlt x); have gb := fun x => I.gb x (hlt x)
  have fa := fun x => I.fa x (hlt x); have fb := fun x => I.fb x (hlt x)
  have hgc : ∀ v, v ≠ a 0 → v ≠ a 2 → g (a 2) < g v := by
    intro v hv0 hv2
    have hp := par _ _ (T.adj₃ hT) (h4 _ hca.symm) (fun h => hbc h.2.symm)
    have h0 := ga _ hca
    rcases hp with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · by_contra hcon
      have h' : g v < g (a 2) := lt_of_le_of_ne (not_lt.1 hcon) fun h => hv2 (I.injg _ _ (hlt _) (hlt _) h)
      rcases dom v _ (h4 v hv2) with h'' | h''
      · have := h v (h4 v hv2) h'' h'
        have := fa v hv0; linarith
      · linarith
    · linarith [h.1]
    · linarith [h.2]
  have hfc : ∀ v, v ≠ a 1 → v ≠ a 2 → f (a 2) < f v := by
    intro v hv1 hv2
    have hp := par _ _ (T.adj₂ hT) (h4 _ hbc) (fun h => hbc h.2.symm)
    have h0 := fb _ hbc.symm
    rcases hp with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · linarith [h.1]
    · by_contra hcon
      have h' : f v < f (a 2) := lt_of_le_of_ne (not_lt.1 hcon) fun h => hv2 (I.injf _ _ (hlt _) (hlt _) h)
      rcases dom v _ (h4 v hv2) with h'' | h''
      · linarith
      · have := h v (h4 v hv2) h'' h'
        have := gb v hv1; linarith
    · linarith [h.1]
  refine ⟨![f, g, fun v => (r v : ℝ)], hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact fun x y h => I.injf x y (hlt x) (hlt y) h
    · exact fun x y h => I.injg x y (hlt x) (hlt y) h
    · exact fun x y h => h1 (by simpa using h)
  · intro i v; fin_cases i
    · exact fa v
    · exact gb v
    · intro h; simpa using h4 v h
  · intro i j v hij hv
    have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact ga v v0
    · exact h2 v v0
    · exact fb v v1
    · exact h3 v v0 v1
    · exact hfc v v1 v2
    · exact hgc v v0 v2
  · intro x y hxy
    rcases lt_or_gt_of_ne (h1.ne hxy) with h | h
    · rcases dom x y h with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    · exact ⟨2, by simpa using h⟩
  · have key : ∀ x y, S.Adj x y → r x < r y → (∀ i j, ¬(x = a i ∧ y = a j)) →
        ∃ i, Par ![f, g, fun v => (r v : ℝ)] i x y ∨ Par ![f, g, fun v => (r v : ℝ)] i y x := by
      intro x y hxy hr hn
      have cone0 : ∀ u w, Cone ![f, g, fun v => (r v : ℝ)] 0 u w ↔ f u < f w ∧ g w < g u ∧ r w < r u := by
        intro u w; simp [Cone, Fin.forall_fin_succ]
      have cone1 : ∀ u w, Cone ![f, g, fun v => (r v : ℝ)] 1 u w ↔ g u < g w ∧ f w < f u ∧ r w < r u := by
        intro u w; simp [Cone, Fin.forall_fin_succ]
      have cone2 : ∀ u w, Cone ![f, g, fun v => (r v : ℝ)] 2 u w ↔ r u < r w ∧ f w < f u ∧ g w < g u := by
        intro u w; simp [Cone, Fin.forall_fin_succ]
      rcases par x y hxy hr (hn 0 1) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨0, Or.inr ⟨(cone0 _ _).2 ⟨h.1, h.2, hr⟩, fun z hz => by
          obtain ⟨z1, z2, z3⟩ := (cone0 _ _).1 hz; exact h' z z3 z1 z2⟩⟩
      · exact ⟨1, Or.inr ⟨(cone1 _ _).2 ⟨h.1, h.2, hr⟩, fun z hz => by
          obtain ⟨z1, z2, z3⟩ := (cone1 _ _).1 hz; exact h' z z3 z1 z2⟩⟩
      · exact ⟨2, Or.inl ⟨(cone2 _ _).2 ⟨hr, h.1, h.2⟩, fun z hz => by
          obtain ⟨z1, z2, z3⟩ := (cone2 _ _).1 hz
          have := h' z (hlt z) z1 z2 z3
          simpa using this⟩⟩
    intro x y hxy hn
    rcases lt_or_gt_of_ne (h1.ne hxy.ne) with h | h
    · exact key x y hxy h hn
    · obtain ⟨i, hi⟩ := key y x hxy.symm h (fun i j h => hn j i ⟨h.2, h.1⟩)
      exact ⟨i, hi.symm⟩

end Sphere

end PolyhedraGrid
