import conjectures.steinitz_polynomial_grid.Sphere

/-! Section 2 of `PROOF.md`: a good order of the corners. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] (S : Sphere V)

/-- `A` is connected. -/
def Conn (A : Set V) : Prop :=
  ∀ B ⊆ A, B.Nonempty → (∀ x ∈ B, ∀ y ∈ A, S.Adj x y → y ∈ B) → A ⊆ B

variable {S}

/-- a set closed under neighbours is everything -/
theorem all_of_closed {A : Set V} (h0 : A.Nonempty) (h : ∀ x ∈ A, ∀ y, S.Adj x y → y ∈ A) (x : V) : x ∈ A :=
  S.conn A h0 (fun x y _ hT hx => h x hx y (T.adj hT)) x

/-- the link of `x` without one corner `p` is connected -/
theorem link_minus {x p : V} {B : Set V}
    (h : ∀ y z, S.T x y z → y ≠ p → z ≠ p → (y ∈ B ↔ z ∈ B)) {y0 : V} (hy0 : S.Adj x y0) (hy0p : y0 ≠ p)
    (hy0B : y0 ∈ B) {y : V} (hy : S.Adj x y) (hyp : y ≠ p) : y ∈ B := by
  obtain ⟨z, hz⟩ := hy; obtain ⟨z0, hz0⟩ := hy0
  by_cases hp : ∃ q, S.T x p q ∧ q ∉ B
  · obtain ⟨q, hq, hqB⟩ := hp
    have := S.link x {y | y ∉ B ∨ y = p} ⟨p, q, Or.inr rfl, hq⟩ (by
      rintro a b hab (ha | rfl)
      · by_cases hb : b = p
        · exact Or.inr hb
        · by_cases hap : a = p
          · subst hap; exact Or.inl (S.uniq hq hab ▸ hqB)
          · exact Or.inl fun h' => ha ((h a b hab hap hb).2 h')
      · exact Or.inl (S.uniq hq hab ▸ hqB)) y0 z0 hz0
    rcases this with h' | h'
    · exact absurd hy0B h'
    · exact absurd h' hy0p
  · push Not at hp
    have := S.link x {y | y ∈ B ∨ y = p} ⟨y0, z0, Or.inl hy0B, hz0⟩ (by
      rintro a b hab (ha | rfl)
      · by_cases hb : b = p
        · exact Or.inr hb
        · by_cases hap : a = p
          · subst hap; exact Or.inl (hp b hab)
          · exact Or.inl ((h a b hab hap hb).1 ha)
      · exact Or.inl (hp b hab)) y z hz
    exact this.resolve_right hyp

theorem conn_compl_pair {a b : V} (hab : S.Adj a b) : S.Conn ({a, b} : Set V)ᶜ := by
  intro B hB hne hcl
  have hBa : a ∉ B := fun h => hB h (by simp)
  have hBb : b ∉ B := fun h => hB h (by simp)
  have hcl' : ∀ x ∈ B, ∀ y, S.Adj x y → y ≠ a → y ≠ b → y ∈ B := fun x hx y hxy h1 h2 =>
    hcl x hx y (by simp [h1, h2]) hxy
  have step : ∀ a b, S.Adj a b → a ∉ B → b ∉ B →
      (∀ x ∈ B, ∀ y, S.Adj x y → y ≠ a → y ≠ b → y ∈ B) → (∃ y ∈ B, S.Adj a y) →
      ∀ y, S.Adj a y → y ≠ b → y ∈ B := by
    rintro a b _ ha hb hc ⟨y0, hy0, hay0⟩ y hy hyb
    refine link_minus (p := b) ?_ hay0 (by rintro rfl; exact hb hy0) hy0 hy hyb
    intro u v huv hu hv
    exact ⟨fun h => hc u h v (T.adj₂ huv) (irr₃ huv) hv,
      fun h => hc v h u (T.adj₂ huv).symm (S.irr huv).symm hu⟩
  have trans : ∀ a b, S.Adj a b → (∀ y, S.Adj a y → y ≠ b → y ∈ B) → ∃ y ∈ B, S.Adj b y := by
    intro a b h1 h2
    obtain ⟨q, hq⟩ := h1
    exact ⟨q, h2 q (T.adj₃ hq) (irr₂ hq).symm, T.adj₂ hq⟩
  have hcl'' : ∀ x ∈ B, ∀ y, S.Adj x y → y ≠ b → y ≠ a → y ∈ B := fun x hx y hxy h1 h2 =>
    hcl' x hx y hxy h2 h1
  have both : (∃ y ∈ B, S.Adj a y) ∧ (∃ y ∈ B, S.Adj b y) := by
    have : (∃ y ∈ B, S.Adj a y) ∨ (∃ y ∈ B, S.Adj b y) := by
      by_contra hcon
      push Not at hcon
      refine hBa (all_of_closed hne (fun x hx y hxy => hcl' x hx y hxy ?_ ?_) a)
      · rintro rfl; exact hcon.1 x hx hxy.symm
      · rintro rfl; exact hcon.2 x hx hxy.symm
    rcases this with h | h
    · exact ⟨h, trans a b hab (step a b hab hBa hBb hcl' h)⟩
    · exact ⟨trans b a hab.symm (step b a hab.symm hBb hBa hcl'' h), h⟩
  have h1 := step a b hab hBa hBb hcl' both.1
  have h2 := step b a hab.symm hBb hBa hcl'' both.2
  intro x hx
  have := all_of_closed (S := S) (A := B ∪ {a, b}) (hne.mono Set.subset_union_left) (by
    rintro x (hx | rfl | rfl) y hxy
    · by_cases ha : y = a
      · simp [ha]
      · by_cases hb : y = b
        · simp [hb]
        · exact Or.inl (hcl' x hx y hxy ha hb)
    · by_cases hb : y = b
      · simp [hb]
      · exact Or.inl (h1 y hxy hb)
    · by_cases hb : y = a
      · simp [hb]
      · exact Or.inl (h2 y hxy hb)) x
  exact this.resolve_right hx

/-- two different neighbours in `U` -/
def Two (S : Sphere V) (U : Set V) (k : V) : Prop :=
  ∃ u ∈ U, ∃ u' ∈ U, u ≠ u' ∧ S.Adj k u ∧ S.Adj k u'

/-- step (a) of section 2 -/
theorem exists_two {U K : Set V} {z a b : V} (hK : K.Nonempty) (hKU : ∀ k ∈ K, k ∉ U) (hz : z ∉ U)
    (hN : ∀ k ∈ K, ∀ y, S.Adj k y → y ∈ K ∨ y ∈ U ∨ y = z) (hU : S.Conn U) (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) : ∃ k ∈ K, S.Two U k := by
  by_contra hcon
  have hone : ∀ k ∈ K, ∀ u ∈ U, ∀ u' ∈ U, S.Adj k u → S.Adj k u' → u = u' := by
    intro k hk u hu u' hu' h h'
    by_contra hne; exact hcon ⟨k, hk, u, hu, u', hu', hne, h, h'⟩
  by_cases h1 : ∃ k ∈ K, ∃ u ∈ U, S.Adj k u
  · obtain ⟨k, hk, u, hu, hku⟩ := h1
    have hall : ∀ y, S.Adj u y → y ≠ z → y ∈ K := by
      intro y hy hyz
      refine link_minus (p := z) ?_ hku.symm (fun h => ?_) hk hy hyz
      · intro y y' hT hy hy'
        constructor
        · intro h
          rcases hN y h y' (T.adj₂ hT) with h' | h' | h'
          · exact h'
          · exact absurd (hone y h u hu y' h' (T.adj hT).symm (T.adj₂ hT)) (irr₃ hT).symm
          · exact absurd h' hy'
        · intro h
          rcases hN y' h y (T.adj₂ hT).symm with h' | h' | h'
          · exact h'
          · exact absurd (hone y' h u hu y h' (T.adj₃ hT).symm (T.adj₂ hT).symm) (S.irr hT)
          · exact absurd h' hy
      · subst h
        -- `z ∈ K`: then all neighbours of `u` lie in `K`; handled by the closed set below
        exact hcon ⟨k, hk, by
          exfalso
          have hcl := S.link u K ⟨k, _, hk, hku.symm.choose_spec⟩ (fun y y' hT h => by
            rcases hN y h y' (T.adj₂ hT) with h' | h' | h'
            · exact h'
            · exact absurd (hone y h u hu y' h' (T.adj hT).symm (T.adj₂ hT)) (irr₃ hT).symm
            · exact h' ▸ hk)
          have := hU {u} (by simpa using hu) ⟨u, rfl⟩ (fun x hx y' hyU hxy => by
            obtain rfl : x = u := hx
            obtain ⟨w, hw⟩ := hxy
            exact absurd hyU (hKU y' (hcl y' w hw)))
          exact hab ((this ha).trans (this hb).symm)⟩
    have := hU {u} (by simpa using hu) ⟨u, rfl⟩ (fun x hx y hy hxy => by
      obtain rfl : x = u := hx
      have hyz : y ≠ z := by rintro rfl; exact hz hy
      exact absurd hy (hKU y (hall y hxy hyz)))
    exact hab ((this ha).trans (this hb).symm)
  · push Not at h1
    have hN' : ∀ k ∈ K, ∀ y, S.Adj k y → y ∈ K ∨ y = z := by
      intro k hk y hy
      rcases hN k hk y hy with h | h | h
      · exact Or.inl h
      · exact absurd hy (h1 k hk y h)
      · exact Or.inr h
    by_cases h2 : ∃ k ∈ K, S.Adj z k
    · obtain ⟨k, hk, w, hw⟩ := h2
      have hcl := S.link z K ⟨k, w, hk, hw⟩ (fun y y' hT h =>
        (hN' y h y' (T.adj₂ hT)).resolve_right (irr₃ hT))
      have := all_of_closed (S := S) (A := K ∪ {z}) (hK.mono Set.subset_union_left) (by
        rintro x (hx | rfl) y hxy
        · exact hN' x hx y hxy
        · obtain ⟨w, hw⟩ := hxy; exact Or.inl (hcl y w hw)) a
      rcases this with h | h
      · exact hKU a h ha
      · exact hz (h ▸ ha)
    · push Not at h2
      exact hKU a (all_of_closed hK (fun x hx y hxy => (hN' x hx y hxy).resolve_right (by
        rintro rfl; exact h2 x hx hxy.symm)) a) ha

/-- step (b) of section 2 -/
theorem exists_next {U : Set V} {a b c : V} (hU : S.Conn U) (hR : S.Conn Uᶜ) (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) (hc : c ∉ U) (hw : ∃ w, w ∉ U ∧ w ≠ c) :
    ∃ z, z ∉ U ∧ z ≠ c ∧ S.Two U z ∧ S.Conn (insert z U)ᶜ := by
  by_contra hcon
  push Not at hcon
  -- bad pairs
  let Bad : V → Set V → Prop := fun z K => z ∉ U ∧ S.Two U z ∧ K.Nonempty ∧ (∀ k ∈ K, k ∉ U ∧ k ≠ z) ∧ c ∉ K ∧
    ∀ k ∈ K, ∀ y, S.Adj k y → y ∉ U → y ≠ z → y ∈ K
  -- a disconnection
  have hdis : ∀ z, z ∉ U → z ≠ c → S.Two U z → ∃ B : Set V, B.Nonempty ∧ (∀ k ∈ B, k ∉ U ∧ k ≠ z) ∧
      (∀ k ∈ B, ∀ y, S.Adj k y → y ∉ U → y ≠ z → y ∈ B) ∧ ∃ w, w ∉ U ∧ w ≠ z ∧ w ∉ B := by
    intro z hz hzc h2
    have := hcon z hz hzc h2
    unfold Conn at this
    push Not at this
    obtain ⟨B, hB, hne, hcl, hn⟩ := this
    obtain ⟨w, hw, hwB⟩ := Set.not_subset.1 hn
    have e : ∀ y, y ∈ (insert z U)ᶜ ↔ y ∉ U ∧ y ≠ z := by intro y; simp [not_or]; tauto
    exact ⟨B, hne, fun k hk => (e k).1 (hB hk), fun k hk y hky h1 h2 => hcl k hk y ((e y).2 ⟨h1, h2⟩) hky,
      w, ((e w).1 hw).1, ((e w).1 hw).2, hwB⟩
  -- the other side of a disconnection
  have hother : ∀ z (B : Set V), (∀ k ∈ B, ∀ y, S.Adj k y → y ∉ U → y ≠ z → y ∈ B) →
      (∀ k ∈ B, k ∉ U ∧ k ≠ z) → ∀ k ∈ {y | y ∉ U ∧ y ≠ z ∧ y ∉ B}, ∀ y, S.Adj k y → y ∉ U → y ≠ z →
        y ∈ {y | y ∉ U ∧ y ≠ z ∧ y ∉ B} := by
    intro z B h1 _ k hk y hky hy hyz
    exact ⟨hy, hyz, fun h => hk.2.2 (h1 y h k hky.symm hk.1 hk.2.1)⟩
  have hex : ∃ n z K, Bad z K ∧ K.ncard = n := by
    obtain ⟨z, hz, h2⟩ := exists_two (S := S) (U := U) (K := Uᶜ) (z := c) ⟨c, hc⟩ (fun k hk => hk) hc
      (fun k _ y _ => (_root_.em (y ∈ U)).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)) hU ha hb hab
    by_cases hzc : z = c
    · subst hzc
      obtain ⟨w, hw, hwz⟩ := hw
      exact ⟨_, z, {y | y ∉ U ∧ y ≠ z}, ⟨hz, h2, ⟨w, hw, hwz⟩, fun k hk => hk, fun h => h.2 rfl,
        fun k _ y _ h1 h2 => ⟨h1, h2⟩⟩, rfl⟩
    · obtain ⟨B, hne, hB, hcl, w, hw, hwz, hwB⟩ := hdis z hz hzc h2
      by_cases hcB : c ∈ B
      · exact ⟨_, z, {y | y ∉ U ∧ y ≠ z ∧ y ∉ B}, ⟨hz, h2, ⟨w, hw, hwz, hwB⟩, fun k hk => ⟨hk.1, hk.2.1⟩,
          fun h => h.2.2 hcB, hother z B hcl hB⟩, rfl⟩
      · exact ⟨_, z, B, ⟨hz, h2, hne, hB, hcB, hcl⟩, rfl⟩
  obtain ⟨z, K, ⟨hz, h2, hne, hKz, hcK, hcl⟩, hn⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  obtain ⟨z', hz'K, h2'⟩ := exists_two (S := S) (U := U) (K := K) (z := z) hne (fun k hk => (hKz k hk).1) hz
    (fun k hk y hky => by
      by_cases h : y ∈ U
      · exact Or.inr (Or.inl h)
      · by_cases h' : y = z
        · exact Or.inr (Or.inr h')
        · exact Or.inl (hcl k hk y hky h h')) hU ha hb hab
  have hz'c : z' ≠ c := by rintro rfl; exact hcK hz'K
  have hz' := (hKz z' hz'K).1
  -- a closed part `A` that misses `z`
  obtain ⟨A, hAne, hA, hAcl, hzA⟩ : ∃ A : Set V, A.Nonempty ∧ (∀ k ∈ A, k ∉ U ∧ k ≠ z') ∧
      (∀ k ∈ A, ∀ y, S.Adj k y → y ∉ U → y ≠ z' → y ∈ A) ∧ z ∉ A := by
    obtain ⟨B, hne, hB, hcl, w, hw, hwz, hwB⟩ := hdis z' hz' hz'c h2'
    by_cases hzB : z ∈ B
    · exact ⟨{y | y ∉ U ∧ y ≠ z' ∧ y ∉ B}, ⟨w, hw, hwz, hwB⟩, fun k hk => ⟨hk.1, hk.2.1⟩,
        hother z' B hcl hB, fun h => h.2.2 hzB⟩
    · exact ⟨B, hne, hB, hcl, hzB⟩
  have hdisj : ∀ x ∈ A, x ∉ K := by
    intro x hxA hxK
    refine hmin (A ∩ K).ncard ?_ ⟨z', A ∩ K, ⟨hz', h2', ⟨x, hxA, hxK⟩, fun k hk => hA k hk.1,
      fun h => hcK h.2, fun k hk y hky hy hyz => ⟨hAcl k hk.1 y hky hy hyz, ?_⟩⟩, rfl⟩
    · rw [← hn]
      exact Set.ncard_lt_ncard ⟨Set.inter_subset_right, fun h => (hA z' (h hz'K).1).2 rfl⟩ (Set.toFinite _)
    · exact hcl k hk.2 y hky hy (by rintro rfl; exact hzA (hAcl k hk.1 _ hky hy hyz))
  have := hR A (fun x hx => (hA x hx).1) hAne (fun x hx y hy hxy => by
    refine hAcl x hx y hxy hy ?_
    rintro rfl
    exact hdisj x hx (hcl y hz'K x hxy.symm (hA x hx).1 (by rintro rfl; exact hzA hx)))
  exact (hA z' (this hz')).2 rfl

theorem exists_order_aux {a b c : V} (hT : S.T a b c) : ∀ (n : ℕ) (U : Set V), Uᶜ.ncard = n → a ∈ U → b ∈ U →
    c ∉ U → S.Conn U → S.Conn Uᶜ → ∃ r : V → ℕ, Set.InjOn r Uᶜ ∧ (∀ v, v ∉ U → v ≠ c → r v < r c) ∧
      (∀ v, v ∉ U → ∃ y y', y ≠ y' ∧ S.Adj v y ∧ S.Adj v y' ∧ (y ∈ U ∨ r y < r v) ∧ (y' ∈ U ∨ r y' < r v)) ∧
      (∀ v, v ∉ U → v ≠ c → ∃ y, y ∉ U ∧ S.Adj v y ∧ r v < r y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn ha hb hc hU hR
  by_cases hw : ∃ w, w ∉ U ∧ w ≠ c
  · obtain ⟨z, hz, hzc, ⟨u, hu, u', hu', huu, h1, h2⟩, hR'⟩ := exists_next hU hR ha hb (S.irr hT) hc hw
    have hU' : S.Conn (insert z U) := by
      intro B hB hne hcl
      have hUB : U ⊆ B := by
        have : (B ∩ U).Nonempty := by
          obtain ⟨x, hx⟩ := hne
          rcases hB hx with rfl | h
          · exact ⟨u, hcl x hx u (Or.inr hu) h1, hu⟩
          · exact ⟨x, hx, h⟩
        exact fun x hx => (hU (B ∩ U) Set.inter_subset_right this
          (fun x hx y hy hxy => ⟨hcl x hx.1 y (Or.inr hy) hxy, hy⟩) hx).1
      rintro x (rfl | hx)
      · exact hcl u (hUB hu) x (Or.inl rfl) h1.symm
      · exact hUB hx
    have hlt : (insert z U)ᶜ.ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨fun x hx h => hx (Or.inr h), fun h => (h hz) (Or.inl rfl)⟩ (Set.toFinite _)
    obtain ⟨r, r1, r2, r3, r4⟩ := ih _ hlt (insert z U) rfl (Or.inr ha) (Or.inr hb)
      (by rintro (h | h); exacts [hzc h.symm, hc h]) hU' hR'
    have e : ∀ v, v ∉ U → v ≠ z → v ∉ insert z U := by rintro v h1 h2 (h | h); exacts [h2 h, h1 h]
    refine ⟨fun v => if v = z then 0 else r v + 1, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy h
      by_cases hxz : x = z <;> by_cases hyz : y = z <;> simp only [hxz, hyz, ite_true, ite_false] at h ⊢
      · omega
      · omega
      · exact r1 (e x hx hxz) (e y hy hyz) (by omega)
    · intro v hv hvc
      by_cases hvz : v = z
      · simp [hvz, hzc.symm]
      · simp only [hvz, hzc.symm, ite_false]; have := r2 v (e v hv hvz) hvc; omega
    · intro v hv
      by_cases hvz : v = z
      · subst hvz; exact ⟨u, u', huu, h1, h2, Or.inl hu, Or.inl hu'⟩
      · obtain ⟨y, y', h1, h2, h3, h4, h5⟩ := r3 v (e v hv hvz)
        have aux : ∀ y, (y ∈ insert z U ∨ r y < r v) →
            (y ∈ U ∨ (if y = z then 0 else r y + 1) < (if v = z then 0 else r v + 1)) := by
          intro y hy
          by_cases hyz : y = z
          · right; simp [hyz, hvz]
          · rcases hy with (h | h) | h
            · exact absurd h hyz
            · exact Or.inl h
            · right; simp only [hyz, hvz, ite_false]; omega
        exact ⟨y, y', h1, h2, h3, aux y h4, aux y' h5⟩
    · intro v hv hvc
      by_cases hvz : v = z
      · subst hvz
        by_contra hno
        push Not at hno
        have := hR {v} (by simpa using hv) ⟨v, rfl⟩ (fun x hx y hy hxy => by
          obtain rfl : x = v := hx
          by_contra hyx
          have := hno y hy hxy
          rw [if_neg (show y ≠ x from hyx), if_pos rfl] at this; omega)
        exact hzc (this hc).symm
      · obtain ⟨y, hy, hvy, hlt⟩ := r4 v (e v hv hvz) hvc
        have hyz : y ≠ z := by rintro rfl; exact hy (Or.inl rfl)
        refine ⟨y, fun h => hy (Or.inr h), hvy, ?_⟩
        simp only [hyz, hvz, ite_false]; omega
  · push Not at hw
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy _; rw [hw x hx, hw y hy]
    · intro v hv hvc; exact absurd (hw v hv) hvc
    · intro v hv; rw [hw v hv]
      exact ⟨a, b, S.irr hT, (T.adj₃ hT).symm, (T.adj₂ hT).symm, Or.inl ha, Or.inl hb⟩
    · intro v hv hvc; exact absurd (hw v hv) hvc

/-- Section 2: the good order. -/
theorem exists_order {a b c : V} (hT : S.T a b c) : ∃ r : V → ℕ, Function.Injective r ∧
    (∀ v, v ≠ a → r a < r v) ∧ (∀ v, v ≠ a → v ≠ b → r b < r v) ∧ (∀ v, v ≠ c → r v < r c) ∧
    (∀ v, v ≠ a → v ≠ b → ∃ y y', y ≠ y' ∧ S.Adj v y ∧ S.Adj v y' ∧ r y < r v ∧ r y' < r v) ∧
    (∀ v, v ≠ c → ∃ y, S.Adj v y ∧ r v < r y) := by
  have hab := S.irr hT; have hbc := irr₂ hT; have hca := irr₃ hT
  have hU : S.Conn ({a, b} : Set V) := by
    intro B hB hne hcl
    obtain ⟨x, hx⟩ := hne
    rcases hB hx with rfl | rfl
    · rintro y (rfl | rfl)
      · exact hx
      · exact hcl x hx y (by simp) (T.adj hT)
    · rintro y (rfl | rfl)
      · exact hcl x hx y (by simp) (T.adj hT).symm
      · exact hx
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_order_aux hT _ {a, b} rfl (by simp) (by simp)
    (by simp [hca, hbc.symm]) hU (conn_compl_pair (T.adj hT))
  have e : ∀ v, v ≠ a → v ≠ b → v ∉ ({a, b} : Set V) := by intro v h1 h2; simp [h1, h2]
  let q : V → ℕ := fun v => if v = a then 0 else if v = b then 1 else r v + 2
  have qa : q a = 0 := by simp [q]
  have qb : q b = 1 := by simp [q, hab.symm]
  have qv : ∀ v, v ≠ a → v ≠ b → q v = r v + 2 := by intro v h1 h2; simp [q, h1, h2]
  refine ⟨q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    by_cases hxa : x = a
    · by_cases hya : y = a
      · rw [hxa, hya]
      · by_cases hyb : y = b
        · rw [hxa, hyb, qa, qb] at h; omega
        · rw [hxa, qa, qv y hya hyb] at h; omega
    · by_cases hxb : x = b
      · by_cases hya : y = a
        · rw [hxb, hya, qa, qb] at h; omega
        · by_cases hyb : y = b
          · rw [hxb, hyb]
          · rw [hxb, qb, qv y hya hyb] at h; omega
      · rw [qv x hxa hxb] at h
        by_cases hya : y = a
        · rw [hya, qa] at h; omega
        · by_cases hyb : y = b
          · rw [hyb, qb] at h; omega
          · rw [qv y hya hyb] at h
            exact r1 (e x hxa hxb) (e y hya hyb) (by omega)
  · intro v hv
    by_cases hvb : v = b
    · rw [hvb, qa, qb]; omega
    · rw [qa, qv v hv hvb]; omega
  · intro v h1 h2; rw [qb, qv v h1 h2]; omega
  · intro v hv
    rw [qv c hca hbc.symm]
    by_cases hva : v = a
    · rw [hva, qa]; omega
    · by_cases hvb : v = b
      · rw [hvb, qb]; omega
      · rw [qv v hva hvb]; have := r2 v (e v hva hvb) hv; omega
  · intro v h1 h2
    obtain ⟨y, y', h3, h4, h5, h6, h7⟩ := r3 v (e v h1 h2)
    have aux : ∀ y, (y ∈ ({a, b} : Set V) ∨ r y < r v) → q y < q v := by
      intro y hy
      rw [qv v h1 h2]
      by_cases hya : y = a
      · rw [hya, qa]; omega
      · by_cases hyb : y = b
        · rw [hyb, qb]; omega
        · rw [qv y hya hyb]
          have := hy.resolve_left (e y hya hyb); omega
    exact ⟨y, y', h3, h4, h5, aux y h6, aux y' h7⟩
  · intro v hv
    by_cases hva : v = a
    · exact ⟨b, hva ▸ T.adj hT, by rw [hva, qa, qb]; omega⟩
    · by_cases hvb : v = b
      · exact ⟨c, hvb ▸ T.adj₂ hT, by rw [hvb, qb, qv c hca hbc.symm]; omega⟩
      · obtain ⟨y, hy, h1, h2⟩ := r4 v (e v hva hvb) hv
        have h3 : y ≠ a := by rintro rfl; simp at hy
        have h4 : y ≠ b := by rintro rfl; simp at hy
        exact ⟨y, h1, by rw [qv v hva hvb, qv y h3 h4]; omega⟩

end Sphere

end PolyhedraGrid
