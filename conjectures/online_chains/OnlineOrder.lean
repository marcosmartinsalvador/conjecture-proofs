import conjectures.online_chains.Game

/-! One level of the on-line algorithm: antichains of size `n` in an order of width `n`, and how a
new antichain is put between two neighbours of the list. -/

namespace OnlineChains
namespace Online
open Finset
open scoped Classical

section order
variable {E : Type*} [PartialOrder E]

/-- No two different elements of `s` are comparable. -/
def AC (s : Finset E) : Prop := ∀ a ∈ s, ∀ b ∈ s, a ≤ b → a = b

/-- Antichains inside `T` have at most `i` elements. -/
def Width (T : Set E) (i : ℕ) : Prop := ∀ s : Finset E, (∀ a ∈ s, a ∈ T) → AC s → s.card ≤ i

theorem Width.mono {T T' : Set E} {i j : ℕ} (h : Width T i) (hT : T' ⊆ T) (hij : i ≤ j) :
    Width T' j := fun s hs as => (h s (fun a ha => hT (hs a ha)) as).trans hij

noncomputable def maxs (s : Finset E) : Finset E := {a ∈ s | ∀ b ∈ s, a ≤ b → a = b}
noncomputable def mins (s : Finset E) : Finset E := {a ∈ s | ∀ b ∈ s, b ≤ a → a = b}

theorem mem_maxs {s : Finset E} {a : E} : a ∈ maxs s ↔ a ∈ s ∧ ∀ b ∈ s, a ≤ b → a = b := by
  simp [maxs]

theorem mem_mins {s : Finset E} {a : E} : a ∈ mins s ↔ a ∈ s ∧ ∀ b ∈ s, b ≤ a → a = b := by
  simp [mins]

theorem AC_maxs (s : Finset E) : AC (maxs s) := fun _ ha b hb h =>
  (mem_maxs.1 ha).2 b (mem_maxs.1 hb).1 h

theorem AC_mins (s : Finset E) : AC (mins s) := fun a ha _ hb h =>
  ((mem_mins.1 hb).2 a (mem_mins.1 ha).1 h).symm

theorem card_maxs_mins {T : Set E} {i : ℕ} (hT : Width T i) {A B : Finset E}
    (hA : ∀ a ∈ A, a ∈ T) (hB : ∀ a ∈ B, a ∈ T) (aA : AC A) (aB : AC B) (cA : A.card = i)
    (cB : B.card = i) : (maxs (A ∪ B)).card = i ∧ (mins (A ∪ B)).card = i := by
  have hAB : ∀ a ∈ A ∪ B, a ∈ T := fun a ha => (mem_union.1 ha).elim (hA a) (hB a)
  have h1 := hT (maxs (A ∪ B)) (fun a ha => hAB a (mem_maxs.1 ha).1) (AC_maxs _)
  have h2 := hT (mins (A ∪ B)) (fun a ha => hAB a (mem_mins.1 ha).1) (AC_mins _)
  have h3 : A ∪ B ⊆ maxs (A ∪ B) ∪ mins (A ∪ B) := by
    intro a ha
    by_contra hn
    rw [mem_union, mem_maxs, mem_mins, not_or] at hn
    obtain ⟨n1, n2⟩ := hn
    simp only [ha, true_and, not_forall] at n1 n2
    obtain ⟨b, hb, lb, nb⟩ := n1
    obtain ⟨c, hc, lc, nc⟩ := n2
    rcases mem_union.1 ha with h | h
    · have hb' : b ∈ B := (mem_union.1 hb).resolve_left fun h' => nb (aA a h b h' lb)
      have hc' : c ∈ B := (mem_union.1 hc).resolve_left fun h' => nc (aA c h' a h lc).symm
      have := aB c hc' b hb' (lc.trans lb)
      subst this
      exact nb (le_antisymm lb lc)
    · have hb' : b ∈ A := (mem_union.1 hb).resolve_right fun h' => nb (aB a h b h' lb)
      have hc' : c ∈ A := (mem_union.1 hc).resolve_right fun h' => nc (aB c h' a h lc).symm
      have := aA c hc' b hb' (lc.trans lb)
      subst this
      exact nb (le_antisymm lb lc)
  have h4 : A ∩ B ⊆ maxs (A ∪ B) ∩ mins (A ∪ B) := by
    intro a ha
    obtain ⟨ha, hb⟩ := mem_inter.1 ha
    refine mem_inter.2 ⟨mem_maxs.2 ⟨mem_union_left _ ha, fun b hb' l => ?_⟩,
      mem_mins.2 ⟨mem_union_left _ ha, fun b hb' l => ?_⟩⟩
    · exact (mem_union.1 hb').elim (fun h => aA a ha b h l) (fun h => aB a hb b h l)
    · exact (mem_union.1 hb').elim (fun h => (aA b h a ha l).symm) (fun h => (aB b h a hb l).symm)
  have h5 := card_le_card h3
  have h6 := card_le_card h4
  have h7 := card_union_add_card_inter A B
  have h8 := card_union_add_card_inter (maxs (A ∪ B)) (mins (A ∪ B))
  omega

/-- Hall's theorem for two antichains of full size. -/
theorem exists_perm {T : Set E} {i : ℕ} (hT : Width T i) {u v : Fin i → E} (hu : ∀ a, u a ∈ T)
    (hv : ∀ a, v a ∈ T) (au : ∀ a b, u a ≤ u b → a = b) (av : ∀ a b, v a ≤ v b → a = b)
    (h : ∀ a b, v b ≤ u a → u a ≤ v b) : ∃ σ : Equiv.Perm (Fin i), ∀ a, u a ≤ v (σ a) := by
  have iu : Function.Injective u := fun a b e => au a b e.le
  have iv : Function.Injective v := fun a b e => av a b e.le
  obtain ⟨f, hf, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun a : Fin i => ({b | u a ≤ v b} : Finset (Fin i)))).1 (by
      intro S
      set N := S.biUnion fun a : Fin i => ({b | u a ≤ v b} : Finset (Fin i)) with hN
      have hNn : ∀ a ∈ S, ∀ b ∈ Nᶜ, ¬ u a ≤ v b := by
        intro a ha b hb hab
        exact mem_compl.1 hb (mem_biUnion.2 ⟨a, ha, by simpa using hab⟩)
      have hd : Disjoint (S.image u) (Nᶜ.image v) := by
        rw [disjoint_left]
        intro y h1 h2
        obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
        obtain ⟨b, hb, e⟩ := mem_image.1 h2
        exact hNn a ha b hb e.ge
      have hw := hT (S.image u ∪ Nᶜ.image v) (by
        intro y hy
        rcases mem_union.1 hy with hy | hy
        · obtain ⟨a, _, rfl⟩ := mem_image.1 hy; exact hu a
        · obtain ⟨a, _, rfl⟩ := mem_image.1 hy; exact hv a) (by
        intro y hy z hz hyz
        rcases mem_union.1 hy with hy | hy <;> rcases mem_union.1 hz with hz | hz <;>
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hy <;> obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
        · rw [au a b hyz]
        · exact absurd hyz (hNn a ha b hb)
        · exact absurd (h b a hyz) (hNn b hb a ha)
        · rw [av a b hyz])
      rw [card_union_of_disjoint hd, card_image_of_injective _ iu, card_image_of_injective _ iv,
        card_compl, Fintype.card_fin] at hw
      have := card_le_univ N
      rw [Fintype.card_fin] at this
      omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun a => ?_⟩
  simpa using hf' a

end order

section core
variable {n : ℕ}

/-- The pairs that lie on a perfect matching of `R`. -/
def core (R : Rel n) : Rel n := fun a b =>
  ∃ σ : Equiv.Perm (Fin n), (∀ i, R i (σ i)) ∧ σ a = b

theorem core_isCore {R : Rel n} (h : ∃ σ : Equiv.Perm (Fin n), ∀ i, R i (σ i)) :
    IsCore (core R) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨⟨σ, fun i => ⟨σ, hσ, rfl⟩⟩, ?_⟩
  rintro a b ⟨τ, hτ, e⟩
  exact ⟨τ, fun i => ⟨τ, hτ, rfl⟩, e⟩

theorem core_sub {R : Rel n} {a b : Fin n} (h : core R a b) : R a b := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact hσ a

theorem core_comp {R₁ R₂ R : Rel n} (h : ∀ a b c, R₁ a b → R₂ b c → R a c) {a b c : Fin n}
    (h₁ : core R₁ a b) (h₂ : core R₂ b c) : core R a c := by
  obtain ⟨σ, hσ, rfl⟩ := h₁
  obtain ⟨τ, hτ, rfl⟩ := h₂
  exact ⟨σ.trans τ, fun i => h _ _ _ (hσ i) (hτ (σ i)), rfl⟩

theorem core_true : core (fun _ _ : Fin n => True) = fun _ _ => True := by
  funext a b
  exact propext ⟨fun _ => trivial, fun _ => ⟨Equiv.swap a b, fun _ => trivial, by simp⟩⟩

end core

section count
variable {n : ℕ} {γ : Type*}

theorem distribute (S : Finset γ) (x : Fin n → ℕ) (h : ∑ m, x m ≤ S.card) :
    ∃ r : γ → Option (Fin n), ∀ m, ({g ∈ S | r g = some m} : Finset γ).card = x m := by
  have hc : Fintype.card (Σ m : Fin n, Fin (x m)) ≤ Fintype.card S := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun g => if h : ∃ p, (e p : γ) = g then some h.choose.1 else none, fun m => ?_⟩
  have : ({g ∈ S | (if h : ∃ p, (e p : γ) = g then some h.choose.1 else none) = some m} :
      Finset γ) = (univ : Finset (Fin (x m))).image fun j => (e ⟨m, j⟩ : γ) := by
    ext g
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, hg⟩
      split_ifs at hg with hh
      have h1 := hh.choose_spec
      have h2 : hh.choose.1 = m := by simpa using hg
      generalize hh.choose = p at h1 h2
      obtain ⟨m', j⟩ := p
      subst h2
      exact ⟨j, h1⟩
    · rintro ⟨j, rfl⟩
      have hh : ∃ p, (e p : γ) = e ⟨m, j⟩ := ⟨_, rfl⟩
      refine ⟨(e ⟨m, j⟩).2, ?_⟩
      rw [dite_eq_left hh]
      have h1 : hh.choose = ⟨m, j⟩ := e.injective (Subtype.ext hh.choose_spec)
      rw [h1]
  rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro j j' hj
  have := e.injective (Subtype.ext hj)
  simpa using this

theorem card_split (s : Finset γ) (q : γ → Option (Fin n)) (h : ∀ g ∈ s, q g ≠ none) :
    s.card = ∑ t, ({g ∈ s | q g = some t} : Finset γ).card := by
  rw [card_eq_sum_card_fiberwise (f := q) (t := univ) (fun _ _ => by simp), Fintype.sum_option,
    card_eq_zero.2, zero_add]
  exact filter_eq_empty_iff.2 fun {g} hg => h g hg

theorem reposition [Fintype γ] (p q : γ → Option (Fin n)) (x : Fin n → Fin n → Fin n → ℕ)
    (hx : ∀ l t, ∑ m, x l m t ≤ ({g | p g = some l ∧ q g = some t} : Finset γ).card) :
    ∃ r : γ → Option (Fin n),
      (∀ g m, r g = some m → ∃ l t, p g = some l ∧ q g = some t ∧ x l m t ≠ 0) ∧
      (∀ l m, ({g | p g = some l ∧ r g = some m} : Finset γ).card = ∑ t, x l m t) ∧
      (∀ m t, ({g | r g = some m ∧ q g = some t} : Finset γ).card = ∑ l, x l m t) := by
  choose h hh using fun l t => distribute _ (fun m => x l m t) (hx l t)
  let r : γ → Option (Fin n) := fun g =>
    match p g, q g with
    | some l, some t => h l t g
    | _, _ => none
  have r1 : ∀ g l t, p g = some l → q g = some t → r g = h l t g := by
    intro g l t e1 e2
    simp only [r, e1, e2]
  have r2 : ∀ g m, r g = some m → ∃ l t, p g = some l ∧ q g = some t := by
    intro g m e
    cases e1 : p g with
    | none => simp [r, e1] at e
    | some l =>
      cases e2 : q g with
      | none => simp [r, e1, e2] at e
      | some t => exact ⟨l, t, rfl, rfl⟩
  have r3 : ∀ l m t, ({g | p g = some l ∧ q g = some t ∧ r g = some m} : Finset γ).card
      = x l m t := by
    intro l m t
    rw [← hh l t m]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e1, e2, e3⟩
      exact ⟨⟨e1, e2⟩, by rw [← r1 g l t e1 e2, e3]⟩
    · rintro ⟨⟨e1, e2⟩, e3⟩
      exact ⟨e1, e2, by rw [r1 g l t e1 e2, e3]⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · intro g m e
    obtain ⟨l, t, e1, e2⟩ := r2 g m e
    refine ⟨l, t, e1, e2, ?_⟩
    rw [← r3 l m t]
    exact (card_pos.2 ⟨g, by simp [e1, e2, e]⟩).ne'
  · intro l m
    rw [card_split _ q]
    · refine sum_congr rfl fun t _ => ?_
      rw [← r3 l m t]
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and]
      tauto
    · intro g hg
      obtain ⟨_, t, _, e⟩ := r2 g m (by simpa using (mem_filter.1 hg).2.2)
      simp [e]
  · intro m t
    rw [card_split _ p]
    · refine sum_congr rfl fun l _ => ?_
      rw [← r3 l m t]
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and]
      tauto
    · intro g hg
      obtain ⟨_, t, e, _⟩ := r2 g m (by simpa using (mem_filter.1 hg).2.1)
      simp [e]

end count

section nodes
variable {n k : ℕ} {C E : Type*} [Fintype C] [PartialOrder E]

/-- An antichain of the list, with the place at which each colour sits. -/
structure Node (n : ℕ) (C E : Type*) where
  A : Fin n → E
  pos : C → Option (Fin n)

structure Good (T : Set E) (u : Node n C E) : Prop where
  mem : ∀ a, u.A a ∈ T
  anti : ∀ a b, u.A a ≤ u.A b → a = b

/-- What holds between neighbours of the list. -/
structure Nbr (S : Strategy n k) (u v : Node n C E) : Prop where
  pm : ∃ σ : Equiv.Perm (Fin n), ∀ a, u.A a ≤ v.A (σ a)
  inv : S.Inv (core fun a b => u.A a ≤ v.A b)
    (fun a b => ({g | u.pos g = some a ∧ v.pos g = some b} : Finset C).card)

def Before (u v : Node n C E) : Prop :=
  ∀ g a b, u.pos g = some a → v.pos g = some b → u.A a ≤ v.A b

theorem insert_node (S : Strategy n k) {T : Set E} (hT : Width T n) {u v : Node n C E}
    (gu : Good T u) (gv : Good T v) (huv : Nbr S u v) {x : E} {A₀ : Finset E}
    (hA : ∀ a ∈ A₀, a ∈ T) (aA : AC A₀) (cA : A₀.card = n) (hx : x ∈ A₀)
    (xu : ∀ l, ¬ x ≤ u.A l) (xv : ∃ t, x ≤ v.A t) :
    ∃ M : Node n C E, Good T M ∧ Nbr S u M ∧ Nbr S M v ∧
      (∀ g m, M.pos g = some m → ∃ l t, u.pos g = some l ∧ v.pos g = some t ∧
        u.A l ≤ M.A m ∧ M.A m ≤ v.A t) ∧ ∃ m g, M.A m = x ∧ M.pos g = some m := by
  have finU : ∀ w : Node n C E, Good T w → (∀ a ∈ univ.image w.A, a ∈ T) ∧ AC (univ.image w.A) ∧
      (univ.image w.A).card = n := by
    intro w gw
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.1 ha
      exact gw.mem b
    · intro a ha b hb hab
      obtain ⟨a, _, rfl⟩ := mem_image.1 ha
      obtain ⟨b, _, rfl⟩ := mem_image.1 hb
      rw [gw.anti _ _ hab]
    · rw [card_image_of_injective _ fun a b e => gw.anti a b e.le, card_univ, Fintype.card_fin]
  obtain ⟨u1, u2, u3⟩ := finU u gu
  obtain ⟨v1, v2, v3⟩ := finU v gv
  obtain ⟨σ, hσ⟩ := huv.pm
  have cN := (card_maxs_mins hT hA u1 aA u2 cA u3).1
  set N := maxs (A₀ ∪ univ.image u.A) with hN
  have hNT : ∀ a ∈ N, a ∈ T := fun a ha =>
    (mem_union.1 (mem_maxs.1 ha).1).elim (hA a) (u1 a)
  have cM := (card_maxs_mins hT hNT v1 (AC_maxs _) v2 cN v3).2
  set M := mins (N ∪ univ.image v.A) with hM
  have hMT : ∀ a ∈ M, a ∈ T := fun a ha =>
    (mem_union.1 (mem_mins.1 ha).1).elim (hNT a) (v1 a)
  have xN : x ∈ N := by
    refine mem_maxs.2 ⟨mem_union_left _ hx, fun b hb hxb => ?_⟩
    rcases mem_union.1 hb with hb | hb
    · exact aA x hx b hb hxb
    · obtain ⟨l, _, rfl⟩ := mem_image.1 hb
      exact absurd hxb (xu l)
  have xM : x ∈ M := by
    refine mem_mins.2 ⟨mem_union_left _ xN, fun b hb hxb => ?_⟩
    rcases mem_union.1 hb with hb | hb
    · exact (AC_maxs _ b hb x xN hxb).symm
    · obtain ⟨t, _, rfl⟩ := mem_image.1 hb
      obtain ⟨t', ht'⟩ := xv
      have := gv.anti _ _ (hxb.trans ht')
      subst this
      exact le_antisymm ht' hxb
  let e := M.equivFinOfCardEq cM
  let B : Fin n → E := fun m => (e.symm m : E)
  have hB : ∀ m, B m ∈ M := fun m => (e.symm m).2
  have aB : ∀ a b, B a ≤ B b → a = b := fun a b h =>
    e.symm.injective (Subtype.ext (AC_mins _ _ (hB a) _ (hB b) h))
  have pm1 : ∃ σ : Equiv.Perm (Fin n), ∀ a, u.A a ≤ B (σ a) := by
    refine exists_perm hT gu.mem (fun a => hMT _ (hB a)) gu.anti aB fun a b h => ?_
    rcases mem_union.1 (mem_mins.1 (hB b)).1 with hb | hb
    · exact ((mem_maxs.1 hb).2 (u.A a) (mem_union_right _ (mem_image_of_mem _ (mem_univ a))) h).ge
    · obtain ⟨t, _, ht⟩ := mem_image.1 hb
      rw [← ht] at h ⊢
      have h1 := hσ (σ.symm t)
      rw [Equiv.apply_symm_apply] at h1
      rwa [gu.anti _ _ (h1.trans h)] at h1
  have pm2 : ∃ σ : Equiv.Perm (Fin n), ∀ a, B a ≤ v.A (σ a) :=
    exists_perm hT (fun a => hMT _ (hB a)) gv.mem aB gv.anti fun a b h =>
      ((mem_mins.1 (hB a)).2 (v.A b) (mem_union_right _ (mem_image_of_mem _ (mem_univ b))) h).le
  have c1 := core_isCore (R := fun a b => u.A a ≤ B b) pm1
  have c2 := core_isCore (R := fun a b => B a ≤ v.A b) pm2
  obtain ⟨y, hy, hy', i1, i2⟩ := S.step _ _ _ _ (core_isCore huv.pm) c1 c2
    (fun l m t h1 h2 => core_comp (R := fun a b => u.A a ≤ v.A b)
      (fun a b c (h : u.A a ≤ B b) (h' : B b ≤ v.A c) => h.trans h') h1 h2) huv.inv
  obtain ⟨r, r1, r2, r3⟩ := reposition u.pos v.pos y hy'
  have j1 : S.Inv (core fun a b => u.A a ≤ B b)
      (fun a b => ({g | u.pos g = some a ∧ r g = some b} : Finset C).card) := by
    simpa only [r2] using i1
  have j2 : S.Inv (core fun a b => B a ≤ v.A b)
      (fun a b => ({g | r g = some a ∧ v.pos g = some b} : Finset C).card) := by
    simpa only [r3] using i2
  refine ⟨⟨B, r⟩, ⟨fun a => hMT _ (hB a), aB⟩, ⟨pm1, j1⟩, ⟨pm2, j2⟩, ?_, ?_⟩
  · intro g m hg
    obtain ⟨l, t, e1, e2, e3⟩ := r1 g m hg
    obtain ⟨h1, h2⟩ := hy l m t e3
    exact ⟨l, t, e1, e2, core_sub (R := fun a b => u.A a ≤ B b) h1,
      core_sub (R := fun a b => B a ≤ v.A b) h2⟩
  · obtain ⟨τ, hτ⟩ := c1.pm
    have h1 := hτ (τ.symm (e ⟨x, xM⟩))
    rw [Equiv.apply_symm_apply] at h1
    obtain ⟨g, hg⟩ := card_pos.1 (S.pos _ _ c1 j1 _ _ h1)
    exact ⟨e ⟨x, xM⟩, g, by simp [B], by simpa using (mem_filter.1 hg).2.2⟩

theorem find_nbrs {α : Type*} (P : α → Prop) : ∀ (L : List α) (u₀ : α), ¬ P u₀ → (∃ v ∈ L, P v) →
    ∃ pre u v post, u₀ :: L = pre ++ u :: v :: post ∧ ¬ P u ∧ P v
  | [], _, _, h => by simp at h
  | w :: L, u₀, h0, h => by
    by_cases hw : P w
    · exact ⟨[], u₀, w, L, rfl, h0, hw⟩
    · obtain ⟨v, hv, pv⟩ := h
      have hv' : v ∈ L := (List.mem_cons.1 hv).resolve_left fun e => hw (e ▸ pv)
      obtain ⟨pre, u, v, post, e, h1, h2⟩ := find_nbrs P L w hw ⟨v, hv', pv⟩
      exact ⟨u₀ :: pre, u, v, post, by rw [e]; rfl, h1, h2⟩

/-- The list of one level, from the antichain `b` to the antichain `t`. -/
structure Chain (S : Strategy n k) (T : Set E) (b t : Fin n → E) (L : List (Node n C E)) :
    Prop where
  ends : ∃ u₀ L', L = u₀ :: L' ∧ u₀.A = b ∧ ∃ v ∈ L', v.A = t
  good : ∀ u ∈ L, Good T u
  nbr : L.IsChain (Nbr S)
  before : L.Pairwise Before

theorem Chain.step {S : Strategy n k} {T : Set E} {b t : Fin n → E} {L : List (Node n C E)}
    (h : Chain S T b t L) (hT : Width T n) {x : E} {A₀ : Finset E}
    (hA : ∀ a ∈ A₀, a ∈ T) (aA : AC A₀) (cA : A₀.card = n) (hx : x ∈ A₀)
    (xb : ∀ l, ¬ x ≤ b l) (xt : ∀ l, x ≤ t l) :
    ∃ (L' : List (Node n C E)) (g : C), Chain S T b t L' ∧ (∀ u ∈ L, u ∈ L') ∧
      ∃ u ∈ L', ∃ a, u.A a = x ∧ u.pos g = some a := by
  have hn : 0 < n := cA ▸ card_pos.2 ⟨x, hx⟩
  obtain ⟨u₀, L₀, e, eb, v₀, hv₀, et⟩ := h.ends
  obtain ⟨pre, u, v, post, e', hu, hv⟩ := find_nbrs (fun w : Node n C E => ∃ l, x ≤ w.A l) L₀ u₀
    (by rintro ⟨l, hl⟩; exact xb l (eb ▸ hl)) ⟨v₀, hv₀, ⟨0, hn⟩, by rw [et]; exact xt _⟩
  have eL := e.trans e'
  have h2 := h.good
  have h3 := h.nbr
  have h4 := h.before
  rw [eL] at h2 h3 h4
  have h3' := (List.isChain_append.1 h3)
  have h3'' := List.isChain_cons_cons.1 h3'.2.1
  obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 h4
  obtain ⟨p4, p5⟩ := List.pairwise_cons.1 p2
  obtain ⟨p6, p7⟩ := List.pairwise_cons.1 p5
  obtain ⟨M, gM, n1, n2, hM, m, g, e1, e2⟩ := insert_node S hT (h2 u (by simp)) (h2 v (by simp))
    h3''.1 hA aA cA hx (fun l hl => hu ⟨l, hl⟩) hv
  refine ⟨pre ++ u :: M :: v :: post, g, ⟨?_, ?_, ?_, ?_⟩, ?_, M, by simp, m, e1, e2⟩
  · cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨u₀, _, rfl, eb, v₀, List.mem_cons_of_mem _ hv₀, et⟩
    | cons w pre =>
      simp only [List.cons_append, List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      refine ⟨u₀, _, rfl, eb, v₀, ?_, et⟩
      change v₀ ∈ pre ++ u :: M :: v :: post
      simp only [List.mem_append, List.mem_cons] at hv₀ ⊢
      tauto
  · intro w hw
    by_cases e : w = M
    · exact e ▸ gM
    · refine h2 w ?_
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      tauto
  · refine List.isChain_append.2 ⟨h3'.1, ?_, ?_⟩
    · exact List.isChain_cons_cons.2 ⟨n1, List.isChain_cons_cons.2 ⟨n2, h3''.2⟩⟩
    · simpa using h3'.2.2
  · have uM : Before u M := by
      intro g a b ha hb
      obtain ⟨l, t, q1, q2, q3, q4⟩ := hM g b hb
      rw [q1, Option.some.injEq] at ha
      exact ha ▸ q3
    have Mv : Before M v := by
      intro g a b ha hb
      obtain ⟨l, t, q1, q2, q3, q4⟩ := hM g a ha
      rw [q2, Option.some.injEq] at hb
      exact hb ▸ q4
    have toM : ∀ w, Before w u → Before w M := by
      intro w hw g a b ha hb
      obtain ⟨l, t, q1, q2, q3, q4⟩ := hM g b hb
      exact (hw g a l ha q1).trans q3
    have ofM : ∀ w, Before v w → Before M w := by
      intro w hw g a b ha hb
      obtain ⟨l, t, q1, q2, q3, q4⟩ := hM g a ha
      exact q4.trans (hw g t b q2 hb)
    refine List.pairwise_append.2 ⟨p1, ?_, ?_⟩
    · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, p5⟩⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact uM
        · exact p4 w hw
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact Mv
        · exact ofM w (p6 w hw)
    · intro w hw z hz
      by_cases e : z = M
      · subst e
        exact toM w (p3 w hw u (by simp))
      · refine p3 w hw z ?_
        simp only [List.mem_cons] at hz ⊢
        tauto
  · intro w hw
    rw [eL] at hw
    simp only [List.mem_append, List.mem_cons] at hw ⊢
    tauto

end nodes

end Online
end OnlineChains
