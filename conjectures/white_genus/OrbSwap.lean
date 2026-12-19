import conjectures.white_genus.Orbits

/-!
# Orbits after a transposition, and the surgery behind the diamond sum

`f` is an injective map of a finite type (a permutation). `Equiv.swap a b` exchanges `a`, `b`.

* `norb_swap_split`: if `a ≠ b` lie in one orbit of `f`, then `f ∘ swap a b` has one orbit
  more. With `b = f^[k] a`, `0 < k < p` (`p` the period of `a`), the orbit
  `a, f a, …, f^[p-1] a` falls into `a, f^[k+1] a, …, f^[p-1] a` (as `a ↦ f b`) and
  `b, f a, …, f^[k-1] a` (as `b ↦ f a`); the other orbits do not change.
* `norb_swap_ge`: `f ∘ swap a b` has at least `norb f - 1` orbits. Put `g = f ∘ swap a b`,
  so `f = g ∘ swap a b`. If `a`, `b` lie in one orbit of `g`, `norb_swap_split` for `g` gives
  `norb f = norb g + 1`. If not, then they lie in one orbit of `f` (from `a`, the map `f`
  goes `a ↦ g b ↦ g (g b) ↦ …` along the `g`-orbit of `b`, which does not contain `a`, until
  it comes back to `b`), and `norb_swap_split` for `f` gives `norb g = norb f + 1`.
* `norb_surgery`: let `a0 ↦ a1 ↦ a2` and `c0 ↦ c1 ↦ c2` under `f`, six different points, and
  `g = f ∘ swap a0 c2 ∘ swap c0 a2`; so `g a0 = f c2`, `g c2 = a1`, `g c0 = f a2`,
  `g a2 = c1`, and `g = f` elsewhere. Then `norb f ≤ norb g`. Proof: `h = f ∘ swap a0 c2` has
  at least `norb f - 1` orbits; under `h`, `c0 ↦ c1 ↦ c2 ↦ a1 ↦ a2`, so `c0` and `a2` lie in
  one orbit of `h`, and `g = h ∘ swap c0 a2` has one orbit more than `h`.
* `norb_surgeries`: the same for a family of surgeries on disjoint sets of points, indexed by
  `ι` (`pt 0 i, …, pt 5 i` are `a0, a1, a2, c0, c1, c2` of the surgery `i`): induction on the
  set of surgeries already done; a surgery does not change the values of the map at the
  points `pt 0 j, pt 1 j, pt 3 j, pt 4 j` of the others.
* `norb_sum`: the orbits of `Sum.map f g` are those of `f` and those of `g`.
-/

open Finset Function

namespace WhiteGenus

section swap

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem os_inj {f : α → α} (hf : Injective f) (a b : α) :
    Injective (f ∘ Equiv.swap a b) :=
  hf.comp (Equiv.swap a b).injective

/-- A set closed under `f` contains the orbit of each of its points. -/
private theorem os_orb_sub {f : α → α} {T : Finset α} (hT : ∀ y ∈ T, f y ∈ T) {x : α}
    (hx : x ∈ T) : orb f x ⊆ T := by
  intro y hy
  obtain ⟨i, rfl⟩ := mem_orb.1 hy
  clear hy
  induction i with
  | zero => exact hx
  | succ i ih => rw [iterate_succ_apply']; exact hT _ ih

private theorem os_symm {f : α → α} (hf : Injective f) {x y : α} (h : y ∈ orb f x) :
    x ∈ orb f y := by
  rw [orb_eq_of_mem hf h]; exact mem_orb_self f x

/-- Outside the orbit of `a` (which contains `b`), nothing changes. -/
private theorem os_out {f : α → α} (hf : Injective f) {a b x : α} (hb : b ∈ orb f a)
    (hx : x ∉ orb f a) : orb (f ∘ Equiv.swap a b) x = orb f x := by
  have hit : ∀ i, (f ∘ Equiv.swap a b)^[i] x = f^[i] x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      have hmem : f^[i] x ∈ orb f x := iterate_mem_orb f x i
      have ha : f^[i] x ≠ a := by
        intro h; rw [h] at hmem; exact hx (os_symm hf hmem)
      have hb' : f^[i] x ≠ b := by
        intro h; rw [h] at hmem
        apply hx
        rw [← orb_eq_of_mem hf hb, orb_eq_of_mem hf hmem]
        exact mem_orb_self f x
      simp [Equiv.swap_apply_of_ne_of_ne ha hb']
  ext y
  simp only [mem_orb, hit]

private theorem os_disj {f : α → α} (hf : Injective f) {a x : α} (hx : x ∉ orb f a) {y : α}
    (hy : y ∈ orb f a) : y ∉ orb f x := by
  intro h
  apply hx
  rw [← orb_eq_of_mem hf hy, orb_eq_of_mem hf h]
  exact mem_orb_self f x

/-- The orbit of `a` under `f` is covered by the orbits of `a` and `b` under `g`. -/
private theorem os_cover {f : α → α} {a b : α} :
    orb f a ⊆ orb (f ∘ Equiv.swap a b) a ∪ orb (f ∘ Equiv.swap a b) b := by
  apply os_orb_sub _ (Finset.mem_union_left _ (mem_orb_self _ a))
  intro z hz
  by_cases hza : z = a
  · subst hza
    apply Finset.mem_union_right
    have : (f ∘ Equiv.swap z b) b = f z := by simp
    rw [← this]; exact iterate_mem_orb _ b 1
  by_cases hzb : z = b
  · subst hzb
    apply Finset.mem_union_left
    have : (f ∘ Equiv.swap a z) a = f z := by simp
    rw [← this]; exact iterate_mem_orb _ a 1
  have hg : f z = (f ∘ Equiv.swap a b) z := by simp [Equiv.swap_apply_of_ne_of_ne hza hzb]
  rw [hg]
  rcases Finset.mem_union.1 hz with h | h
  · apply Finset.mem_union_left
    obtain ⟨i, rfl⟩ := mem_orb.1 h
    rw [← iterate_succ_apply' (f ∘ Equiv.swap a b)]
    exact iterate_mem_orb _ _ _
  · apply Finset.mem_union_right
    obtain ⟨i, rfl⟩ := mem_orb.1 h
    rw [← iterate_succ_apply' (f ∘ Equiv.swap a b)]
    exact iterate_mem_orb _ _ _

/-- `a` is not in the orbit of `b` after the swap. -/
private theorem os_sep {f : α → α} (hf : Injective f) {a b : α} (hab : a ≠ b)
    (h : b ∈ orb f a) : a ∉ orb (f ∘ Equiv.swap a b) b := by
  classical
  have hex : ∃ k, f^[k] a = b := mem_orb.1 h
  set k := Nat.find hex with hk
  have hkb : f^[k] a = b := Nat.find_spec hex
  have hmin : ∀ j < k, f^[j] a ≠ b := fun j hj => Nat.find_min hex hj
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hkb; exact absurd hkb hab
    · exact h0
  set B : Finset α := (range k).image (fun j => f^[j + 1] a) with hB
  have haB : a ∉ B := by
    intro haB
    obtain ⟨j, hj, hja⟩ := Finset.mem_image.1 haB
    rw [Finset.mem_range] at hj
    apply hmin (k - (j + 1)) (by omega)
    rw [← hkb, show k = (k - (j + 1)) + (j + 1) by omega, iterate_add_apply, hja,
      Nat.add_sub_cancel]
  have hbB : b ∈ B := Finset.mem_image.2 ⟨k - 1, Finset.mem_range.2 (by omega), by
    rw [Nat.sub_add_cancel hk0, hkb]⟩
  have hcl : ∀ y ∈ B, (f ∘ Equiv.swap a b) y ∈ B := by
    intro y hy
    by_cases hyb : y = b
    · subst hyb
      have : (f ∘ Equiv.swap a y) y = f a := by simp
      rw [this]
      exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 hk0, rfl⟩
    have hya : y ≠ a := fun h => haB (h ▸ hy)
    have : (f ∘ Equiv.swap a b) y = f y := by simp [Equiv.swap_apply_of_ne_of_ne hya hyb]
    rw [this]
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_range] at hj
    have hjk : j + 1 < k := by
      rcases Nat.lt_or_ge (j + 1) k with h | h
      · exact h
      · exact absurd (by rw [show j + 1 = k by omega, hkb]) hyb
    refine Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 hjk, ?_⟩
    rw [iterate_succ_apply' f (j + 1)]
  exact fun h' => haB (os_orb_sub hcl hbB h')

/-- A transposition of two points of one orbit splits it. -/
theorem norb_swap_split {f : α → α} (hf : Injective f) {a b : α} (hab : a ≠ b)
    (h : b ∈ orb f a) : norb (f ∘ Equiv.swap a b) = norb f + 1 := by
  classical
  set g := f ∘ Equiv.swap a b with hg
  have hgi : Injective g := os_inj hf a b
  set S := orb f a
  set U := univ.filter (fun x => x ∉ S)
  have hf_im : univ.image (orb f) = insert S (U.image (orb f)) := by
    ext O
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, U,
      Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ S
      · exact Or.inl (orb_eq_of_mem hf hx)
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (rfl | ⟨x, -, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨x, rfl⟩
  have hg_im : univ.image (orb g) = insert (orb g a) (insert (orb g b) (U.image (orb f))) := by
    ext O
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, U,
      Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ S
      · rcases Finset.mem_union.1 (os_cover hx) with h1 | h1
        · exact Or.inl (orb_eq_of_mem hgi h1)
        · exact Or.inr (Or.inl (orb_eq_of_mem hgi h1))
      · exact Or.inr (Or.inr ⟨x, hx, (os_out hf h hx).symm⟩)
    · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨x, os_out hf h hx⟩
  have hnot : ∀ y ∈ S, ∀ O ∈ U.image (orb f), y ∉ O := by
    intro y hy O hO
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hO
    exact os_disj hf (Finset.mem_filter.1 hx).2 hy
  have haS : a ∈ S := mem_orb_self f a
  have h1 : S ∉ U.image (orb f) := fun hS => hnot a haS S hS haS
  have h2 : orb g a ∉ U.image (orb f) := fun hS => hnot a haS _ hS (mem_orb_self g a)
  have h3 : orb g b ∉ U.image (orb f) := fun hS => hnot b h _ hS (mem_orb_self g b)
  have h4 : orb g a ∉ insert (orb g b) (U.image (orb f)) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun he => os_sep hf hab h ?_, h2⟩
    rw [← he]; exact mem_orb_self g a
  unfold norb
  rw [hf_im, hg_im, Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem h3,
    Finset.card_insert_of_notMem h1]


/-- Merging: if `b` is not in the orbit of `a` under `f`, it is after the swap. -/
private theorem os_merge {f : α → α} (hf : Injective f) {a b : α}
    (h : b ∉ orb f a) : b ∈ orb (f ∘ Equiv.swap a b) a := by
  classical
  have hab : a ≠ b := fun e => h (e ▸ mem_orb_self f a)
  have hnot : ∀ i, f^[i] b ≠ a := by
    intro i e
    apply h
    have : a ∈ orb f b := e ▸ iterate_mem_orb f b i
    rw [orb_eq_of_mem hf this]; exact mem_orb_self f b
  obtain ⟨P, hP, hPb⟩ := exists_period hf b
  have hex : ∃ j, f^[j + 1] b = b := ⟨P - 1, by rw [Nat.sub_add_cancel hP]; exact hPb⟩
  set j := Nat.find hex
  have hjb : f^[j + 1] b = b := Nat.find_spec hex
  have hmin : ∀ i < j, f^[i + 1] b ≠ b := fun i hi => Nat.find_min hex hi
  have key : ∀ i ≤ j, (f ∘ Equiv.swap a b)^[i + 1] a = f^[i + 1] b := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), iterate_succ_apply' f (i + 1)]
      have h1 := hnot (i + 1)
      have h2 := hmin i (by omega)
      simp only [comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact mem_orb.2 ⟨j + 1, by rw [key j le_rfl, hjb]⟩

/-- A transposition lowers the number of orbits by at most one. -/
theorem norb_swap_ge {f : α → α} (hf : Injective f) (a b : α) :
    norb f ≤ norb (f ∘ Equiv.swap a b) + 1 := by
  by_cases hab : a = b
  · subst hab
    have : f ∘ Equiv.swap a a = f := by ext x; simp
    rw [this]; omega
  set g := f ∘ Equiv.swap a b
  have hgi : Injective g := os_inj hf a b
  have hfg : g ∘ Equiv.swap a b = f := by ext x; simp [g]
  by_cases hb : b ∈ orb g a
  · have := norb_swap_split hgi hab hb
    rw [hfg] at this
    omega
  · have hb' : b ∈ orb f a := by
      by_contra hc
      exact hb (os_merge hf hc)
    have : norb g = norb f + 1 := norb_swap_split hf hab hb'
    omega

/-- One surgery (see the head of the file) does not lower the number of orbits. -/
theorem norb_surgery {f : α → α} (hf : Injective f) {a0 a1 a2 c0 c1 c2 : α}
    (h1 : f a0 = a1) (h2 : f a1 = a2) (h4 : f c0 = c1) (h5 : f c1 = c2)
    (hd : [a0, a1, a2, c0, c1, c2].Nodup) :
    norb f ≤ norb (f ∘ Equiv.swap a0 c2 ∘ Equiv.swap c0 a2) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨n01, n02, n03, n04, n05⟩, ⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45⟩ := hd
  set h := f ∘ Equiv.swap a0 c2
  have hi : Injective h := os_inj hf a0 c2
  have hge := norb_swap_ge hf a0 c2
  have e1 : h c0 = c1 := by
    simp [h, Equiv.swap_apply_of_ne_of_ne (Ne.symm n03) n35, h4]
  have e2 : h c1 = c2 := by
    simp [h, Equiv.swap_apply_of_ne_of_ne (Ne.symm n04) n45, h5]
  have e3 : h c2 = a1 := by simp [h, h1]
  have e4 : h a1 = a2 := by
    simp [h, Equiv.swap_apply_of_ne_of_ne (Ne.symm n01) n15, h2]
  have hmem : a2 ∈ orb h c0 := mem_orb.2 ⟨4, by simp [e1, e2, e3, e4]⟩
  have := norb_swap_split hi (Ne.symm n23) hmem
  have hc : f ∘ Equiv.swap a0 c2 ∘ Equiv.swap c0 a2 = h ∘ Equiv.swap c0 a2 := rfl
  rw [hc, this]
  omega

/-- A family of surgeries on disjoint sets of points does not lower the number of orbits. -/
theorem norb_surgeries {ι : Type} [Fintype ι] [DecidableEq ι] {f g : α → α} (hf : Injective f)
    (pt : Fin 6 → ι → α) (hinj : Injective (fun q : Fin 6 × ι => pt q.1 q.2))
    (hf1 : ∀ i, f (pt 0 i) = pt 1 i) (hf2 : ∀ i, f (pt 1 i) = pt 2 i)
    (hf4 : ∀ i, f (pt 3 i) = pt 4 i) (hf5 : ∀ i, f (pt 4 i) = pt 5 i)
    (hg0 : ∀ i, g (pt 0 i) = f (pt 5 i)) (hg3 : ∀ i, g (pt 3 i) = f (pt 2 i))
    (hg2 : ∀ i, g (pt 2 i) = pt 4 i) (hg5 : ∀ i, g (pt 5 i) = pt 1 i)
    (hgf : ∀ x, (∀ i, x ≠ pt 0 i ∧ x ≠ pt 2 i ∧ x ≠ pt 3 i ∧ x ≠ pt 5 i) → g x = f x) :
    norb f ≤ norb g := by
  classical
  have hpt : ∀ q i q' i', pt q i = pt q' i' → q = q' ∧ i = i' := by
    intro q i q' i' e
    have := @hinj (q, i) (q', i') e
    simp only [Prod.mk.injEq] at this
    exact this
  let P : ι → α → Prop := fun i x => x = pt 0 i ∨ x = pt 2 i ∨ x = pt 3 i ∨ x = pt 5 i
  let G : Finset ι → α → α := fun s x => if ∃ i ∈ s, P i x then g x else f x
  have hG0 : G ∅ = f := by ext x; simp [G]
  have hGu : G univ = g := by
    ext x
    by_cases hx : ∃ i ∈ (univ : Finset ι), P i x
    · show (if _ then _ else _) = _
      rw [if_pos hx]
    · show (if _ then _ else _) = _
      rw [if_neg hx]
      symm
      apply hgf
      intro i
      simp only [Finset.mem_univ, true_and, not_exists, P, not_or] at hx
      exact hx i
  -- the values of `G s` at the points of a surgery `i ∉ s`
  have hGout : ∀ (s : Finset ι) (i : ι) (x : α), i ∉ s → (∀ j ∈ s, ¬ P j x) → G s x = f x := by
    intro s i x _ hx
    have : ¬ ∃ j ∈ s, P j x := fun ⟨j, hj, hp⟩ => hx j hj hp
    simp [G, this]
  have hnP : ∀ (s : Finset ι) (i : ι) (q : Fin 6), i ∉ s → ∀ j ∈ s, ¬ P j (pt q i) := by
    intro s i q hi j hj hp
    have key : ∀ q', pt q i = pt q' j → False := by
      intro q' e
      have := (hpt _ _ _ _ e).2
      subst this
      exact hi hj
    rcases hp with e | e | e | e
    · exact key _ e
    · exact key _ e
    · exact key _ e
    · exact key _ e
  have hnP1 : ∀ i j : ι, ¬ P j (pt 1 i) := by
    intro i j hp
    rcases hp with e | e | e | e <;> exact absurd (hpt _ _ _ _ e).1 (by decide)
  have hnP4 : ∀ i j : ι, ¬ P j (pt 4 i) := by
    intro i j hp
    rcases hp with e | e | e | e <;> exact absurd (hpt _ _ _ _ e).1 (by decide)
  have hne : ∀ q q' : Fin 6, q ≠ q' → ∀ i : ι, pt q i ≠ pt q' i := by
    intro q q' hq i e
    exact hq (hpt _ _ _ _ e).1
  have step : ∀ (s : Finset ι) (i : ι), i ∉ s →
      G (insert i s) = G s ∘ Equiv.swap (pt 0 i) (pt 5 i) ∘ Equiv.swap (pt 3 i) (pt 2 i) := by
    intro s i hi
    ext x
    show G (insert i s) x =
      G s ((Equiv.swap (pt 0 i) (pt 5 i)) ((Equiv.swap (pt 3 i) (pt 2 i)) x))
    by_cases hx : P i x
    · have hin : ∃ j ∈ insert i s, P j x := ⟨i, Finset.mem_insert_self i s, hx⟩
      have hL : G (insert i s) x = g x := if_pos hin
      rw [hL]
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hg0, Equiv.swap_apply_of_ne_of_ne (hne 0 3 (by decide) i) (hne 0 2 (by decide) i),
          Equiv.swap_apply_left]
        exact (hGout s i _ hi (hnP s i 5 hi)).symm
      · rw [hg2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hne 3 0 (by decide) i)
          (hne 3 5 (by decide) i), hGout s i _ hi (hnP s i 3 hi), hf4]
      · rw [hg3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hne 2 0 (by decide) i)
          (hne 2 5 (by decide) i), hGout s i _ hi (hnP s i 2 hi)]
      · rw [hg5, Equiv.swap_apply_of_ne_of_ne (hne 5 3 (by decide) i) (hne 5 2 (by decide) i),
          Equiv.swap_apply_right, hGout s i _ hi (hnP s i 0 hi), hf1]
    · have hx' : x ≠ pt 0 i ∧ x ≠ pt 2 i ∧ x ≠ pt 3 i ∧ x ≠ pt 5 i := by
        simp only [P, not_or] at hx; exact hx
      obtain ⟨x0, x2, x3, x5⟩ := hx'
      rw [Equiv.swap_apply_of_ne_of_ne x3 x2, Equiv.swap_apply_of_ne_of_ne x0 x5]
      have : (∃ j ∈ insert i s, P j x) ↔ (∃ j ∈ s, P j x) := by
        constructor
        · rintro ⟨j, hj, hp⟩
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact absurd hp hx
          · exact ⟨j, hj, hp⟩
        · rintro ⟨j, hj, hp⟩; exact ⟨j, Finset.mem_insert_of_mem hj, hp⟩
      simp only [G, this]
  have main : ∀ s : Finset ι, Injective (G s) ∧ norb f ≤ norb (G s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [hG0]; exact ⟨hf, le_rfl⟩
    | insert i s hi ih =>
      obtain ⟨hinjs, hle⟩ := ih
      rw [step s i hi]
      refine ⟨hinjs.comp ((Equiv.swap _ _).injective.comp (Equiv.swap _ _).injective), ?_⟩
      refine le_trans hle (norb_surgery hinjs (a1 := pt 1 i) (c1 := pt 4 i) ?_ ?_ ?_ ?_ ?_)
      · rw [hGout s i _ hi (hnP s i 0 hi), hf1]
      · rw [hGout s i _ hi (fun j _ => hnP1 i j), hf2]
      · rw [hGout s i _ hi (hnP s i 3 hi), hf4]
      · rw [hGout s i _ hi (fun j _ => hnP4 i j), hf5]
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨hne 0 1 (by decide) i, hne 0 2 (by decide) i, hne 0 3 (by decide) i,
          hne 0 4 (by decide) i, hne 0 5 (by decide) i⟩, ⟨hne 1 2 (by decide) i,
          hne 1 3 (by decide) i, hne 1 4 (by decide) i, hne 1 5 (by decide) i⟩,
          ⟨hne 2 3 (by decide) i, hne 2 4 (by decide) i, hne 2 5 (by decide) i⟩,
          ⟨hne 3 4 (by decide) i, hne 3 5 (by decide) i⟩, hne 4 5 (by decide) i⟩
  have := (main univ).2
  rwa [hGu] at this

end swap

/-- The orbits of a map on a disjoint union. -/
theorem norb_sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → α) (g : β → β) : norb (Sum.map f g) = norb f + norb g := by
  classical
  have hl : ∀ x, orb (Sum.map f g) (Sum.inl x) = (orb f x).image Sum.inl :=
    fun x => orb_map Sum.inl (fun _ => rfl) x
  have hr : ∀ x, orb (Sum.map f g) (Sum.inr x) = (orb g x).image Sum.inr :=
    fun x => orb_map Sum.inr (fun _ => rfl) x
  have him : univ.image (orb (Sum.map f g)) =
      (univ.image (orb f)).image (Finset.image Sum.inl) ∪
        (univ.image (orb g)).image (Finset.image Sum.inr) := by
    ext O
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨x | x, rfl⟩
      · exact Or.inl ⟨_, ⟨x, rfl⟩, (hl x).symm⟩
      · exact Or.inr ⟨_, ⟨x, rfl⟩, (hr x).symm⟩
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl x, hl x⟩
      · exact ⟨Sum.inr x, hr x⟩
  have hdisj : Disjoint ((univ.image (orb f)).image (Finset.image (Sum.inl : α → α ⊕ β)))
      ((univ.image (orb g)).image (Finset.image (Sum.inr : β → α ⊕ β))) := by
    rw [Finset.disjoint_left]
    intro O h1 h2
    obtain ⟨O1, hO1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨O2, hO2, e⟩ := Finset.mem_image.1 h2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hO1
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hO2
    have : (Sum.inl x : α ⊕ β) ∈ (orb f x).image Sum.inl :=
      Finset.mem_image_of_mem _ (mem_orb_self f x)
    rw [← e] at this
    simp at this
  unfold norb
  rw [him, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Finset.image_injective Sum.inl_injective),
    Finset.card_image_of_injective _ (Finset.image_injective Sum.inr_injective)]

end WhiteGenus
