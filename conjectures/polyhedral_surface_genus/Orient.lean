import conjectures.polyhedral_surface_genus.Pattern

/-! # Direction of the triangles, and their number -/

namespace PolyhedralSurface

open Vtx

/-- The direction of every triangle, starting at its corner `A i`. -/
def Dir (m : ℕ) : Vtx → Vtx → Vtx → Prop
  | A i, B j e, C k e' => e = e' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m ∧ k < m ∧
      (i + k = j + 1 ∧ e = false ∨ i + k = j ∧ e = true)
  | A i, C k e', B j e => e = e' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m ∧ k < m ∧
      (i + k = j + 1 ∧ e = true ∨ i + k = j ∧ e = false)
  | A i, B j true, B j' false => j = j' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m ∧ i = j + 1
  | A i, B j false, B j' true => j = j' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m ∧ i + m = j + 1
  | A i, C k true, C k' false => k = k' ∧ k < m ∧ i + k + 1 = m
  | A i, C k false, C k' true => k = k' ∧ k < m ∧ i + k + 1 = 2 * m
  | _, _, _ => False

/-- `x y z` runs in the chosen direction. -/
def O (m : ℕ) (x y z : Vtx) : Prop := Dir m x y z ∨ Dir m y z x ∨ Dir m z x y

theorem O_rot {m : ℕ} {x y z : Vtx} (h : O m x y z) : O m y z x := by
  unfold O at *; tauto

theorem O_total {m : ℕ} {x y z : Vtx} (h : T m x y z) : O m x y z ∨ O m x z y := by
  rcases x with i | ⟨j, _ | _⟩ | ⟨k, _ | _⟩ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
    rcases z with i'' | ⟨j'', _ | _⟩ | ⟨k'', _ | _⟩ <;> simp [T, Tri, O, Dir] at h ⊢ <;> omega

theorem O_unique {m : ℕ} {x y z w : Vtx} (h : O m x y z) (h' : O m x y w) : z = w := by
  rcases x with i | ⟨j, _ | _⟩ | ⟨k, _ | _⟩ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
    rcases z with i'' | ⟨j'', _ | _⟩ | ⟨k'', _ | _⟩ <;>
    first
    | (exfalso; simp [O, Dir] at h; done)
    | (rcases w with i₃ | ⟨j₃, _ | _⟩ | ⟨k₃, _ | _⟩ <;> simp [O, Dir] at h h' ⊢ <;> omega)

theorem pat_finite (m : ℕ) : (Pat m).Finite := by
  classical
  let V : Finset Vtx := (Finset.range (2 * m)).image A ∪
    (Finset.range (2 * m) ×ˢ Finset.univ).image (fun p => B p.1 p.2) ∪
    (Finset.range (2 * m) ×ˢ Finset.univ).image (fun p => C p.1 p.2)
  refine (V.powerset.finite_toSet).subset ?_
  rintro s ⟨-, x, y, z, h, hs⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  refine hs.trans ?_
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  have hxyz : x ∈ V ∧ y ∈ V ∧ z ∈ V := by
    rcases x with i | ⟨j, _ | _⟩ | ⟨k, _ | _⟩ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      rcases z with i'' | ⟨j'', _ | _⟩ | ⟨k'', _ | _⟩ <;> simp [Tri, V] at h ⊢ <;> omega
  rcases hw with rfl | rfl | rfl
  exacts [hxyz.1, hxyz.2.1, hxyz.2.2]

/-- **The pattern is a closed surface.** -/
theorem pat_closed {m : ℕ} (hm : 1 ≤ m) : IsClosedSurface (Pat m) where
  finite := pat_finite m
  nonempty := by
    have h : T m (A (m - 1)) (C 0 false) (C 0 true) := by
      have h1 : m - 1 + 1 = m := by omega
      simp [T, Tri, h1]; omega
    exact ⟨_, (mem3.2 h).2⟩
  pure := by
    rintro s ⟨-, x, y, z, h, hs⟩
    exact ⟨{x, y, z}, (mem3.2 (Or.inl h)).2, hs, (mem3.2 (Or.inl h)).1⟩
  two_triangles := by
    intro s hs h2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨w₁, w₂, hw, h⟩ := two_all (mem2.1 ⟨hxy, hs⟩)
    have e : {t ∈ Pat m | t.card = 3 ∧ {x, y} ⊆ t} = {{x, y, w₁}, {x, y, w₂}} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht, h3, hsub⟩
        have hx : x ∈ t := hsub (by simp)
        have hy : y ∈ t := hsub (by simp)
        have h1 : (t \ {x, y}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, h3, h2]
        obtain ⟨w, hw'⟩ := Finset.card_eq_one.1 h1
        have ht' : t = {x, y, w} := by
          ext u
          have := Finset.ext_iff.1 hw' u
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          constructor
          · intro hu; tauto
          · rintro (rfl | rfl | hu)
            · exact hx
            · exact hy
            · exact (this.2 hu).1
        subst ht'
        rcases (h w).1 (mem3.1 ⟨h3, ht⟩) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have hsub : ∀ w, ({x, y} : Finset Vtx) ⊆ {x, y, w} := by
          intro w u hu; simp at hu ⊢; tauto
        rintro (rfl | rfl)
        · have := mem3.2 ((h w₁).2 (Or.inl rfl))
          exact ⟨this.2, this.1, hsub _⟩
        · have := mem3.2 ((h w₂).2 (Or.inr rfl))
          exact ⟨this.2, this.1, hsub _⟩
    rw [e, Set.ncard_pair]
    intro hcon
    have h1 := ((h w₁).2 (Or.inl rfl)).ne
    have : w₁ ∈ ({x, y, w₂} : Finset Vtx) := hcon ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h2 | h2 | h2
    · exact h1.2.1 h2.symm
    · exact h1.2.2 h2.symm
    · exact hw h2
  link_connected := by
    intro v a b ha hb
    rw [edge_adj] at ha hb
    rcases v with i | ⟨j, e⟩ | ⟨k, e⟩
    · exact (link_A ha).symm.trans (link_A hb)
    · exact (link_B ha).symm.trans (link_B hb)
    · exact (link_C ha).symm.trans (link_C hb)
  connected := fun a b ha hb => (pat_connected ha).symm.trans (pat_connected hb)
  orientable := ⟨O m, fun a b c h h' => O_total (mem3.1 ⟨h, h'⟩), fun a b c => O_rot,
    fun a b c d => O_unique⟩

/-! ### Counting -/

theorem pat_vertices {m : ℕ} (hm : 1 ≤ m) : {s ∈ Pat m | s.card = 1}.ncard = 6 * m := by
  let f : Fin (2 * m) ⊕ (Fin m × Bool) ⊕ (Fin m × Bool) → Finset Vtx
    | .inl i => {A i}
    | .inr (.inl p) => {B (m - 1 + p.1) p.2}
    | .inr (.inr p) => {C p.1 p.2}
  have hf : Function.Injective f := by
    rintro (i | ⟨j, e⟩ | ⟨k, e⟩) (i' | ⟨j', e'⟩ | ⟨k', e'⟩) h <;> simp [f, Fin.ext_iff] at h ⊢ <;>
      exact h
  have e : {s ∈ Pat m | s.card = 1} = Set.range f := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hs, h1⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      obtain ⟨y, z, h⟩ := mem1.1 hs
      rcases x with i | ⟨j, e⟩ | ⟨k, e⟩
      · have hi : i < 2 * m := by
          rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
            rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
        exact ⟨.inl ⟨i, hi⟩, rfl⟩
      · have hj : m ≤ j + 1 ∧ j + 1 < 2 * m := by
          rcases e with _ | _ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
            rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
        refine ⟨.inr (.inl (⟨j + 1 - m, by omega⟩, e)), ?_⟩
        simp only [f, Finset.singleton_inj, B.injEq, and_true]
        omega
      · have hk : k < m := by
          rcases e with _ | _ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
            rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
        exact ⟨.inr (.inr (⟨k, hk⟩, e)), rfl⟩
    · rintro ⟨i | ⟨j, e⟩ | ⟨k, e⟩, rfl⟩
      · refine ⟨mem1.2 ?_, rfl⟩
        have := i.2
        by_cases him : m ≤ i.1
        · refine ⟨B (i.1 - 1) false, C 0 false, ?_⟩
          simp [T, Tri]; omega
        · refine ⟨B (m - 1) false, C (m - 1 - i.1) false, ?_⟩
          simp [T, Tri]; omega
      · refine ⟨mem1.2 ?_, rfl⟩
        have := j.2
        refine ⟨C 0 e, A (m - 1 + j), ?_⟩
        rcases e with _ | _ <;> simp [T, Tri] <;> omega
      · refine ⟨mem1.2 ?_, rfl⟩
        have := k.2
        refine ⟨B (m - 1) e, A (m - 1 - k), ?_⟩
        rcases e with _ | _ <;> simp [T, Tri] <;> omega
  rw [e, Set.ncard_range_of_injective hf]
  simp [Nat.card_eq_fintype_card]
  ring

theorem pat_triangles {m : ℕ} (hm : 1 ≤ m) :
    {s ∈ Pat m | s.card = 3}.ncard = 4 * m ^ 2 + 4 * m := by
  let f : (Fin m × Fin m × Bool × Bool) ⊕ (Fin m × Bool) ⊕ (Fin m × Bool) → Finset Vtx
    | .inl p => {A (m - 1 + p.1 + p.2.2.2.toNat - p.2.1), B (m - 1 + p.1) p.2.2.1, C p.2.1 p.2.2.1}
    | .inr (.inl p) => {A (p.1 + p.2.toNat * m), B (m - 1 + p.1) false, B (m - 1 + p.1) true}
    | .inr (.inr p) => {A (m - 1 - p.1 + p.2.toNat * m), C p.1 false, C p.1 true}
  have hf : Function.Injective f := by
    rintro (⟨j, k, e, u⟩ | ⟨j, u⟩ | ⟨k, u⟩) (⟨j', k', e', u'⟩ | ⟨j', u'⟩ | ⟨k', u'⟩) h
    · have h1 := (Finset.ext_iff.1 h (A (m - 1 + j + u.toNat - k))).1 (by simp [f])
      have h2 := (Finset.ext_iff.1 h (B (m - 1 + j) e)).1 (by simp [f])
      have h3 := (Finset.ext_iff.1 h (C k e)).1 (by simp [f])
      simp [f] at h1 h2 h3
      obtain ⟨h2, rfl⟩ := h2
      have := k.2
      have h4 : j = j' := Fin.ext (by omega)
      have h5 : k = k' := Fin.ext (by omega)
      subst h4 h5
      have : u = u' := by
        rcases u with _ | _ <;> rcases u' with _ | _ <;> simp at h1 ⊢ <;> omega
      rw [this]
    · have h3 := (Finset.ext_iff.1 h (C k e)).1 (by simp [f])
      simp [f] at h3
    · have h3 := (Finset.ext_iff.1 h (B (m - 1 + j) e)).1 (by simp [f])
      simp [f] at h3
    · have h3 := (Finset.ext_iff.1 h (C k' e')).2 (by simp [f])
      simp [f] at h3
    · have h1 := (Finset.ext_iff.1 h (A (j + u.toNat * m))).1 (by simp [f])
      have h2 := (Finset.ext_iff.1 h (B (m - 1 + j) false)).1 (by simp [f])
      simp [f] at h1 h2
      have h4 : j = j' := Fin.ext (by omega)
      subst h4
      have : u = u' := by
        rcases u with _ | _ <;> rcases u' with _ | _ <;> simp at h1 ⊢ <;> omega
      rw [this]
    · have h3 := (Finset.ext_iff.1 h (B (m - 1 + j) false)).1 (by simp [f])
      simp [f] at h3
    · have h3 := (Finset.ext_iff.1 h (B (m - 1 + j') e')).2 (by simp [f])
      simp [f] at h3
    · have h3 := (Finset.ext_iff.1 h (C k false)).1 (by simp [f])
      simp [f] at h3
    · have h1 := (Finset.ext_iff.1 h (A (m - 1 - k + u.toNat * m))).1 (by simp [f])
      have h2 := (Finset.ext_iff.1 h (C k false)).1 (by simp [f])
      simp [f] at h1 h2
      have h4 : k = k' := Fin.ext (by omega)
      subst h4
      have : u = u' := by
        rcases u with _ | _ <;> rcases u' with _ | _ <;> simp at h1 ⊢ <;> omega
      rw [this]
  have e : {s ∈ Pat m | s.card = 3} = Set.range f := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨-, x, y, z, h, hs⟩, h3⟩
      have hs' : s = {x, y, z} := Finset.eq_of_subset_of_card_le hs (by
        rw [h3]; exact Finset.card_le_three)
      subst hs'
      rcases x with i | ⟨j, _ | _⟩ | ⟨k, _ | _⟩ <;> rcases y with i' | ⟨j, e⟩ | ⟨k, e⟩ <;>
        rcases z with i'' | ⟨j', e'⟩ | ⟨k', e'⟩ <;> try (simp [Tri] at h; done)
      · rcases e with _ | _ <;> rcases e' with _ | _ <;> simp [Tri] at h
        obtain ⟨rfl, h1, h2, h4⟩ := h
        have hj : m - 1 + (j + 1 - m) = j := by omega
        rcases h4 with h4 | h4
        · exact ⟨.inr (.inl (⟨j + 1 - m, by omega⟩, true)), by
            simp [f, hj]; congr 2; omega⟩
        · exact ⟨.inr (.inl (⟨j + 1 - m, by omega⟩, false)), by
            simp [f, hj]; congr 2; omega⟩
      · simp [Tri] at h
        obtain ⟨rfl, h1, h2, h4, h5⟩ := h
        have hj : m - 1 + (j + 1 - m) = j := by omega
        rcases h5 with h5 | h5
        · exact ⟨.inl (⟨j + 1 - m, by omega⟩, ⟨k', h4⟩, e, false), by
            simp [f, hj]; congr 2; omega⟩
        · exact ⟨.inl (⟨j + 1 - m, by omega⟩, ⟨k', h4⟩, e, true), by
            simp [f, hj]; congr 2; omega⟩
      · rcases e with _ | _ <;> rcases e' with _ | _ <;> simp [Tri] at h
        obtain ⟨rfl, h1, h2⟩ := h
        rcases h2 with h2 | h2
        · exact ⟨.inr (.inr (⟨k, h1⟩, false)), by simp [f]; congr 2; omega⟩
        · exact ⟨.inr (.inr (⟨k, h1⟩, true)), by simp [f]; congr 2; omega⟩
    · rintro ⟨⟨j, k, e, u⟩ | ⟨j, u⟩ | ⟨k, u⟩, rfl⟩
      · have := j.2
        have := k.2
        refine and_comm.1 (mem3.2 (Or.inl ?_))
        rcases u with _ | _ <;> simp [Tri] <;> omega
      · have := j.2
        refine and_comm.1 (mem3.2 (Or.inl ?_))
        rcases u with _ | _ <;> simp [Tri] <;> omega
      · have := k.2
        refine and_comm.1 (mem3.2 (Or.inl ?_))
        rcases u with _ | _ <;> simp [Tri] <;> omega
  rw [e, Set.ncard_range_of_injective hf]
  simp [Nat.card_eq_fintype_card]
  ring

end PolyhedralSurface
