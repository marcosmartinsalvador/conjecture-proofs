import conjectures.polyhedral_genus_half.Edges
import conjectures.polyhedral_genus_half.Links

/-! # Direction of the triangles: the pattern is a closed surface -/

namespace PolyhedralSurface

open Vtx

/-- The direction of every triangle, starting at its first corner in the list `Tri`. -/
def Dir (m : ℕ) : Vtx → Vtx → Vtx → Prop
  | A i, X j, Y l => i < 4 * m ∧ j < 4 * m ∧ l < 4 * m ∧
      ((j < l ∨ l + 3 ≤ j) ∧ i + j + l = 6 * m ∨ j = l + 1 ∧ i + 2 * l = 6 * m ∨
        j = l ∧ i + j = 2 * m)
  | A i, Y l, X j => i < 4 * m ∧ j < 4 * m ∧ l < 4 * m ∧
      ((j < l ∨ l + 3 ≤ j) ∧ i + j + l + 1 = 6 * m ∨ j = l + 1 ∧ i + 2 * l + 3 = 6 * m ∨
        j = l ∧ i + j = 6 * m)
  | X p, Y j, Y l => p < 4 * m ∧ j < 4 * m ∧ l < 4 * m ∧
      (j < l ∧ (j + l = 6 * m ∧ p = j ∨ j + l = 2 * m ∧ p = l ∨
          j + 1 = l ∧ (l = 3 * m ∧ p = l + 1 ∨ l = m ∧ p = l)) ∨
        l < j ∧ (j + l = 6 * m ∧ p = j ∨ j + l = 2 * m ∧ p = l ∨
          l + 1 = j ∧ (j = 3 * m ∧ p = j ∨ j = m ∧ p = j + 1)))
  | _, _, _ => False

/-- `x y z` runs in the chosen direction. -/
def O (m : ℕ) (x y z : Vtx) : Prop := Dir m x y z ∨ Dir m y z x ∨ Dir m z x y

theorem O_rot {m : ℕ} {x y z : Vtx} (h : O m x y z) : O m y z x := by
  unfold O at *; tauto

theorem O_of_Tri {m : ℕ} {x y z : Vtx} (h : Tri m x y z) : Dir m x y z ∨ Dir m x z y := by
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | j'' | j'' <;>
    try (simp [Tri] at h; done)
  · obtain ⟨h1, h2, h3, ⟨h4, h5 | h5⟩ | ⟨h4, h5 | h5⟩ | ⟨h4, h5 | h5⟩⟩ := h
    · right; simp only [Dir]; omega
    · left; simp only [Dir]; omega
    · right; simp only [Dir]; omega
    · left; simp only [Dir]; omega
    · left; simp only [Dir]; omega
    · right; simp only [Dir]; omega
  · obtain ⟨h1, h2, h3, ⟨h4 | h4, h5 | h5⟩ | ⟨h4, h5 | h5, h6 | h6⟩⟩ := h
    · right; simp only [Dir]; omega
    · left; simp only [Dir]; omega
    · left; simp only [Dir]; omega
    · right; simp only [Dir]; omega
    · left; simp only [Dir]; omega
    · right; simp only [Dir]; omega
    · right; simp only [Dir]; omega
    · left; simp only [Dir]; omega

theorem O_total {m : ℕ} {x y z : Vtx} (h : T m x y z) : O m x y z ∨ O m x z y := by
  unfold O
  rcases h with h | h | h | h | h | h <;> have := O_of_Tri h <;> tauto

theorem O_unique {m : ℕ} {x y z w : Vtx} (h : O m x y z) (h' : O m x y w) : z = w := by
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | j'' | j'' <;>
   
    first
    | (exfalso; simp [O, Dir] at h; done)
    | (rcases w with i₃ | j₃ | j₃ <;> simp [O, Dir] at h h' ⊢ <;> omega)

theorem pat_finite (m : ℕ) : (Pat m).Finite := by
  classical
  let V : Finset Vtx := (Finset.range (4 * m)).image A ∪ (Finset.range (4 * m)).image X ∪
    (Finset.range (4 * m)).image Y
  refine (V.powerset.finite_toSet).subset ?_
  rintro s ⟨-, x, y, z, h, hs⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  refine hs.trans ?_
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  have hxyz : x ∈ V ∧ y ∈ V ∧ z ∈ V := by
    rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | j'' | j'' <;>
      simp [Tri, V] at h ⊢ <;> omega
  rcases hw with rfl | rfl | rfl
  exacts [hxyz.1, hxyz.2.1, hxyz.2.2]

/-- **The pattern is a closed surface.** -/
theorem pat_closed {m : ℕ} (hm : 2 ≤ m) : IsClosedSurface (Pat m) where
  finite := pat_finite m
  nonempty := by
    have h : T m (A (2 * m)) (X 0) (Y 0) := by
      simp [T, Tri]; omega
    exact ⟨_, (mem3.2 h).2⟩
  pure := by
    rintro s ⟨-, x, y, z, h, hs⟩
    exact ⟨{x, y, z}, (mem3.2 (Or.inl h)).2, hs, (mem3.2 (Or.inl h)).1⟩
  two_triangles := by
    intro s hs h2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨w₁, w₂, hw, h⟩ := two_all hm (mem2.1 ⟨hxy, hs⟩)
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
    exact link_all hm ha hb
  connected := by
    intro a b ha hb
    have used : ∀ v, {v} ∈ Pat m → Used m v := by
      intro v hv
      obtain ⟨y, z, h⟩ := mem1.1 hv
      exact used_of_T h
    exact (edge_reach hm a (used a ha)).symm.trans (edge_reach hm b (used b hb))
  orientable := ⟨O m, fun a b c h h' => O_total (mem3.1 ⟨h, h'⟩), fun a b c => O_rot,
    fun a b c d => O_unique⟩

end PolyhedralSurface
