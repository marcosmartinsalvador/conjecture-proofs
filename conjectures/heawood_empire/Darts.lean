import conjectures.heawood_empire.Star

/-!
# From directed borders to a map

`D` is the set of directed borders of a triangulated surface, `nxt` walks round a triangle and
`rev` goes to the triangle on the other side; `tw d` says that the two triangles are glued with
opposite senses, and then `rev d` runs the same way as `d`.
-/

open Function

namespace HeawoodEmpire
open StarTab

theorem three {p q r : Bool} (h : p ≠ q) (h' : q ≠ r) : p = r := by
  revert p q r; decide

structure Darts (D : Type) where
  nxt : D → D
  nxt3 : ∀ d, nxt (nxt (nxt d)) = d
  nxt_ne : ∀ d, nxt d ≠ d
  rev : D → D
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  tw : D → Bool
  tw_rev : ∀ d, tw (rev d) = tw d
  root : D
  conn : ∀ g : D → Prop, (∀ d, g (nxt d) = g d) → (∀ d, g (rev d) = g d) → ∀ d, g d = g root

namespace Darts
variable {D : Type} (E : Darts D)

theorem nxt2_ne (d : D) : E.nxt (E.nxt d) ≠ d := fun h => E.nxt_ne d (by
  have := E.nxt3 d; rw [h] at this; exact this)

/-- Stepping over a border. -/
def vP : Equiv.Perm (D × Bool) :=
  Involutive.toPerm (fun x => (x.1, !x.2)) (fun x => by simp)

/-- Turning round a corner of a triangle. -/
def eP : Equiv.Perm (D × Bool) :=
  Involutive.toPerm (fun x => if x.2 then (E.nxt x.1, false) else (E.nxt (E.nxt x.1), true))
    (fun ⟨d, b⟩ => by cases b <;> simp [E.nxt3])

/-- Moving to the other triangle at a border. -/
def fP : Equiv.Perm (D × Bool) :=
  Involutive.toPerm (fun x => (E.rev x.1, xor (!E.tw x.1) x.2))
    (fun ⟨d, b⟩ => by simp [E.rev_rev, E.tw_rev])

@[simp] theorem vP_apply (d b) : (vP : Equiv.Perm (D × Bool)) (d, b) = (d, !b) := rfl
@[simp] theorem eP_true (d) : E.eP (d, true) = (E.nxt d, false) := rfl
@[simp] theorem eP_false (d) : E.eP (d, false) = (E.nxt (E.nxt d), true) := rfl
@[simp] theorem fP_apply (d b) : E.fP (d, b) = (E.rev d, xor (!E.tw d) b) := rfl

/-- The map. -/
def toMap : SurfaceMap (D × Bool) where
  nonempty := ⟨(E.root, false)⟩
  v := vP
  e := E.eP
  f := E.fP
  v_sq := fun ⟨d, b⟩ => by simp
  e_sq := fun ⟨d, b⟩ => by cases b <;> simp [E.nxt3]
  f_sq := fun ⟨d, b⟩ => by simp [E.rev_rev, E.tw_rev]
  v_ne := fun ⟨d, b⟩ => by simp
  e_ne := fun ⟨d, b⟩ => by cases b <;> simp
  f_ne := fun ⟨d, b⟩ => by simp [E.rev_ne]
  vf_comm := fun ⟨d, b⟩ => by simp
  vf_ne := fun ⟨d, b⟩ => by simp [E.rev_ne]
  corner := fun ⟨d, b⟩ => by cases b <;> simp [E.nxt_ne, E.nxt2_ne, E.nxt3]
  connected := connected_of_inv (E.root, false) (by
    intro g hv he hf
    have h0 : ∀ d b, g (d, b) = g (d, false) := by
      intro d b; cases b
      · rfl
      · exact (hv (d, false))
    have h1 := E.conn (fun d => g (d, false))
      (fun d => by rw [← h0 d true, ← he (d, true)]; rfl)
      (fun d => by have := hf (d, false); rwa [fP_apply, h0 (E.rev d)] at this)
    rintro ⟨d, b⟩
    rw [h0, h1])

@[simp] theorem toMap_v (x) : E.toMap.v x = vP x := rfl
@[simp] theorem toMap_e (x) : E.toMap.e x = E.eP x := rfl
@[simp] theorem toMap_f (x) : E.toMap.f x = E.fP x := rfl

theorem toMap_tri : E.toMap.Tri := fun ⟨d, b⟩ => by cases b <;> simp [E.nxt3]

/-- The six flags of a triangle, in order. -/
def around (y : D × Bool) (i : Fin 6) : D × Bool := (E.toMap.six y).get (i.cast (by rfl))

/-- One flag in each triangle of the star round the triangle of `d`. -/
def base (d : D) : Fin 4 → D × Bool :=
  ![(d, false), (E.rev d, !E.tw d), (E.rev (E.nxt (E.nxt d)), E.tw (E.nxt (E.nxt d))),
    (E.rev (E.nxt d), E.tw (E.nxt d))]

/-- The 24 flags of the star round the triangle of `d`. -/
def star (d : D) (k : Fin 24) : D × Bool :=
  E.around (E.base d ⟨k / 6, by omega⟩) ⟨k % 6, Nat.mod_lt _ (by decide)⟩

theorem around_e (y i) : E.eP (E.around y i) = E.around y (![1, 0, 3, 2, 5, 4] i) := by
  obtain ⟨d, b⟩ := y
  fin_cases i <;> cases b <;> simp [around, SurfaceMap.six, E.nxt3]

theorem around_v (y i) : vP (E.around y i) = E.around y (![5, 2, 1, 4, 3, 0] i) := by
  obtain ⟨d, b⟩ := y
  fin_cases i <;> cases b <;> simp [around, SurfaceMap.six, E.nxt3]

variable {T : Type} (τ : D → T) (hτ : ∀ d, τ (E.nxt d) = τ d)
include hτ

theorem around_tri (y i) : τ (E.around y i).1 = τ y.1 := by
  obtain ⟨d, b⟩ := y
  fin_cases i <;> cases b <;> simp [around, SurfaceMap.six, hτ]

set_option maxHeartbeats 1000000 in
theorem star_isStar (d : D) (h : ([d, E.rev d, E.rev (E.nxt (E.nxt d)), E.rev (E.nxt d)].map τ).Nodup) :
    IsStar E.toMap (E.star d) where
  inj := by
    have hdiv : ∀ k, τ (E.star d k).1 = ([d, E.rev d, E.rev (E.nxt (E.nxt d)), E.rev (E.nxt d)].map τ).get
        ⟨k / 6, by simp; omega⟩ := by
      intro k
      rw [star, E.around_tri τ hτ]
      generalize_proofs h1 h2
      generalize k.1 / 6 = j at h1 h2
      interval_cases j <;> rfl
    intro k l hkl
    have h1 := (hdiv k).symm.trans ((congrArg (fun x => τ x.1) hkl).trans (hdiv l))
    have h2 := congrArg Fin.val (h.injective_get h1)
    have h2 : k.1 / 6 = l.1 / 6 := h2
    simp only [star] at hkl
    have h3 : (⟨l / 6, by omega⟩ : Fin 4) = ⟨k / 6, by omega⟩ := by simp [h2]
    rw [h3, around, around] at hkl
    have h4 := congrArg Fin.val ((E.toMap.six_nodup _).injective_get hkl)
    have h4 : k.1 % 6 = l.1 % 6 := h4
    ext; omega
  e := fun k => by
    fin_cases k <;> exact E.around_e _ _
  v := fun k => by
    fin_cases k <;> exact E.around_v _ _
  f := fun k => by
    rcases h1 : E.tw d <;> rcases h2 : E.tw (E.nxt d) <;> rcases h3 : E.tw (E.nxt (E.nxt d)) <;>
      fin_cases k <;> simp [star, around, base, SurfaceMap.six, fS, E.nxt3, E.rev_rev, E.tw_rev, h1, h2, h3]

omit hτ in
/-- From directed borders, a name for every country, and a list of stars to the map we want. -/
theorem possible (hτ : ∀ d, τ (E.nxt d) = τ d) [Fintype D] {m n : ℕ} (vt : D → Fin n × Fin m)
    (hv0 : ∀ d, E.tw d = false → vt (E.rev d) = vt (E.nxt d))
    (hv1 : ∀ d, E.tw d = true → vt (E.rev d) = vt d)
    (hv2 : ∀ d, E.tw d = true → vt (E.nxt (E.rev d)) = vt (E.nxt d))
    (hsur : Surjective vt)
    (hsep : ∀ g : D → Prop, (∀ d, E.tw d = false → g (E.rev d) = g (E.nxt d)) →
      (∀ d, E.tw d = true → g (E.rev d) = g d) →
      (∀ d, E.tw d = true → g (E.nxt (E.rev d)) = g (E.nxt d)) → ∀ d d', vt d = vt d' → g d = g d')
    (L : List D) (h1 : ∀ d ∈ L, ([d, E.rev d, E.rev (E.nxt (E.nxt d)), E.rev (E.nxt d)].map τ).Nodup)
    (h2 : L.Pairwise fun a b => ∀ x ∈ [a, E.rev a, E.rev (E.nxt (E.nxt a)), E.rev (E.nxt a)],
      ∀ y ∈ [b, E.rev b, E.rev (E.nxt (E.nxt b)), E.rev (E.nxt b)], τ x ≠ τ y)
    (h3 : L ≠ [] ∨ ¬ ∃ c : D → Bool, (∀ d, c (E.nxt d) = c d) ∧ ∀ d, c (E.rev d) = xor (E.tw d) (c d))
    (h4 : ∀ i j, i ≠ j → (∃ d, (vt d).1 = i ∧ (vt (E.nxt d)).1 = j) ∨
      (∃ d, (vt d).1 = j ∧ (vt (E.nxt d)).1 = i) ∨
      ∃ a ∈ L, ∃ d ∈ [a, E.nxt a, E.nxt (E.nxt a)],
        ((vt (E.nxt (E.nxt d))).1 = i ∧ (vt (E.nxt (E.nxt (E.rev d)))).1 = j) ∨
        ((vt (E.nxt (E.nxt d))).1 = j ∧ (vt (E.nxt (E.nxt (E.rev d)))).1 = i)) :
    ∃ χ : ℤ, 12 * χ = 12 * (m * n) - (2 * Fintype.card D + 12 * L.length) ∧
      Possible false χ m n := by
  classical
  let G : D × Bool → Fin n × Fin m := fun x => vt (if x.2 then E.nxt x.1 else x.1)
  have Ge : ∀ x, G (E.toMap.e x) = G x := by
    rintro ⟨d, b⟩; cases b <;> simp [G, E.nxt3]
  have hv0' : ∀ d, E.tw d = false → vt (E.nxt (E.rev d)) = vt d := fun d h => by
    rw [← hv0 (E.rev d) (by rw [E.tw_rev, h]), E.rev_rev]
  have Gf : ∀ x, G (E.toMap.f x) = G x := by
    rintro ⟨d, b⟩
    rcases h : E.tw d <;> cases b <;> simp [G, h, hv0, hv1, hv2, hv0']
  have Gs : Surjective G := fun p => by
    obtain ⟨d, rfl⟩ := hsur p; exact ⟨(d, false), rfl⟩
  have Ce : ∀ d, cell E.toMap.e E.toMap.f (d, true) = cell E.toMap.e E.toMap.f (E.nxt d, false) :=
    fun d => (cell_left (a := E.toMap.e) (b := E.toMap.f) (d, true)).symm
  have key : ∀ d d', vt d = vt d' →
      cell E.toMap.e E.toMap.f (d, false) = cell E.toMap.e E.toMap.f (d', false) := by
    intro d d' hd
    have := hsep (fun x => cell E.toMap.e E.toMap.f (x, false) = cell E.toMap.e E.toMap.f (d', false))
      ?_ ?_ ?_ d d' hd
    · exact this.mpr rfl
    · intro d h
      have := cell_right (a := E.toMap.e) (b := E.toMap.f) (d, true)
      rw [toMap_f, fP_apply, h, Ce] at this
      exact congrArg (· = _) this
    · intro d h
      have := cell_right (a := E.toMap.e) (b := E.toMap.f) (d, false)
      rw [toMap_f, fP_apply, h] at this
      exact congrArg (· = _) this
    · intro d h
      have := cell_right (a := E.toMap.e) (b := E.toMap.f) (d, true)
      rw [toMap_f, fP_apply, h] at this
      change cell E.toMap.e E.toMap.f (E.rev d, true) = _ at this
      rw [Ce, Ce] at this
      exact congrArg (· = _) this
  have Gsep : ∀ x y, G x = G y → cell E.toMap.e E.toMap.f x = cell E.toMap.e E.toMap.f y := by
    have : ∀ x, cell E.toMap.e E.toMap.f x =
        cell E.toMap.e E.toMap.f (if x.2 then E.nxt x.1 else x.1, false) := by
      rintro ⟨d, b⟩; cases b
      · rfl
      · exact Ce d
    intro x y h
    rw [this x, this y]
    exact key _ _ h
  let φ : E.toMap.Country ≃ Fin n × Fin m := cellEquiv G Ge Gf Gs Gsep
  have hφ : ∀ x, φ (E.toMap.country x) = G x := fun x => rfl
  have hc := possible_of_stars E.toMap E.toMap_tri (n := n) (m := m) (fun C => (φ C).1) (fun i => ?_)
    (L.map E.star) ?_ ?_ ?_ ?_
  · obtain ⟨χ, h, h'⟩ := hc
    refine ⟨χ, ?_, h'⟩
    rw [h, List.length_map, Fintype.card_prod, Fintype.card_bool]; push_cast; ring
  · rw [Nat.card_congr (φ.subtypeEquiv (q := fun p : Fin n × Fin m => p.1 = i) fun C => Iff.rfl)]
    let ψ : {p : Fin n × Fin m // p.1 = i} ≃ Fin m :=
      ⟨fun p => p.1.2, fun k => ⟨(i, k), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by
        have h : a = i := h
        subst h; rfl, fun k => rfl⟩
    rw [Nat.card_congr ψ]; simp
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact E.star_isStar τ hτ d (h1 d hd)
  · rw [List.pairwise_map]
    refine h2.imp fun {a b} h i j hij => ?_
    have hmem : ∀ d k, ∃ x ∈ [d, E.rev d, E.rev (E.nxt (E.nxt d)), E.rev (E.nxt d)],
        τ x = τ (E.star d k).1 := by
      intro d k
      rw [star, E.around_tri τ hτ]
      generalize_proofs h1 h2
      generalize k.1 / 6 = j at h1 h2
      interval_cases j <;> simp [base]
    obtain ⟨x, hx, ex⟩ := hmem a i
    obtain ⟨y, hy, ey⟩ := hmem b j
    exact h x hx y hy (by rw [ex, ey, hij])
  · rcases h3 with h3 | h3
    · exact .inl (by simpa using h3)
    · refine .inr fun ⟨c, hc⟩ => h3 ⟨fun d => c (d, false), fun d => ?_, fun d => ?_⟩
      · have a1 : c (E.nxt d, false) ≠ c (d, true) := (hc (d, true)).2.1
        have a2 : c (d, true) ≠ c (d, false) := (hc (d, false)).1
        change c (E.nxt d, false) = c (d, false)
        exact three a1 a2
      · change c (E.rev d, false) = xor (E.tw d) (c (d, false))
        have a1 := (hc (d, false)).2.2
        have a2 : c (E.rev d, true) ≠ c (E.rev d, false) := (hc (E.rev d, false)).1
        rw [toMap_f, fP_apply] at a1
        rcases h : E.tw d <;> rw [h] at a1
        · rw [Bool.false_xor]
          exact three a2.symm a1
        · rw [Bool.true_xor]
          exact bool_flip a1
  · have hG : ∀ x, (φ (E.toMap.country x)).1 = (G x).1 := fun x => rfl
    intro i j hij
    simp only [hG]
    rcases h4 i j hij with ⟨d, e1, e2⟩ | ⟨d, e1, e2⟩ | ⟨a, ha, d, hd, h⟩
    · exact .inl ⟨(d, false), e1, e2⟩
    · exact .inl ⟨(d, true), e2, e1⟩
    · refine .inr ⟨E.star a, List.mem_map_of_mem ha, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have opp : ∀ (d : D) (b : Bool), G (E.toMap.v (E.toMap.e (E.rev d, b))) =
          vt (E.nxt (E.nxt (E.rev d))) := by
        intro d b; cases b <;> simp [G]
      have n0 : G (E.star a 0) = vt a := rfl
      have n4 : G (E.star a 4) = vt (E.nxt a) := by
        simp [star, around, base, SurfaceMap.six, G, E.nxt3]
      have n2 : G (E.star a 2) = vt (E.nxt (E.nxt a)) := by
        simp [star, around, base, SurfaceMap.six, G]
      have n8 : G (E.star a 8) = vt (E.nxt (E.nxt (E.rev a))) := opp a _
      have n14 : G (E.star a 14) = vt (E.nxt (E.nxt (E.rev (E.nxt (E.nxt a))))) := opp _ _
      have n20 : G (E.star a 20) = vt (E.nxt (E.nxt (E.rev (E.nxt a)))) := opp _ _
      rcases hd with rfl | rfl | rfl
      · refine ⟨1, ?_⟩
        change ((G (E.star d 8)).1 = i ∧ (G (E.star d 2)).1 = j) ∨
          ((G (E.star d 8)).1 = j ∧ (G (E.star d 2)).1 = i)
        rw [n8, n2]; tauto
      · refine ⟨0, ?_⟩
        change ((G (E.star a 0)).1 = i ∧ (G (E.star a 20)).1 = j) ∨
          ((G (E.star a 0)).1 = j ∧ (G (E.star a 20)).1 = i)
        rw [n0, n20]; rw [E.nxt3] at h; exact h
      · refine ⟨2, ?_⟩
        change ((G (E.star a 4)).1 = i ∧ (G (E.star a 14)).1 = j) ∨
          ((G (E.star a 4)).1 = j ∧ (G (E.star a 14)).1 = i)
        rw [n4, n14]; rw [E.nxt3] at h; exact h

end Darts
end HeawoodEmpire
