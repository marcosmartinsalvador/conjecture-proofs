import conjectures.bipartite_thickness.Single

namespace BT
open Finset

/-- Concatenate the interiors of two sectors and take successive pairs. -/
def point (u v h j : ℕ) := if j < h then u+j else v+(j-h)

variable {k a b d s N x z q : ℕ}

theorem split_pairs (H : Params k a b d s N) (hq : q < 2*k)
    {u v h p : ℕ} (size : h+p = d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (vp : v+p < N)
    (parity : (h%2 = 1 ∧ u+h = N ∧ v = 1 ∧ b%2 = 1 ∧ home k b q ≠ 0) ∨
      (h%2 = 0 ∧ u+h = N-1))
    {need : ℕ → Prop} (hit : ∀ y, need y →
      (∃ j < h, (u+j)%N = y) ∨ (∃ j < p, (v+j)%N = y)) :
    Paired N (b%2 = 1) (range k \ {home k b q}) need := by
  let path := fun j => (point u v h (2*j), point u v h (2*j+1))
  have hd := H.hd
  have usual : ∀ j, 2*j+1 ≠ h → (path j).2 = (path j).1+1 := by
    intro j he
    simp only [path,point]
    split_ifs <;> omega
  apply deal (hub_card hq) path
  · intro hn j _
    apply usual
    intro hj
    apply hn
    obtain ⟨_,_,_,hb,hq0⟩ := parity.resolve_right (by omega)
    exact ⟨hb, mem_sdiff.mpr ⟨mem_range.mpr (by have := H.hk; omega),by simp [Ne.symm hq0]⟩⟩
  · intro _ _
    have hk := H.hk
    rcases parity with ⟨odd,ue,ve,_⟩|⟨even,ue⟩
    · refine ⟨h/2, by omega, Or.inr ⟨trivial,?_,?_⟩, fun j _ hj => usual j (by omega)⟩
      · simp only [path,point]; split <;> omega
      · simp only [path,point]; split <;> omega
    · refine ⟨0, by omega, Or.inl ⟨usual _ (by omega),?_⟩,fun j _ _ => usual j (by omega)⟩
      intro _
      simp only [path,point]
      split_ifs <;> omega
  · intro y _ hy
    obtain ⟨i,hi,he⟩ : ∃ i < d, point u v h i % N = y := by
      rcases hit y hy with ⟨j,hj,e⟩|⟨j,hj,e⟩
      · exact ⟨j,by omega,by simpa [point,hj] using e⟩
      · exact ⟨h+j,by omega,by simpa [point] using e⟩
    refine ⟨i/2,by omega,?_⟩
    simp only [path]
    by_cases h0 : i%2 = 0
    · left; rwa [show 2*(i/2) = i by omega]
    · right; rwa [show 2*(i/2)+1 = i by omega]

/-- At most two sectors can use any hemisphere. -/
theorem hub (H : Params k a b d s N) (ha : 2 ≤ a)
    (W : ℕ → Cut) (hw : ∀ x, Row a b d s x (W x)) (hq : q < 2*k) :
    Paired N (b%2 = 1) (range k \ {home k b q})
      (fun y => ∃ x < a, (W x).active q ∧ ((W x).arc k a b d x q).inside N y) := by
  by_cases two : ∃ x z, x < z ∧ z < a ∧ (W x).active q ∧ (W z).active q
  · obtain ⟨x,z,lt,za,l,r⟩ := two
    obtain ⟨e,ql,qr,size⟩ := adjacent H (hw x) (hw z) lt za l r
    subst z
    have te := (hw x).tail_end H ha (by omega)
    have hd := H.hd
    have hk := H.hk
    have hn := H.size
    have pv := base_le (a:=a) (b:=b) (x:=x+1)
    have nz : b%2 = 1 → home k b q ≠ 0 := by
      intro ho hz
      rcases (hw x).zero H (by omega) ho l hz with ⟨_,ef,_⟩|⟨_,_,_⟩
      · unfold Cut.last at ql; omega
      · omega
    apply split_pairs H hq (u := (W x).tail k a b d x+1)
      (v := base a b (x+1)+1) size (by omega) (by omega) (by omega)
    · rcases split_parity H (hw x) (by omega) with ⟨h1,h2,h3,h4⟩|⟨h1,h2⟩
      · exact Or.inl ⟨h1, by omega, by omega,h4,nz h4⟩
      · exact Or.inr ⟨h1,by omega⟩
    · rintro y ⟨j,ja,hj,hs⟩
      have cases : j = x ∨ j = x+1 := by
        by_contra! hne
        rcases (show j < x ∨ x+1 < j by omega) with hlt|hlt
        · have := (adjacent H (hw j) (hw (x+1)) (by omega) za hj r).1
          omega
        · have := (adjacent H (hw x) (hw j) (by omega) ja l hj).1
          omega
      rcases cases with eq|eq <;> subst j
      · rw [ql,Cut.lastArc] at hs
        exact Or.inl hs
      · rw [qr,Cut.firstArc] at hs
        exact Or.inr hs
  · by_cases one : ∃ x < a, (W x).active q
    · obtain ⟨x,xa,hx⟩ := one
      apply single H hq (((W x).arc k a b d x q).u+1)
      rintro y ⟨j,ja,hj,hs⟩
      have eq : j = x := by
        rcases Nat.lt_trichotomy j x with hlt|e|hlt
        · exact (two ⟨j,x,hlt,xa,hj,hx⟩).elim
        · exact e
        · exact (two ⟨x,j,hlt,ja,hx,hj⟩).elim
      subst j
      have le : ((W x).arc k a b d x q).h ≤ d := by
        have := Fits.plen (hw x)
        have := Fits.rlen (hw x)
        unfold Cut.arc
        split_ifs <;> simp only <;> omega
      obtain ⟨i,hi,e⟩ := hs
      exact ⟨i,lt_of_lt_of_le hi le,e⟩
    · apply single H hq 0
      rintro y ⟨x,xa,hx,_⟩
      exact (one ⟨x,xa,hx⟩).elim

end BT
