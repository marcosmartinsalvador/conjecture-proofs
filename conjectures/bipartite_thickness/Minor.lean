import conjectures.bipartite_thickness.Grid
import conjectures.bipartite_thickness.Faces

/-! Obtain the dual certificate for a grid minor. Keep contracting until
every non-loop joins two different marked regions. Connectivity then
leaves exactly one vertex per region. Delete all surplus edges. -/
namespace BT
open Finset
variable {N : ℕ}

def Linked (N : ℕ) (P : Pixel → Prop) (x y : Pixel) :=
  ∀ U : Pixel → Prop, U x →
    (∀ e ∈ links N, P (start e) → P (finish e) → (U (start e) ↔ U (finish e))) → U y

private theorem box_linked {p q : Pixel} (hp : p ∈ box N) (hq : q ∈ box N) :
    Linked N (fun _ => True) p q := by
  intro U hu h
  have eq (a : Pixel) (ha : a ∈ box N) : U a ↔ U (0,0) := by
    obtain ⟨x,y⟩ := a
    simp only [box,mem_product,mem_range] at ha
    obtain ⟨hx,hy⟩ := ha
    have row : U (x,y) ↔ U (0,y) := by
      induction x with
      | zero => rfl
      | succ x ih =>
        exact (h (true,x,y) (by simp [links,hy]; omega) trivial trivial).symm.trans
          (ih (by omega))
    apply row.trans
    clear row
    induction y with
    | zero => rfl
    | succ y ih =>
      exact (h (false,y,0) (by simp [links]; omega) trivial trivial).symm.trans
        (ih (by omega))
  exact (eq q hq).mpr ((eq p hp).mp hu)

variable {I : Type} {P : I → Pixel → Prop}

def Separate (P : I → Pixel → Prop) (φ : Pixel → Pixel) :=
  ∀ i j x y, P i x → P j y → φ x = φ y → i = j

private theorem contract_all (E : Finset Link) (sub : E ⊆ links N)
    (φ : Pixel → Pixel) (sep : Separate P φ)
    (d : Dual E (φ ∘ start) (φ ∘ finish) ((box N).image φ).card)
    (gone : ∀ e ∈ links N, e ∉ E → φ (start e) = φ (finish e)) :
    ∃ (D : Finset Link) (ψ : Pixel → Pixel), Separate P ψ ∧
      Dual D (ψ ∘ start) (ψ ∘ finish) ((box N).image ψ).card ∧
      (∀ e ∈ links N, ψ (start e) ≠ ψ (finish e) →
        e ∈ D ∧ ¬ Separate P (fuse (ψ (start e)) (ψ (finish e)) ∘ ψ)) := by
  induction E using Finset.strongInductionOn generalizing φ with
  | _ E ih =>
    by_cases h : ∃ e ∈ E, φ (start e) ≠ φ (finish e) ∧
        Separate P (fuse (φ (start e)) (φ (finish e)) ∘ φ)
    · obtain ⟨e,he,ne,se⟩ := h
      let p := fuse (φ (start e)) (φ (finish e))
      have eq : p (φ (start e)) = p (φ (finish e)) := by simp [p,fuse]
      refine ih (E.erase e) (erase_ssubset he) ((erase_subset _ _).trans sub)
        (p ∘ φ) se (d.contract he ne p eq ?_) ?_
      · rw [← image_image]
        exact fuse_card _ _ _
      · intro a ha hn
        by_cases ae : a = e
        · subst a; exact eq
        exact congrArg p (gone _ ha (fun am => hn (mem_erase.mpr ⟨ae,am⟩)))
    · refine ⟨E,φ,sep,d,fun e he ne => ?_⟩
      have mem : e ∈ E := by_contra fun hn => ne (gone _ he hn)
      exact ⟨mem,fun bad => h ⟨e,mem,ne,bad⟩⟩

private theorem blocked {φ : Pixel → Pixel} {a b : Pixel} (sep : Separate P φ)
    (h : ¬ Separate P (fuse a b ∘ φ)) :
    ∃ i j x y, P i x ∧ P j y ∧ φ x = a ∧ φ y = b ∧ i ≠ j := by
  unfold Separate at h
  push Not at h
  obtain ⟨i,j,x,y,hx,hy,eq,ne⟩ := h
  have diff : φ x ≠ φ y := fun e => ne (sep _ _ _ _ hx hy e)
  simp only [Function.comp_apply,fuse] at eq
  split_ifs at eq with ex ey ey
  · exact (diff (ex.trans ey.symm)).elim
  · exact ⟨i,j,x,y,hx,hy,ex,eq.symm,ne⟩
  · exact ⟨j,i,y,x,hy,hx,ey,eq,Ne.symm ne⟩
  · exact (diff eq).elim

theorem shrink [Fintype I] [Nonempty I] (s : I → Pixel)
    (inside : ∀ i, s i ∈ box N)
    (dis : ∀ i j p, P i p → P j p → i = j)
    (conn : ∀ i p, P i p → Linked N (P i) (s i) p) :
    ∃ (D : Finset Link) (φ : Pixel → Pixel), Separate P φ ∧
      Dual D (φ ∘ start) (φ ∘ finish) (Fintype.card I) ∧
      (∀ e ∈ links N, φ (start e) ≠ φ (finish e) → e ∈ D) ∧
      ∀ i p, P i p → φ p = φ (s i) := by
  have ds : Separate P id := by
    intro i j x y hx hy he
    change x = y at he
    subst y
    exact dis _ _ _ hx hy
  obtain ⟨D,φ,sep,dual,last⟩ := contract_all (links N) (Subset.refl _) id ds
    (by simpa using grid_dual N) (by intro e he hn; exact (hn he).elim)
  have both (e) (he : e ∈ links N) (ne : φ (start e) ≠ φ (finish e)) :=
    blocked sep (last e he ne).2
  have flat (i) (p) (hp : P i p) : φ p = φ (s i) := by
    apply conn i p hp (fun x => φ x = φ (s i)) rfl
    intro e he hx hy
    by_cases eq : φ (start e) = φ (finish e)
    · rw [eq]
    obtain ⟨j,k,x,y,hx',hy',ex,ey,njk⟩ := both e he eq
    exact (njk ((sep _ _ _ _ hx' hx ex).trans (sep _ _ _ _ hy' hy ey).symm)).elim
  refine ⟨D,φ,sep,?_,fun e he ne => (last e he ne).1,flat⟩
  let V := univ.image (φ ∘ s)
  have sub : (box N).image φ ⊆ V := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨i⟩ := ‹Nonempty I›
    apply box_linked (inside i) hp (fun x => φ x ∈ V)
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    intro e he _ _
    by_cases eq : φ (start e) = φ (finish e)
    · rw [eq]
    obtain ⟨j,k,x,y,hx,hy,ex,ey,_⟩ := both e he eq
    exact iff_of_true (mem_image.mpr ⟨j,mem_univ _,(flat _ _ hx).symm.trans ex⟩)
      (mem_image.mpr ⟨k,mem_univ _,(flat _ _ hy).symm.trans ey⟩)
  have size := (card_le_card sub).trans (card_image_le.trans (card_univ.le))
  obtain ⟨F,l,r,c,h,k⟩ := dual
  exact ⟨F,l,r,c.trans (Nat.add_le_add_right size _),h,k⟩

end BT
