import conjectures.bipartite_thickness.Slots
import Mathlib.Data.Finset.Max

namespace BT
open Finset

structure Frame (k a N : ℕ) where
  move : Prop
  home : ℕ → ℕ
  active : ℕ → ℕ → Prop
  arc : ℕ → ℕ → Band
  size : 4 ≤ N
  homes : ∀ q < 2*k, home q < k
  side : ∀ q z, q < z → z < 2*k → home q = home z → q < k ∧ k ≤ z
  good : ∀ x < a, ∀ q < 2*k, active x q → (arc x q).good N (move ∧ home q = 0)
  disj : ∀ q < 2*k, ∀ x z, x < z → z < a → active x q → active z q →
    (arc x q).apart (arc z q) N

namespace Frame
variable {k a N q r y g p : ℕ}

def page (k q : ℕ) := decide (q < k)

noncomputable def col (F : Frame k a N) (i : ℕ) := rank N (F.move ∧ i = 0)

def clear (F : Frame k a N) (q g : ℕ) :=
  ∀ x < a, F.active x q → (F.arc x q).out N g

theorem has_slot (F : Frame k a N) (hq : q < 2*k) : ∃ g < N, F.clear q g := by
  classical
  let S := (range a).filter (fun x => F.active x q)
  by_cases ne : S.Nonempty
  · let z := S.max' ne
    obtain ⟨hz,act⟩ := mem_filter.mp (S.max'_mem ne)
    have za := mem_range.mp hz
    have hg := F.good z za q hq act
    refine ⟨(F.arc z q).right N,(Band.bounds hg).2.1,?_⟩
    intro x xa ha
    have le : x ≤ z := le_max' S x (mem_filter.mpr ⟨mem_range.mpr xa,ha⟩)
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst x; exact Band.clear hg
    · exact (Band.separated (F.good x xa q hq ha) hg (F.disj q hq x z lt za ha act)).2.2.1
  · refine ⟨0, by have := F.size; omega, ?_⟩
    intro x xa ha
    exact (ne ⟨x,mem_filter.mpr ⟨mem_range.mpr xa,ha⟩⟩).elim

def pole (F : Frame k a N) (q g y : ℕ) :=
  F.clear q g ∧ ¬ ∃ x < a, F.active x q ∧ (F.arc x q).inside N y

def fan (F : Frame k a N) (q x g y : ℕ) :=
  x < a ∧ F.active x q ∧ g = (F.arc x q).left N ∧ (F.arc x q).contains N y

def spoke (F : Frame k a N) (q r g y : ℕ) :=
  (r = q ∧ F.pole q g y) ∨ ∃ x, r = 2*k+x ∧ F.fan q x g y

def core (F : Frame k a N) : Core := fun i r g y side =>
  ∃ q < 2*k, F.home q = i ∧ page k q = side ∧ F.spoke q r g y

theorem other (F : Frame k a N) (hq : q < 2*k) {x z u w : ℕ}
    (fx : F.fan q x g y) (fz : F.fan q z u w) (ne : x ≠ z) :
    (F.arc x q).out N u ∧ (F.arc x q).outCol N (F.col (F.home q) w) := by
  obtain ⟨xa,hx,_,_⟩ := fx
  obtain ⟨za,hz,rfl,hw⟩ := fz
  have b := F.good x xa q hq hx
  have c := F.good z za q hq hz
  have v := Band.neighbour c hw
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have hh := Band.separated b c (F.disj q hq x z l za hx hz)
    exact ⟨hh.1,hh.2.2.2.1 _ v⟩
  · have hh := Band.separated c b (F.disj q hq z x l xa hz hx)
    exact ⟨hh.2.1,hh.2.2.2.2 _ v⟩

theorem pos {m t v : ℕ} {side : Bool} : (centre m t v side).2 > 0 := by
  unfold centre
  split <;> simp

theorem vs_fan (F : Frame k a N) (hq : q < 2*k) {x u w m : ℕ} {side : Bool}
    (hw : w < N) (ne : 2*k+x ≠ r) (fx : F.fan q x g y) (oth : F.spoke q r u w) :
    Noncross (centre m (2*k+x) g side) (F.col (F.home q) y,0)
      (centre m r u side) (F.col (F.home q) w,0) := by
  have hh := F.good x fx.1 q hq fx.2.1
  have hv := Band.neighbour hh fx.2.2.2
  obtain ⟨h1,h2⟩ : (F.arc x q).out N u ∧
      (F.arc x q).outCol N (F.col (F.home q) w) := by
    rcases oth with ⟨_,hg,hn⟩|⟨z,rfl,hz⟩
    · exact ⟨hg x fx.1 fx.2.1, Band.outside hh hw (fun h => hn ⟨x,fx.1,fx.2.1,h⟩)⟩
    · exact F.other hq fx hz (by omega)
  apply sector (e := (F.arc x q).right N) pos pos
  simp only [centre,fx.2.2.1,col]
  unfold Band.inCol at hv
  unfold Band.out at h1
  unfold Band.outCol col at h2
  omega

theorem compatible (F : Frame k a N) : Compatible (2*k+a) N k F.col F.core := by
  rintro i _ r _ s _ ne y hy w hw g u p ⟨q,hq,rfl,rfl,hr⟩ ⟨z,hz,he,hp,hs⟩
  have eq : z = q := by
    unfold page at hp
    rcases Nat.lt_trichotomy z q with lt|e|lt
    · obtain ⟨h1,h2⟩ := F.side z q lt hq he
      simp [h1,Nat.not_lt.mpr h2] at hp
    · exact e
    · obtain ⟨h1,h2⟩ := F.side q z lt hz he.symm
      simp [h1,Nat.not_lt.mpr h2] at hp
  subst z
  rcases hr with ⟨rfl,h⟩|⟨x,rfl,hx⟩
  · rcases hs with ⟨e,_⟩|⟨x,rfl,hx⟩
    · exact (ne e.symm).elim
    · exact Noncross.flip pos pos rfl rfl (F.vs_fan hq hy (Ne.symm ne) hx (Or.inl ⟨rfl,h⟩))
  · exact F.vs_fan hq hw ne hx hs

end Frame
end BT
