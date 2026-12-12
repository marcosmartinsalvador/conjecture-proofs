import conjectures.bipartite_thickness.Dual
import conjectures.bipartite_thickness.Statement
import Mathlib.Data.Fintype.BigOperators

namespace BT
open Finset
variable {m n : ℕ} {A : Finset (Fin m × Fin n)}

def Joins (s t x y : Pixel) := (s = x ∧ t = y) ∨ (s = y ∧ t = x)

theorem Joins.unique {s t x y u v : Pixel} (h : Joins s t x y)
    (k : Joins s t u v) (ne : x ≠ v) : x = u ∧ y = v := by
  unfold Joins at *
  grind

/-- A nonempty subgraph of a simple bipartite graph with no leaves
has at least four edges. Take three sides of a walk, then extend it. -/
private theorem four (ne : A.Nonempty)
    (rows : ∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ b.1 = a.1)
    (cols : ∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ b.2 = a.2) : 4 ≤ A.card := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,ba,br⟩ := rows a ha
  obtain ⟨c,hc,ca,cc⟩ := cols a ha
  obtain ⟨d,hd,db,dc⟩ := cols b hb
  have bc : b.2 ≠ a.2 := fun h => ba (Prod.ext br h)
  have bd : b ≠ c := fun h => bc (h ▸ cc)
  have da : d ≠ a := fun h => bc (dc.symm.trans (congrArg Prod.snd h))
  have dd : d ≠ c := fun h => bc (dc.symm.trans ((congrArg Prod.snd h).trans cc))
  have sub : ({d,b,c,a} : Finset _) ⊆ A := by
    intro x hx
    simp at hx
    grind
  simpa [dd,db,da,bd,ba,ca] using card_le_card sub

theorem face_bound {α : Type} [DecidableEq α] (i : Fin m × Fin n → α)
    (R : Fin m → Pixel) (C : Fin n → Pixel) (ir : Function.Injective R)
    (ic : Function.Injective C) (dis : ∀ x y, R x ≠ C y)
    (s t : α → Pixel)
    (joins : ∀ a ∈ A, Joins (s (i a)) (t (i a)) (R a.1) (C a.2))
    (d : Dual (A.image i) s t (m+n)) (hs : 3 ≤ m+n) :
    A.card ≤ 2*(m+n-2) := by
  have inj : Set.InjOn i A := by
    intro a ha b hb eq
    have h := joins a ha
    rw [eq] at h
    obtain ⟨l,r⟩ := h.unique (joins b hb) (dis _ _)
    exact Prod.ext (ir l) (ic r)
  obtain ⟨F,l,r,c,h,k⟩ := d
  rw [card_image_of_injOn inj] at c
  by_cases small : F.card ≤ 1
  · omega
  let B (p : Pixel) := A.filter fun a => l (i a) ≠ r (i a) ∧ (l (i a) = p ∨ r (i a) = p)
  let delta (p q : Pixel) : ℤ := if q = p then 1 else 0
  have many (p : Pixel) (hp : p ∈ F) : 4 ≤ (B p).card := by
    have nz (a) : a ∈ B p ↔ a ∈ A ∧ delta p (l (i a)) ≠ delta p (r (i a)) := by
      simp only [B,mem_filter,delta]
      split_ifs <;> grind
    have ne : (B p).Nonempty := by
      by_contra hn
      have eq : ∀ e ∈ A.image i, delta p (l e) = delta p (r e) := by
        intro e he
        obtain ⟨a,ha,rfl⟩ := mem_image.mp he
        exact by_contra fun bad => hn ⟨a,(nz a).mpr ⟨ha,bad⟩⟩
      apply small
      apply card_le_one.mpr
      have same (a) (ha : a ∈ F) : a = p := by
        have := k _ eq a ha p hp
        by_contra he
        simp [delta,he] at this
      exact fun a ha b hb => (same a ha).trans (same b hb).symm
    have other (a) (ha : a ∈ B p) (x : Pixel) (hx : x = R a.1 ∨ x = C a.2) :
        ∃ b ∈ B p, b ≠ a ∧ (x = R b.1 ∨ x = C b.2) := by
      by_contra hn
      have hb := h (delta p) (delta x)
      rw [sum_image inj, sum_eq_single_of_mem a ((nz a).mp ha).1] at hb
      · have diff := ((nz a).mp ha).2
        have neq := dis a.1 a.2
        rcases joins a ((nz a).mp ha).1 with ⟨u,v⟩|⟨u,v⟩ <;>
          rcases hx with rfl|rfl <;>
          simp [u,v,delta,neq,Ne.symm neq,sub_eq_zero] at hb <;> first | exact diff hb | exact diff hb.symm
      · intro b hba hne
        by_cases he : delta p (l (i b)) = delta p (r (i b))
        · rw [he,sub_self,zero_mul]
        have off : ¬ (x = R b.1 ∨ x = C b.2) :=
          fun bad => hn ⟨b,(nz b).mpr ⟨hba,he⟩,hne,bad⟩
        obtain ⟨u,v⟩ := not_or.mp off
        rcases joins b hba with ⟨j,o⟩|⟨j,o⟩ <;> simp [j,o,delta,Ne.symm u,Ne.symm v]
    apply four ne
    · intro a ha
      obtain ⟨b,hb,ba,eq⟩ := other a ha _ (Or.inl rfl)
      exact ⟨b,hb,ba,ir (eq.resolve_right (dis _ _)).symm⟩
    · intro a ha
      obtain ⟨b,hb,ba,eq⟩ := other a ha _ (Or.inr rfl)
      exact ⟨b,hb,ba,ic (eq.resolve_left (Ne.symm (dis _ _))).symm⟩
  have count : F.card * 4 ≤ A.card * 2 := by
    calc
      _ = ∑ _p ∈ F, 4 := by simp
      _ ≤ ∑ p ∈ F, (B p).card := sum_le_sum many
      _ ≤ _ := by
        simp only [B, card_filter]
        rw [sum_comm]
        apply sum_le_card_nsmul
        intro a _
        rw [sum_boole, Nat.cast_id]
        have sub : (F.filter fun p => l (i a) ≠ r (i a) ∧
            (l (i a) = p ∨ r (i a) = p)) ⊆ {l (i a), r (i a)} := by
          intro p hp
          simp only [mem_insert,mem_singleton]
          exact ((mem_filter.mp hp).2.2).imp Eq.symm Eq.symm
        exact le_trans (card_le_card sub) (by simpa using card_insert_le (l (i a)) {r (i a)})
  omega

end BT
