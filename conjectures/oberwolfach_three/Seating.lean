import conjectures.oberwolfach_three.Geometry

namespace Ober.Layout

variable {g : Layout} {r i x a b c : ℕ} {S : Night} {p q : Duo} {t w : Tile}

theorem rows (h : g.OK) (fp : Fills t p 0 (r+2)) (fq : Fills w q 0 (r+2))
    (ps : g.Contains false r p S) (qs : g.Contains true r q S)
    (ends : ∀ y, y < g.m → g.outside y → g.put r (seat g.m i y) ∈ S.flatten)
    (hi : i < 2) (hx : x < g.M r) : seat (g.M r) i x ∈ S.flatten := by
  have cfg := h
  unfold OK at cfg
  unfold M at hx
  have gap (y : ℕ) (hy : y < g.m) (ho : g.outside y) (e : g.col r y = x) :
      seat (g.M r) i x ∈ S.flatten := by
    have := ends y hy ho
    rwa [put_seat hy, e] at this
  by_cases a : x < 4+2*r
  · simpa [start] using (ps.band fp hi (x:=x) (by omega)).1
  by_cases b : x ≤ g.t+4+2*r
  · apply gap (x-2*r) (by omega) (by unfold outside; omega)
    unfold col speed; split_ifs <;> omega
  by_cases c : x ≤ g.t+8+4*r
  · have := (ps.band fp hi (x:=g.D r-x) (by unfold D; omega)).2
    rwa [show g.start false r + (g.D r-(g.D r-x)) = x by simp [start,D]; omega] at this
  by_cases d : x < g.q+4*r
  · apply gap (x-4*r) (by omega) (by unfold outside; omega)
    unfold col speed; split_ifs <;> omega
  by_cases e : x < g.q+4+6*r
  · have := (qs.band fq hi (x:=x-(g.q+4*r)) (by omega)).1
    rwa [show g.start true r + (x-(g.q+4*r)) = x by simp [start]; omega] at this
  by_cases f : x ≤ g.q+g.t+4+6*r
  · apply gap (x-6*r) (by omega) (by unfold outside; omega)
    unfold col speed; split_ifs <;> omega
  by_cases l : x ≤ g.q+g.t+8+8*r
  · have := (qs.band fq hi (x:=g.q+4*r+g.D r-x) (by unfold D; omega)).2
    rwa [show g.start true r + (g.D r-(g.q+4*r+g.D r-x)) = x by
      simp [start,D]; omega] at this
  apply gap (x-8*r) (by omega) (by unfold outside; omega)
  unfold col speed; split_ifs <;> omega

def Remainder (g : Layout) (r : ℕ) (S : Night) :=
  (∀ i < 2, ∀ y < g.m, g.outside y → g.put r (seat g.m i y) ∈ S.flatten) ∧
  ∀ x, 2*g.m ≤ x → x < g.n → g.put r x ∈ S.flatten

theorem seating (h : g.OK) (fp : Fills t p 0 (r+2)) (fq : Fills w q 0 (r+2))
    (ps : g.Contains false r p S) (qs : g.Contains true r q S)
    (ends : g.Remainder r S) (eq : a+b+c = g.N r)
    (lens : S.map List.length = [a,b,c]) : Seating a b c S := by
  have sub : List.range (a+b+c) ⊆ S.flatten := by
    intro x hx
    rw [List.mem_range,eq,N] at hx
    by_cases small : x < g.M r
    · exact rows h fp fq ps qs (ends.1 0 (by decide)) (by decide) small
    by_cases med : x < 2*g.M r
    · have hx' := rows h fp fq ps qs (ends.1 1 (by decide)) (by decide) (x:=x-g.M r) (by omega)
      simpa [seat,Nat.add_sub_of_le (Nat.le_of_not_gt small)] using hx'
    unfold M at med
    have := ends.2 (x-16*r) (by omega) (by omega)
    rwa [show g.put r (x-16*r) = x by unfold put; split_ifs <;> omega] at this
  refine ⟨lens, ((List.nodup_range.subperm sub).perm_of_length_le ?_).symm⟩
  rw [List.length_flatten, lens, List.length_range]
  simp [Nat.add_assoc]

end Ober.Layout
