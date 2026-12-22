import conjectures.oberwolfach_many.Rotation

namespace Ober

/-- Two ordinary rows and, when needed, either of the fixed diners. -/
def seat (m r x : ℕ) := if r = 0 then x else m + x

def Represents (m : ℕ) (S T : Night) (r s d : ℕ) : Prop :=
  if s < 2 then
    ∃ x < m, ∃ y < m, gap m x y = d ∧ Has m S T (seat m r x) (seat m s y)
  else
    ∃ x < m, Has m S T (seat m r x) (2*m+(s-2))

def Required (n m r s d : ℕ) : Prop :=
  r < 2 ∧ r ≤ s ∧
  if s < 2 then
    if r = s then 0 < d ∧ d ≤ m/2 ∧ (n % 2 = 1 ∨ 2*d ≠ m)
    else d < m ∧ (n % 2 = 1 ∨ m % 2 = 0 ∨ d ≠ 0)
  else 2*m+(s-2) < n ∧ d = 0

def Complete (n m : ℕ) (S T : Night) : Prop :=
  ∀ r s d, Required n m r s d → Represents m S T r s d

def mate (n m x : ℕ) :=
  if n % 2 = 1 then x
  else if x ≥ 2*m then (if x = 2*m then 2*m+1 else 2*m)
  else if m % 2 = 1 then (if x < m then m+x else x-m)
  else spin m (m/2) x

variable {a b c w n m r s d x y i u v : ℕ} {S T : Night}

theorem matching_mate (hn : m = (n-1)/2) (hm : 0 < m) : Matching n (mate n m) := by
  intro x hx
  by_cases ho : n % 2 = 1
  · simp [mate, ho, hx]
  by_cases h : 2*m ≤ x
  · unfold mate
    split_ifs <;> omega
  by_cases k : m % 2 = 1
  · unfold mate
    split_ifs <;> omega
  have hh : spin m (m/2) x < 2*m ∧ spin m (m/2) x ≠ x := by
    unfold spin addCol
    split_ifs <;> omega
  have inv := spin_half (m:=m) (by omega) (i:=0) (by omega) x
  have hz : spin m 0 x = x := by unfold spin addCol; split_ifs <;> omega
  rw [hz, ite_eq_left (show 0 < m / 2 by omega), Nat.zero_add] at inv
  simp [mate, ho, h, k, show ¬ spin m (m/2) x ≥ 2*m by omega, inv, hh.2]
  omega

theorem col_spin (_hi : i < m) (hx : x < m) (r : ℕ) :
    spin m i (seat m r x) = seat m r (addCol m i x) := by
  unfold spin seat addCol
  split_ifs <;> omega

theorem align (hx : x < m) (hy : y < m) (hu : u < m) (hv : v < m)
    (e : gap m x y = gap m u v) :
    ∃ i < m, addCol m i u = x ∧ addCol m i v = y := by
  refine ⟨gap m u x, ?_⟩
  unfold addCol gap at *
  split_ifs at * <;> omega

def Met (m : ℕ) (S T : Night) (x y : ℕ) := (x,y) ∈ (nights m S T).flatMap sides

theorem Met.flip (h : Met m S T x y) : Met m S T y x := by
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨l,hl,side_flip e⟩

theorem from_gap (hs : s < 2) (hx : x < m) (hy : y < m)
    (w : Represents m S T r s (gap m x y)) :
    Met m S T (seat m r x) (seat m s y) := by
  rw [Represents, ite_eq_left hs] at w
  obtain ⟨u,hu,v,hv,e,h⟩ := w
  obtain ⟨i,hi,hx',hy'⟩ := align hx hy hu hv e.symm
  have k := h.orbit hi
  rw [col_spin hi hu, col_spin hi hv, hx', hy'] at k
  exact k

theorem from_pure (q : Complete n m S T) (hr : r < 2) (hx : x < m) (hy : y < m)
    (lt : x < y) (ok : n % 2 = 1 ∨ 2*(y-x) ≠ m) :
    Met m S T (seat m r x) (seat m r y) := by
  have rep (d : ℕ) (h : 0 < d ∧ d ≤ m/2 ∧ (n % 2 = 1 ∨ 2*d ≠ m)) :
      Represents m S T r r d :=
    q r r d ⟨hr, Nat.le_refl _, by simpa [hr] using h⟩
  by_cases k : y-x ≤ m/2
  · apply from_gap hr hx hy
    apply rep
    unfold gap; split <;> omega
  · apply Met.flip
    apply from_gap hr hy hx
    apply rep
    unfold gap; split <;> omega

theorem from_fixed (q : Complete n m S T) (hr : r < 2) (hx : x < m)
    (hy : 2*m ≤ y) (hy' : y < n) :
    Met m S T (seat m r x) y := by
  have w := q r (y-2*m+2) 0 ⟨hr, by omega, by split <;> omega⟩
  rw [Represents, ite_eq_right (by omega), show 2*m+(y-2*m+2-2) = y by omega] at w
  obtain ⟨u,hu,h⟩ := w
  have hi : gap m u x < m := by unfold gap; split <;> omega
  have he : addCol m (gap m u x) u = x := by unfold addCol gap; split_ifs <;> omega
  have k := h.orbit hi
  rwa [col_spin hi hu, he, show spin m (gap m u x) y = y by
    unfold spin; split_ifs <;> omega] at k

theorem all_pairs (hn : m = (n-1)/2) (q : Complete n m S T)
    (hx : x < n) (hy : y < n) (lt : x < y) (ne : y ≠ mate n m x) : Met m S T x y := by
  by_cases f : 2*m ≤ y
  · have ordinary : x < 2*m := by
      by_contra h
      unfold mate at ne
      split_ifs at ne <;> omega
    by_cases h : x < m
    · exact from_fixed q (r:=0) (by decide) h f hy
    · simpa [seat, Nat.add_sub_of_le (show m ≤ x by omega)] using
        from_fixed q (r:=1) (x:=x-m) (by decide) (by omega) f hy
  by_cases low : y < m
  · refine from_pure q (r:=0) (x:=x) (y:=y) (by decide) (by omega) low lt ?_
    unfold mate spin addCol at ne
    split_ifs at ne <;> omega
  have eq : seat m 1 (y-m) = y := by unfold seat; split <;> omega
  by_cases h : x < m
  · have w : Required n m 0 1 (gap m x (y-m)) := by
      unfold Required
      simp only [show (1:ℕ) < 2 by decide, ↓reduceIte, Nat.zero_ne_one]
      unfold gap
      unfold mate at ne
      split_ifs at * <;> omega
    rw [← eq]
    exact from_gap (r:=0) (s:=1) (by decide) h (by omega) (q _ _ _ w)
  · have eq' : seat m 1 (x-m) = x := by unfold seat; split <;> omega
    rw [← eq, ← eq']
    refine from_pure q (by decide) (by omega) (by omega) (by omega) ?_
    unfold mate spin addCol at ne
    split_ifs at ne <;> omega

theorem develop (hm : m = (a+b+c+w-1)/2) (ha : 3 ≤ a)
    (hs : Seating a b c w S) (ht : Seating a b c w T) (q : Complete (a+b+c+w) m S T) :
    OP a b c w := by
  have hp := matching_mate hm (by omega)
  apply of_cover (nights m S T) (by rw [nights,List.length_map,List.length_range,hm]) _ hp
  · intro x hx y hy ne he
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · apply Met.flip
      apply all_pairs hm q hy hx lt
      intro e
      apply he
      rw [e, (hp y hy).2.1]
    exact all_pairs hm q hx hy lt he
  · intro t h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    apply move_seats (by omega) (List.mem_range.mp hi)
    split <;> assumption

end Ober
