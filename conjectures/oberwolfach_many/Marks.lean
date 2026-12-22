import conjectures.oberwolfach_many.Differences

namespace Ober

/-- Pack the pure, mixed, and fixed-point orbits consecutively. -/
def key (m r s d : ℕ) :=
  if s < 2 then
    if r = s then (if r = 0 then d-1 else m/2+d-1)
    else 2*(m/2)+d
  else 2*(m/2)+m+2*(s-2)+r

/-- 0..n-1 can be checked in one comparison using bit operations. -/
def full (n : ℕ) := 2^n - 1

def demand (n m : ℕ) :=
  let h := m/2
  let all := full (2*h + m + 2*(n-2*m))
  if n % 2 = 1 then all
  else if m % 2 = 0 then all ^^^ (2^(h-1) ||| 2^(2*h-1))
  else all ^^^ 2^(2*h)

variable {a b c w n m r s d k u v : ℕ} {S T : Night}

theorem demand_bit (pos : 0 < m) (hm : m = (n-1)/2) (hr : Required n m r s d) :
    (demand n m).testBit (key m r s d) = true := by
  obtain ⟨h₁,h₂,h₃⟩ := hr
  have bounds : key m r s d < 2*(m/2)+m+2*(n-2*m) := by
    unfold key
    split_ifs at * <;> omega
  have h : (full (2*(m/2)+m+2*(n-2*m))).testBit (key m r s d) = true := by
    simp [full,Nat.testBit_two_pow_sub_one,bounds]
  unfold demand
  dsimp only
  split
  · exact h
  split
  · have ne : m/2-1 ≠ key m r s d ∧ 2*(m/2)-1 ≠ key m r s d := by
      unfold key; split_ifs at * <;> omega
    simp [Nat.testBit_xor, Nat.testBit_or, h, ne]
  · have ne : 2*(m/2) ≠ key m r s d := by
      unfold key; split_ifs at * <;> omega
    simp [Nat.testBit_xor, h, ne]

def shorter (m d : ℕ) := if 2*d ≤ m then d else m-d

/-- For an edge in increasing order. The fallback bit is past all required keys. -/
def label (m u v : ℕ) :=
  if v < m then shorter m (v-u)-1
  else if v < 2*m then
    if u < m then 2*(m/2)+gap m u (v-m)
    else m/2+shorter m (v-u)-1
  else 2*(m/2)+m+2*(v-2*m)+(if u < m then 0 else 1)

theorem pure_rep (hr : r < 2) (lt : u < v) (hv : v < m)
    (h : Has m S T (seat m r u) (seat m r v)) :
    Represents m S T r r (shorter m (v-u)) := by
  rw [Represents, ite_eq_left hr]
  unfold shorter
  split
  · exact ⟨u,by omega,v,hv,by unfold gap; split <;> omega,h⟩
  · exact ⟨v,hv,u,by omega,by unfold gap; split <;> omega,h.flip⟩

theorem label_rep (hm : m = (n-1)/2) (hr : Required n m r s d)
    (lt : u < v) (_hv : v < n) (hu : u < 2*m)
    (h : Has m S T u v) (e : label m u v = key m r s d) :
    Represents m S T r s d := by
  obtain ⟨h₁,h₂,h₃⟩ := hr
  have sh : v-u < m → 0 < shorter m (v-u) ∧ shorter m (v-u) ≤ m/2 := by
    unfold shorter
    split <;> omega
  unfold label at e
  split at e
  · obtain ⟨_,_⟩ := sh (by omega)
    have he : r = 0 ∧ s = 0 ∧ d = shorter m (v-u) := by
      unfold key at e; split_ifs at * <;> omega
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact pure_rep (r:=0) (by decide) lt (by omega) h
  split at e
  · split at e
    · have hlt : gap m u (v-m) < m := by unfold gap; split <;> omega
      have he : r = 0 ∧ s = 1 ∧ d = gap m u (v-m) := by
        unfold key at e; split_ifs at * <;> omega
      obtain ⟨rfl,rfl,rfl⟩ := he
      simp only [Represents, show (1:ℕ) < 2 by decide, ↓reduceIte]
      refine ⟨u,by omega,v-m,by omega,rfl,?_⟩
      simpa [seat,Nat.add_sub_of_le (show m ≤ v by omega)] using h
    · obtain ⟨_,_⟩ := sh (by omega)
      have he : r = 1 ∧ s = 1 ∧ d = shorter m (v-u) := by
        unfold key at e; split_ifs at * <;> omega
      obtain ⟨rfl,rfl,rfl⟩ := he
      rw [show v-u = (v-m)-(u-m) by omega]
      apply pure_rep (by decide) (by omega) (by omega)
      simpa [seat,Nat.add_sub_of_le (show m ≤ v by omega),
        Nat.add_sub_of_le (show m ≤ u by omega)] using h
  · have he : 2 ≤ s ∧ v = 2*m+(s-2) ∧ r = (if u < m then 0 else 1) := by
      unfold key at e; split_ifs at * <;> omega
    rw [Represents, ite_eq_right (by omega), ← he.2.1, he.2.2]
    split
    · exact ⟨u,by omega,h⟩
    · refine ⟨u-m,by omega,?_⟩
      simpa [seat,Nat.add_sub_of_le (show m ≤ u by omega)] using h

/-- A mask is a lower bound on the represented orbits. -/
def Sound (n m : ℕ) (S T : Night) (mask : ℕ) :=
  ∀ r s d, Required n m r s d → mask.testBit (key m r s d) = true → Represents m S T r s d

theorem Sound.complete {mask : ℕ} (h : Sound n m S T mask) (pos : 0 < m) (hm : m = (n-1)/2)
    (e : mask &&& demand n m = demand n m) : Complete n m S T := by
  intro r s d hr
  have z := congrArg (fun x : ℕ => x.testBit (key m r s d)) e
  simp only [Nat.testBit_and, demand_bit pos hm hr, Bool.and_true] at z
  exact h r s d hr z

end Ober
