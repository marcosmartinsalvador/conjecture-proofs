import conjectures.oberwolfach_full.Inventory
import conjectures.oberwolfach_full.Assemble

namespace Ober

def col (m : ℕ) (x : ℤ) := (x % (m:ℤ)).toNat

theorem col_lt {m : ℕ} (hm : 0 < m) (x : ℤ) : col m x < m := by
  have := Int.emod_lt_of_pos x (show (0:ℤ)<m by omega)
  unfold col
  omega

theorem col_mod {m : ℕ} (hm : 0 < m) (x : ℤ) : (col m x : ℤ) ≡ x [ZMOD m] := by
  have := Int.emod_nonneg x (show (m:ℤ)≠0 by omega)
  unfold col Int.ModEq
  rw [Int.toNat_of_nonneg this,Int.emod_emod]

theorem col_eq {m : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD m]) : col m x = col m y :=
  congrArg Int.toNat h

theorem col_nat {m x : ℕ} (h : x<m) : col m x = x := by
  unfold col
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem col_sub {m : ℕ} (hm : 0<m) (x y : ℤ) :
    gap m (col m x) (col m y) = col m (y-x) := by
  rw [← col_eq ((col_mod hm y).sub (col_mod hm x))]
  have hx := col_lt hm x
  have hy := col_lt hm y
  unfold gap
  split
  · rw [← col_nat (show col m y - col m x < m by omega)]
    exact congrArg (col m) (by omega)
  · rw [← col_nat (show col m y + m - col m x < m by omega)]
    apply col_eq
    exact Int.modEq_iff_dvd.mpr ⟨-1,by omega⟩

def diner (m r x : ℕ) := if r<2 then seat m r x else 2*m+(r-2)

structure Spot where
  row : ℕ
  f : Form
deriving DecidableEq

def Spot.put (p : Spot) (m k i : ℕ) := diner (modulus m k) p.row
    (col (modulus m k) (p.f.val k i))

/-- For s = 4 we ask for a vertex in each night. Otherwise the request
is for the representative with first row r and second row or fixed diner s. -/
structure Key where
  r : ℕ
  s : ℕ
  f : Form
deriving DecidableEq

def Goal (m : ℕ) (S T : Night) (r s d : ℕ) :=
  if s=4 then (∃ y, (diner m r d,y) ∈ sides S) ∧ (∃ y, (diner m r d,y) ∈ sides T)
  else Represents m S T r s d

def Key.given (a : Key) (m k i : ℕ) (S T : Night) : Prop :=
  Goal (modulus m k) S T a.r a.s (col (modulus m k) (a.f.val k i))

def Key.arc (a : Key) (m : ℕ) (p q : Spot) :=
  decide (a.r<2 ∧ a.s<4 ∧ a.r=p.row ∧ a.s=q.row) &&
    (decide (2≤a.s) || Form.same m a.f (q.f.sub p.f))

def Key.point (a : Key) (m : ℕ) (p : Spot) :=
  decide (a.s=4 ∧ a.r=p.row) &&
    (decide (2≤a.r) || Form.same m a.f p.f)

variable {a : Key} {p q : Spot} {m k i : ℕ} {S T : Night}

theorem Key.arc_sound (hm : 0<modulus m k)
    (h : a.arc m p q = true) (t : Has (modulus m k) S T (p.put m k i) (q.put m k i)) :
    a.given m k i S T := by
  simp only [arc,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨hr,hs,er,es⟩,d⟩ := h
  simp only [Spot.put,← er,← es,diner,ite_eq_left hr] at t
  rw [given,Goal,ite_eq_right (by omega),Represents]
  split
  · rename_i h
    rw [ite_eq_left h] at t
    refine ⟨_,col_lt hm _,_,col_lt hm _,?_,t⟩
    rw [col_sub hm]
    apply col_eq
    have e := Form.same_sound (d.resolve_left (by omega)) k i
    rw [Form.val_sub] at e
    exact e.symm
  · rename_i h
    rw [ite_eq_right h] at t
    exact ⟨_,col_lt hm _,t⟩

theorem Key.point_sound (h : a.point m p = true)
    (t : (∃ y, (p.put m k i,y) ∈ sides S) ∧ (∃ y, (p.put m k i,y) ∈ sides T)) :
    a.given m k i S T := by
  simp only [point,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨hs,er⟩,d⟩ := h
  rw [given,Goal,ite_eq_left hs,er]
  rcases d with d|d
  · simp only [Spot.put,diner,ite_eq_right (show ¬p.row<2 by omega)] at t ⊢
    exact t
  rw [col_eq (Form.same_sound d k i)]
  exact t

def Key.delay (a : Key) (j : ℕ) : Key := { a with f := a.f.atStep j }
theorem Key.delay_sound {j : ℕ} (h : (a.delay j).given m k i S T) :
    a.given m k (i+j) S T := by
  simpa only [given,delay,Form.val_step] using h

end Ober
