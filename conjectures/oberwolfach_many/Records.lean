import conjectures.oberwolfach_many.Band
import conjectures.oberwolfach_many.Shell

namespace Ober

/-- The low sixteen bits record positions. The high sixteen record the
row pair and the sum of the layers after removing the two margins. -/
def flag (x y : ℕ) :=
  (if 8 ≤ x ∧ x < 24 then 2^(x-8) else 0) |||
  (if x%8 < 4 ∧ 4 ≤ y%8 ∧ x%2 = y%2 ∧ 2 ≤ x/8+y/8 ∧ x/8+y/8 < 6
   then 2^(14+8*(x/2%2)+4*(y/2%2)+x/8+y/8) else 0)

def flags : List Arc → ℕ
  | [] => 0
  | (x,y)::es => flag x y ||| flags es

def ticket (s : ℕ) (p : Link) := (flags p.arcs % 2^32) <<< (32*s)

def Found (A : Arc → Prop) (t i : ℕ) :=
  ∃ x y, (flag x y).testBit i = true ∧ A (x+16*t,y+16*t)

variable {A B : Arc → Prop} {s t i m x y : ℕ} {p : Link}

theorem Found.mono (h : Found A t i) (sub : ∀ a, A a → B a) : Found B t i := by
  obtain ⟨x,y,b,e⟩ := h
  exact ⟨x,y,b,sub _ e⟩

theorem flag_read {l : List Arc} (h : (flags l).testBit i = true) :
    ∃ x y, (flag x y).testBit i = true ∧ (x,y) ∈ l := by
  induction l with
  | nil => simp [flags] at h
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    rw [flags,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with b|b
    · exact ⟨_,_,b,.head _⟩
    obtain ⟨u,v,c,a⟩ := ih b
    exact ⟨_,_,c,.tail _ a⟩

theorem ticket_read {j : ℕ} (hi : i < 32)
    (h : (ticket s p).testBit (32*j+i) = true) :
    j = s ∧ ∀ t, Found (edges t p) t i := by
  simp only [ticket,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨_,_,h⟩ := h
  have eq : j = s := by omega
  rw [eq,Nat.add_sub_cancel_left] at h
  obtain ⟨x,y,b,e⟩ := flag_read h
  exact ⟨eq,fun t => ⟨x,y,b,Link.arc_map _ e⟩⟩

theorem flag_low {z : ℕ} (hz : z < 16) (h : (flag x y).testBit z = true) : x = 8+z := by
  unfold flag at h
  split_ifs at h <;> simp only [Nat.testBit_or,Nat.testBit_two_pow,Nat.zero_testBit,
    Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false,false_or] at h <;> omega

theorem fields {a b c i j d : ℕ} (hb : b < 2) (hc : 2 ≤ c) (hc' : c < 6)
    (hj : j < 2) (hd : d < 4)
    (e : 14+8*a+4*b+c = 16+8*i+4*j+d) : a = i ∧ b = j ∧ c = 2+d := by
  have ai : a = i := by omega
  have bj : b = j := by omega
  omega

set_option maxHeartbeats 1000000 in
theorem flag_high {j d : ℕ} (hi : i < 2) (hj : j < 2) (hd : d < 4)
    (h : (flag x y).testBit (16+8*i+4*j+d) = true) :
    x = 8*(x/8)+2*i+x%2 ∧ y = 8*(y/8)+4+2*j+x%2 ∧ x/8+y/8 = 2+d := by
  have aux := fields (a:=x/2%2) (b:=y/2%2) (c:=x/8+y/8) (by omega) (i:=i) (hj:=hj) (hd:=hd)
  have xr : x%8 < 4 → x = 8*(x/8)+2*(x/2%2)+x%2 := by
    intro hl
    have ex : x/2/2 = 2*(x/8) := by rw [Nat.div_div_eq_div_mul]; omega
    omega
  have yr : 4 ≤ y%8 → y = 8*(y/8)+4+2*(y/2%2)+y%2 := by
    intro hr
    have ey : y/2/2 = 2*(y/8)+1 := by rw [Nat.div_div_eq_div_mul]; omega
    omega
  unfold flag at h
  split_ifs at h <;> simp only [Nat.testBit_or,Nat.testBit_two_pow,Nat.zero_testBit,
    Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false,false_or] at h <;> omega

theorem block_of_flags (h : ∀ i < 32, Found A t i) : Block A t := by
  constructor
  · intro z hz
    obtain ⟨x,y,b,e⟩ := h z (by omega)
    rw [flag_low hz b,show 8+z+16*t = 16*t+8+z by omega] at e
    exact ⟨_,e⟩
  intro i j d hi hj hd
  obtain ⟨x,y,b,e⟩ := h (16+8*i+4*j+d) (by omega)
  obtain ⟨a,c,l⟩ := flag_high hi hj hd b
  refine ⟨x%2,x/8+2*t,y/8+2*t,by omega,by omega,?_⟩
  rwa [show 8*(x/8+2*t)+2*i+x%2 = x+16*t by omega,
    show 8*(y/8+2*t)+4+2*j+x%2 = y+16*t by omega]

end Ober
