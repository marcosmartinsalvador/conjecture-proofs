import conjectures.bipartite_thickness.Theta

namespace BT.Theta
variable {k d N i y j r : ℕ}

def index (i j : ℕ) := if i < j then i else i-1

/-- Hub 2j misses R and hub 2j+1 misses L. Use pair number index i j
from that half of group j in the foreign layer i. -/
def offset (d r : ℕ) := if r%2 = 0 then d else 0

def first (d i r : ℕ) := start d (r/2)+1+offset d r + 2*index i (r/2)

def slot (k d i r : ℕ) :=
  if r = 2*k then d
  else if r/2 = i then (if r%2 = 0 then 0 else 2*d)
  else 2*d+2+first d i r

def layout (k d N i : ℕ) : Drawing :=
  ⟨fun r => (slot k d i r,r+1), column d N i,
    fun r y => Edge d N (slot k d i r) (column d N i y)⟩

theorem disjoint (h : i < j) : start d i + (2*d+2) ≤ start d j := by
  have := Nat.mul_le_mul_right (2*d+2) (show i+1 ≤ j from h)
  rwa [Nat.add_mul,Nat.one_mul] at this

theorem total (ht : N = k*(2*d+2)) (hj : j < k) : start d j + (2*d+2) ≤ N := by
  rw [ht]
  exact disjoint hj

theorem foreign (ne : i ≠ j) (hy : start d j ≤ y) (hu : y < start d j + (2*d+2)) :
    column d N i y = 2*d+2+y := by
  have : start d i + (2*d+2) ≤ start d j ∨ start d j + (2*d+2) ≤ start d i :=
    (Nat.lt_or_gt_of_ne ne).imp disjoint disjoint
  unfold column
  split_ifs <;> omega

theorem foreign_slot (hr : r < 2*k) (ne : i ≠ r/2) :
    slot k d i r = 2*d+2+first d i r := by
  simp [slot,ne.symm, Nat.ne_of_lt hr]

theorem slot_lt (ht : N = k*(2*d+2)) (hd : d+2 = 2*k)
    (hi : i < k) (hr : r < 2*k+1) : slot k d i r < far d N := by
  unfold slot far
  split
  · omega
  split
  · split <;> omega
  · rename_i h e
    have := total ht (show r/2 < k by omega)
    unfold first offset index
    split_ifs <;> omega

theorem valid (ht : N = k*(2*d+2)) (hd : d+2 = 2*k) (hk : k ≥ 2) (hi : i < k) :
    (layout k d N i).Valid (2*k+1) N := by
  refine ⟨fun _ _ => Nat.succ_pos _,fun _ _ _ _ h => Nat.succ.inj (congrArg Prod.snd h),
    fun _ hy _ hw => col_inj hy hw,?_⟩
  intro r hr y hy s hs w hw p e f
  apply nc (by omega : 0 < d) (col_bound hy) (col_bound hw)
    (slot_lt ht hd hi hr) (slot_lt ht hd hi hs) _ e f
  unfold slot
  split_ifs <;> omega

theorem extra (ht : N = k*(2*d+2)) (hy : y < N) :
    ∃ i < k, ∃ p, (layout k d N i).edge (2*k) y p := by
  let i := y/(2*d+2)
  have hi : i < k := (Nat.div_lt_iff_lt_mul (by omega)).2 (ht ▸ hy)
  have l : start d i ≤ y := Nat.div_mul_le_self _ _
  have u : y < start d i + (2*d+2) := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*d+2)).mp (show y/(2*d+2) < i+1 from Nat.lt_succ_self _)
    rwa [Nat.add_mul, Nat.one_mul] at this
  refine ⟨i,hi,?_⟩
  suffices Main d N d (column d N i y) true ∨ Main d N d (column d N i y) false by
    rcases this with e|e
    · exact ⟨true,Or.inl (by simpa [slot] using e)⟩
    · exact ⟨false,Or.inl (by simpa [slot] using e)⟩
  simp only [Main, column, Bool.false_eq_true, ite_false, ite_true, true_and]
  split_ifs <;> omega

theorem own (hr : r < 2*k) (hy : y < N)
    (miss : ¬ (start d (r/2)+1+offset d r ≤ y ∧
               y < start d (r/2)+1+offset d r + d)) :
    ∃ p, (layout k d N (r/2)).edge r y p := by
  have h : Main d N (slot k d (r/2) r) (column d N (r/2) y) true ∨
      Main d N (slot k d (r/2) r) (column d N (r/2) y) false := by
    simp only [Main,column,slot,far,offset,Bool.false_eq_true,ite_true,ite_false] at *
    split_ifs at * <;> omega
  rcases h with e|e
  · exact ⟨true, Or.inl e⟩
  · exact ⟨false, Or.inl e⟩

theorem away (hr : r < 2*k) (hd : d+2 = 2*k)
    (miss : start d (r/2)+1+offset d r ≤ y ∧ y < start d (r/2)+1+offset d r + d) :
    ∃ i < k, ∃ p, (layout k d N i).edge r y p := by
  let j := r/2
  let a := (y-(start d j+1+offset d r))/2
  have h : a < k-1 := by unfold a j; omega
  let i := if a < j then a else a+1
  have hj : j < k := by unfold j; omega
  have hi : i < k := by unfold i; split <;> omega
  have ne : i ≠ j := by unfold i; split <;> omega
  have eq : index i j = a := by unfold index i; split_ifs <;> omega
  have he : first d i r = start d j+1+offset d r+2*a := by
    unfold first
    rw [show index i (r/2) = a from eq]
  have hv : y = first d i r ∨ y = first d i r+1 := by rw [he]; unfold a j; omega
  have off : offset d r ≤ d := by unfold offset; split <;> omega
  have hc : column d N i y = 2*d+2+y := foreign (j:=r/2) ne (by omega) (by omega)
  refine ⟨i,hi,?_⟩
  change ∃ p, Edge d N (slot k d i r) (column d N i y) p
  rw [hc,foreign_slot hr ne]
  rcases hv with e|e
  · exact ⟨true,Or.inr ⟨by omega,by simp [e]⟩⟩
  · exact ⟨false,Or.inr ⟨by omega,by simp [e,Nat.add_assoc]⟩⟩

theorem cover (ht : N = k*(2*d+2)) (hd : d+2 = 2*k) (hk : k ≥ 2) :
    Covers (layout k d N) (2*k+1) N k := by
  refine ⟨fun _ => valid ht hd hk,?_⟩
  intro r hr y hy
  by_cases e : r = 2*k
  · subst r
    exact extra ht hy
  by_cases miss : start d (r/2)+1+offset d r ≤ y ∧ y < start d (r/2)+1+offset d r+d
  · exact away (by omega) hd miss
  · exact ⟨r/2, by omega, own (by omega) hy miss⟩

end BT.Theta
