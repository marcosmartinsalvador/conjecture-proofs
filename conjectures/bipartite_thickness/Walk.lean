import conjectures.bipartite_thickness.Schedule
import conjectures.bipartite_thickness.Pairs

namespace BT

/-- The starting column of an extra row. -/
def base (a b x : ℕ) := if b%2 = 1 ∧ x%2 = 0 ∧ x+1 ≠ a then 1 else 0

def Cut.afterFirst (a b x : ℕ) (w : Cut) := base a b x + w.p + 2

/-- On the final row reserve block 2k-1 immediately after the first
piece. On all other rows the last piece goes after all the pairs. -/
def Cut.mid (a b d x : ℕ) (w : Cut) :=
  w.afterFirst a b x + if x+1 = a then d+2 else 0

def Cut.gaps (a b d x : ℕ) (w : Cut) :=
  w.mid a b d x + w.t*(d+2)

def Cut.tail (k a b d x : ℕ) (w : Cut) :=
  if x+1 = a then w.afterFirst a b x else w.gaps a b d x + 2*(k-(w.t+2))

def Cut.arc (k a b d x : ℕ) (w : Cut) (q : ℕ) : Band :=
  if q = w.f then ⟨base a b x,w.p⟩
  else if q = w.last then ⟨w.tail k a b d x, w.r⟩
  else ⟨w.mid a b d x + (q-(w.f+1))*(d+2),d⟩

variable {k a b d s N x q : ℕ} {w : Cut}

theorem Cut.firstArc : w.arc k a b d x w.f = ⟨base a b x,w.p⟩ := by
  simp [Cut.arc]

theorem Cut.lastArc : w.arc k a b d x w.last = ⟨w.tail k a b d x,w.r⟩ := by
  have hn : w.last ≠ w.f := by unfold Cut.last; omega
  simp [Cut.arc, hn]

theorem base_le : base a b x ≤ 1 := by unfold base; split <;> omega

theorem Row.walk (h : Row a b d s x w) (H : Params k a b d s N) (ha : 2 ≤ a) :
    w.gaps a b d x + 2*(k-(w.t+2)) + (if x+1 = a then 0 else w.r+2) =
      base a b x+N + if x+1 = a then s else 0 := by
  have := h.count H ha
  have := H.cols
  have el := h.len
  unfold Cut.gaps Cut.mid Cut.afterFirst
  rw [Nat.mul_add,Nat.mul_two]
  by_cases e : x+1 = a
  · have := (h.final H e).2
    simp only [e, ite_true] at el ⊢
    omega
  · simp only [e, ite_false] at el ⊢
    omega

theorem Row.tail_end (h : Row a b d s x w) (H : Params k a b d s N) (ha : 2 ≤ a)
    (hn : x+1 ≠ a) :
    w.tail k a b d x + w.r + 2 = base a b x+N := by
  have := h.walk H ha
  unfold Cut.tail
  simp only [hn, ite_false] at *
  omega

theorem Row.good (h : Row a b d s x w) (H : Params k a b d s N) (hx : x < a)
    (hq : w.active q) :
    (w.arc k a b d x q).good N (b%2 = 1 ∧ home k b q = 0) := by
  have pp := Fits.ppos h
  have pl := Fits.plen h
  have rp := Fits.rpos h
  have rl := Fits.rlen h
  have hd := H.hd
  have hk := H.hk
  have hn := H.size
  have hg : 0 < (w.arc k a b d x q).h ∧ (w.arc k a b d x q).h ≤ d := by
    unfold Cut.arc
    split_ifs <;> simp only <;> omega
  refine ⟨hg.1, by omega, ?_⟩
  rintro ⟨ho,hz⟩
  rcases h.zero H hx ho hq hz with ⟨rfl,rfl,_⟩|⟨he,rfl,_⟩
  · rw [Cut.firstArc]
    have he := (H.odd ho).1
    simp [base,ho, show 1 ≠ a by omega]
    omega
  · rw [Cut.lastArc]
    have hc : base a b x = 0 := by simp [base,he]
    have := H.cols
    have := H.hb
    simp only [Cut.tail,he,ite_true,Cut.afterFirst,hc]
    omega

theorem Row.gaps_only (h : Row a b d s x w) (H : Params k a b d s N)
    (ha : 2 ≤ a) (hx : x < a) {y : ℕ} (hy : y < N)
    (hn : ¬ ∃ q < 2*k, w.active q ∧ (w.arc k a b d x q).contains N y) :
    ∃ i < 2*(k-(w.t+2)), (w.gaps a b d x + i)%N = y := by
  obtain ⟨z,hz,hl,hu⟩ : ∃ z, z%N = y ∧ base a b x ≤ z ∧ z < base a b x+N := by
    have := base_le (a:=a) (b:=b) (x:=x)
    by_cases e : base a b x ≤ y
    · exact ⟨y,Nat.mod_eq_of_lt hy,e,by omega⟩
    · exact ⟨y+N,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hy],by omega,by omega⟩
  have avoid : ∀ q, w.active q → ∀ u v, w.arc k a b d x q = ⟨u,v⟩ →
      z < u ∨ u+v+2 ≤ z := by
    intro q hq u v e
    by_contra! hbad
    refine hn ⟨q,lt_of_le_of_lt hq.2 (h.last_le H hx),hq,?_⟩
    rw [e]
    exact ⟨z-u,by simp; omega, by simp only; rwa [Nat.add_sub_of_le (by omega : u ≤ z)]⟩
  have hf := avoid w.f ⟨le_rfl,by unfold Cut.last; omega⟩ _ _ Cut.firstArc
  have he := avoid w.last ⟨by unfold Cut.last; omega, le_rfl⟩ _ _ Cut.lastArc
  have hw := h.walk H ha
  have hmid : w.mid a b d x ≤ z := by
    unfold Cut.mid Cut.afterFirst
    by_cases e : x+1 = a
    · have := (h.final H e).2
      simp only [Cut.tail,Cut.afterFirst,e,ite_true] at he ⊢
      omega
    · simp only [e,ite_false]
      omega
  have hg : w.gaps a b d x ≤ z := by
    unfold Cut.gaps
    by_contra! lt
    let j := (z-w.mid a b d x)/(d+2)
    have hj : j < w.t := (Nat.div_lt_iff_lt_mul (by omega : 0 < d+2)).mpr (by omega)
    have uj : j*(d+2) ≤ z-w.mid a b d x := Nat.div_mul_le_self _ _
    have lj : z-w.mid a b d x < (j+1)*(d+2) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul, one_mul] at lj
    clear_value j
    have ql : w.f+1+j ≠ w.last := by unfold Cut.last; omega
    have hh := avoid (w.f+1+j) ⟨by omega,by unfold Cut.last; omega⟩
      (w.mid a b d x+j*(d+2)) d (by simp [Cut.arc, ql, show w.f+1+j ≠ w.f by omega])
    omega
  refine ⟨z-w.gaps a b d x, ?_, by rwa [Nat.add_sub_of_le hg]⟩
  unfold Cut.tail at he
  split at he <;> rename_i e <;> simp only [e,ite_true,ite_false] at hw <;> omega

theorem Row.paired (h : Row a b d s x w) (H : Params k a b d s N)
    (ha : 2 ≤ a) (hx : x < a) :
    Paired N (b%2 = 1) (Finset.range k \ w.busy k b)
      (fun y => ¬ ∃ q < 2*k, w.active q ∧ (w.arc k a b d x q).contains N y) := by
  refine consecutive (u := w.gaps a b d x) (h.free H ha hx) ?_ (fun _ => h.gaps_only H ha hx)
  intro ho hz
  have hn : x+1 ≠ a := by
    intro he
    have ef := (h.final H he).1
    apply (Finset.mem_sdiff.mp hz).2
    exact Cut.mem_busy.mpr ⟨w.last, ⟨by unfold Cut.last; omega, le_rfl⟩,
      by unfold home; split_ifs <;> have := H.hk <;> omega⟩
  have p := Fits.rpos h
  have c := h.odd_count H ho
  have e := h.walk H ha
  have l := base_le (a:=a) (b:=b) (x:=x)
  have he : 1 ≤ w.gaps a b d x := by unfold Cut.gaps Cut.mid Cut.afterFirst; omega
  simp only [hn, ite_false] at e
  exact ⟨0, by omega, by omega, by omega⟩

end BT
