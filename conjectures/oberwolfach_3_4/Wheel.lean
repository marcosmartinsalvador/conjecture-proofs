import conjectures.oberwolfach_3_4.Transport
import conjectures.oberwolfach_3_4.SeedSound

/-! Plans given by one or two nights and a rotation. The first `k*M` diners
form `k` rows of length `M`; the others stay where they are. -/

namespace Ober

/-- Turn every row by `t` places. -/
def spin (P M t x : ℕ) : ℕ := bif Nat.blt x P then x/M*M + (x%M+t)%M else x

/-- Who is not met: nobody, the same place in the other row, or the opposite
place in the own row. The two fixed diners do not meet each other. -/
def partner (P M kind x : ℕ) : ℕ :=
  match kind with
  | 0 => x
  | 1 => if x < M then x+M else if x < P then x-M else if x = P then P+1 else P
  | _ => if x < P then spin P M (M/2) x else if x = P then P+1 else P

/-- The number of the class of an ordered pair under the rotation. -/
def code (n P k M x y : ℕ) : ℕ :=
  bif Nat.blt x P then
    bif Nat.blt y P then (x/M*k+y/M)*M + (y%M+M-x%M)%M
    else k*k*M + (x/M*(n-P)+(y-P))
  else k*k*M + k*(n-P)

def classes (n P k M m : ℕ) (F : Night) : ℕ :=
  let A := arcs n F
  marks (fun x y => bif A.testBit (n*spin P M m x+spin P M m y) then
    2^code n P k M x y ||| 2^code n P k M y x else 0) F

def diagonal (k M d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 2^((r*k+r)*M+d) ||| diagonal k M d r

def excused (k M kind : ℕ) : ℕ :=
  diagonal k M 0 k |||
    match kind with
    | 0 => 0
    | 1 => 2^M ||| 2^(2*M)
    | _ => diagonal k M (M/2) k

def nightOK (n b : ℕ) (F : Night) : Bool :=
  F.all (fun T => Nat.beq T.length 3 || Nat.beq T.length 4) &&
    Nat.beq (F.countP fun T => T.length == 4) b && Nat.beq F.flatten.length n &&
    Nat.beq (vertexBits F) (full n)

def allClasses (n P k M m : ℕ) : List Night → ℕ
  | [] => 0
  | F::Fs => classes n P k M m F ||| allClasses n P k M m Fs

def shapeOK (n k M m kind j : ℕ) : Bool :=
  let P := k*M
  Nat.blt 0 m && (Nat.beq M m || Nat.beq M (2*m)) && Nat.beq (j*m) ((n-1)/2) &&
  match kind with
  | 0 => Nat.beq n (P+1) && Nat.beq (n%2) 1
  | 1 => Nat.beq n (P+2) && Nat.beq k 2
  | _ => Nat.beq n (P+2) && Nat.beq (M%2) 0

def wheelOK (n b k M m kind : ℕ) (Fs : List Night) : Bool :=
  shapeOK n k M m kind Fs.length && Fs.all (nightOK n b) &&
    let c := full (k*k*M + k*(n-k*M))
    Nat.beq ((allClasses n (k*M) k M m Fs ||| excused k M kind) &&& c) c

variable {n b k M m kind P t x y : ℕ}

theorem spin_lt (hx : x < P) : spin P M t x = x/M*M + (x%M+t)%M := by simp [spin, hx]
theorem spin_ge (hx : P ≤ x) : spin P M t x = x := by simp [spin, hx]

theorem spin_parts (hM : 0 < M) (hx : x < k*M) :
    spin (k*M) M t x < k*M ∧ spin (k*M) M t x / M = x/M ∧ spin (k*M) M t x % M = (x%M+t)%M := by
  rw [spin_lt hx]
  have l := Nat.mod_lt (x%M+t) hM
  refine ⟨?_,?_,?_⟩
  · have : x/M < k := by rwa [Nat.div_lt_iff_lt_mul hM]
    have := Nat.mul_le_mul_right M (show x/M+1 ≤ k from this)
    rw [Nat.succ_mul] at this
    omega
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt l, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l]

theorem parts_ext {x y : ℕ} (h : x/M = y/M) (h' : x%M = y%M) : x = y := by
  rw [← Nat.div_add_mod x M, ← Nat.div_add_mod y M, h, h']

theorem spin_injOn (hM : 0 < M) {x y : ℕ}
    (h : spin (k*M) M t x = spin (k*M) M t y) : x = y := by
  by_cases hx : x < k*M <;> by_cases hy : y < k*M
  · obtain ⟨_,a₂,a₃⟩ := spin_parts (t:=t) hM hx
    obtain ⟨_,b₂,b₃⟩ := spin_parts (t:=t) hM hy
    rw [h] at a₂ a₃
    refine parts_ext (a₂.symm.trans b₂) ?_
    have e : x%M+t ≡ y%M+t [MOD M] := a₃.symm.trans b₃
    have := Nat.ModEq.add_right_cancel' t e
    simpa [Nat.ModEq] using this
  · have := (spin_parts (t:=t) hM hx).1
    rw [spin_ge (Nat.le_of_not_lt hy)] at h; omega
  · have := (spin_parts (t:=t) hM hy).1
    rw [spin_ge (Nat.le_of_not_lt hx)] at h; omega
  · rwa [spin_ge (Nat.le_of_not_lt hx), spin_ge (Nat.le_of_not_lt hy)] at h

theorem spin_range (hM : 0 < M) (hn : k*M ≤ n) :
    ((List.range n).map (spin (k*M) M t)).Perm (List.range n) := by
  have nd : ((List.range n).map (spin (k*M) M t)).Nodup :=
    List.nodup_range.map fun _ _ h => spin_injOn hM h
  refine (nd.subperm ?_).perm_of_length_le (by simp)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at *
  by_cases h : x < k*M
  · exact (spin_parts hM h).1.trans_le hn
  · rwa [spin_ge (Nat.le_of_not_lt h)]

theorem pair_inj {M a b d e : ℕ} (hd : d < M) (he : e < M) (h : a*M+d = b*M+e) : a = b ∧ d = e :=
  index_inj hd he (by rw [Nat.mul_comm M, Nat.mul_comm M]; exact h)

theorem blt_no {x y : ℕ} (h : ¬ x < y) : Nat.blt x y = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; exact h

theorem code_bound {r s d : ℕ} (hr : r < k) (hs : s < k) (hd : d < M) :
    (r*k+s)*M+d < k*k*M := by
  have h₁ := Nat.mul_le_mul_right k (show r+1 ≤ k from hr)
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.mul_le_mul_right M (show r*k+s+1 ≤ k*k by omega)
  rw [Nat.succ_mul] at h₂
  omega

/-- Pairs with the same class number differ by a turn. -/
theorem turn_to (hM : 0 < M) (hn : k*M ≤ n) {u v : ℕ} (hu : u < k*M) (hv : v < n) (hx : x < k*M)
    (hy : y < n) (h : code n (k*M) k M u v = code n (k*M) k M x y) :
    ∃ t < M, spin (k*M) M t u = x ∧ spin (k*M) M t v = y := by
  let t := (x%M+M-u%M)%M
  have mx := Nat.mod_lt x hM
  have mu := Nat.mod_lt u hM
  have ht : (u%M+t)%M = x%M := by
    simp only [t, Nat.add_mod_mod]
    rw [show u%M+(x%M+M-u%M) = x%M+M by omega, Nat.add_mod_right, Nat.mod_mod]
  have row {z : ℕ} (hz : z < k*M) : z/M < k := by rwa [Nat.div_lt_iff_lt_mul hM]
  refine ⟨t,Nat.mod_lt _ hM,?_⟩
  obtain ⟨_,a₂,a₃⟩ := spin_parts (t:=t) hM hu
  simp only [code, hu, hx, Nat.blt_eq.mpr, Bool.cond_true] at h
  by_cases hv' : v < k*M <;> by_cases hy' : y < k*M
  · simp only [hv', hy', Nat.blt_eq.mpr, Bool.cond_true] at h
    have my := Nat.mod_lt y hM
    have mv := Nat.mod_lt v hM
    have d₁ := Nat.mod_lt (v%M+M-u%M) hM
    have d₂ := Nat.mod_lt (y%M+M-x%M) hM
    have i₁ := pair_inj d₁ d₂ h
    have i₂ := pair_inj (row hv') (row hy') i₁.1
    refine ⟨parts_ext (a₂.trans i₂.1) (a₃.trans ht),?_⟩
    obtain ⟨_,b₂,b₃⟩ := spin_parts (t:=t) hM hv'
    refine parts_ext (b₂.trans i₂.2) (b₃.trans ?_)
    have e₁ : v%M + t ≡ y%M [MOD M] := by
      have c₁ : (v%M+M-u%M) ≡ (y%M+M-x%M) [MOD M] := i₁.2
      have c₂ : t ≡ x%M+M-u%M [MOD M] := Nat.mod_modEq _ _
      have c₃ := (c₁.add c₂).add_right (u%M)
      have c₄ : v%M+M-u%M+t+u%M = v%M+t+M := by omega
      have c₅ : y%M+M-x%M+(x%M+M-u%M)+u%M = y%M+M+M := by omega
      rw [c₄, c₅] at c₃
      simpa [Nat.ModEq] using c₃
    rw [show (v%M+t)%M = y%M%M from e₁, Nat.mod_mod]
  · simp only [hv', Nat.blt_eq.mpr, Bool.cond_true] at h
    rw [blt_no hy'] at h
    have := code_bound (row hu) (row hv') (Nat.mod_lt (v%M+M-u%M) hM)
    simp only [Bool.cond_false] at h
    omega
  · simp only [hy', Nat.blt_eq.mpr, Bool.cond_true] at h
    rw [blt_no hv'] at h
    have := code_bound (row hx) (row hy') (Nat.mod_lt (y%M+M-x%M) hM)
    simp only [Bool.cond_false] at h
    omega
  · rw [blt_no hv',
      blt_no hy'] at h
    simp only [Bool.cond_false] at h
    have i := pair_inj (M:=n-k*M) (a:=u/M) (b:=x/M) (d:=v-k*M) (e:=y-k*M) (by omega) (by omega)
      (by omega)
    refine ⟨parts_ext (a₂.trans i.1) (a₃.trans ht),?_⟩
    rw [spin_ge (Nat.le_of_not_lt hv')]; omega

theorem sides_spin {F : Night} {t : ℕ} (h : (x,y) ∈ sides F) :
    Next (F.map (List.map (spin P M t))) (spin P M t x) (spin P M t y) :=
  (next_sides.mpr h).map _

end Ober
