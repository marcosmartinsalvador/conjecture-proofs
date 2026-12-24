import conjectures.oberwolfach_3_4.Wheel

namespace Ober

variable {n b k M m kind P t x y : ℕ}

theorem spin_add (hM : 0 < M) (s t x : ℕ) :
    spin (k*M) M s (spin (k*M) M t x) = spin (k*M) M (t+s) x := by
  by_cases hx : x < k*M
  · obtain ⟨a₁,a₂,a₃⟩ := spin_parts (t:=t) hM hx
    obtain ⟨_,b₂,b₃⟩ := spin_parts (t:=s) hM a₁
    obtain ⟨_,c₂,c₃⟩ := spin_parts (t:=t+s) hM hx
    refine parts_ext (b₂.trans (a₂.trans c₂.symm)) ?_
    rw [b₃, c₃, a₃, Nat.mod_add_mod, Nat.add_assoc]
  · have hx := Nat.le_of_not_lt hx
    rw [spin_ge hx, spin_ge hx, spin_ge hx]

theorem night_day {F : Night} (h : nightOK n b F = true) : Day (List.range n) b F := by
  simp only [nightOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  refine ⟨h₁,h₂,?_⟩
  symm
  apply (List.nodup_range.subperm ?_).perm_of_length_le (by simp [h₃])
  exact covers_vertices h₄

theorem side_mem {F : Night} (h : (x,y) ∈ sides F) : x ∈ F.flatten ∧ y ∈ F.flatten := by
  have key {u v : ℕ} (e : (u,v) ∈ sides F) : u ∈ F.flatten := by
    obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp e
    refine List.mem_flatten.mpr ⟨l,hl,?_⟩
    have aux (x z : ℕ) (xs : List ℕ) (he : (u,v) ∈ path x z xs) :
        u = x ∨ u = z ∨ u ∈ xs := by
      induction xs generalizing x with
      | nil => simp [path] at he; grind
      | cons a as ih => simp only [path, List.mem_cons, Prod.mk.injEq] at he; grind
    cases l with
    | nil => exact (List.not_mem_nil e).elim
    | cons x xs => have := aux x x xs e; simp only [List.mem_cons]; tauto
  exact ⟨key h,key (side_flip h)⟩

theorem classes_sound {F : Night} (hF : ∀ x ∈ F.flatten, x < n) (hM : 0 < M) (hn : k*M ≤ n) {c : ℕ}
    (h : (classes n (k*M) k M m F).testBit c = true) :
    ∃ u v, (u,v) ∈ sides F ∧ (spin (k*M) M m u,spin (k*M) M m v) ∈ sides F ∧ u < n ∧ v < n ∧
      code n (k*M) k M u v = c := by
  obtain ⟨u,v,e,h⟩ := bit_marks h
  have ⟨mu,mv⟩ := side_mem e
  have mu := hF u mu
  have mv := hF v mv
  have keep {z : ℕ} (hz : z < n) : spin (k*M) M m z < n := by
    have := (spin_range (t:=m) hM hn).mem_iff.mp (List.mem_map_of_mem (List.mem_range.mpr hz))
    exact List.mem_range.mp this
  by_cases g : (arcs n F).testBit (n*spin (k*M) M m u+spin (k*M) M m v) = true
  · rw [g, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq] at h
    have g := in_arcs (keep mv) g
    rcases h with h|h
    · exact ⟨u,v,e,g,mu,mv,h⟩
    · exact ⟨v,u,side_flip e,side_flip g,mv,mu,h⟩
  · rw [Bool.not_eq_true] at g
    rw [g, Bool.cond_false, Nat.zero_testBit] at h
    exact (Bool.false_ne_true h).elim

theorem allClasses_sound {Fs : List Night} {c : ℕ}
    (h : (allClasses n P k M m Fs).testBit c = true) :
    ∃ F ∈ Fs, (classes n P k M m F).testBit c = true := by
  induction Fs with
  | nil => simp [allClasses] at h
  | cons F Fs ih =>
    rw [allClasses, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨F,by simp,h⟩
    · obtain ⟨G,hG,e⟩ := ih h; exact ⟨G,by simp [hG],e⟩

theorem diagonal_sound {d r c : ℕ} (h : (diagonal k M d r).testBit c = true) :
    ∃ i < r, c = (i*k+i)*M+d := by
  induction r with
  | zero => simp [diagonal] at h
  | succ r ih =>
    rw [diagonal, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨r,by omega,h.symm⟩
    · obtain ⟨i,hi,e⟩ := ih h; exact ⟨i,by omega,e⟩

theorem gap_solve (hM : 0 < M) {d : ℕ} (h : (y%M+M-x%M)%M = d) : y%M = (x%M+d)%M := by
  have mx := Nat.mod_lt x hM
  subst h
  rw [Nat.add_mod_mod, show x%M+(y%M+M-x%M) = y%M+M by omega, Nat.add_mod_right, Nat.mod_mod]

theorem code_split (hM : 0 < M) (hx : x < k*M) {q d : ℕ} (hd : d < M) (hq : q < k*k)
    (h : code n (k*M) k M x y = q*M+d) :
    y < k*M ∧ x/M*k+y/M = q ∧ y%M = (x%M+d)%M := by
  have lt : q*M+d < k*k*M := by
    have := Nat.mul_le_mul_right M (show q+1 ≤ k*k from hq)
    rw [Nat.succ_mul] at this; omega
  by_cases hy : y < k*M
  · simp only [code, hx, hy, Nat.blt_eq.mpr, Bool.cond_true] at h
    obtain ⟨a,b⟩ := pair_inj (Nat.mod_lt _ hM) hd h
    exact ⟨hy,a,gap_solve hM b⟩
  · simp only [code, hx, Nat.blt_eq.mpr, Bool.cond_true] at h
    rw [blt_no hy, Bool.cond_false] at h
    omega

/-- Facts about the shape that do not depend on the nights. -/
structure Shape (n k M m kind : ℕ) : Prop where
  pos : 0 < m
  turn : M = m ∨ M = 2*m
  kinds : (kind = 0 ∧ n = k*M+1 ∧ n%2 = 1) ∨ (kind = 1 ∧ n = k*M+2 ∧ k = 2) ∨
    (2 ≤ kind ∧ n = k*M+2 ∧ M%2 = 0)

theorem shape_of {j : ℕ} (h : shapeOK n k M m kind j = true) :
    Shape n k M m kind ∧ j*m = (n-1)/2 := by
  simp only [shapeOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  refine ⟨⟨h₁,h₂,?_⟩,h₃⟩
  match kind with
  | 0 => simpa [beq_iff] using h₄
  | 1 => simpa [beq_iff] using h₄
  | i+2 => right; right; simpa [beq_iff] using h₄

theorem partner_ok (h : Shape n k M m kind) : ∀ x < n, partner (k*M) M kind x < n ∧
    partner (k*M) M kind (partner (k*M) M kind x) = x ∧
    (partner (k*M) M kind x = x ↔ n%2 = 1) := by
  intro x hx
  have hM : 0 < M := by have := h.pos; have := h.turn; omega
  rcases h.kinds with ⟨rfl,_,e⟩|⟨rfl,e,rfl⟩|⟨hk,e,ev⟩
  · simp [partner, hx, e]
  · simp only [partner]
    split_ifs <;> omega
  · match kind, hk with
    | i+2, _ =>
      have pe : (k*M)%2 = 0 := by rw [Nat.mul_mod, ev, Nat.mul_zero, Nat.zero_mod]
      simp only [partner]
      by_cases lt : x < k*M
      · obtain ⟨a₁,a₂,a₃⟩ := spin_parts (t:=M/2) hM lt
        rw [ite_eq_left lt, ite_eq_left a₁]
        refine ⟨by omega,?_,?_⟩
        · rw [spin_add hM]
          have : M/2+M/2 = M := by omega
          rw [this]
          obtain ⟨_,b₂,b₃⟩ := spin_parts (t:=M) hM lt
          exact parts_ext b₂ (by rw [b₃, Nat.add_mod_right, Nat.mod_mod])
        · constructor
          · intro s
            rw [s] at a₃
            have l := Nat.mod_lt x hM
            by_cases c : x%M+M/2 < M
            · rw [Nat.mod_eq_of_lt c] at a₃; omega
            · rw [Nat.mod_eq_sub_mod (a:=x%M+M/2) (by omega),
                Nat.mod_eq_of_lt (a:=x%M+M/2-M) (by omega)] at a₃; omega
          · intro s; omega
      · rw [ite_eq_right lt]
        split_ifs <;> omega

theorem excused_sound (h : Shape n k M m kind) (hx : x < k*M)
    (e : (excused k M kind).testBit (code n (k*M) k M x y) = true) :
    y = x ∨ y = partner (k*M) M kind x := by
  have hM : 0 < M := by have := h.pos; have := h.turn; omega
  have hn : k*M ≤ n := by have := h.kinds; omega
  have diag {d r : ℕ} (hr : r < k) (hd : d < M) (e : code n (k*M) k M x y = (r*k+r)*M+d) :
      y < k*M ∧ y/M = x/M ∧ y%M = (x%M+d)%M := by
    have hq : r*k+r < k*k := by
      have := Nat.mul_le_mul_right k (show r+1 ≤ k from hr)
      rw [Nat.succ_mul] at this; omega
    obtain ⟨a₁,a₂,a₃⟩ := code_split hM hx hd hq e
    have row {z : ℕ} (hz : z < k*M) : z/M < k := by rwa [Nat.div_lt_iff_lt_mul hM]
    have := pair_inj (row a₁) hr a₂
    exact ⟨a₁,by omega,a₃⟩
  unfold excused at e
  rw [Nat.testBit_or, Bool.or_eq_true] at e
  rcases e with e|e
  · obtain ⟨r,hr,e⟩ := diagonal_sound e
    obtain ⟨_,a₂,a₃⟩ := diag hr hM e
    exact .inl (parts_ext a₂ (by simpa using a₃))
  · right
    rcases h.kinds with ⟨rfl,_,_⟩|⟨rfl,_,rfl⟩|⟨hk,_,ev⟩
    · simp at e
    · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at e
      have fx := Nat.div_add_mod x M
      have fy := Nat.div_add_mod y M
      rcases e with e|e
      · obtain ⟨a₁,a₂,a₃⟩ := code_split (n:=n) (y:=y) (q:=1) (d:=0) hM hx hM (by omega) (by omega)
        have key : ∀ q r : ℕ, q*2+r = 1 → q = 0 ∧ r = 1 := by omega
        obtain ⟨x0,y1⟩ := key _ _ a₂
        rw [x0] at fx; rw [y1] at fy
        simp only [Nat.add_zero, Nat.mod_mod] at a₃
        have : x < M := by have := Nat.mod_lt x hM; omega
        simp only [partner, this, ite_eq_left]; omega
      · obtain ⟨a₁,a₂,a₃⟩ := code_split (n:=n) (y:=y) (q:=2) (d:=0) hM hx hM (by omega) (by omega)
        have y1 : y/M < 2 := by rwa [Nat.div_lt_iff_lt_mul hM]
        have key : ∀ q r : ℕ, r < 2 → q*2+r = 2 → q = 1 ∧ r = 0 := by omega
        obtain ⟨x0,y1⟩ := key _ _ y1 a₂
        rw [x0] at fx; rw [y1] at fy
        simp only [Nat.add_zero, Nat.mod_mod] at a₃
        have : ¬ x < M := by omega
        simp only [partner, this, hx, ite_eq_left, ite_false]; omega
    · match kind, hk with
      | i+2, _ =>
        obtain ⟨r,hr,e⟩ := diagonal_sound e
        obtain ⟨_,a₂,a₃⟩ := diag hr (by omega) e
        obtain ⟨_,b₂,b₃⟩ := spin_parts (t:=M/2) hM hx
        simp only [partner, hx, ite_eq_left]
        exact parts_ext (a₂.trans b₂.symm) (a₃.trans b₃.symm)

/-- The checker is right: rotating the nights gives a plan. -/
theorem wheel_sound {a : ℕ} {Fs : List Night} (hn : n = 3*a+4*b)
    (h : wheelOK n b k M m kind Fs = true) : OP (tables a b) := by
  simp only [wheelOK, Bool.and_eq_true, List.all_eq_true, beq_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨sh,count⟩ := shape_of h₁
  have hM : 0 < M := by have := sh.pos; have := sh.turn; omega
  have le : k*M ≤ n := by have := sh.kinds; omega
  have hp := partner_ok sh
  let turned (F : Night) (t : ℕ) : Night := F.map (List.map (spin (k*M) M t))
  refine op_of (List.range n) List.nodup_range (by simp [hn])
    (Fs.flatMap fun F => (List.range m).map (turned F)) ?_ ?_ (partner (k*M) M kind) ?_ ?_
  · rw [flat_length (k:=m) (by simp), count, List.length_range]
  · intro t ht
    obtain ⟨F,hF,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact ((night_day (h₂ F hF)).map _).perm (spin_range hM le)
  · intro x hx
    obtain ⟨a₁,a₂,a₃⟩ := hp x (List.mem_range.mp hx)
    exact ⟨List.mem_range.mpr a₁,a₂,by rw [List.length_range]; exact a₃⟩
  · -- first a turning diner and anyone else
    have main {x y : ℕ} (hx : x < k*M) (hy : y < n) (ne : y ≠ x)
        (nm : y ≠ partner (k*M) M kind x) :
        ∃ t ∈ Fs.flatMap fun F => (List.range m).map (turned F), Next t x y := by
      have top : code n (k*M) k M x y < k*k*M+k*(n-k*M) := by
        have row {z : ℕ} (hz : z < k*M) : z/M < k := by rwa [Nat.div_lt_iff_lt_mul hM]
        by_cases hy' : y < k*M
        · simp only [code, hx, hy', Nat.blt_eq.mpr, Bool.cond_true]
          have := code_bound (row hx) (row hy') (Nat.mod_lt (y%M+M-x%M) hM)
          omega
        · simp only [code, hx, Nat.blt_eq.mpr, Bool.cond_true]
          rw [blt_no hy', Bool.cond_false]
          have := Nat.mul_le_mul_right (n-k*M) (show x/M+1 ≤ k from row hx)
          rw [Nat.succ_mul] at this
          omega
      have bit := congrArg (fun z : ℕ => z.testBit (code n (k*M) k M x y)) h₃
      simp only [Nat.testBit_and, Nat.testBit_or, bit_full, top, decide_true, Bool.and_true,
        Bool.or_eq_true] at bit
      rcases bit with bit|bit
      · obtain ⟨F,hF,bit⟩ := allClasses_sound bit
        have D := night_day (h₂ F hF)
        obtain ⟨u,v,e₁,e₂,hu,hv,ec⟩ := classes_sound
          (fun z hz => List.mem_range.mp (D.all.mem_iff.mp hz)) hM le bit
        have hu' : u < k*M := by
          by_contra c
          rw [code, blt_no c, Bool.cond_false] at ec
          omega
        obtain ⟨t,ht,q₁,q₂⟩ := turn_to hM le hu' hv hx hy ec
        by_cases small : t < m
        · refine ⟨turned F t,List.mem_flatMap.mpr ⟨F,hF,List.mem_map_of_mem
            (List.mem_range.mpr small)⟩,?_⟩
          have := sides_spin (P:=k*M) (M:=M) (t:=t) e₁
          rwa [q₁, q₂] at this
        · have := sh.turn
          refine ⟨turned F (t-m),List.mem_flatMap.mpr ⟨F,hF,List.mem_map_of_mem
            (List.mem_range.mpr (by omega))⟩,?_⟩
          have := sides_spin (P:=k*M) (M:=M) (t:=t-m) e₂
          rw [spin_add hM, spin_add hM, show m+(t-m) = t by omega, q₁, q₂] at this
          exact this
      · rcases excused_sound sh hx bit with e|e
        · exact (ne e).elim
        · exact (nm e).elim
    intro x hx y hy ne nm
    have hx := List.mem_range.mp hx
    have hy := List.mem_range.mp hy
    by_cases hx' : x < k*M
    · exact main hx' hy ne nm
    · by_cases hy' : y < k*M
      · obtain ⟨t,ht,e⟩ := main hy' hx (Ne.symm ne) (by
          intro e; apply nm; rw [e, (hp y hy).2.1])
        refine ⟨t,ht,?_⟩
        rw [next_sides] at e ⊢
        exact side_flip e
      · exfalso
        rcases sh.kinds with ⟨_,e,_⟩|⟨rfl,e,rfl⟩|⟨hk,e,_⟩
        · omega
        · apply nm
          simp only [partner]
          split_ifs <;> omega
        · match kind, hk with
          | i+2, _ =>
            apply nm
            simp only [partner]
            split_ifs <;> omega

end Ober
