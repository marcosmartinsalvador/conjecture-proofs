import conjectures.oberwolfach_3_4.Inflate

/-! Frame, fillings and one last schedule together give a whole plan. -/

namespace Ober

/-- Nights for a group of `G` diners who share `h` extra diners with the other
groups: `G/2` nights with the extras, `f` nights without them. Pairs of two
extras are not asked for. Diners `G, G+1, ...` are the extras. -/
structure Filling (G h f b c : ℕ) (F : ℕ → Night) (p : ℕ → ℕ) : Prop where
  whole : ∀ k < G/2, Day (List.range (G+h)) b (F k)
  alone : ∀ k < f, Day (List.range G) c (F (G/2+k))
  mate : ∀ x < G, p x < G ∧ p (p x) = x ∧ (p x = x ↔ h % 2 = 1)
  cover : ∀ x < G, ∀ y < G+h, y ≠ x → y ≠ p x → ∃ k < G/2+f, Next (F k) x y

/-- Diner `u` of group `i`; from `G` on these are the extras, kept as group `e`. -/
def place (e i G u : ℕ) : Point := if u < G then (i,u) else (e,u-G)

theorem place_range (e i G h : ℕ) : (List.range (G+h)).map (place e i G) =
    (List.range G).map (Prod.mk i) ++ (List.range h).map (Prod.mk e) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro u hu
    simp [place, List.mem_range.mp hu]
  · apply List.map_congr_left
    intro u _
    simp [place]

theorem sum_erase (l : List ℕ) (g : ℕ → ℕ) {i : ℕ} (h : i ∈ l) :
    ((l.erase i).map g).sum + g i = (l.map g).sum := by
  have := ((List.perm_cons_erase h).map g).sum_eq
  simp only [List.map_cons, List.sum_cons] at this
  omega

theorem sum_groups (L g₀ : ℕ) (k : ℕ) :
    ((List.range (L+1)).map fun i => k * (if i = L then g₀ else 12)).sum = k*(12*L+g₀) := by
  rw [List.range_succ, List.map_append, List.sum_append]
  have : ((List.range L).map fun i => k * (if i = L then g₀ else 12)) =
      List.replicate L (k*12) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right (by have := List.mem_range.mp hi; omega)]
  rw [this]
  simp
  ring

theorem assemble {L h g₀ a b : ℕ} (hg : g₀ = 6 ∨ g₀ = 12) (hh : 1 ≤ h)
    (total : 3*a+4*b = 48*L+4*g₀+h)
    (frame : Frame (List.range (L+1)) fun i => if i = L then g₀ else 12)
    (q c w : ℕ → ℕ) (F : ℕ → ℕ → Night) (p : ℕ → ℕ → ℕ)
    (fill : ∀ i < L, Filling 48 h ((h-1)/2) (q i) (c i) (F i) (p i))
    (last : ∀ k < 2*g₀+(h-1)/2, Day (List.range (4*g₀+h)) (q L) (F L k))
    (lastMate : ∀ x < 4*g₀+h, p L x < 4*g₀+h ∧ p L (p L x) = x ∧ (p L x = x ↔ h % 2 = 1))
    (lastCover : ∀ x < 4*g₀+h, ∀ y < 4*g₀+h, y ≠ x → y ≠ p L x →
      ∃ k < 2*g₀+(h-1)/2, Next (F L k) x y)
    (units : ∀ i ≤ L, 3*w i + q i = b)
    (room : ∀ i < L, 3*w i ≤ 12*L+g₀-12) (roomL : 3*w L ≤ 12*L)
    (rest : ((List.range L).map c).sum + q L = b) : OP (tables a b) := by
  classical
  let g (i : ℕ) : ℕ := if i = L then g₀ else 12
  change Frame (List.range (L+1)) g at frame
  have gL : g L = g₀ := by simp [g]
  have gi {i : ℕ} (hi : i < L) : g i = 12 := by simp [g, Nat.ne_of_lt hi]
  have geven (i : ℕ) : 4*(g i/2) = 2*g i := by
    simp only [g]; split <;> omega
  obtain ⟨R,rows,meet⟩ := frame
  let f := (h-1)/2
  let extra : List Point := (List.range h).map (Prod.mk (L+1))
  let V : List Point := (List.range (L+1)).flatMap (crowd g) ++ extra
  let at' (i : ℕ) := place (L+1) i (4*g i)
  let N (i k : ℕ) : List (List Point) :=
    outer (w i) (k%4) (R i (k/4)) ++ (F i k).map (List.map (at' i))
  let M (k : ℕ) : List (List Point) :=
    (List.range L).flatMap (fun i => (F i (24+k)).map (List.map (at' i))) ++
      (F L (2*g₀+k)).map (List.map (at' L))
  let days := (List.range (L+1)).flatMap (fun i => (List.range (2*g i)).map (N i)) ++
    (List.range f).map M
  -- the nights with the extras, for every group alike
  have whole {i : ℕ} (hi : i ≤ L) {k : ℕ} (hk : k < 2*g i) :
      Day (List.range (4*g i+h)) (q i) (F i k) := by
    rcases Nat.lt_or_eq_of_le hi with hi|rfl
    · rw [gi hi] at hk ⊢; exact (fill i hi).whole k hk
    · rw [gL] at hk ⊢; exact last k (by omega)
  have place_all (i : ℕ) : (List.range (4*g i+h)).map (at' i) = crowd g i ++ extra :=
    place_range _ _ _ _
  have size : V.length = 48*L+4*g₀+h := by
    simp only [V, extra, List.length_append, List.length_flatMap, crowd, List.length_map,
      List.length_range]
    rw [show (fun i => 4*g i) = fun i => 4*(if i = L then g₀ else 12) from rfl, sum_groups]
    ring
  have memV (x : Point) : x ∈ V ↔ (x.1 ≤ L ∧ x.2 < 4*g x.1) ∨ (x.1 = L+1 ∧ x.2 < h) := by
    obtain ⟨i,u⟩ := x
    simp only [V, extra, crowd, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro (⟨j,hj,v,hv,rfl,rfl⟩|⟨v,hv,rfl,rfl⟩)
      · exact .inl ⟨by omega,hv⟩
      · exact .inr ⟨rfl,hv⟩
    · rintro (⟨hi,hu⟩|⟨rfl,hu⟩)
      · exact .inl ⟨i,by omega,u,hu,rfl,rfl⟩
      · exact .inr ⟨u,hu,rfl,rfl⟩
  have nd : V.Nodup := by
    refine List.nodup_append.mpr ⟨?_,List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2,?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2,?_⟩
      refine List.nodup_range.imp ?_
      intro i j ne z hz hz'
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨_,_,e⟩ := List.mem_map.mp hz'
      exact ne (Prod.mk.inj e).1.symm
    · intro x hx y hy e
      subst e
      obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,e⟩ := List.mem_map.mp hy
      have := (Prod.mk.inj e).1
      have := List.mem_range.mp hi
      omega
  -- a last group with the extras, numbered as in the last schedule
  let idx (x : Point) : ℕ := if x.1 = L then x.2 else 4*g₀+x.2
  have idx_lt {x : Point} (hx : x ∈ V) (h' : L ≤ x.1) : idx x < 4*g₀+h ∧ at' L (idx x) = x := by
    obtain ⟨i,u⟩ := x
    rcases (memV _).mp hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have e : i = L := Nat.le_antisymm h₁ h'
      subst e
      simp only [gL] at h₂
      simp only [idx, ite_eq_left, at', place, gL, h₂]
      exact ⟨by omega,trivial⟩
    · simp only at h₁ h₂
      subst h₁
      have : ¬ (L+1 = L) := by omega
      simp only [idx, this, ite_false, at', place, gL]
      refine ⟨by omega,?_⟩
      rw [ite_eq_right (by omega)]; simp
  have at_back {u : ℕ} (hu : u < 4*g₀+h) : at' L u ∈ V ∧ L ≤ (at' L u).1 ∧ idx (at' L u) = u := by
    simp only [at', place, gL]
    split
    · refine ⟨(memV _).mpr (.inl ⟨le_rfl,by simpa [gL]⟩),le_rfl,by simp [idx]⟩
    · refine ⟨(memV _).mpr (.inr ⟨rfl,by simp only; omega⟩),by simp,?_⟩
      simp only [idx, show ¬ (L+1 = L) by omega, ite_false]; omega
  let P (x : Point) : Point := if x.1 < L then (x.1,p x.1 x.2) else at' L (p L (idx x))
  refine op_of V nd (by rw [size, total]) days ?_ ?_ P ?_ ?_
  · -- the number of nights
    rw [size]
    simp only [days, List.length_append, List.length_flatMap, List.length_map, List.length_range]
    rw [show (fun i => 2*g i) = fun i => 2*(if i = L then g₀ else 12) from rfl, sum_groups]
    simp only [f]; omega
  · -- every night is a seating
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      have hk := List.mem_range.mp hk
      have le : i ≤ L := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      have hk' : k/4 < g i/2 := by have := geven i; omega
      obtain ⟨three,part⟩ := rows i hi (k/4) hk'
      have len := part.length_eq
      rw [flatten_threes' three, List.length_flatMap] at len
      have len : 3*(R i (k/4)).length = (((List.range (L+1)).erase i).map g).sum := by
        rw [len]; congr 2; funext j; simp [people]
      have se := sum_erase _ g hi
      have sg := sum_groups L g₀ 1
      simp only [Nat.one_mul] at sg
      have sg : ((List.range (L+1)).map g).sum = 12*L+g₀ := sg
      have enough : w i ≤ (R i (k/4)).length := by
        rcases Nat.lt_or_eq_of_le le with lt|rfl
        · have := room i lt; rw [gi lt] at se; omega
        · rw [gL] at se; omega
      have d := (outer_day (s:=k%4) (Nat.mod_lt _ (by omega)) three enough).append
        ((whole le hk).map (at' i))
      rw [units i le, place_all] at d
      refine d.perm ?_
      have e₁ : ((R i (k/4)).flatten.flatMap four).Perm
          (((List.range (L+1)).erase i).flatMap (crowd g)) := by
        refine (part.flatMap_right _).trans (List.Perm.of_eq ?_)
        rw [List.flatMap_assoc]
        exact List.flatMap_congr fun j _ => people_four g j
      have e₂ : ((List.range (L+1)).flatMap (crowd g)).Perm
          (crowd g i ++ ((List.range (L+1)).erase i).flatMap (crowd g)) :=
        (List.perm_cons_erase hi).flatMap_right _
      rw [← List.append_assoc]
      exact ((e₁.append_right _).trans (List.perm_append_comm.trans e₂.symm)).append_right _
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      have hk := List.mem_range.mp hk
      have d := (Day.bind (List.range L) (crowd g) c
        (fun i => (F i (24+k)).map (List.map (at' i))) (by
          intro i hi
          have hi := List.mem_range.mp hi
          have := ((fill i hi).alone k hk).map (at' i)
          refine this.perm (List.Perm.of_eq ?_)
          simp only [crowd, gi hi]
          apply List.map_congr_left
          intro u hu
          have := List.mem_range.mp hu
          simp only [at', place, gi hi]
          rw [ite_eq_left (by omega)])).append ((last (2*g₀+k) (by omega)).map (at' L))
      have pl := place_all L
      rw [gL] at pl
      rw [rest, pl] at d
      refine d.perm (List.Perm.of_eq ?_)
      simp only [V]
      rw [List.range_succ, List.flatMap_append]
      simp
  · -- the diners who do not meet
    intro x hx
    by_cases lt : x.1 < L
    · have hu : x.2 < 48 := by
        rcases (memV _).mp hx with ⟨_,h₂⟩|⟨h₁,_⟩
        · rwa [gi lt] at h₂
        · omega
      obtain ⟨a₁,a₂,a₃⟩ := (fill x.1 lt).mate x.2 hu
      have e : P x = (x.1,p x.1 x.2) := by simp only [P, ite_eq_left lt]
      rw [e]
      refine ⟨(memV _).mpr (.inl ⟨by simp only; omega,by simp only [gi lt]; exact a₁⟩),?_,?_⟩
      · simp only [P, ite_eq_left lt, a₂]
      · rw [size]
        have : (48*L+4*g₀+h)%2 = h%2 := by omega
        rw [this, ← a₃]
        exact ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext rfl e⟩
    · obtain ⟨i₁,i₂⟩ := idx_lt hx (Nat.le_of_not_lt lt)
      obtain ⟨a₁,a₂,a₃⟩ := lastMate _ i₁
      obtain ⟨b₁,b₂,b₃⟩ := at_back a₁
      have e : P x = at' L (p L (idx x)) := by simp only [P, ite_eq_right lt]
      rw [e]
      refine ⟨b₁,?_,?_⟩
      · simp only [P, ite_eq_right (Nat.not_lt.mpr b₂), b₃, a₂, i₂]
      · rw [size]
        have : (48*L+4*g₀+h)%2 = h%2 := by omega
        rw [this, ← a₃]
        constructor
        · intro e
          have := congrArg idx e
          rwa [b₃] at this
        · intro e
          rw [e, i₂]
  · -- every pair that has to meet does
    have night {i k : ℕ} (hi : i ≤ L) (hk : k < 2*g i) : N i k ∈ days :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
        List.mem_map_of_mem (List.mem_range.mpr hk)⟩)
    have shared {k : ℕ} (hk : k < f) : M k ∈ days :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hk))
    -- a diner of an ordinary group with one of the same group or an extra
    have inside {i u v : ℕ} (hi : i < L) (hu : u < 48) (hv : v < 48+h) (ne : v ≠ u)
        (nm : v ≠ p i u) : ∃ t ∈ days, Next t (i,u) (at' i v) := by
      obtain ⟨k,hk,e⟩ := (fill i hi).cover u hu v hv ne nm
      have e := e.map (at' i)
      have eu : at' i u = (i,u) := by simp only [at', place, gi hi]; rw [ite_eq_left (by omega)]
      rw [eu] at e
      by_cases hk' : k < 24
      · exact ⟨_,night (Nat.le_of_lt hi) (by rw [gi hi]; exact hk'),e.right _⟩
      · refine ⟨M (k-24),shared (by omega),Next.left _ ?_⟩
        obtain ⟨T,hT,e⟩ := e
        refine ⟨T,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩,e⟩
        rwa [show 24+(k-24) = k by omega]
    -- two diners of different groups
    have across {x y : Point} (hx : x.1 ≤ L ∧ x.2 < 4*g x.1) (hy : y.1 ≤ L ∧ y.2 < 4*g y.1)
        (ne : x.1 ≠ y.1) : ∃ t ∈ days, Next t x y := by
      obtain ⟨l,hl,k,hk,T,hT,m₁,m₂⟩ := meet x.1 (List.mem_range.mpr (by omega)) y.1
        (List.mem_range.mpr (by omega)) ne (x.2/4) (by omega) (y.2/4) (by omega)
      have le : l ≤ L := Nat.lt_succ_iff.mp (List.mem_range.mp hl)
      obtain ⟨s,hs,e⟩ := outer_next (w l) hT ((rows l hl k hk).1 T hT) m₁ m₂
        (fun e => ne (Prod.mk.inj e).1) (Nat.mod_lt x.2 (by omega)) (Nat.mod_lt y.2 (by omega))
      have ex (z : Point) : diner (z.1,z.2/4) (z.2%4) = z :=
        Prod.ext rfl (Nat.div_add_mod z.2 4)
      rw [ex, ex] at e
      refine ⟨N l (4*k+s),night le (by have := geven l; omega),Next.left _ ?_⟩
      rwa [show (4*k+s)%4 = s by omega, show (4*k+s)/4 = k by omega]
    intro x hx y hy ne nm
    have swap (h : ∃ t ∈ days, Next t y x) : ∃ t ∈ days, Next t x y := by
      obtain ⟨t,ht,e⟩ := h; exact ⟨t,ht,e.symm⟩
    by_cases hxL : L ≤ x.1
    · by_cases hyL : L ≤ y.1
      · -- both in the last schedule
        obtain ⟨i₁,i₂⟩ := idx_lt hx hxL
        obtain ⟨j₁,j₂⟩ := idx_lt hy hyL
        obtain ⟨k,hk,e⟩ := lastCover _ i₁ _ j₁ (by
          intro e; apply ne; rw [← i₂, ← j₂, e]) (by
          intro e; apply nm
          simp only [P, ite_eq_right (Nat.not_lt.mpr hxL)]
          rw [← j₂, e])
        have e := e.map (at' L)
        rw [i₂, j₂] at e
        by_cases hk' : k < 2*g₀
        · exact ⟨_,night le_rfl (by rw [gL]; exact hk'),e.right _⟩
        · refine ⟨M (k-2*g₀),shared (by omega),Next.right _ ?_⟩
          rwa [show 2*g₀+(k-2*g₀) = k by omega]
      · have hyL := Nat.lt_of_not_le hyL
        have hv : y.2 < 48 := by
          rcases (memV _).mp hy with ⟨_,h₂⟩|⟨h₁,_⟩
          · rwa [gi hyL] at h₂
          · omega
        rcases (memV _).mp hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · exact across ⟨h₁,h₂⟩ ⟨by omega,by rw [gi hyL]; exact hv⟩ (by omega)
        · apply swap
          obtain ⟨m₁,_,_⟩ := (fill _ hyL).mate _ hv
          obtain ⟨t,ht,e⟩ := inside hyL hv (v:=48+x.2) (by omega) (by omega) (by omega)
          refine ⟨t,ht,?_⟩
          have : at' y.1 (48+x.2) = x := by
            simp only [at', place, gi hyL]
            rw [ite_eq_right (by omega)]
            exact Prod.ext h₁.symm (by simp)
          rwa [this] at e
    · have hxL := Nat.lt_of_not_le hxL
      have hu : x.2 < 48 := by
        rcases (memV _).mp hx with ⟨_,h₂⟩|⟨h₁,_⟩
        · rwa [gi hxL] at h₂
        · omega
      have hP : P x = (x.1,p x.1 x.2) := by simp only [P, ite_eq_left hxL]
      rw [hP] at nm
      have hv (v : ℕ) (e : at' x.1 v = y) (hv : v < 48+h) : ∃ t ∈ days, Next t x y := by
        obtain ⟨m₁,_,_⟩ := (fill _ hxL).mate _ hu
        have self (u : ℕ) (h : u < 48) : at' x.1 u = (x.1,u) := by
          simp only [at', place, gi hxL]; rw [ite_eq_left (by omega)]
        have := inside hxL hu hv (by
          rintro rfl; exact ne (e.symm.trans (self _ hu))) (by
          rintro rfl; exact nm (e.symm.trans (self _ m₁)))
        rwa [e] at this
      rcases (memV _).mp hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · by_cases same : x.1 = y.1
        · rw [← same, gi hxL] at h₂
          refine hv y.2 ?_ (by omega)
          simp only [at', place, gi hxL]
          rw [ite_eq_left (by omega)]
          exact Prod.ext same rfl
        · exact across ⟨by omega,by rw [gi hxL]; exact hu⟩ ⟨h₁,h₂⟩ same
      · refine hv (48+y.2) ?_ (by omega)
        simp only [at', place, gi hxL]
        rw [ite_eq_right (by omega)]
        exact Prod.ext h₁.symm (by simp)

end Ober
