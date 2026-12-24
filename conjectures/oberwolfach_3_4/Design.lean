import conjectures.oberwolfach_3_4.Frames

/-! Larger frames from smaller ones: a general family of block designs. -/

namespace Ober

theorem Blocks.nodup {I : List ℕ} {B : List (List ℕ)} (hB : Blocks I B) (hI : I.Nodup)
    (sub : ∀ b ∈ B, b ⊆ I) {b : List ℕ} (hb : b ∈ B) : b.Nodup := by
  cases b with
  | nil => exact .nil
  | cons i l =>
    have hi := sub _ hb (List.mem_cons_self (a:=i))
    have mem : (i::l) ∈ B.filter (i ∈ ·) := List.mem_filter.mpr ⟨hb,by simp⟩
    have nd := ((hB i hi).nodup_iff).mpr (hI.erase i)
    have nl := (List.nodup_flatMap.mp nd).1 _ mem
    rw [List.erase_cons_head] at nl
    refine List.nodup_cons.mpr ⟨?_,nl⟩
    intro h
    have : i ∈ I.erase i := (hB i hi).mem_iff.mp
      (List.mem_flatMap.mpr ⟨_,mem,by rw [List.erase_cons_head]; exact h⟩)
    exact (hI.not_mem_erase) this

/-- Blocks that meet in at most one index and cover every pair. -/
theorem blocks_of {I : List ℕ} {B : List (List ℕ)} (hI : I.Nodup)
    (sub : ∀ b ∈ B, b ⊆ I) (nd : ∀ b ∈ B, b.Nodup)
    (sep : B.Pairwise fun b c => ∀ i ∈ b, ∀ j ∈ b, i ∈ c → j ∈ c → i = j)
    (cover : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ b ∈ B, i ∈ b ∧ j ∈ b) : Blocks I B := by
  intro i hi
  rw [List.perm_ext_iff_of_nodup _ (hI.erase i)]
  · intro j
    rw [hI.mem_erase_iff, List.mem_flatMap]
    constructor
    · rintro ⟨b,hb,hj⟩
      obtain ⟨hb,_⟩ := List.mem_filter.mp hb
      rw [(nd b hb).mem_erase_iff] at hj
      exact ⟨hj.1,sub b hb hj.2⟩
    · rintro ⟨ne,hj⟩
      obtain ⟨b,hb,m₁,m₂⟩ := cover i hi j hj (Ne.symm ne)
      exact ⟨b,List.mem_filter.mpr ⟨hb,by simpa using m₁⟩,(List.mem_erase_of_ne ne).mpr m₂⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b hb => (nd b (List.mem_filter.mp hb).1).erase i,?_⟩
    rw [List.pairwise_filter]
    refine sep.imp_of_mem ?_
    intro b c hb hc h mb mc x hx hx'
    simp only [decide_eq_true_eq] at mb mc
    rw [(nd b hb).mem_erase_iff] at hx
    rw [(nd c hc).mem_erase_iff] at hx'
    exact hx.1 (h i mb x hx.2 mc hx'.2).symm

/-- The place of the block `(x,y)` in each of the five columns. -/
def slope {q : ℕ} (x y : ZMod q) : ℕ → ZMod q
  | 0 => y
  | 1 => x
  | 2 => x+y
  | 3 => x+2*y
  | _ => x+3*y

theorem slope_solve {q : ℕ} (hq : q.Coprime 6) {c d : ℕ} (hc : c < d) (hd : d < 5) (a b : ZMod q) :
    ∃ x y, slope x y c = a ∧ slope x y d = b ∧
      ∀ x' y', slope x' y' c = a → slope x' y' d = b → x' = x ∧ y' = y := by
  have two : ∃ h : ZMod q, 2*h = 1 := by
    have u : IsUnit ((2 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr
      (Nat.Coprime.coprime_dvd_left (by norm_num) hq.symm)
    obtain ⟨h,e⟩ := u.exists_right_inv
    exact ⟨h,by simpa using e⟩
  have three : ∃ t : ZMod q, 3*t = 1 := by
    have u : IsUnit ((3 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime 3 q).mpr
      (Nat.Coprime.coprime_dvd_left (by norm_num) hq.symm)
    obtain ⟨h,e⟩ := u.exists_right_inv
    exact ⟨h,by simpa using e⟩
  obtain ⟨h,eh⟩ := two
  obtain ⟨t,et⟩ := three
  have cases : (c = 0 ∧ d = 1) ∨ (c = 0 ∧ d = 2) ∨ (c = 0 ∧ d = 3) ∨ (c = 0 ∧ d = 4) ∨
      (c = 1 ∧ d = 2) ∨ (c = 1 ∧ d = 3) ∨ (c = 1 ∧ d = 4) ∨ (c = 2 ∧ d = 3) ∨
      (c = 2 ∧ d = 4) ∨ (c = 3 ∧ d = 4) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [slope]
  · exact ⟨b,a,rfl,rfl,fun x' y' e₁ e₂ => ⟨e₂,e₁⟩⟩
  · exact ⟨b-a,a,rfl,by ring,fun x' y' e₁ e₂ => ⟨by rw [← e₁,← e₂]; ring,e₁⟩⟩
  · exact ⟨b-2*a,a,rfl,by ring,fun x' y' e₁ e₂ => ⟨by rw [← e₁,← e₂]; ring,e₁⟩⟩
  · exact ⟨b-3*a,a,rfl,by ring,fun x' y' e₁ e₂ => ⟨by rw [← e₁,← e₂]; ring,e₁⟩⟩
  · exact ⟨a,b-a,rfl,by ring,fun x' y' e₁ e₂ => ⟨e₁,by rw [← e₁,← e₂]; ring⟩⟩
  · refine ⟨a,h*(b-a),rfl,by linear_combination (b-a)*eh,fun x' y' e₁ e₂ => ⟨e₁,?_⟩⟩
    rw [← e₁,← e₂]; linear_combination (-y')*eh
  · refine ⟨a,t*(b-a),rfl,by linear_combination (b-a)*et,fun x' y' e₁ e₂ => ⟨e₁,?_⟩⟩
    rw [← e₁,← e₂]; linear_combination (-y')*et
  · exact ⟨2*a-b,b-a,by ring,by ring,fun x' y' e₁ e₂ => ⟨by rw [← e₁,← e₂]; ring,by
      rw [← e₁,← e₂]; ring⟩⟩
  · refine ⟨a-h*(b-a),h*(b-a),by ring,by linear_combination (b-a)*eh,fun x' y' e₁ e₂ => ⟨?_,?_⟩⟩
    · rw [← e₁,← e₂]; linear_combination y'*eh
    · rw [← e₁,← e₂]; linear_combination (-y')*eh
  · exact ⟨3*a-2*b,b-a,by ring,by ring,fun x' y' e₁ e₂ => ⟨by rw [← e₁,← e₂]; ring,by
      rw [← e₁,← e₂]; ring⟩⟩

section
variable (q t : ℕ) [NeZero q]

/-- A block of the design: one index in each column, unless the last column is
too short. -/
def cut (x y : ZMod q) : List ℕ :=
  ((List.range 5).map fun c => c*q + (slope x y c).val).filter (· < 4*q+t)

def column (c : ℕ) : List ℕ := (List.range q).map (c*q + ·)

def cuts : List (List ℕ) :=
  (List.range 4).map (column q) ++ (List.range t).map (4*q + ·) ::
    (List.range q ×ˢ List.range q).map fun p => cut q t (p.1 : ZMod q) p.2

variable {q t}

theorem mem_cut {x y : ZMod q} {i : ℕ} : i ∈ cut q t x y ↔
    i < 4*q+t ∧ i/q < 5 ∧ (slope x y (i/q)) = (i : ZMod q) := by
  have pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  simp only [cut, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,lt⟩
    have v := ZMod.val_lt (slope x y c)
    have e : (c*q+(slope x y c).val)/q = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt v, Nat.zero_add]
    refine ⟨lt,by rw [e]; exact hc,?_⟩
    rw [e]; simp
  · rintro ⟨lt,hc,e⟩
    refine ⟨⟨i/q,hc,?_⟩,lt⟩
    rw [e, ZMod.val_natCast]
    exact Nat.div_add_mod' i q

theorem column_mem {c i : ℕ} : i ∈ column q c ↔ i/q = c := by
  have pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  simp only [column, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hx, Nat.zero_add]
  · rintro rfl
    exact ⟨i%q,Nat.mod_lt _ pos,Nat.div_add_mod' i q⟩

theorem last_mem (ht : t ≤ q) {i : ℕ} : i ∈ (List.range t).map (4*q + ·) ↔ i/q = 4 ∧ i < 4*q+t := by
  have pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,by omega⟩
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (by omega)]
  · rintro ⟨e,lt⟩
    have := Nat.div_add_mod i q
    rw [e, Nat.mul_comm] at this
    exact ⟨i%q,by omega,this⟩

omit [NeZero q] in
theorem same_place {i j : ℕ} (h : i/q = j/q) (e : (i : ZMod q) = j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' i j q).mp e
  rw [← Nat.div_add_mod i q, ← Nat.div_add_mod j q, h, this]

theorem cuts_blocks (hq : q.Coprime 6) (ht : t ≤ q) : Blocks (List.range (4*q+t)) (cuts q t) := by
  have pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have col_lt {i : ℕ} (h : i < 4*q+t) : i/q < 5 := by
    rw [Nat.div_lt_iff_lt_mul pos]; omega
  have both {i j : ℕ} (hi : i < 4*q+t) (hj : j < 4*q+t) (ne : i/q ≠ j/q) :
      ∃ x y, (i ∈ cut q t x y ∧ j ∈ cut q t x y) ∧
        ∀ x' y', i ∈ cut q t x' y' → j ∈ cut q t x' y' → x' = x ∧ y' = y := by
    simp only [mem_cut, hi, hj, col_lt hi, col_lt hj, true_and]
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · obtain ⟨x,y,e₁,e₂,u⟩ := slope_solve hq h (col_lt hj) (i : ZMod q) j
      exact ⟨x,y,⟨e₁,e₂⟩,u⟩
    · obtain ⟨x,y,e₁,e₂,u⟩ := slope_solve hq h (col_lt hi) (j : ZMod q) i
      exact ⟨x,y,⟨e₂,e₁⟩,fun x' y' a b => u x' y' b a⟩
  apply blocks_of List.nodup_range
  · intro b hb i hi
    rw [List.mem_range]
    simp only [cuts, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨c,hc,rfl⟩|rfl|⟨p,_,rfl⟩
    · have e := column_mem.mp hi
      have : i/q < 4 := by omega
      rw [Nat.div_lt_iff_lt_mul pos] at this; omega
    · exact ((last_mem ht).mp hi).2
    · exact (mem_cut.mp hi).1
  · intro b hb
    simp only [cuts, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨c,hc,rfl⟩|rfl|⟨p,_,rfl⟩
    · exact List.nodup_range.map fun a b h => by simpa using h
    · exact List.nodup_range.map fun a b h => by simpa using h
    · refine (List.nodup_range.map_on ?_).filter _
      intro c _ d _ h
      have a := ZMod.val_lt (slope (p.1 : ZMod q) p.2 c)
      have b := ZMod.val_lt (slope (p.1 : ZMod q) p.2 d)
      have := congrArg (· / q) h
      simpa [Nat.add_comm (_*q), Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt a,
        Nat.div_eq_of_lt b] using this
  · rw [cuts, List.pairwise_append, List.pairwise_cons, List.pairwise_map, List.pairwise_map]
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · refine List.nodup_range.imp ?_
      intro c d ne i hi _ _ hi' _
      exact (ne ((column_mem.mp hi).symm.trans (column_mem.mp hi'))).elim
    · intro b hb i hi j hj hi' hj'
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
      have a := ((last_mem ht).mp hi).1
      have b := ((last_mem ht).mp hj).1
      have c := (mem_cut.mp hi').2.2
      have d := (mem_cut.mp hj').2.2
      rw [a] at c; rw [b] at d
      exact same_place (a.trans b.symm) (c.symm.trans d)
    · refine (List.Nodup.product List.nodup_range List.nodup_range).imp_of_mem ?_
      intro a b ha hb ne i hi j hj hi' hj'
      by_contra nij
      have li := (mem_cut.mp hi)
      have lj := (mem_cut.mp hj)
      by_cases h : i/q = j/q
      · apply nij
        refine same_place h ?_
        rw [← li.2.2, ← lj.2.2, h]
      · obtain ⟨x,y,_,u⟩ := both li.1 lj.1 h
        have e₁ := u _ _ hi hj
        have e₂ := u _ _ hi' hj'
        apply ne
        have ha := List.mem_product.mp ha
        have hb := List.mem_product.mp hb
        simp only [List.mem_range] at ha hb
        have f₁ := (ZMod.natCast_eq_natCast_iff' _ _ q).mp (e₁.1.trans e₂.1.symm)
        have f₂ := (ZMod.natCast_eq_natCast_iff' _ _ q).mp (e₁.2.trans e₂.2.symm)
        rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at f₁
        rw [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at f₂
        exact Prod.ext f₁ f₂
    · intro a ha b hb i hi j hj hi' hj'
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      have e₁ := column_mem.mp hi
      have e₂ := column_mem.mp hj
      rcases List.mem_cons.mp hb with rfl|hb
      · have := ((last_mem ht).mp hi').1
        have := List.mem_range.mp hc
        omega
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
        refine same_place (e₁.trans e₂.symm) ?_
        rw [← (mem_cut.mp hi').2.2, ← (mem_cut.mp hj').2.2, e₁, e₂]
  · intro i hi j hj ne
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    by_cases h : i/q = j/q
    · by_cases c : i/q < 4
      · exact ⟨column q (i/q),List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr c)),
          column_mem.mpr rfl,column_mem.mpr h.symm⟩
      · have := col_lt hi
        exact ⟨_,List.mem_append_right _ List.mem_cons_self,
          (last_mem ht).mpr ⟨by omega,hi⟩,(last_mem ht).mpr ⟨by omega,hj⟩⟩
    · obtain ⟨x,y,m,_⟩ := both hi hj h
      refine ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(x.val,y.val),List.mem_product.mpr ⟨List.mem_range.mpr (ZMod.val_lt x),
          List.mem_range.mpr (ZMod.val_lt y)⟩,rfl⟩)),?_⟩
      simpa using m

theorem cut_length (x y : ZMod q) : 4 ≤ (cut q t x y).length ∧ (cut q t x y).length ≤ 5 := by
  constructor
  · have sub : ((List.range 4).map fun c => c*q + (slope x y c).val).Sublist (cut q t x y) := by
      have e : ((List.range 4).map fun c => c*q + (slope x y c).val) =
          ((List.range 4).map fun c => c*q + (slope x y c).val).filter (· < 4*q+t) := by
        symm
        rw [List.filter_eq_self]
        intro i hi
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
        have v := ZMod.val_lt (slope x y c)
        have := Nat.mul_le_mul_right q (show c+1 ≤ 4 from List.mem_range.mp hc)
        rw [Nat.succ_mul] at this
        simp; omega
      rw [e]
      exact ((List.range_sublist.mpr (by omega : 4 ≤ 5)).map _).filter _
    simpa using sub.length_le
  · exact (List.length_filter_le _ _).trans (by simp)

theorem cut_last {x y : ZMod q} {i : ℕ} (hi : i ∈ cut q t x y) (c : 4*q ≤ i) :
    (cut q t x y).length = 5 := by
  have pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨lt,h5,e⟩ := mem_cut.mp hi
  have h4 : i/q = 4 := by
    have := (Nat.le_div_iff_mul_le pos).mpr c; omega
  rw [cut, List.filter_eq_self.mpr]
  · simp
  · intro j hj
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hj
    have v := ZMod.val_lt (slope x y c)
    have hc := List.mem_range.mp hc
    simp only [decide_eq_true_eq]
    by_cases c4 : c = 4
    · subst c4
      have e' : (slope x y 4).val = i%q := by rw [← h4, e, ZMod.val_natCast]
      rw [e']
      have := Nat.div_add_mod' i q
      rw [h4] at this; omega
    · have := Nat.mul_le_mul_right q (show c+1 ≤ 4 by omega)
      rw [Nat.succ_mul] at this
      omega
end

end Ober
