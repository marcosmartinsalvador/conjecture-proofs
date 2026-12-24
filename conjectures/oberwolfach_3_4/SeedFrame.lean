import conjectures.oberwolfach_3_4.SeedSound

namespace Ober

theorem frame_congr {I : List ℕ} {g g' : ℕ → ℕ} (h : Frame I g) (e : ∀ i ∈ I, g i = g' i) :
    Frame I g' := by
  have := h.rename (g':=g') id Function.injective_id (fun i hi => (e i hi).symm)
  rwa [List.map_id] at this

theorem seed_frame {u s : ℕ} {base extra : List (List ℕ)} (hs : s ≤ 1)
    (h : seedOK u s base extra = true) : Frame (List.range (u+s)) (sizeAt u) := by
  simp only [seedOK, Bool.and_eq_true, List.all_eq_true, beq_iff] at h
  obtain ⟨rows,pairs⟩ := h
  have size (i : ℕ) (hi : i < u+s) : (i < u ∧ sizeAt u i = 12) ∨ (i = u ∧ s = 1 ∧ sizeAt u i = 6) := by
    by_cases e : i = u
    · subst e
      exact .inr ⟨rfl,by omega,by simp [sizeAt]⟩
    · refine .inl ⟨by omega,?_⟩
      have : Nat.beq i u = false := by
        rw [← Bool.not_eq_true, beq_iff]; exact e
      simp [sizeAt, this]
  have fits {i x : ℕ} (hi : i < u+s) (hx : x < sizeAt u i) : 12*i+x < 12*u+6*s ∧ x < 12 := by
    rcases size i hi with ⟨a,b⟩|⟨a,b,c⟩ <;> omega
  have key : ∀ r ∈ rowsOf u s base extra, r.1 < u+s ∧ ∀ T ∈ r.2, ∀ a ∈ T, a < 12*u+6*s := by
    intro r hr
    have lt : r.1 < u+s := by
      simp only [rowsOf, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hr
      rcases hr with ⟨j,hj,k,_,rfl⟩|⟨k,hk,rfl⟩
      · change j < u+s; omega
      · change u < u+s; omega
    refine ⟨lt,?_⟩
    have bound : 12*r.1+sizeAt u r.1 ≤ 12*u+6*s := by
      rcases size _ lt with ⟨a,b⟩|⟨a,b,c⟩ <;> omega
    intro T hT a ha
    have := (row_perm bound (rows r hr)).2.mem_iff.mp (List.mem_flatten.mpr ⟨T,hT,ha⟩)
    exact List.mem_range.mp (List.mem_filter.mp this).1
  refine ⟨fun i k => (rowOf u base extra i k).map (List.map split),?_,?_⟩
  · intro i hi k hk
    have hi := List.mem_range.mp hi
    have mem : (i,rowOf u base extra i k) ∈ rowsOf u s base extra := by
      simp only [rowsOf, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
      rcases size i hi with ⟨a,b⟩|⟨a,b,c⟩
      · exact .inl ⟨i,a,k,by omega,rfl⟩
      · subst a
        exact .inr ⟨k,by omega,rfl⟩
    have bound : 12*i+sizeAt u i ≤ 12*u+6*s := by
      rcases size _ hi with ⟨a,b⟩|⟨a,b,c⟩ <;> omega
    obtain ⟨h₁,h₂⟩ := row_perm bound (rows _ mem)
    refine ⟨?_,?_⟩
    · intro T hT
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hT
      rw [List.length_map]; exact h₁ U hU
    · rw [← List.map_flatten]
      apply (h₂.map split).trans
      rw [List.perm_ext_iff_of_nodup]
      · rintro ⟨j,x⟩
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
          List.mem_flatMap, people, List.nodup_range.mem_erase_iff, Prod.mk.injEq, split]
        constructor
        · rintro ⟨a,⟨ha,ne⟩,rfl,rfl⟩
          have hj : a/12 < u+s := by omega
          refine ⟨a/12,⟨?_,hj⟩,a%12,?_,rfl,rfl⟩
          · rcases size i hi with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
          · rcases size _ hj with ⟨a,b⟩|⟨a,b,c⟩ <;> omega
        · rintro ⟨j,⟨ne,hj⟩,x,hx,rfl,rfl⟩
          have := fits hj hx
          refine ⟨12*j+x,⟨this.1,?_⟩,by omega,by omega⟩
          rcases size i hi with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
      · exact (List.nodup_range.filter _).map split_inj
      · rw [List.nodup_flatMap]
        refine ⟨?_,?_⟩
        · intro j _
          exact List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2
        · apply List.Pairwise.imp _ (List.nodup_range.erase i)
          intro a b ne z hz hz'
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
          obtain ⟨_,_,e⟩ := List.mem_map.mp hz'
          exact ne (Prod.mk.inj e).1.symm
  · intro i hi j hj ne x hx y hy
    obtain ⟨hx',x12⟩ := fits (List.mem_range.mp hi) hx
    obtain ⟨hy',y12⟩ := fits (List.mem_range.mp hj) hy
    have b := congrArg (fun m : ℕ => m.testBit ((12*u+6*s)*(12*i+x)+(12*j+y))) pairs
    have inside : (12*u+6*s)*(12*i+x)+(12*j+y) < (12*u+6*s)*(12*u+6*s) := by
      have t := Nat.mul_le_mul_left (12*u+6*s) (show 12*i+x+1 ≤ 12*u+6*s by omega)
      rw [Nat.mul_succ] at t
      omega
    simp only [Nat.testBit_and, Nat.testBit_or, bit_full, inside, decide_true, Bool.and_true,
      Bool.or_eq_true] at b
    rcases b with b|b
    · obtain ⟨r,hr,e⟩ := allPairs_sound b
      obtain ⟨T,hT,m₁,m₂⟩ := pairBits_sound (key r hr).2 hy' e
      have split_at {l z : ℕ} (hz : z < 12) : split (12*l+z) = (l,z) := by
        simp only [split, Prod.mk.injEq]; omega
      have found (l k : ℕ) (e : r = (l,rowOf u base extra l k)) (hl : l < u+s)
          (hk : k < sizeAt u l / 2) : ∃ l ∈ List.range (u+s), ∃ k < sizeAt u l / 2,
          ∃ T ∈ (rowOf u base extra l k).map (List.map split), (i,x) ∈ T ∧ (j,y) ∈ T := by
        subst e
        refine ⟨l,List.mem_range.mpr hl,k,hk,_,List.mem_map_of_mem hT,?_,?_⟩
        · rw [← split_at x12]; exact List.mem_map_of_mem m₁
        · rw [← split_at y12]; exact List.mem_map_of_mem m₂
      simp only [rowsOf, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hr
      rcases hr with ⟨l,hl,k,hk,rfl⟩|⟨k,hk,rfl⟩
      · refine found l k rfl (by omega) ?_
        rcases size l (by omega) with ⟨a,b⟩|⟨a,b,c⟩ <;> omega
      · refine found u k rfl (by omega) ?_
        rcases size u (by omega) with ⟨a,b⟩|⟨a,b,c⟩ <;> omega
    · have := ownPairs_sound le_rfl hy' b
      omega

theorem seed_plain {u : ℕ} {base extra : List (List ℕ)}
    (h : seedOK u 0 base extra = true) : Plain u := by
  refine frame_congr (seed_frame (by omega) h) ?_
  intro i hi
  have ne : Nat.beq i u = false := by
    rw [← Bool.not_eq_true, beq_iff]; have := List.mem_range.mp hi; omega
  simp [sizeAt, ne]

theorem seed_mixed {u : ℕ} {base extra : List (List ℕ)}
    (h : seedOK u 1 base extra = true) : Mixed u := by
  refine frame_congr (seed_frame le_rfl h) ?_
  intro i _
  by_cases e : i = u
  · subst e; simp [sizeAt, twelve]
  · have ne : Nat.beq i u = false := by rw [← Bool.not_eq_true, beq_iff]; exact e
    simp [sizeAt, twelve, ne, e]

end Ober
