import conjectures.oberwolfach_three.Ranges

namespace Ober

/-- The four small nonstandard schedules are supplied in full. -/
def direct (a b c : ℕ) (ts : List ℕ) : Bool :=
  let n := a+b+c
  let days := ts.map (decode a b c)
  let mask := days.foldr (fun t z => arcs n t ||| z) 0
  ts.length == (n-1)/2 && days.all (fun s => vertexBits s == full n) &&
  (List.range n).all fun x =>
    (List.range n).all fun y => x == y || mask.testBit (n*x+y)

theorem direct_sound {a b c : ℕ} (ts : List ℕ) (ho : (a+b+c)%2 = 1)
    (h : direct a b c ts = true) : OP a b c := by
  simp only [direct,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hp : Matching (a+b+c) id := by intro x hx; simp [hx,ho]
  apply of_cover (ts.map (decode a b c)) (by rw [List.length_map,h.1.1]) _ hp
  · intro x hx y hy ne _
    have hb := h.2 x (List.mem_range.mpr hx) y (List.mem_range.mpr hy)
    rw [Bool.or_eq_true, beq_iff_eq] at hb
    have help (l : List Night)
        (e : (l.foldr (fun t z => arcs (a+b+c) t ||| z) 0).testBit ((a+b+c)*x+y) = true) :
        (x,y) ∈ l.flatMap sides := by
      induction l with
      | nil => simp at e
      | cons s l ih =>
        rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at e
        rw [List.flatMap_cons,List.mem_append]
        exact e.imp (in_arcs hy) ih
    exact help _ (hb.resolve_left (Ne.symm ne))
  · intro s hs
    have k := h.1.2 s hs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    exact decoded k

theorem initial : InRange 0 13 := by
  intro n hn he a b c ha hab hbc hs ne
  by_cases h : a = 3 ∧ b = 3 ∧ c = 3
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact direct_sound [506659632350069120, 580427963135197312, 217329504327172608, 147510583346971264] (by decide) (by decide +kernel)
  by_cases h : a = 3 ∧ b = 3 ∧ c = 4
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact certify_sound (t:=55705032897356480640) (u:=0) (by decide) (by decide +kernel)
  by_cases h : a = 3 ∧ b = 4 ∧ c = 4
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact certify_sound (t:=9491283899989864072449) (u:=0) (by decide) (by decide +kernel)
  by_cases h : a = 3 ∧ b = 3 ∧ c = 6
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact certify_sound (t:=458162291470259376456832) (u:=0) (by decide) (by decide +kernel)
  by_cases h : a = 3 ∧ b = 4 ∧ c = 5
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact certify_sound (t:=1672926140832058968196097) (u:=0) (by decide) (by decide +kernel)
  by_cases h : a = 4 ∧ b = 4 ∧ c = 4
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact certify_sound (t:=1369541766086289172546816) (u:=0) (by decide) (by decide +kernel)
  by_cases h : a = 3 ∧ b = 3 ∧ c = 7
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact direct_sound [194340839651107244865667328, 213832407381776579074080769, 175299077329619991950164098, 233637975300694832368910720, 233786711254600152898421249, 233485669687314123453416066] (by decide) (by decide +kernel)
  by_cases h : a = 3 ∧ b = 4 ∧ c = 6
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact direct_sound [194194390947109044593279232, 213236162493643956529807361, 174702841663183716180197506, 233787910720837591595286912, 233486841481746601732030977, 233635605321940814933312130] (by decide) (by decide +kernel)
  by_cases h : a = 3 ∧ b = 5 ∧ c = 5
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact direct_sound [233178678756284396615123200, 233330984369651911391084545, 233029942586193099832344706, 233787901213180123230044544, 233486859429708117538062849, 233635595599799414314549890] (by decide) (by decide +kernel)
  by_cases h : a = 4 ∧ b = 4 ∧ c = 5
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact certify_sound (t:=117420572689386826213950465) (u:=175905817977758333081289729) (by decide) (by decide +kernel)
  omega

end Ober
