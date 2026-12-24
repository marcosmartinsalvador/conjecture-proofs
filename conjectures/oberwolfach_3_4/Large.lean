import conjectures.oberwolfach_3_4.AllFrames
import conjectures.oberwolfach_3_4.FillCheck

/-! From 193 diners on. -/

namespace Ober

/-- The most units of three fours that fit next to `h % 3` fours. -/
def most (h : ℕ) : ℕ := (48+h-4*(h%3))/12

/-- The three kinds of group: no unit, two units, as many as possible. -/
structure Kinds (h : ℕ) : Prop where
  low : Fills h (h%3) 0
  mid : Fills h (h%3+6) 6
  top : Fills h (h%3+3*most h) 12

theorem seating_day {a b n : ℕ} (hn : n = 3*a+4*b) {t : Night} (h : Seating (tables a b) t) :
    Day (List.range n) b t := by
  obtain ⟨len,all⟩ := h
  have sum : (tables a b).sum = n := by simp [tables, hn, Nat.mul_comm]
  refine ⟨?_,?_,by rwa [sum] at all⟩
  · intro T hT
    have : T.length ∈ tables a b := by rw [← len]; exact List.mem_map_of_mem hT
    simp only [tables, List.mem_append, List.mem_replicate] at this
    omega
  · have : t.countP (·.length == 4) = (t.map List.length).countP (· == 4) := by
      rw [List.countP_map]; rfl
    rw [this, len, tables, List.countP_append, List.countP_replicate, List.countP_replicate]
    simp

/-- The nights of a plan, numbered. -/
theorem plan_nights {a b n : ℕ} (hn : n = 3*a+4*b) (h : OP (tables a b)) :
    ∃ (F : ℕ → Night) (p : ℕ → ℕ), (∀ k < (n-1)/2, Day (List.range n) b (F k)) ∧
      (∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n%2 = 1)) ∧
      ∀ x < n, ∀ y < n, y ≠ x → y ≠ p x → ∃ k < (n-1)/2, Next (F k) x y := by
  have sum : (tables a b).sum = n := by simp [tables, hn, Nat.mul_comm]
  obtain ⟨days,p,len,seats,hp,_,cover⟩ := h
  rw [sum] at len hp cover
  have get {k : ℕ} (hk : k < days.length) : days.getD k [] = days[k] := by
    simp [List.getD, hk]
  refine ⟨fun k => days.getD k [],p,?_,hp,?_⟩
  · intro k hk
    beta_reduce
    rw [get (k:=k) (by omega)]
    exact seating_day hn (seats _ (List.getElem_mem _))
  · intro x hx y hy ne nm
    obtain ⟨d,hd,e⟩ := List.mem_flatMap.mp ((cover x hx y hy).mpr ⟨ne,nm⟩)
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hd
    refine ⟨k,by omega,?_⟩
    beta_reduce
    rw [get hk]
    exact next_sides.mpr e

/-- `j` groups of the top kind, then `s` of the middle kind. -/
def pick (j s : ℕ) (A B C : ℕ) (i : ℕ) : ℕ := if i < j then A else if i < j+s then B else C

theorem pick_sum (j s L : ℕ) (h : j+s ≤ L) :
    ((List.range L).map (pick j s 12 6 0)).sum = 12*j+6*s := by
  have key (L : ℕ) : ((List.range L).map (pick j s 12 6 0)).sum =
      12*min j L + 6*(min (j+s) L - min j L) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pick]
      split_ifs <;> omega
  rw [key]; omega

theorem large {L h g₀ a b : ℕ} (hg : g₀ = 6 ∨ g₀ = 12) (h1 : 1 ≤ h) (h24 : h ≤ 24)
    (hL : 3 ≤ L) (total : 3*a+4*b = 48*L+4*g₀+h)
    (frame : Frame (List.range (L+1)) fun i => if i = L then g₀ else 12)
    (small : Solved (4*g₀+h)) (kinds : Kinds h) : OP (tables a b) := by
  obtain ⟨⟨F₀,p₀,f₀⟩,⟨F₁,p₁,f₁⟩,⟨F₂,p₂,f₂⟩⟩ := kinds
  have hU : most h = (48+h-4*(h%3))/12 := rfl
  generalize most h = U at *
  obtain ⟨w,hw⟩ : ∃ w, b = h%3+3*w := ⟨b/3,by omega⟩
  -- how many units each group takes
  obtain ⟨j,s,e,js,sum,he,low,mid,top,own⟩ : ∃ j s e, j+s ≤ L ∧ w = 4*j+2*s+e ∧
      4*(h%3+3*e) ≤ 4*g₀+h ∧ (j+s < L → 3*w ≤ 12*L+g₀-12) ∧
      (0 < s → 2 ≤ w ∧ 3*(w-2) ≤ 12*L+g₀-12) ∧ (0 < j → U ≤ w ∧ 3*(w-U) ≤ 12*L+g₀-12) ∧
      3*(w-e) ≤ 12*L := by
    by_cases c₁ : 4*L ≤ w
    · exact ⟨L,0,w-4*L,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · by_cases c₂ : w < 6
      · exact ⟨0,w/2,w%2,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
      · exact ⟨w/4,(w%4)/2,w%2,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨F,p,day,hp,cover⟩ := plan_nights (n:=4*g₀+h) (a:=(4*g₀+h-4*(h%3+3*e))/3)
    (b:=h%3+3*e) (by omega) (small _ _ (by omega))
  have half : (4*g₀+h-1)/2 = 2*g₀+(h-1)/2 := by omega
  rw [half] at day cover
  have odd : (4*g₀+h)%2 = h%2 := by omega
  rw [odd] at hp
  let q (i : ℕ) : ℕ := if i = L then h%3+3*e else pick j s (h%3+3*U) (h%3+6) (h%3) i
  let G (i : ℕ) : ℕ → Night :=
    if i = L then F else if i < j then F₂ else if i < j+s then F₁ else F₀
  let r (i : ℕ) : ℕ → ℕ :=
    if i = L then p else if i < j then p₂ else if i < j+s then p₁ else p₀
  have qL : q L = h%3+3*e := by simp [q]
  have atL : G L = F := by simp [G]
  have rL : r L = p := by simp [r]
  refine assemble hg h1 total frame q (pick j s 12 6 0) (fun i => (b-q i)/3) G r
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have ne : i ≠ L := by omega
    simp only [q, G, r, ne, ite_false, pick]
    split_ifs
    · exact f₂
    · exact f₁
    · exact f₀
  · rw [qL, atL]; exact day
  · rw [rL]; exact hp
  · rw [rL, atL]; exact cover
  · intro i hi
    simp only [q, pick]
    split_ifs <;> omega
  · intro i hi
    have ne : i ≠ L := by omega
    simp only [q, pick, ne, ite_false]
    split_ifs <;> omega
  · simp only [qL]; omega
  · rw [pick_sum j s L js, qL]; omega

theorem from_193 {a b : ℕ} (hn : 193 ≤ 3*a+4*b)
    (small : ∀ n, 25 ≤ n → n ≤ 72 → Solved n) (kinds : ∀ h, 1 ≤ h → h ≤ 24 → Kinds h) :
    OP (tables a b) := by
  generalize hN : 3*a+4*b = N at hn
  let h := (N-1)%24+1
  let m := (N-h)/24
  have h1 : 1 ≤ h := by omega
  have h24 : h ≤ 24 := by omega
  have e : N = 24*m+h := by omega
  have hm : 8 ≤ m := by omega
  rcases Nat.mod_two_eq_zero_or_one m with even|odd
  · have f := plain_frame (u:=m/2) (by omega)
    obtain ⟨L,hL⟩ : ∃ L, m/2 = L+1 := ⟨m/2-1,by omega⟩
    rw [hL] at f
    refine large (L:=L) (h:=h) (g₀:=12) (.inr rfl) h1 h24 (by omega) (by omega) ?_
      (small _ (by omega) (by omega)) (kinds h h1 h24)
    simpa [Plain] using f
  · have f := mixed_frame (u:=m/2) (by omega)
    exact large (L:=m/2) (h:=h) (g₀:=6) (.inl rfl) h1 h24 (by omega) (by omega) f
      (small _ (by omega) (by omega)) (kinds h h1 h24)

end Ober
