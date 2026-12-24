import conjectures.oberwolfach_3_4.SeedCheck

namespace Ober

theorem bit_full (n i : ℕ) : (full n).testBit i = decide (i < n) := by
  rw [full, Nat.testBit_two_pow_sub_one]

theorem mem_of_vertexBits {S : Night} {i : ℕ} (b : (vertexBits S).testBit i = true) :
    i ∈ S.flatten := by
  unfold vertexBits at b
  obtain ⟨u,v,e,hv⟩ := bit_marks b
  simp [Nat.testBit_two_pow] at hv
  subst i
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp e
  apply List.mem_flatten.mpr
  refine ⟨l,hl,?_⟩
  have aux (x z : ℕ) (xs : List ℕ) (he : (u,v) ∈ path x z xs) :
      u = x ∨ u = z ∨ u ∈ xs := by
    induction xs generalizing x with
    | nil => simp [path] at he; grind
    | cons a as ih => simp only [path, List.mem_cons, Prod.mk.injEq] at he; grind
  cases l with
  | nil => exact False.elim (List.not_mem_nil e)
  | cons x xs =>
    have := aux x x xs e
    simp only [List.mem_cons]; tauto

theorem flatten_threes {S : Night} (h : ∀ T ∈ S, T.length = 3) : S.flatten.length = 3*S.length := by
  induction S with
  | nil => rfl
  | cons T S ih =>
    rw [List.flatten_cons, List.length_append, h T (by simp), ih fun U hU => h U (by simp [hU]),
      List.length_cons]
    omega

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

def split (a : ℕ) : Point := (a/12,a%12)

theorem split_inj : split.Injective := by
  intro a b h
  simp only [split, Prod.mk.injEq] at h
  omega

theorem row_perm {p g j : ℕ} {r : Night} (hp : 12*j+g ≤ p)
    (h : rowOK p g j r = true) :
    (∀ T ∈ r, T.length = 3) ∧
      r.flatten.Perm ((List.range p).filter fun a => a < 12*j ∨ 12*j+g ≤ a) := by
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, beq_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  refine ⟨h₁,?_⟩
  symm
  have nd : ((List.range p).filter fun a => a < 12*j ∨ 12*j+g ≤ a).Nodup :=
    List.nodup_range.filter _
  apply (nd.subperm ?_).perm_of_length_le
  · rw [flatten_threes h₁]
    have split : (List.range p) = List.range' 0 (12*j) ++ (List.range' (12*j) g ++
        List.range' (12*j+g) (p-(12*j+g))) := by
      rw [List.range_eq_range', ← List.append_assoc]
      have := List.range'_append_1 (s:=0) (m:=12*j) (n:=g)
      rw [Nat.zero_add] at this
      rw [this]
      have := List.range'_append_1 (s:=0) (m:=12*j+g) (n:=p-(12*j+g))
      rw [Nat.zero_add] at this
      rw [this]
      congr 1; omega
    rw [split, List.filter_append, List.filter_append, List.length_append, List.length_append,
      List.filter_eq_self.mpr, List.length_range',
      List.filter_eq_self (l:=List.range' (12*j+g) _) |>.mpr, List.length_range']
    · omega
    · intro a ha
      simp only [List.mem_range'_1] at ha
      simp; omega
    · intro a ha
      simp only [List.mem_range'_1] at ha
      simp; omega
  · intro a ha
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
    apply mem_of_vertexBits
    have b := congrArg (fun m : ℕ => m.testBit a) h₃
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, bit_full] at b
    have : ¬ (a ≥ 12*j ∧ a-12*j < g) := by omega
    simp only [ha.1, decide_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at b
    exact b.resolve_right this

theorem pairBits_sound {p : ℕ} {r : Night} {x y : ℕ} (hr : ∀ T ∈ r, ∀ a ∈ T, a < p)
    (hy : y < p) (h : (pairBits p r).testBit (p*x+y) = true) : ∃ T ∈ r, x ∈ T ∧ y ∈ T := by
  have bit {a b c : ℕ} (hb : b < p) (hc : c < p)
      (e : ((2^b ||| 2^c) <<< (p*a)).testBit (p*x+y) = true) : x = a ∧ (y = b ∨ y = c) := by
    simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Bool.or_eq_true] at e
    obtain ⟨le,e⟩ := e
    have main (d : ℕ) (hd : d < p) (e : d = p*x+y-p*a) : x = a ∧ y = d := by
      have : p*x+y = p*a+d := by omega
      exact index_inj hy hd this
    rcases e with e|e
    · have := main b hb e; exact ⟨this.1,.inl this.2⟩
    · have := main c hc e; exact ⟨this.1,.inr this.2⟩
  induction r with
  | nil => simp [pairBits] at h
  | cons T r ih =>
    have next (h : (pairBits p r).testBit (p*x+y) = true) : ∃ U ∈ T::r, x ∈ U ∧ y ∈ U := by
      obtain ⟨U,hU,e⟩ := ih (fun U hU => hr U (by simp [hU])) h
      exact ⟨U,by simp [hU],e⟩
    match T with
    | [] | [_] | [_,_] => simp [pairBits] at h
    | a::b::c::l =>
      have hT := hr _ (List.mem_cons_self)
      have ha := hT a (by simp)
      have hb := hT b (by simp)
      have hc := hT c (by simp)
      simp only [pairBits, Nat.testBit_or (_ ||| _) (pairBits _ _), Bool.or_eq_true] at h
      rcases h with h|h
      · rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at h
        refine ⟨_,List.mem_cons_self,?_⟩
        rcases h with (h|h)|h
        · obtain ⟨rfl,rfl|rfl⟩ := bit hb hc h <;> simp
        · obtain ⟨rfl,rfl|rfl⟩ := bit ha hc h <;> simp
        · obtain ⟨rfl,rfl|rfl⟩ := bit ha hb h <;> simp
      · exact next h

theorem allPairs_sound {p : ℕ} {R : List (ℕ × Night)} {i : ℕ}
    (h : (allPairs p R).testBit i = true) : ∃ r ∈ R, (pairBits p r.2).testBit i = true := by
  induction R with
  | nil => simp [allPairs] at h
  | cons r R ih =>
    rw [allPairs, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨r,by simp,h⟩
    · obtain ⟨s,hs,e⟩ := ih h; exact ⟨s,by simp [hs],e⟩

theorem ownPairs_sound {p n x y : ℕ} (hn : n ≤ p) (hy : y < p)
    (h : (ownPairs p n).testBit (p*x+y) = true) : x/12 = y/12 := by
  induction n with
  | zero => simp [ownPairs] at h
  | succ n ih =>
    rw [ownPairs, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · have e : (4095 : ℕ) = full 12 := rfl
      simp only [e, Nat.testBit_shiftLeft, Nat.testBit_and, bit_full, Bool.and_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨h₁,⟨h₂,h₃⟩,h₄⟩ := h
      have : p*x+y = p*n+(p*x+y-p*n) := by omega
      obtain ⟨rfl,e⟩ := index_inj hy h₄ this
      omega
    · exact ih (by omega) h

end Ober
