import conjectures.oberwolfach_full.Marks

namespace Ober

def scan (f : ℕ → ℕ → ℕ) (x z : ℕ) : List ℕ → ℕ
  | [] => f x z
  | y :: ys => f x y ||| scan f y z ys

def tableMask (f : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => scan f x x xs

def marks (f : ℕ → ℕ → ℕ) : Night → ℕ
  | [] => 0
  | t :: ts => tableMask f t ||| marks f ts

variable {n m x y i : ℕ} {S T : Night} {f : ℕ → ℕ → ℕ}

theorem bit_scan {l : List ℕ} (h : (scan f x y l).testBit i = true) :
    ∃ u v, (u,v) ∈ path x y l ∧ (f u v).testBit i = true := by
  induction l generalizing x with
  | nil => exact ⟨x,y,by simp [path],h⟩
  | cons z zs ih =>
    rw [scan, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x,z,by simp [path],h⟩
    obtain ⟨u,v,e,k⟩ := ih h
    exact ⟨u,v,by simp [path,e], k⟩

theorem bit_marks (h : (marks f S).testBit i = true) :
    ∃ u v, (u,v) ∈ sides S ∧ (f u v).testBit i = true := by
  induction S with
  | nil => simp [marks] at h
  | cons t ts ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · cases t with
      | nil => simp [tableMask] at h
      | cons x l =>
        obtain ⟨u,v,e,k⟩ := bit_scan (x:=x) (y:=x) (l:=l) h
        exact ⟨u,v,List.mem_flatMap.mpr ⟨_,List.mem_cons_self,e⟩,k⟩
    obtain ⟨u,v,e,k⟩ := ih h
    exact ⟨u,v,List.mem_append_right _ e,k⟩

def vertexBits (S : Night) := marks (fun x _ => 2^x) S

theorem covers_vertices (h : vertexBits S = full n) :
    List.range n ⊆ S.flatten := by
  intro i hi
  have b : (vertexBits S).testBit i = true := by
    rw [h,full,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (List.mem_range.mp hi)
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

theorem valid_seats {sizes : List ℕ} (lengths : S.map List.length = sizes)
    (h : vertexBits S = full sizes.sum) : Seating sizes S := by
  refine ⟨lengths, ((List.nodup_range.subperm (covers_vertices h)).perm_of_length_le ?_).symm⟩
  rw [List.length_flatten, lengths, List.length_range]
  exact Nat.le_refl _

/-- The mask below records both orientations of every side. -/
def arcs (n : ℕ) (S : Night) :=
  marks (fun x y => if x < n ∧ y < n then 2^(n*x+y) ||| 2^(n*y+x) else 0) S

theorem index_inj {u v : ℕ} (hy : y < n) (hv : v < n) (e : n*x+y = n*u+v) :
    x = u ∧ y = v := by
  have eq : x = u := by
    rcases Nat.lt_trichotomy x u with h|h|h
    · have le := Nat.mul_le_mul_left n (show x+1 ≤ u by omega)
      rw [Nat.mul_succ] at le
      omega
    · exact h
    · have le := Nat.mul_le_mul_left n (show u+1 ≤ x by omega)
      rw [Nat.mul_succ] at le
      omega
  subst u
  exact ⟨rfl,by omega⟩

theorem in_arcs (hy : y < n) (h : (arcs n S).testBit (n*x+y) = true) :
    (x,y) ∈ sides S := by
  unfold arcs at h
  obtain ⟨u,v,e,k⟩ := bit_marks h
  split at k
  · rename_i h
    simp [Nat.testBit_or,Nat.testBit_two_pow] at k
    rcases k with k|k
    · obtain ⟨rfl,rfl⟩ := index_inj hy h.2 k.symm
      exact e
    · obtain ⟨rfl,rfl⟩ := index_inj hy h.1 k.symm
      exact side_flip e
  · simp at k

def edgeBit (n m x y : ℕ) :=
  if x < y ∧ y < n ∧ x < 2*m then 2^label m x y else 0

def color (n m u v : ℕ) := if u < v then edgeBit n m u v else edgeBit n m v u

def paired (n m self other x y : ℕ) : ℕ :=
  if other.testBit (n*x+y) then color n m x y
  else
    let u := spin m (m/2) x
    let v := spin m (m/2) y
    if m % 2 = 0 ∧ v < n ∧ self.testBit (n*u+v) = true then color n m x y else 0

def colors (n m : ℕ) (S T : Night) :=
  marks (paired n m (arcs n S) (arcs n T)) S ||| marks (paired n m (arcs n T) (arcs n S)) T

theorem color_sound (hm : m = (n-1)/2) (h : Has m S T x y) :
    Sound n m S T (color n m x y) := by
  intro r s d hr hb
  unfold color edgeBit at hb
  split_ifs at hb <;> simp only [Nat.testBit_two_pow, decide_eq_true_eq,
    Nat.zero_testBit, Bool.false_eq_true] at hb
  · rename_i _ k
    exact label_rep hm hr k.1 k.2.1 k.2.2 h hb
  · rename_i _ k
    exact label_rep hm hr k.1 k.2.1 k.2.2 h.flip hb

theorem one_sound (hm : m = (n-1)/2) : Sound n m S S (marks (color n m) S) := by
  intro r s d hr h
  obtain ⟨u,v,e,b⟩ := bit_marks h
  exact color_sound hm (S:=S) (T:=S) (x:=u) (y:=v) (.inl ⟨e,e⟩) r s d hr b

theorem paired_sound {U V : Night} (hm : m = (n-1)/2)
    (hu : U ∈ [S,T]) (ord : U = S ∧ V = T ∨ U = T ∧ V = S) :
    Sound n m S T (marks (paired n m (arcs n U) (arcs n V)) U) := by
  intro r s d hr h
  obtain ⟨x,y,e,hb⟩ := bit_marks h
  unfold paired at hb
  split at hb
  · rename_i k
    have hy : y < n := by
      by_contra hn
      unfold color edgeBit at hb
      split_ifs at hb <;> first | omega | simp at hb
    have he := in_arcs hy k
    apply color_sound hm (x:=x) (y:=y) _ r s d hr hb
    left
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  · dsimp only at hb
    split at hb
    · rename_i k
      exact color_sound hm (S:=S) (T:=T) (x:=x) (y:=y)
        (.inr ⟨k.1,U,hu,e,in_arcs k.2.1 k.2.2⟩) r s d hr hb
    · simp at hb

theorem two_sound (hm : m = (n-1)/2) : Sound n m S T (colors n m S T) := by
  intro r s d hr h
  rw [colors,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact paired_sound hm (S:=S) (T:=T) (U:=S) (V:=T) (by simp) (.inl ⟨rfl,rfl⟩) r s d hr h
  · exact paired_sound hm (S:=S) (T:=T) (U:=T) (V:=S) (by simp) (.inr ⟨rfl,rfl⟩) r s d hr h

end Ober

namespace Ober
def checkBase (sizes : List ℕ) (S T : Night) :=
  let n := sizes.sum
  let m := (n-1)/2
  decide (3 ≤ n) && (S.map List.length == sizes) && (T.map List.length == sizes) &&
  (vertexBits S == full n) && (vertexBits T == full n) &&
  ((colors n m S T &&& demand n m) == demand n m)

theorem checkBase_sound {sizes : List ℕ} {S T : Night} (h : checkBase sizes S T = true) :
    OP sizes := by
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hs⟩,ht⟩,vs⟩,vt⟩,hc⟩ := h
  exact develop rfl hn (valid_seats hs vs) (valid_seats ht vt)
    ((two_sound rfl).complete (by omega) rfl hc)

end Ober
