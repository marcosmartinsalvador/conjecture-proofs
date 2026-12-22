import conjectures.oberwolfach_many.Links

namespace Ober

/-- A witness need only include all the indicated arcs. Counting in
the completed seating will ensure uniqueness. -/
def Span (x y n : ℕ) (E : Arc → Prop) : Prop :=
  ∃ p : Link, p.src = x ∧ p.dst = y ∧ p.len = n ∧ ∀ e, E e → e ∈ p.arcs

def atStep (s : ℕ) (p : Link) := p.relabel (fun z => z+16*s)
def edges (s : ℕ) (p : Link) (e : Arc) := e ∈ (atStep s p).arcs

theorem single_span (s : ℕ) (p : Link) :
    Span (p.src+16*s) (p.dst+16*s) p.len (edges s p) :=
  ⟨atStep s p,rfl,rfl,Link.len_relabel _ _,fun _ h => h⟩

namespace Span

variable {x y z i j k : ℕ} {E F : Arc → Prop}

theorem mono (h : Span x y i E) (sub : ∀ e, F e → E e) : Span x y i F := by
  obtain ⟨p,hp,hq,l,e⟩ := h
  exact ⟨p,hp,hq,l,fun a b => e a (sub a b)⟩

theorem flip (h : Span x y i E) : Span y x i E := by
  obtain ⟨p,hp,hq,l,e⟩ := h
  exact ⟨p.rev,hq,hp,(Link.len_rev _).trans l,fun a b => (Link.rev_arcs _ _).mpr (e a b)⟩

theorem append (h : Span x y i E) (g : Span y z j F) :
    Span x z (i+j) (fun e => E e ∨ F e) := by
  obtain ⟨p,hp,hq,l,e⟩ := h
  obtain ⟨q,hr,hs,m,f⟩ := g
  refine ⟨p.join q,hp,hs,by rw [Link.len_join,l,m],?_⟩
  intro a ha
  rw [Link.join_arcs (hq.trans hr.symm),List.mem_append]
  exact ha.imp (e a) (f a)

end Span

/-- Two paths directed from the new ends of a path into its old ends.
The step may be added on either side of the intervening turn. -/
structure Shell where
  up : Bool
  a : Link
  b : Link

namespace Shell

def off (up : Bool) : ℕ := if up then 16 else 0
def base (up : Bool) (s n : ℕ) := if up then s+n else s
def x (p : Shell) := p.a.src - off p.up
def y (p : Shell) := p.b.src - off p.up
def u (p : Shell) := p.a.dst - off (!p.up)
def v (p : Shell) := p.b.dst - off (!p.up)
def len (p : Shell) := p.a.len + p.b.len
def legal (p : Shell) :=
  off p.up ≤ p.a.src ∧ off p.up ≤ p.b.src ∧
  off (!p.up) ≤ p.a.dst ∧ off (!p.up) ≤ p.b.dst
def repeats (p : Shell) :=
  (p.x = p.u ∧ p.y = p.v) ∨ (p.x = p.v ∧ p.y = p.u)

instance (p : Shell) : Decidable p.legal := by unfold legal; infer_instance
instance (p : Shell) : Decidable p.repeats := by unfold repeats; infer_instance

def layer (p : Shell) (s : ℕ) (e : Arc) := edges s p.a e ∨ edges s p.b e
def layers (p : Shell) (s n : ℕ) (e : Arc) := ∃ i, s ≤ i ∧ i < s+n ∧ p.layer i e

variable {p : Shell} {s n k : ℕ} {E : Arc → Prop}

theorem once (ok : p.legal)
    (h : Span (p.u+16*base (!p.up) s 1) (p.v+16*base (!p.up) s 1) k E) :
    Span (p.x+16*base p.up s 1) (p.y+16*base p.up s 1) (k+p.len)
      (fun e => E e ∨ p.layer s e) := by
  have move (t : Bool) (a : ℕ) (ha : off t ≤ a) :
      a - off t + 16 * base t s 1 = a+16*s := by
    cases t <;> simp [base,off] at *; omega
  unfold legal at ok
  unfold u v at h
  unfold x y len
  rw [move _ _ ok.2.2.1, move _ _ ok.2.2.2] at h
  rw [move _ _ ok.1,move _ _ ok.2.1,show k+(p.a.len+p.b.len) = (p.a.len+k)+p.b.len by omega]
  apply (((single_span s p.a).append h).append (single_span s p.b).flip).mono
  unfold layer
  tauto

theorem orient (ok : p.repeats) (i : ℕ)
    (h : Span (p.x+16*i) (p.y+16*i) k E) :
    Span (p.u+16*i) (p.v+16*i) k E := by
  rcases ok with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b]
  · exact h
  exact h.flip

/-- With two crossings the middle path may be reversed at each repetition. -/
theorem grow (ok : p.legal) (loop : n = 1 ∨ p.repeats)
    (h : Span (p.u+16*base (!p.up) s n) (p.v+16*base (!p.up) s n) k E) :
    Span (p.x+16*base p.up s n) (p.y+16*base p.up s n) (k+n*p.len)
      (fun e => E e ∨ p.layers s n e) := by
  rcases loop with rfl|loop
  · rw [Nat.one_mul]
    apply (once ok h).mono
    rintro e (he|⟨i,hi,lt,he⟩)
    · exact .inl he
    exact .inr ((show i = s by omega) ▸ he)
  induction n generalizing s with
  | zero =>
    simp only [base,Nat.add_zero,ite_self,Nat.zero_mul] at h ⊢
    have hh : Span (p.x+16*s) (p.y+16*s) k E := by
      rcases loop with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
      · exact h
      exact h.flip
    apply hh.mono
    rintro e (he|⟨_,_,_,_⟩)
    · exact he
    omega
  | succ n ih =>
    let t := if p.up then s else s+1
    let j := if p.up then s+n else s
    have eq1 : base (!p.up) s (n+1) = base (!p.up) t n := by
      unfold base t; cases p.up <;> simp; omega
    have eq2 : base p.up t n = base (!p.up) j 1 := by
      unfold base t j; cases p.up <;> simp
    have eq3 : base p.up s (n+1) = base p.up j 1 := by
      unfold base j; cases p.up <;> simp [Nat.add_assoc]
    rw [eq1] at h
    have hh := ih h
    rw [eq2] at hh
    rw [eq3,Nat.succ_mul n p.len,← Nat.add_assoc k]
    apply (once ok (orient loop _ hh)).mono
    rintro e (he|⟨i,hi,lt,he⟩)
    · exact .inl (.inl he)
    by_cases hj : i = j
    · exact .inr (hj ▸ he)
    exact .inl (.inr ⟨i,by unfold t; unfold j at hj; split_ifs at * <;> omega,
      by unfold t; unfold j at hj; split_ifs at * <;> omega,he⟩)

end Shell
end Ober
