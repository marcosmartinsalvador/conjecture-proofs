import conjectures.oberwolfach_three.Rotation

namespace Ober

structure Link where
  src : ℕ
  dst : ℕ
  mid : List ℕ

namespace Link
def len (p : Link) := p.mid.length + 1
def arcs (p : Link) := path p.src p.dst p.mid
def rev (p : Link) : Link := ⟨p.dst, p.src, p.mid.reverse⟩
def relabel (f : ℕ → ℕ) (p : Link) : Link := ⟨f p.src, f p.dst, p.mid.map f⟩
def join (p q : Link) : Link := ⟨p.src, q.dst, p.mid ++ p.dst :: q.mid⟩

@[simp] theorem len_rev (p : Link) : p.rev.len = p.len := by simp [rev,len]
@[simp] theorem len_relabel (f : ℕ → ℕ) (p : Link) : (p.relabel f).len = p.len := by
  simp [relabel,len]
@[simp] theorem len_join (p q : Link) : (p.join q).len = p.len + q.len := by
  simp only [len,join,List.length_append,List.length_cons]; omega

theorem path_split (x y z : ℕ) (xs ys : List ℕ) :
    path x z (xs ++ y :: ys) = path x y xs ++ path y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => simp [path,ih]

theorem join_arcs {p q : Link} (h : p.dst = q.src) :
    (p.join q).arcs = p.arcs ++ q.arcs := by
  simp only [join, arcs, path_split,h]

theorem path_rev (x y : ℕ) (xs : List ℕ) (e : Arc) :
    e ∈ path y x xs.reverse ↔ e ∈ path x y xs := by
  induction xs generalizing x with
  | nil => simp only [List.reverse_nil, path, List.mem_cons]; tauto
  | cons a xs ih =>
    rw [List.reverse_cons,path_split,List.mem_append,ih]
    simp only [path, List.mem_cons, List.not_mem_nil]; tauto

@[simp] theorem rev_arcs (p : Link) (e : Arc) : e ∈ p.rev.arcs ↔ e ∈ p.arcs :=
  path_rev _ _ _ _

theorem arc_map {p : Link} {x y : ℕ} (f : ℕ → ℕ) (h : (x,y) ∈ p.arcs) :
    (f x,f y) ∈ (p.relabel f).arcs := by
  rw [arcs, relabel, path_move]
  exact List.mem_map.mpr ⟨(x,y), h, rfl⟩

end Link

/-- Two paths, in local layer coordinates. -/
structure Duo where
  a : Link
  b : Link

namespace Duo
def arcs (p : Duo) := p.a.arcs ++ p.b.arcs
def shift (p : Duo) (i : ℕ) : Duo :=
  ⟨p.a.relabel (· + 8*i), p.b.relabel (· + 8*i)⟩

theorem shift_arc {p : Duo} {x y : ℕ} (i : ℕ) (h : (x,y) ∈ p.arcs) :
    (x+8*i,y+8*i) ∈ (p.shift i).arcs := by
  rw [arcs,List.mem_append] at h ⊢
  exact h.imp (Link.arc_map (· + 8*i)) (Link.arc_map (· + 8*i))

/-- The two paths, glued to a pair of straight pieces on the outer side. -/
def outer (p s : Duo) : Duo :=
  ⟨(s.a.join p.a.rev).join s.b.rev, p.b⟩

/-- Gluing on the inner side. -/
def inner (p s : Duo) : Duo :=
  ⟨p.a, (s.b.rev.join p.b.rev).join s.a⟩

/-- Two consecutive swaps of the paths preserve their order. -/
def twice (p s t : Duo) : Duo :=
  ⟨(p.a.join s.a).join t.b, (p.b.join s.b).join t.a⟩

def Turns (p : Duo) (x y i j : ℕ) : Prop :=
  p.a.src = x+8*i ∧ p.a.dst = y+8*i ∧ p.b.src = x+8*j ∧ p.b.dst = y+8*j

def Cross (p : Duo) (x y i : ℕ) : Prop :=
  p.a.src = x+8*i ∧ p.a.dst = y+8*(i+1) ∧ p.b.src = y+8*i ∧ p.b.dst = x+8*(i+1)

def Through (p : Duo) (x y i j : ℕ) : Prop :=
  p.a.src = x+8*i ∧ p.a.dst = x+8*j ∧ p.b.src = y+8*i ∧ p.b.dst = y+8*j

variable {p s t : Duo} {x y i j : ℕ}

theorem Cross.shifted (h : Cross p x y 0) (k : ℕ) : Cross (p.shift k) x y k := by
  unfold Cross at h
  simp only [Cross, shift, Link.relabel]
  omega

theorem Turns.shifted (h : Turns p x y 0 2) (k : ℕ) : Turns (p.shift k) x y k (k+2) := by
  unfold Turns at h
  simp only [Turns, shift, Link.relabel]
  omega

theorem outer_rule (hp : Turns p x y (i+1) j) (hs : Cross s x y i) :
    Turns (p.outer s) x y i j ∧
    ∀ e, e ∈ (p.outer s).arcs ↔ e ∈ p.arcs ∨ e ∈ s.arcs := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  obtain ⟨s₁,s₂,s₃,s₄⟩ := hs
  refine ⟨⟨s₁,s₃,h₃,h₄⟩,fun e => ?_⟩
  have a : s.a.dst = p.a.rev.src := s₂.trans h₂.symm
  have b : (s.a.join p.a.rev).dst = s.b.rev.src := h₁.trans s₄.symm
  simp only [outer,arcs,Link.join_arcs b,Link.join_arcs a,List.mem_append,Link.rev_arcs]
  tauto

theorem inner_rule (hp : Turns p x y i j) (hs : Cross s x y j) :
    Turns (p.inner s) x y i (j+1) ∧
    ∀ e, e ∈ (p.inner s).arcs ↔ e ∈ p.arcs ∨ e ∈ s.arcs := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  obtain ⟨s₁,s₂,s₃,s₄⟩ := hs
  -- Travel back from the new x-port, then across to the new y-port.
  have a : s.b.rev.dst = p.b.rev.src := s₃.trans h₄.symm
  have b : (s.b.rev.join p.b.rev).dst = s.a.src := h₃.trans s₁.symm
  refine ⟨⟨h₁,h₂,s₄,s₂⟩,fun e => ?_⟩
  simp only [inner,arcs,Link.join_arcs b,Link.join_arcs a,List.mem_append,Link.rev_arcs]
  tauto

theorem twice_rule (hp : Through p x y i j) (hs : Cross s x y j)
    (ht : Cross t x y (j+1)) :
    Through (p.twice s t) x y i (j+2) ∧
    ∀ e, e ∈ (p.twice s t).arcs ↔ e ∈ p.arcs ∨ e ∈ s.arcs ∨ e ∈ t.arcs := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  obtain ⟨s₁,s₂,s₃,s₄⟩ := hs
  obtain ⟨t₁,t₂,t₃,t₄⟩ := ht
  have a : p.a.dst = s.a.src := h₂.trans s₁.symm
  have b : p.b.dst = s.b.src := h₄.trans s₃.symm
  have c : (p.a.join s.a).dst = t.b.src := s₂.trans t₃.symm
  have d : (p.b.join s.b).dst = t.a.src := s₄.trans t₁.symm
  refine ⟨⟨h₁,t₄,h₃,t₂⟩,fun e => ?_⟩
  simp only [twice,arcs,Link.join_arcs c,Link.join_arcs d,
    Link.join_arcs a,Link.join_arcs b,List.mem_append]
  tauto

end Duo
end Ober
