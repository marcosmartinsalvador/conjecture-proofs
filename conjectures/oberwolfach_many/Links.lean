import conjectures.oberwolfach_many.Rotation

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

end Ober
