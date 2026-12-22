import conjectures.oberwolfach_full.Rotation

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

namespace Link

def At (p : Link) (k : Arc) := p.src = k.1 ∧ p.dst = k.2

def loop (p q : Link) := p.src :: (p.join q.rev).mid

theorem loop_len (p q : Link) : (p.loop q).length = p.len + q.len := by
  change (p.join q.rev).len = _
  rw [len_join,len_rev]

theorem loop_arcs {p q : Link} {k : Arc} (hp : p.At k) (hq : q.At k) :
    ∀ e, e ∈ circle (p.loop q) ↔ e ∈ p.arcs ∨ e ∈ q.arcs := by
  have hd : p.dst = q.rev.src := hp.2.trans hq.2.symm
  have hs : (p.join q.rev).dst = p.src := hq.1.trans hp.1.symm
  have hc : circle (p.loop q) = (p.join q.rev).arcs := by
    unfold loop circle arcs
    rw [hs]
    rfl
  intro e
  rw [hc,join_arcs hd,List.mem_append,rev_arcs]

/-- Orient the path from the first outgoing port to the second. -/
theorem extend {p l r : Link} {k t : Arc} (hp : p.At k)
    (hl : l.src = k.1) (hr : r.src = k.2)
    (h : (l.dst = t.1 ∧ r.dst = t.2) ∨ (l.dst = t.2 ∧ r.dst = t.1)) :
    ∃ q : Link, q.At t ∧ q.len = p.len + (l.len + r.len) ∧
      ∀ e, e ∈ q.arcs ↔ e ∈ p.arcs ∨ e ∈ l.arcs ∨ e ∈ r.arcs := by
  let s := (l.rev.join p).join r
  have h₁ : l.rev.dst = p.src := hl.trans hp.1.symm
  have h₂ : (l.rev.join p).dst = r.src := hp.2.trans hr.symm
  have hs : s.len = p.len + (l.len + r.len) := by
    simp only [s,len_join,len_rev]
    omega
  have arcsS (e : Arc) : e ∈ s.arcs ↔ e ∈ p.arcs ∨ e ∈ l.arcs ∨ e ∈ r.arcs := by
    simp only [s,join_arcs h₂,join_arcs h₁,List.mem_append,rev_arcs]
    tauto
  rcases h with h | h
  · exact ⟨s,h,hs,arcsS⟩
  · exact ⟨s.rev,⟨h.2,h.1⟩,(len_rev _).trans hs,fun e => (rev_arcs _ e).trans (arcsS e)⟩

end Link

theorem reorder {A : Night} {L : List ℕ} (h : (A.map List.length).Perm L) :
    ∃ B : Night, B.map List.length = L ∧ sides A ⊆ sides B := by
  have t : Relation.Comp (· = List.map List.length ·) (·.Perm ·) L A := by
    rw [List.eq_map_comp_perm]
    exact h.symm
  obtain ⟨B,h₁,h₂⟩ := t
  exact ⟨B,h₁.symm,fun _ e => (h₂.symm.flatMap (f:=circle) (g:=circle)
    (fun _ _ => .refl _)).mem_iff.mp e⟩

theorem total {a b : List ℕ} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

end Ober
