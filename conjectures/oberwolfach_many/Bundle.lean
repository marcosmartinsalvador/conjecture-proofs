import conjectures.oberwolfach_many.Frames

namespace Ober.Layout
open Clock

/-- Only boundary ports can be joined to the permanent routes. -/
def outerPort (c : Clock) (a : Port) :=
  if a.1 = 0 then decide (exterior false a.2)
  else a.1 == c.length && decide (exterior true a.2)

def labelPort (g : Layout) (a : Port) :=
  g.pos 0 (a.2 + if a.1 = 0 then 0 else 16*g.k)

def socket (g : Layout) (a : Info) :=
  ((g.labelPort a.src,g.labelPort a.dst),a.len)

def goodCap (c : Clock) (p : Cap) :=
  let a := Cap.info c p
  a.ok && outerPort c a.src && outerPort c a.dst

def slotList (g : Layout) (c : Clock) (L : List Cap) : Ports :=
  L.map (fun p => g.socket (Cap.info c p))

def tickets (c : Clock) : List Cap → ℕ
  | [] => 0
  | p::ps => (Cap.info c p).bits ||| tickets c ps

def program (c : Clock) (L : List Cap) :=
  L.all (goodCap c) && tickets c L == 2^(32*c.length)-1

variable {g : Layout} {r : ℕ} {v : Form} {a : Port} {c : Clock} {L : List Cap}

theorem outside_port (ok : g.OK) (total : time c v c.length = g.k+r)
    (h : outerPort c a = true) :
    g.pos r (addr c v a) = g.put r (g.labelPort a) := by
  unfold outerPort at h
  split at h
  · rename_i e
    simpa [addr,e,time,Clock.sum,labelPort] using
      (port ok false r (of_decide_eq_true h)).symm
  rename_i e
  rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rw [labelPort,ite_eq_right e,addr,h.1,total]
  exact (port ok true r h.2).symm

theorem read_tickets {i : ℕ} (h : (tickets c L).testBit i = true) :
    ∃ j, ∃ hj : j < L.length, (Cap.info c L[j]).bits.testBit i = true := by
  induction L with
  | nil => simp [tickets] at h
  | cons p ps ih =>
    rw [tickets,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with b|b
    · exact ⟨0,by simp,b⟩
    obtain ⟨j,hj,b⟩ := ih b
    exact ⟨j+1,by simpa using hj,by simpa using b⟩

theorem build (ok : g.OK) (he : v.e = 1) (total : time c v c.length = g.k+r)
    (h : program c L = true) :
    ∃ (P : Pieces) (A : Arc → Prop), Fits (g.put r) (g.slotList c L) v P ∧
      Band A (g.k+r) ∧ ∀ x y, A (x,y) →
        ∃ i < (g.slotList c L).length, (g.pos r x,g.pos r y) ∈ (P i).arcs := by
  simp only [program,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have one (i : ℕ) : ∃ p : Link, ∀ hi : i < L.length,
      let a := Cap.info c L[i]
      (p.src = addr c v a.src ∧ p.dst = addr c v a.dst ∧ p.len = a.len.dot v) ∧
        Reports c v a.bits (fun e => e ∈ p.arcs) := by
    by_cases b : i < L.length
    · have hp := h.1 _ (List.getElem_mem b)
      simp only [goodCap,Bool.and_eq_true] at hp
      obtain ⟨E,⟨p,hx,hy,hl,hp'⟩,hr⟩ := Cap.sound _ he hp.1.1
      exact ⟨p,fun _ => ⟨⟨hx,hy,hl⟩,hr.mono hp'⟩⟩
    exact ⟨⟨0,0,[]⟩,fun hi => (b hi).elim⟩
  choose p hp using one
  let A := fun e => ∃ i < L.length, e ∈ (p i).arcs
  have rep : Reports c v (tickets c L) A := by
    intro s j hj b
    obtain ⟨i,hi,bi⟩ := read_tickets b
    exact (hp i hi).2.mono (B:=A) (fun _ e => ⟨i,hi,e⟩) s j hj bi
  rw [h.2] at rep
  refine ⟨fun i => (p i).relabel (g.pos r), A, ⟨he,?_⟩, total ▸ rep.full,?_⟩
  · intro i hi
    have lt : i < L.length := by simpa [slotList] using hi
    have hh := h.1 _ (List.getElem_mem lt)
    simp only [goodCap,Bool.and_eq_true] at hh
    obtain ⟨hx,hy,hl⟩ := (hp i lt).1
    rw [cost,ite_eq_left hi]
    simp only [portAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some]
    simp only [slotList,List.getElem_map,socket,Link.len_relabel,hl]
    exact ⟨(congrArg (g.pos r) hx).trans (outside_port ok total hh.1.2),
      (congrArg (g.pos r) hy).trans (outside_port ok total hh.2),trivial⟩
  · rintro x y ⟨i,hi,e⟩
    exact ⟨i,by simpa [slotList] using hi,Link.arc_map _ e⟩

end Ober.Layout
