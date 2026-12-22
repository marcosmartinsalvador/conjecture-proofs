import conjectures.oberwolfach_full.Travel
import conjectures.oberwolfach_full.Leftovers

namespace Ober

theorem OP.perm {L K : List ℕ} (h : OP L) (p : L.Perm K) : OP K := by
  obtain ⟨days,matchFn,len,seat,good,nd,cover⟩ := h
  have aux (ds : List Night) (hs : ∀ t ∈ ds, Seating L t) :
      ∃ es : List Night, es.length = ds.length ∧ (∀ t ∈ es, Seating K t) ∧
        (ds.flatMap sides).Perm (es.flatMap sides) := by
    induction ds with
    | nil => exact ⟨[],rfl,by simp,.nil⟩
    | cons t ds ih =>
      obtain ⟨es,eq,se,arcs⟩ := ih (fun _ hx => hs _ (List.mem_cons_of_mem _ hx))
      obtain ⟨e,per⟩ := hs t (by simp)
      have comp : Relation.Comp (· = List.map List.length ·) (·.Perm ·) K t := by
        rw [List.eq_map_comp_perm]
        change K.Perm (t.map List.length)
        rw [e]
        exact p.symm
      obtain ⟨u,eu,pu⟩ := comp
      refine ⟨u::es,by simp [eq],?_,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact ⟨eu.symm,pu.flatten.trans (by rw [← total p]; exact per)⟩
        exact se v hv
      · simp only [List.flatMap_cons]
        exact (pu.symm.flatMap (fun _ _ => List.Perm.refl _)).append arcs
  obtain ⟨ds,e,s,t⟩ := aux days seat
  unfold OP
  rw [← total p]
  exact ⟨ds,matchFn,e.trans len,s,good,t.nodup nd,fun x hx y hy =>
    t.mem_iff.symm.trans (cover x hx y hy)⟩

namespace Window

/-- An earlier cut with open length y, leaving todo still to be fitted. -/
structure Cut where
  y : ℕ
  todo : List ℕ
deriving DecidableEq

structure State where
  y : ℕ
  lo : ℕ
  old : List Cut
  trace : Option (List ℕ)
deriving DecidableEq

def State.now (s : State) : Cut := ⟨s.y,[]⟩
def State.bank (s : State) := s.now::s.old
def State.select (s : State) (i : ℕ) := s.bank[i]?.getD s.now

def Cut.valid (q : Cut) (A : Menu) (a : ℕ) (P : List ℕ) :=
  ∃ K, Play A a K q.y ∧ (q.todo++K).Perm P

def State.valid (s : State) (A : Menu) (a : ℕ) (P : List ℕ) :=
  Play A a P s.y ∧ (∀ q ∈ s.old, q.valid A a P) ∧ (∀ L, s.trace=some L → P=L)

variable {s t : State} {q : Cut} {A : Menu} {M : List Kind}
  {a b d v i : ℕ} {P D L K : List ℕ}

theorem State.valid.bank (h : s.valid A a P) (q : Cut) (hq : q ∈ s.bank) :
    q.valid A a P := by
  rcases List.mem_cons.mp hq with rfl|hq
  · exact ⟨_,h.1,List.Perm.refl _⟩
  exact h.2.1 q hq

theorem State.valid.select (h : s.valid A a P) (i : ℕ) :
    (s.select i).valid A a P := by
  apply h.bank
  unfold State.select
  cases e : s.bank[i]? with
  | none => exact List.mem_cons_self
  | some _ => exact List.mem_of_getElem? e

def Cut.push (v : ℕ) (q : Cut) : Cut := ⟨q.y,v::q.todo⟩

def keeps (s : State) (v : ℕ) (t : State) :=
  decide (t.lo ≤ v) &&
  t.old.all (fun q => decide (q ∈ s.bank.map (Cut.push v))) &&
  decide (t.trace=none ∨ t.trace=s.trace.map (v::·))

theorem keeps_sound (h : s.valid A a P) (hk : keeps s v t = true)
    (p : Play A a (v::P) t.y) : t.lo ≤ v ∧ t.valid A a (v::P) := by
  simp only [keeps,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hk
  obtain ⟨⟨lo,old⟩,tr⟩ := hk
  refine ⟨lo,p,?_,?_⟩
  · intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (old r hr)
    obtain ⟨K,hK,eq⟩ := h.bank c hc
    exact ⟨_,hK,eq.cons v⟩
  · intro L hl
    rcases tr with tr|tr
    · simp [tr] at hl
    rw [tr] at hl
    cases e : s.trace with
    | none => simp [e] at hl
    | some X => simpa [e,h.2.2 X e] using hl

/-- The selected turn closes one table and isolates up to two others.
The host length is recovered by subtracting the isolated table sizes. -/
def fits (q : Cut) (p : Kind) (J : List ℕ) :=
  let d := J.sum-p.cycles.sum
  decide (0<p.x ∧ q.y+p.x≤d ∧ (q.y+p.x)%16=d%16) && (d::p.cycles).isPerm J

theorem fits_sound (unit : menu M 0 16 []) {p : Kind}
    (mem : p ∈ M) (h : fits q p L = true) : Play (menu M) q.y L p.y := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at h
  obtain ⟨⟨hx,le,eq⟩,perm⟩ := h
  let d := L.sum-p.cycles.sum
  have pass : Play (menu M) q.y [] (d-p.x) := Play.pad unit (by unfold d; omega)
    (by unfold d; omega)
  have turn : Play (menu M) (d-p.x) ((d-p.x+p.x)::p.cycles) p.y := .turn mem hx
  rw [show d-p.x+p.x=d by unfold d; omega] at turn
  exact (pass.cat turn).perm perm

def advance (s : State) (M : List Kind) (v i j : ℕ) :=
  let q := s.select i
  fits q (Script.pick M j) (v::q.todo)

theorem advance_sound (unit : menu M 0 16 []) (h : s.valid (menu M) a P) {j : ℕ}
    (test : advance s M v i j = true) :
    Play (menu M) a (v::P) (Script.pick M j).y := by
  obtain ⟨K,p,eq⟩ := h.select i
  have t := fits_sound unit (Script.pick_mem unit j) test
  exact (p.cat t).perm (List.perm_append_comm.trans (eq.cons v))

end Window
end Ober
