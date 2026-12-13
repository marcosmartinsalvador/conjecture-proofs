import conjectures.oberwolfach_three.Links

namespace Ober

/-- One straight block and the corresponding turn in one strip. -/
structure Tile where
  x : ℕ
  y : ℕ
  run : Duo
  bend : Duo

def Incident (p : Duo) (z : ℕ) := ∃ y, (z,y) ∈ p.arcs

/-- The sum of the two layer indices determines the difference.
The bound allows the two positions that protrude past a block. -/
def Stamp (p : Duo) (i r s d : ℕ) :=
  ∃ u v, u < 2*i+4 ∧ v < 2*i+4 ∧ u+v = 4*i+d ∧
    (4*u+r,4*v+2+s) ∈ p.arcs

def UnitOK (t : Tile) (p : Duo) (i : ℕ) :=
  (∀ z < 8, Incident p (z+8*i)) ∧
  ∀ r s d, r < 2 → s < 2 → d < 4 → Stamp t.run 0 r s d → Stamp p i r s d

structure Tile.Valid (t : Tile) : Prop where
  xBound : t.x < 4
  yBound : 4 ≤ t.y ∧ t.y < 8
  cross : t.run.Cross t.x t.y 0
  back : t.bend.Turns t.x t.y 0 2
  straightLen : t.run.a.len + t.run.b.len = 8
  turnLen : t.bend.a.len + t.bend.b.len = 16
  full : ∀ z < 8, Incident t.run z
  first : UnitOK t t.bend 0
  second : UnitOK t t.bend 1

structure Complement (t w : Tile) : Prop where
  left : t.Valid
  right : w.Valid
  records : ∀ r s d, r < 2 → s < 2 → d < 4 →
    Stamp t.run 0 r s d ∨ Stamp w.run 0 r s d

variable {p q : Duo} {t w : Tile} {i j : ℕ}

theorem UnitOK.mono (h : UnitOK t p i) (sub : ∀ e, e ∈ p.arcs → e ∈ q.arcs) :
    UnitOK t q i := by
  constructor
  · intro z hz
    obtain ⟨y,hy⟩ := h.1 z hz
    exact ⟨y,sub _ hy⟩
  · intro r s d hr hs hd st
    obtain ⟨u,v,hu,hv,eq,e⟩ := h.2 r s d hr hs hd st
    exact ⟨u,v,hu,hv,eq,sub _ e⟩

theorem UnitOK.translate (h : UnitOK t p i) (k : ℕ) : UnitOK t (p.shift k) (k+i) := by
  constructor
  · intro z hz
    obtain ⟨y,hy⟩ := h.1 z hz
    refine ⟨y+8*k, ?_⟩
    rw [show z+8*(k+i) = z+8*i+8*k by omega]
    exact Duo.shift_arc k hy
  · intro r s d hr hs hd st
    obtain ⟨u,v,hu,hv,eq,e⟩ := h.2 r s d hr hs hd st
    refine ⟨u+2*k,v+2*k,by omega,by omega,by omega,?_⟩
    rw [show 4*(u+2*k)+r = 4*u+r+8*k by omega,
        show 4*(v+2*k)+2+s = 4*v+2+s+8*k by omega]
    exact Duo.shift_arc k e

theorem Tile.Valid.step (h : t.Valid) (k : ℕ) : UnitOK t (t.run.shift k) k := by
  have b : UnitOK t t.run 0 := ⟨by simpa using h.full, fun _ _ _ _ _ _ hh => hh⟩
  exact b.translate k

def Fills (t : Tile) (p : Duo) (i j : ℕ) :=
  ∀ l, i ≤ l → l < j → UnitOK t p l

theorem Tile.Valid.outer (h : t.Valid) (u i : ℕ) :
    ∃ p : Duo, p.Turns t.x t.y i (i+u+2) ∧ Fills t p i (i+u+2) ∧
      p.a.len = t.bend.a.len + 8*u ∧ p.b.len = t.bend.b.len := by
  induction u generalizing i with
  | zero =>
    refine ⟨t.bend.shift i,h.back.shifted i,?_,by simp [Duo.shift],by simp [Duo.shift]⟩
    intro l lo hi
    rcases show l = i ∨ l = i+1 by omega with rfl|rfl
    · exact h.first.translate _
    · exact h.second.translate _
  | succ u ih =>
    obtain ⟨p,hp,f,ha,hb⟩ := ih (i+1)
    obtain ⟨g,e⟩ := Duo.outer_rule hp (h.cross.shifted i)
    rw [show i+1+u+2 = i+u.succ+2 by omega] at g
    refine ⟨_,g,?_,?_,hb⟩
    · intro l lo hi
      by_cases he : l = i
      · subst l; exact (h.step i).mono fun a ha => (e a).mpr (.inr ha)
      exact (f l (by omega) (by omega)).mono fun a ha => (e a).mpr (.inl ha)
    · simp only [Duo.outer,Duo.shift,Link.len_join,Link.len_rev,Link.len_relabel]
      have := h.straightLen
      omega

/-- Each new straight can be spent on either side of the turn. -/
theorem Tile.Valid.turns (h : t.Valid) (u v : ℕ) :
    ∃ p : Duo, p.Turns t.x t.y 0 (u+v+2) ∧ Fills t p 0 (u+v+2) ∧
      p.a.len = t.bend.a.len + 8*u ∧ p.b.len = t.bend.b.len + 8*v := by
  induction v with
  | zero => simpa using h.outer u 0
  | succ v ih =>
    obtain ⟨p,hp,f,ha,hb⟩ := ih
    obtain ⟨g,e⟩ := Duo.inner_rule hp (h.cross.shifted _)
    refine ⟨_,g,?_,ha,?_⟩
    · intro l lo hi
      by_cases he : l = u+v+2
      · subst l; exact (h.step _).mono fun a ha => (e a).mpr (.inr ha)
      exact (f l lo (by omega)).mono fun a ha => (e a).mpr (.inl ha)
    · simp only [Duo.inner,Duo.shift,Link.len_join,Link.len_rev,Link.len_relabel]
      have := h.straightLen
      omega

theorem Tile.Valid.straights (h : t.Valid) (k : ℕ) :
    ∃ p : Duo, p.Through t.x t.y 0 (2*k+2) ∧ Fills t p 0 (2*k+2) ∧
      p.a.len = 8*k+8 ∧ p.b.len = 8*k+8 := by
  have L := h.straightLen
  induction k with
  | zero =>
    let p : Duo := ⟨t.run.a.join (t.run.shift 1).b,t.run.b.join (t.run.shift 1).a⟩
    have hc := h.cross
    have hd := h.cross.shifted 1
    have a : t.run.a.dst = (t.run.shift 1).b.src := hc.2.1.trans hd.2.2.1.symm
    have b : t.run.b.dst = (t.run.shift 1).a.src := hc.2.2.2.trans hd.1.symm
    refine ⟨p,⟨hc.1,hd.2.2.2,hc.2.2.1,hd.2.1⟩,?_,?_,?_⟩
    · intro l lo hi
      apply (h.step l).mono
      intro e he
      simp only [p,Duo.arcs,Link.join_arcs a,Link.join_arcs b,List.mem_append]
      have z : t.run.shift 0 = t.run := by
        simp [Duo.shift,Link.relabel,show (fun x : ℕ => x) = id by rfl]
      rcases show l = 0 ∨ l = 1 by omega with rfl|rfl
      · rw [z] at he; exact (List.mem_append.mp he).imp Or.inl Or.inl
      · rcases List.mem_append.mp he with he|he
        · exact .inr (.inr he)
        · exact .inl (.inr he)
    · simp [p,Duo.shift,L]
    · simp only [p,Duo.shift,Link.len_join,Link.len_relabel]; omega
  | succ k ih =>
    obtain ⟨p,hp,f,ha,hb⟩ := ih
    obtain ⟨g,e⟩ := Duo.twice_rule hp (h.cross.shifted _) (h.cross.shifted _)
    rw [show 2*k+2+2 = 2*k.succ+2 by omega] at g
    refine ⟨_,g,?_,?_,?_⟩
    · intro l lo hi
      by_cases hl : l < 2*k+2
      · exact (f l lo hl).mono fun a h => (e a).mpr (.inl h)
      apply (h.step l).mono
      intro a he
      apply (e a).mpr
      rcases show l = 2*k+2 ∨ l = 2*k+2+1 by omega with rfl|rfl
      · exact .inr (.inl he)
      · exact .inr (.inr he)
    · simp only [Duo.twice,Duo.shift,Link.len_join,Link.len_relabel]; omega
    · simp only [Duo.twice,Duo.shift,Link.len_join,Link.len_relabel]; omega

theorem Fills.vertices {z : ℕ} (h : Fills t p 0 j) (hz : z < 8*j) : Incident p z := by
  have v := (h (z/8) (by omega) (by omega)).1 (z%8) (by omega)
  rwa [show z%8+8*(z/8) = z by omega] at v

theorem Complement.cover (h : Complement t w) (hp : Fills t p 0 j)
    (hq : Fills w q 0 j) (r s d : ℕ) (hr : r < 2) (hs : s < 2) (hd : d < 4*j) :
    ∃ u v, u < 2*j+2 ∧ v < 2*j+2 ∧ u+v = d ∧
      (4*u+r,4*v+2+s) ∈ (p.arcs ++ q.arcs) := by
  rcases h.records r s (d%4) hr hs (by omega) with ht|hw
  · obtain ⟨u,v,hu,hv,eq,e⟩ :=
      (hp (d/4) (by omega) (by omega)).2 r s (d%4) hr hs (by omega) ht
    exact ⟨u,v,by omega,by omega,by omega,List.mem_append_left _ e⟩
  · obtain ⟨u,v,hu,hv,eq,e⟩ :=
      (hq (d/4) (by omega) (by omega)).2 r s (d%4) hr hs (by omega) hw
    exact ⟨u,v,by omega,by omega,by omega,List.mem_append_right _ e⟩

end Ober
