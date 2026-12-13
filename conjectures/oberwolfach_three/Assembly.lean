import conjectures.oberwolfach_three.Frames

namespace Ober

/-- An allocation in units of one straight block. With no turns the
two strands in each strip receive equal amounts. -/
def Allowed (s : Bool) (r : ℕ) (z : Counts) :=
  z.a+z.b = r ∧ z.c+z.d = r ∧ z.e = 0 ∧ (s = true → z.a = z.b ∧ z.c = z.d)

instance (s : Bool) (r : ℕ) (z : Counts) : Decidable (Allowed s r z) := by
  unfold Allowed
  infer_instance

def outerLen (s : Bool) (t : Tile) := if s then 8 else t.bend.a.len
def innerLen (s : Bool) (t : Tile) := if s then 8 else t.bend.b.len

def weights (s : Bool) (t w : Tile) : Counts :=
  ⟨outerLen s t,innerLen s t,outerLen s w,innerLen s w,1⟩

def Counts.scale (k : ℕ) (q : Counts) : Counts := ⟨q.a*k,q.b*k,q.c*k,q.d*k,q.e*k⟩

namespace Layout

def endsA (g : Layout) (s b : Bool) (t : Tile) : Arc :=
  (g.pos b 0 t.x,if s then g.pos b 0 (t.x+16) else g.pos b 0 t.y)

def endsB (g : Layout) (s b : Bool) (t : Tile) : Arc :=
  (if s then g.pos b 0 t.y else g.pos b 0 (t.x+16),g.pos b 0 (t.y+16))

def ports (g : Layout) (s : Bool) (t w : Tile) : Ports := fun i =>
  if i = 0 then g.endsA s false t else if i = 1 then g.endsB s false t
  else if i = 2 then g.endsA s true w else g.endsB s true w

def joins (f : ℕ → ℕ) (e : Arc) (l : Link) (a : ℕ) :=
  l.src = f e.1 ∧ l.dst = f e.2 ∧ l.len = a

variable {g : Layout} {s b : Bool} {r a c u v : ℕ} {t w : Tile} {z : Counts}

theorem stretch (h : g.OK) (ht : t.Valid) (b : Bool)
    (huv : u+v = r) (hs : s = true → u = v) :
    ∃ p : Duo, Fills t p 0 (r+2) ∧
      joins (g.put r) (g.endsA s b t) (p.a.relabel (g.pos b r)) (outerLen s t+u*8) ∧
      joins (g.put r) (g.endsB s b t) (p.b.relabel (g.pos b r)) (innerLen s t+v*8) := by
  have x := ht.xBound
  have y := ht.yBound
  have xo : g.put r (g.pos b 0 t.x) = g.pos b r t.x := port (x:=t.x) h b false r (by omega)
  have yo : g.put r (g.pos b 0 t.y) = g.pos b r t.y := port (x:=t.y) h b false r (by omega)
  have xi : g.put r (g.pos b 0 (t.x+16)) = g.pos b r (t.x+8*(r+2)) := port h b true r (by omega)
  have yi : g.put r (g.pos b 0 (t.y+16)) = g.pos b r (t.y+8*(r+2)) := port h b true r (by omega)
  cases s with
  | false =>
    obtain ⟨p,hp,f,ha,hb⟩ := ht.turns u v
    rw [huv] at f hp
    obtain ⟨e₁,e₂,e₃,e₄⟩ := hp
    refine ⟨p,f,?_,?_⟩ <;>
      simp [joins,endsA,endsB,outerLen,innerLen,Link.relabel,e₁,e₂,e₃,e₄,xo,yo,xi,yi,
        Link.len] <;> unfold Link.len at * <;> omega
  | true =>
    have := hs rfl
    obtain ⟨p,hp,f,ha,hb⟩ := ht.straights u
    rw [show 2*u = r by omega] at hp f
    obtain ⟨e₁,e₂,e₃,e₄⟩ := hp
    refine ⟨p,f,?_,?_⟩ <;>
      simp [joins,endsA,endsB,outerLen,innerLen,Link.relabel,e₁,e₂,e₃,e₄,xo,yo,xi,yi,
        Link.len] <;> unfold Link.len at * <;> omega

def pieces (g : Layout) (r : ℕ) (p q : Duo) : Pieces := fun i =>
  if i = 0 then p.a.relabel (g.pos false r) else if i = 1 then p.b.relabel (g.pos false r)
  else if i = 2 then q.a.relabel (g.pos true r) else q.b.relabel (g.pos true r)

theorem build (h : g.OK) (hc : Complement t w) (hz : Allowed s r z) :
    ∃ p q, Fills t p 0 (r+2) ∧ Fills w q 0 (r+2) ∧
      Fits (g.put r) (g.ports s t w) ((weights s t w).add (z.scale 8)) (g.pieces r p q) := by
  obtain ⟨p,fp,h₀,h₁⟩ := stretch h hc.left false hz.1 (fun e => (hz.2.2.2 e).1)
  obtain ⟨q,fq,h₂,h₃⟩ := stretch h hc.right true hz.2.1 (fun e => (hz.2.2.2 e).2)
  refine ⟨p,q,fp,fq,by simp [weights,Counts.add,Counts.scale,hz.2.2.1],?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

open Frame

theorem fillFrame {p q : Duo} {H : Ports} {L : Counts} {B : Frame} {b : ℕ}
    (h : g.OK) (eq : a+b+c = g.N r)
    (fp : Fills t p 0 (r+2)) (fq : Fills w q 0 (r+2))
    (fit : Fits (g.put r) H L (g.pieces r p q)) (ok : checks g H B = true)
    (lens : (counts B).map (fun d => d.dot L) = [a,b,c]) :
    ∃ S, Seating a b c S ∧ g.Contains false r p S ∧ g.Contains true r q S ∧
      g.Supplies r (combine (Route.mask g.n) B) S := by
  simp only [checks,Bool.and_eq_true] at ok
  have paths := fun i hi => slot fit ok.1.1 ok.1.2 (i:=i) hi
  let S := draw (g.put r) H (g.pieces r p q) B
  have ps : g.Contains false r p S := by
    intro x y he
    rcases List.mem_append.mp he with he|he
    · exact paths 0 (by decide) (Link.arc_map _ he)
    · exact paths 1 (by decide) (Link.arc_map _ he)
  have qs : g.Contains true r q S := by
    intro x y he
    rcases List.mem_append.mp he with he|he
    · exact paths 2 (by decide) (Link.arc_map _ he)
    · exact paths 3 (by decide) (Link.arc_map _ he)
  exact ⟨S,seating h fp fq ps qs (rest ok.2) eq ((lengths fit ok.1.1).trans lens),
    ps,qs,supplies fit ok.1.1⟩

def ready (g : Layout) (s : Bool) (t w : Tile) (B C : Frame) (bag : ℕ) :=
  let H := g.ports s t w
  decide g.OK && checks g H B && checks g H C &&
    g.test (combine (Route.mask g.n) B) (combine (Route.mask g.n) C) g.targets bag

theorem assemble {B C : Frame} {bag b : ℕ}
    (hc : Complement t w) (ok : g.ready s t w B C bag = true)
    (hz : Allowed s r z) (ha : 3 ≤ a) (eq : a+b+c = g.N r)
    (lb : (counts B).map (fun d => d.dot ((weights s t w).add (z.scale 8))) = [a,b,c])
    (lc : (counts C).map (fun d => d.dot ((weights s t w).add (z.scale 8))) = [a,b,c]) :
    OP a b c := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h,hb⟩,hd⟩,e⟩ := ok
  obtain ⟨p,q,fp,fq,fit⟩ := build h hc hz
  obtain ⟨S,hs,ps,qs,es⟩ := fillFrame h eq fp fq fit hb lb
  obtain ⟨T,ht,pt,qt,et⟩ := fillFrame h eq fp fq fit hd lc
  apply develop _ ha hs ht
  · rw [eq]
    exact complete h hc fp fq ps qs pt qt (test_sound h es et e)
  · unfold OK at h; unfold N at eq; unfold M; omega

end Layout
end Ober
