import conjectures.oberwolfach_many.Bundle

namespace Ober

/-- All four arguments are lengths as functions of the same four
arbitrary natural numbers. -/
def Family (a b c d : Form) :=
  ∀ v : Form, v.e = 1 → OP (a.dot v) (b.dot v) (c.dot v) (d.dot v)

namespace Layout
open Frame

variable {g : Layout} {r : ℕ} {a b c d : Form} {v : Form} {A : Arc → Prop}

theorem fillFrame {H : Ports} {P : Pieces} {B : Frame}
    (h : g.OK) (eq : a.dot v+b.dot v+c.dot v+d.dot v = g.N r)
    (band : Band A (g.k+r))
    (sub : ∀ x y, A (x,y) → ∃ i < H.length, (g.pos r x,g.pos r y) ∈ (P i).arcs)
    (fit : Fits (g.put r) H v P) (ok : checks g H B = true)
    (lens : counts H B = [a,b,c,d]) :
    ∃ S, Seating (a.dot v) (b.dot v) (c.dot v) (d.dot v) S ∧ g.Contains r A S ∧
      g.Supplies r (combine (Route.mask H g.n) B) S := by
  simp only [checks,Bool.and_eq_true] at ok
  let S := draw (g.put r) H P B
  have ps : g.Contains r A S := by
    intro x y he
    obtain ⟨i,hi,e⟩ := sub _ _ he
    exact slot fit ok.1.1 ok.1.2 hi e
  have l := lengths fit ok.1.1
  rw [lens] at l
  exact ⟨S,seating h band ps (rest ok.2) eq l,ps,supplies fit ok.1.1⟩

/-- The order and width must grow together. -/
def sizeOK (g : Layout) (C : Clock) (a b c d : Form) :=
  let w := Clock.sum C C.length
  decide (3 ≤ a.e ∧ g.k ≤ w.e ∧
    ((((a.add b).add c).add d).add (Form.const (16*g.k))) =
      (Form.const g.n).add (w.mul 16))

def ready (g : Layout) (H : Ports) (B D : Frame) (bag : ℕ) :=
  checks g H B && checks g H D &&
    g.test (combine (Route.mask H g.n) B) (combine (Route.mask H g.n) D) g.targets bag

def certify (g : Layout) (C : Clock) (L : List Cap) (B D : Frame) (bag : ℕ)
    (a b c d : Form) :=
  let H := g.slotList C L
  decide g.OK && program C L && g.sizeOK C a b c d && g.ready H B D bag &&
    decide (counts H B = [a,b,c,d] ∧ counts H D = [a,b,c,d])

theorem bound (q : Form) (he : v.e = 1) : q.e ≤ q.dot v := by
  simp only [Form.dot,he,Nat.mul_one]; omega

theorem assemble (g : Layout) (C : Clock) (L : List Cap) (B D : Frame) (bag : ℕ)
    (ok : g.certify C L B D bag a b c d = true) : Family a b c d := by
  simp only [certify,sizeOK,ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h,prog⟩,ha,hk,sz⟩,⟨hb,hd⟩,test⟩,lb,ld⟩ := ok
  intro v he
  let r := Clock.time C v C.length - g.k
  have total : Clock.time C v C.length = g.k+r := by
    have := Nat.le_trans hk (bound _ he)
    unfold r Clock.time
    omega
  have eq : a.dot v+b.dot v+c.dot v+d.dot v = g.N r := by
    have e := congrArg (fun z => Form.dot z v) sz
    simp only [Form.dot_add,Form.dot_const he,Form.dot_mul] at e
    unfold Clock.time at total
    unfold N
    omega
  obtain ⟨P,A,fit,band,sub⟩ := build h he total prog
  obtain ⟨S,hs,ps,es⟩ := fillFrame h eq band sub fit hb lb
  obtain ⟨T,ht,pt,et⟩ := fillFrame h eq band sub fit hd ld
  apply develop _ (Nat.le_trans ha (bound _ he)) hs ht
  · rw [eq]
    exact complete h band ps pt (test_sound h es et test)
  · unfold OK at h; unfold N at eq; unfold M; omega

end Layout
end Ober
