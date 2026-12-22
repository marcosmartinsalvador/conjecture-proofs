import conjectures.oberwolfach_many.Routes

namespace Ober

abbrev Frame := List (ℕ × List ℕ)

namespace Frame
open Route

def draw (f : ℕ → ℕ) (H : Ports) (P : Pieces) (B : Frame) : Night :=
  B.map fun (x,ks) => trace f H P x ks

def counts (H : Ports) (B : Frame) := B.map fun p => count H p.2
def valid (H : Ports) (B : Frame) := B.all fun (x,ks) => Route.valid H x x ks
def covers (H : Ports) (B : Frame) := (List.range H.length).all fun i => B.any fun p => uses i p.2

def combine (w : ℕ → List ℕ → ℕ) : Frame → ℕ
  | [] => 0
  | (x,ks)::bs => w x ks ||| combine w bs

def checkRest (g : Layout) (v : ℕ) :=
  ((List.range g.m).all fun x => !(decide (g.outside x)) || (v.testBit x && v.testBit (g.m+x))) &&
    (List.range' (2*g.m) (g.n-2*g.m)).all (fun x => v.testBit x)

def checks (g : Layout) (H : Ports) (B : Frame) :=
  valid H B && covers H B && checkRest g (combine seen B)

variable {g : Layout} {r i j : ℕ} {v : Form} {P : Pieces} {H : Ports} {B : Frame} {f : ℕ → ℕ}

theorem bit_combine {w : ℕ → List ℕ → ℕ} (h : (combine w B).testBit i = true) :
    ∃ x ks, (x,ks) ∈ B ∧ (w x ks).testBit i = true := by
  induction B with
  | nil => simp [combine] at h
  | cons p B ih =>
    obtain ⟨x,ks⟩ := p
    rw [combine,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨x,ks,List.mem_cons_self,h⟩
    obtain ⟨y,ls,hy,k⟩ := ih h
    exact ⟨y,ls,List.mem_cons_of_mem _ hy,k⟩

theorem lengths (fit : Fits f H v P) (ok : valid H B = true) :
    (draw f H P B).map List.length = (counts H B).map (fun c => c.dot v) := by
  rw [draw,counts,List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨x,ks⟩ h
  exact trace_length fit (List.all_eq_true.mp ok _ h)

theorem supplies (fit : Fits (g.put r) H v P) (ok : valid H B = true) :
    g.Supplies r (combine (mask H g.n) B) (draw (g.put r) H P B) := by
  intro x y he
  rw [Layout.edge,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨z,ks,hz,bit⟩ := bit_combine he.2
  obtain ⟨zs,eq,e⟩ := real_arc fit (List.all_eq_true.mp ok _ hz) he.1 bit
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,hz,rfl⟩,by dsimp only; rw [eq]; exact e⟩

theorem slot (fit : Fits f H v P) (ok : valid H B = true) (cover : covers H B = true)
    (hi : i < H.length) : (P i).arcs ⊆ sides (draw f H P B) := by
  obtain ⟨⟨z,ks⟩,hz,hu⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ (List.mem_range.mpr hi))
  obtain ⟨zs,eq,e⟩ := use_arc fit (List.all_eq_true.mp ok _ hz) hi hu
  intro a ha
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,hz,rfl⟩,by dsimp only; rw [eq]; exact e ha⟩

theorem rest (ok : checkRest g (combine seen B) = true) :
    g.Remainder r (draw (g.put r) H P B) := by
  have v (x : ℕ) (hx : (combine seen B).testBit x = true) :
      g.put r x ∈ (draw (g.put r) H P B).flatten := by
    obtain ⟨z,ks,hz,bit⟩ := bit_combine hx
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,hz,rfl⟩,seen_mem bit⟩
  simp only [checkRest,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.mem_range'_1] at ok
  constructor
  · intro i hi y hy ho
    have := ok.1 y hy
    simp [ho] at this
    apply v
    unfold seat; split
    · exact this.1
    · exact this.2
  · intro x hx hn
    exact v _ (ok.2 x (by omega))

end Frame
end Ober
