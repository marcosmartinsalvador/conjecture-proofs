import conjectures.oberwolfach_full.Ledger

namespace Ober

def End.relabel (e : End) (f : ℕ → ℕ) : End :=
  ⟨e.left.relabel f, e.right.relabel f, e.extra.map (List.map f)⟩

@[simp] theorem End.extra_len (e : End) (f : ℕ → ℕ) :
    (e.relabel f).extra.map List.length = e.extra.map List.length := by
  simp [End.relabel,List.map_map,Function.comp_def]

theorem End.arc_map {e : End} {x y : ℕ} (f : ℕ → ℕ) (h : (x,y)∈e.arcs) :
    (f x,f y) ∈ (e.relabel f).arcs := by
  simp only [arcs,List.mem_append,relabel] at h ⊢
  rcases h with (h|h)|h
  · exact .inl (.inl (Link.arc_map _ h))
  · exact .inl (.inr (Link.arc_map _ h))
  right
  obtain ⟨l,hl,t⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  cases l with
  | nil => simp [circle] at t
  | cons z zs =>
    rw [List.map_cons,circle,path_move]
    exact List.mem_map.mpr ⟨(x,y),t,rfl⟩

def Spot.delay (p : Spot) (j : ℕ) : Spot := ⟨p.row,p.f.atStep j⟩

structure Grid where
  book : Ledger
  slots : List Spot
  entry : Arc

namespace Grid

def pos (g : Grid) (x : ℕ) : Spot :=
  (g.slots[x%16]?.getD ⟨0,⟨0,0,0⟩⟩).delay (x/16)

def put (g : Grid) (k j x : ℕ) := (g.pos x).put g.book.m k j

def field (g : Grid) (k : ℕ) : Field where
  port j := (g.put k j g.entry.1,g.put k j g.entry.2)
  need i E := ∀ S T, E ⊆ sides S → E ⊆ sides T →
    ∀ a ∈ g.book.moving, a.given g.book.m k i S T

theorem shift (g : Grid) (k i w x : ℕ) : g.put k i (x+16*w) = g.put k (i+w) x := by
  have a : (x+16*w)%16 = x%16 := by omega
  have b : (x+16*w)/16 = w+x/16 := by omega
  simp only [put,pos,Spot.delay,Spot.put,Form.val_step,a,b,Nat.add_assoc]

/-- Code 0..127 witnesses a vertex. The other codes witness an oriented edge. -/
def bit (x y : ℕ) := if x<128 ∧ y<128 then 2^x ||| 2^(128+128*x+y) else 0

def mask : List Arc → ℕ
  | [] => 0
  | (x,y)::L => bit x y ||| mask L

theorem marked {i : ℕ} {E : List Arc} (h : (mask E).testBit i = true) :
    ∃ x y, (x,y) ∈ E ∧ x<128 ∧ y<128 ∧ (i=x ∨ i=128+128*x+y) := by
  induction E with
  | nil => simp [mask] at h
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · unfold bit at h
      split at h
      · rename_i b
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
        exact ⟨x,y,by simp,b.1,b.2,by omega⟩
      simp at h
    obtain ⟨u,v,e,t⟩ := ih h
    exact ⟨u,v,List.mem_cons_of_mem _ e,t⟩

def goodBit (g : Grid) (a : Key) (c : ℕ) :=
  if c<128 then a.point g.book.m (g.pos c)
  else a.arc g.book.m (g.pos ((c-128)/128)) (g.pos (c%128))

theorem from_bit {g : Grid} {a : Key} {c k j : ℕ} {e : End} {S T : Night}
    (hm : 0<g.book.M k) (h : g.goodBit a c = true)
    (b : (mask e.arcs).testBit c = true)
    (hs : (e.relabel (g.put k j)).arcs ⊆ sides S)
    (ht : (e.relabel (g.put k j)).arcs ⊆ sides T) : a.given g.book.m k j S T := by
  obtain ⟨x,y,he,hx,hy,t⟩ := marked b
  have z := End.arc_map (g.put k j) he
  rcases t with rfl|rfl
  · rw [goodBit,ite_eq_left hx] at h
    exact Key.point_sound h ⟨⟨_,hs z⟩,⟨_,ht z⟩⟩
  rw [goodBit,ite_eq_right (by omega),show (128+128*x+y-128)/128=x by omega,
      show (128+128*x+y)%128=y by omega] at h
  exact Key.arc_sound hm h (.inl ⟨hs z,ht z⟩)

abbrev Layer := List (List ℕ)
abbrev Sheet := List Layer

def validLayer (g : Grid) (t : ℕ) : List Key → Layer → Bool
  | [],_ => true
  | a::L,O::R => O.all (g.goodBit (a.delay t)) && validLayer g t L R
  | _,[] => false

def validSheet (g : Grid) (t : ℕ) : Sheet → Bool
  | [] => true
  | L::R => validLayer g t g.book.moving L && validSheet g (t+1) R

def covers (b : ℕ) : ℕ → Sheet → Bool
  | 0,_ => true
  | w+1,L::R => L.all (fun o => o.any (Nat.testBit b)) && covers b w R
  | _+1,[] => false

theorem from_layer {g : Grid} {k j t : ℕ} {e : End} {S T : Night}
    (hm : 0<g.book.M k) (hs : (e.relabel (g.put k j)).arcs ⊆ sides S)
    (ht : (e.relabel (g.put k j)).arcs ⊆ sides T)
    {A : List Key} {L : Layer} (h : g.validLayer t A L = true)
    (hc : L.all (fun o => o.any (Nat.testBit (mask e.arcs))) = true) :
    ∀ a ∈ A, a.given g.book.m k (j+t) S T := by
  induction A generalizing L with
  | nil => simp
  | cons a A ih =>
    cases L with
    | nil => simp [validLayer] at h
    | cons o L =>
      rw [validLayer,Bool.and_eq_true,List.all_eq_true] at h
      rw [List.all_cons,Bool.and_eq_true,List.any_eq_true] at hc
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · obtain ⟨c,ho,bit⟩ := hc.1
        exact Key.delay_sound (from_bit hm (h.1 c ho) bit hs ht)
      exact ih h.2 hc.2 b hb

theorem from_sheet {g : Grid} {k j t w : ℕ} {e : End} {R : Sheet}
    (hm : 0<g.book.M k) (h : g.validSheet t R = true) (hc : covers (mask e.arcs) w R = true) :
    (g.field k).band (j+t) w (e.relabel (g.put k j)).arcs := by
  induction w generalizing t R with
  | zero => intro i hi hj; omega
  | succ w ih =>
    cases R with
    | nil => simp [covers] at hc
    | cons L R =>
      rw [validSheet,Bool.and_eq_true] at h
      rw [covers,Bool.and_eq_true] at hc
      intro i hi hj
      by_cases a : i=j+t
      · subst i
        exact ⟨_,fun _ e => e,fun _ _ hs ht => from_layer hm hs ht h.1 hc.1⟩
      exact ih h.2 hc.2 i (by omega) (by omega)

end Grid
end Ober
