import conjectures.oberwolfach_full.Tiles

namespace Ober

def Spot.same (m : ℕ) (p q : Spot) :=
  decide (p.row=q.row) && Form.same m p.f q.f

theorem Spot.same_sound {m : ℕ} {p q : Spot} (h : same m p q = true) (k j : ℕ) :
    p.put m k j = q.put m k j := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [put,put,h.1,col_eq (Form.same_sound h.2 k j)]

def Spot.half (m : ℕ) (p q : Spot) :=
  decide (p.row=q.row) && (decide (2≤p.row) ||
    Form.same m ⟨4,0,m/2⟩ (q.f.sub p.f))

theorem Spot.half_sound {m k : ℕ} {p q : Spot} (h : half m p q = true)
    (hm : 0<modulus m k) :
    spin (modulus m k) (modulus m k/2) (p.put m k 0) = q.put m k 0 := by
  simp only [half,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨er,h⟩ := h
  simp only [put,← er,diner]
  split
  · rename_i h₂
    have H := Form.same_sound (h.resolve_left (by omega)) k 0
    rw [Form.val_sub,show (⟨4,0,m/2⟩:Form).val k 0 = ((modulus m k/2:ℕ):ℤ) by
      simp only [Form.val,modulus]; omega] at H
    have e := col_eq H
    rw [col_nat (show modulus m k/2<modulus m k by omega),← col_sub hm] at e
    have x := col_lt hm (p.f.val k 0)
    have y := col_lt hm (q.f.val k 0)
    unfold gap at e
    unfold spin seat addCol
    split_ifs at * <;> omega
  · unfold spin; split_ifs <;> omega

/-- Two local end graphs, with a shared symbolic labelling of the vertices. -/
structure Cap where
  pts : List Spot
  S : End
  T : End

structure Witness where
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ

namespace Cap

def pt (c : Cap) (i : ℕ) := c.pts[i]?.getD ⟨0,⟨0,0,0⟩⟩
def put (c : Cap) (m k i : ℕ) := (c.pt i).put m k 0

def pair (E x y : ℕ) := decide (x<128 ∧ y<128) && E.testBit (128+128*x+y)
def double (E : ℕ) (w : Witness) := pair E w.x w.y && pair E w.u w.v

def good (c : Cap) (m A B : ℕ) (a : Key) (w : Witness) :=
  if a.s=4 then
    a.point m (c.pt w.x) && decide (w.x<128) && A.testBit w.x && B.testBit w.x
  else a.arc m (c.pt w.x) (c.pt w.y) &&
    ((pair A w.x w.y && pair B w.x w.y) ||
     (decide (m%2=0) && Spot.half m (c.pt w.x) (c.pt w.u) &&
       Spot.half m (c.pt w.y) (c.pt w.v) && (double A w || double B w)))

def test (c : Cap) (m A B : ℕ) : List Key → List Witness → Bool
  | [],_ => true
  | a::L,w::W => good c m A B a w && test c m A B L W
  | _,[] => false

variable {c : Cap} {m k x y : ℕ} {e : End} {S T : Night} {a : Key} {w : Witness}

theorem from_point (h : (Grid.mask e.arcs).testBit x = true) (hx : x<128)
    (hs : (e.relabel (c.put m k)).arcs ⊆ sides S) :
    ∃ y, (c.put m k x,y)∈sides S := by
  obtain ⟨u,v,t,_,_,b⟩ := Grid.marked h
  rw [show x=u by omega]
  exact ⟨_,hs (End.arc_map _ t)⟩

theorem from_pair (h : pair (Grid.mask e.arcs) x y = true)
    (hs : (e.relabel (c.put m k)).arcs ⊆ sides S) :
    (c.put m k x,c.put m k y)∈sides S := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨u,v,t,hu,hv,b⟩ := Grid.marked h.2
  rw [show x=u by omega,show y=v by omega]
  exact hs (End.arc_map _ t)

theorem from_good (hm : 0<modulus m k) (hs : (c.S.relabel (c.put m k)).arcs ⊆ sides S)
    (ht : (c.T.relabel (c.put m k)).arcs ⊆ sides T)
    (h : c.good m (Grid.mask c.S.arcs) (Grid.mask c.T.arcs) a w = true) :
    a.given m k 0 S T := by
  unfold good at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact Key.point_sound h.1.1.1 ⟨from_point h.1.2 h.1.1.2 hs,from_point h.2 h.1.1.2 ht⟩
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,double] at h
  apply Key.arc_sound hm h.1
  rcases h.2 with ⟨a,b⟩|⟨⟨⟨a,b⟩,d⟩,e⟩
  · exact .inl ⟨from_pair a hs,from_pair b ht⟩
  right
  refine ⟨by unfold modulus; omega,?_⟩
  rw [Spot.half_sound b hm,Spot.half_sound d hm]
  rcases e with ⟨f,g⟩|⟨f,g⟩
  · exact ⟨S,by simp,from_pair f hs,from_pair g hs⟩
  · exact ⟨T,by simp,from_pair f ht,from_pair g ht⟩

theorem test_sound (hm : 0<modulus m k) (hs : (c.S.relabel (c.put m k)).arcs ⊆ sides S)
    (ht : (c.T.relabel (c.put m k)).arcs ⊆ sides T)
    {A : List Key} {W : List Witness}
    (h : c.test m (Grid.mask c.S.arcs) (Grid.mask c.T.arcs) A W = true) :
    ∀ a ∈ A, a.given m k 0 S T := by
  induction A generalizing W with
  | nil => simp
  | cons a A ih =>
    cases W with
    | nil => simp [test] at h
    | cons w W =>
      rw [test,Bool.and_eq_true] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact from_good hm hs ht h.1
      exact ih h.2 b hb

def freeze (p : Spot) (last : Bool) : Spot :=
  ⟨p.row,⟨if last then p.f.s+p.f.v else p.f.s,0,p.f.b⟩⟩

theorem frozen (p : Spot) (b : Bool) :
    (freeze p b).put m k 0 = p.put m k (if b then k else 0) := by
  cases b <;> simp [Spot.put,freeze,Form.val,add_mul,add_assoc]

def fits (c : Cap) (g : Grid) (a b : ℕ) (D : List ℕ) (e : End) :=
  let check i x z := Spot.same g.book.m (c.pt i) (freeze (g.pos x) z)
  check e.left.src g.entry.1 false && check e.left.dst g.entry.2 false &&
    check e.right.src g.entry.1 true && check e.right.dst g.entry.2 true &&
    decide (e.left.len=a ∧ e.right.len=b ∧ e.extra.map List.length=D)

theorem fits_sound {g : Grid} {a b : ℕ} {D : List ℕ} (h : c.fits g a b D e = true) (k : ℕ) :
    (e.relabel (c.put g.book.m k)).matches (g.field k) k a b D := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨l,r⟩,u⟩,v⟩,ll,rr,dd⟩ := h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · exact (Spot.same_sound l k 0).trans (frozen _ false)
  · exact (Spot.same_sound r k 0).trans (frozen _ false)
  · exact (Spot.same_sound u k 0).trans (frozen _ true)
  · exact (Spot.same_sound v k 0).trans (frozen _ true)
  · exact (Link.len_relabel _ _).trans ll
  · exact (Link.len_relabel _ _).trans rr
  · exact (End.extra_len _ _).trans dd

end Cap

theorem Grid.certified {g : Grid} {R : Sheet} {P : List Piece} {c : Cap} {W : List Witness}
    {a b : ℕ} {D : List ℕ} (ledger : g.book.ok = true)
    (hs : g.validSheet 0 R = true) (hp : P.all (validPiece g.entry R) = true)
    (checks : (c.fits g a b D c.S && c.fits g a b D c.T &&
      c.test g.book.m (mask c.S.arcs) (mask c.T.arcs) g.book.fixed W &&
      decide (g.book.n=a+b+D.sum)) = true) :
    Certified (menu (P.map Piece.kind)) a b D := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checks
  obtain ⟨⟨⟨ps,pt⟩,test⟩,eq⟩ := checks
  intro w
  have hm := (Ledger.size (Ledger.ok_size ledger) w).1
  refine ⟨g.field w, c.S.relabel (c.put g.book.m w),c.T.relabel (c.put g.book.m w),
    valid_menu hm hs hp,Cap.fits_sound ps w,Cap.fits_sound pt w,?_⟩
  intro E S T hBand hS hT
  have u : g.book.Supplied w S T := by
    refine ⟨?_,Cap.test_sound hm (fun _ hx => hS (List.mem_append_left _ hx))
      (fun _ hx => hT (List.mem_append_left _ hx)) test⟩
    intro x hx i hi
    obtain ⟨F,sub,t⟩ := hBand i (by omega) (by omega)
    exact t S T (fun _ he => hS (List.mem_append_right _ (sub he)))
      (fun _ he => hT (List.mem_append_right _ (sub he))) x hx
  have out := u.sound ledger
  unfold Ledger.N at out
  rw [eq] at out
  exact out

end Ober
