import conjectures.infinite_chess_undecidable.Floor

/-!
# A fast check of the entries of a table

`entF` does the same as `entOk`, written for Lean's kernel: bare recursors, `Nat.beq` and `Nat.ble` instead of
decidable propositions, the windows of the views as numbers that are given (`Quick.W`), the rows in a tree.
`entF_sound`: what `entF` accepts, `entOk` accepts.
-/

namespace InfiniteChess
namespace Fast

noncomputable section

/-! ### Tools -/

def bnd (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def sel {α : Type} (c : Bool) (a b : α) : α := @Bool.rec (fun _ => α) b a c

theorem bnd_iff {a b : Bool} : bnd a b = true ↔ a = true ∧ b = true := by cases a <;> simp [bnd]
theorem bor_iff {a b : Bool} : bor a b = true ↔ a = true ∨ b = true := by cases a <;> simp [bor]
theorem sel_eq {α : Type} (c : Bool) (a b : α) : sel c a b = if c = true then a else b := by cases c <;> rfl
theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-- The element number `n` has the property. -/
def getK {α : Type} (p : α → Bool) (t : Tr α) : ℕ → Bool :=
  @Tr.rec α (fun _ => ℕ → Bool) (fun _ => false) (fun a _ _ gl gr n =>
    @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (gr (Nat.sub (Nat.div n 2) 1)) (gl (Nat.div n 2))
      (Nat.beq (Nat.mod n 2) 1)) (p a) (Nat.beq n 0)) t

theorem getK_spec {α : Type} {p : α → Bool} : ∀ {t : Tr α} {n : ℕ}, getK p t n = true → ∃ a, t.get n = some a ∧ p a = true := by
  intro t
  induction t with
  | lf => intro n h; simp [getK] at h
  | nd a l r hl hr =>
    intro n h
    have e : getK p (.nd a l r) n = sel (Nat.beq n 0) (p a) (sel (Nat.beq (n % 2) 1) (getK p l (n / 2)) (getK p r (n / 2 - 1))) := rfl
    rw [e] at h
    simp only [sel_eq, beq_iff] at h
    unfold Tr.get
    split_ifs at h ⊢ with h1 h2
    · exact ⟨a, rfl, h⟩
    · exact hl h
    · exact hr h

/-- The element number `n` has the property. -/
def nthK {α : Type} (p : α → Bool) (l : List α) : ℕ → Bool :=
  @List.rec α (fun _ => ℕ → Bool) (fun _ => false) (fun a _ r n =>
    @Bool.rec (fun _ => Bool) (r (Nat.sub n 1)) (p a) (Nat.beq n 0)) l

theorem nthK_spec {α : Type} {p : α → Bool} : ∀ {l : List α} {n : ℕ}, nthK p l n = true → ∃ a, l[n]? = some a ∧ p a = true := by
  intro l
  induction l with
  | nil => intro n h; simp [nthK] at h
  | cons a l ih =>
    intro n h
    have e : nthK p (a :: l) n = sel (Nat.beq n 0) (p a) (nthK p l (n - 1)) := rfl
    rw [e, sel_eq] at h
    rcases n with _ | n
    · exact ⟨a, rfl, h⟩
    · rw [ite_eq_right (by simp)] at h
      obtain ⟨b, h1, h2⟩ := ih h
      exact ⟨b, by simpa using h1, h2⟩

def anyK {α : Type} (p : α → Bool) (l : List α) : Bool :=
  @List.rec α (fun _ => Bool) false (fun a _ r => bor (p a) r) l

theorem anyK_eq {α : Type} {p : α → Bool} {l : List α} : anyK p l = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.any_cons, ← ih]; show bor _ _ = _; cases p a <;> rfl

/-! ### Windows -/

def cellF (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 4 i)) 16
def putF (w i c : ℕ) : ℕ := Nat.xor w (Nat.shiftLeft (Nat.xor (cellF w i) c) (Nat.mul 4 i))

theorem cellF_eq (w i : ℕ) : cellF w i = cell w i := rfl
theorem putF_eq (w i c : ℕ) : putF w i c = put w i c := rfl

def putsF (x y w : ℕ) (l : Dif) : ℕ :=
  @List.rec (ℕ × ℕ × ℕ) (fun _ => ℕ) w
    (fun d _ r => putF r (Nat.add (Nat.mul (Nat.sub d.2.1 y) 32) (Nat.sub d.1 x)) d.2.2) l

theorem putsF_eq (x y w : ℕ) (l : Dif) : putsF x y w l = l.puts x y w := by
  induction l with
  | nil => rfl
  | cons d l ih => unfold Dif.puts; rw [← ih]; rfl

/-- A queen in the window. -/
def qput (w a : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) w (putF w (Nat.sub a 100) 13) (Nat.ble 100 a)

/-- The window of a position; `w` is the window of the picture. -/
def winT (w x y : ℕ) (k : ℕ × ℕ) (l : Dif) (a b : ℕ) : ℕ :=
  putF (qput (qput (putsF x y w l) b) a) (Nat.add (Nat.mul (Nat.sub k.2 y) 32) (Nat.sub k.1 x)) 6

def stF (s : St) (w x y : ℕ) (k : ℕ × ℕ) (l : Dif) (a b u : ℕ) : Bool :=
  bnd (Nat.beq s.k (Nat.add (Nat.mul (Nat.sub k.2 y) 32) (Nat.sub k.1 x))) (bnd (Nat.beq s.a a) (bnd (Nat.beq s.b b)
    (bnd (Nat.beq s.u u) (Nat.beq s.w (winT w x y k l a b)))))

theorem qput_eq (x y w a : ℕ) (l : Dif) : qput (l.puts x y w) a = Dif.puts x y w (qof x y a ++ l) := by
  have e : qput (l.puts x y w) a = sel (Nat.ble 100 a) (putF (l.puts x y w) (a - 100) 13) (l.puts x y w) := rfl
  rw [e, sel_eq]
  unfold qof
  simp only [ble_iff]
  split_ifs with h
  · simp only [List.cons_append, List.nil_append, Dif.puts, putF_eq]
    congr 1
    omega
  · rfl

theorem stF_spec {s : St} {w x y : ℕ} {k : ℕ × ℕ} {l : Dif} {a b u : ℕ} {E : Pic} (hw : E.win x y = w)
    (h : stF s w x y k l a b u = true) : s = vw E x y k l a b u := by
  unfold stF at h
  simp only [bnd_iff, beq_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨sw, sk, sa, sb, su⟩ := s
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5 hw
  unfold vw view winT
  rw [putsF_eq, qput_eq, qput_eq]
  rfl

/-! ### The list may be used -/

def okD (x y : ℕ) (l : Dif) : Bool :=
  @List.rec (ℕ × ℕ × ℕ) (fun _ => Bool) true (fun d _ r => bnd (Nat.ble (Nat.succ x) d.1) (bnd (Nat.ble d.1 (Nat.add x 30))
    (bnd (Nat.ble (Nat.succ y) d.2.1) (bnd (Nat.ble d.2.1 (Nat.add y 30))
      (bnd (Nat.beq (Nat.mod (Nat.shiftRight 1599 d.2.2) 2) 1) r))))) l

def okK (x y : ℕ) (k : ℕ × ℕ) : Bool :=
  bnd (Nat.ble (Nat.succ x) k.1) (bnd (Nat.ble k.1 (Nat.add x 30)) (bnd (Nat.ble (Nat.succ y) k.2) (Nat.ble k.2 (Nat.add y 30))))

def okN (a : ℕ) : Bool := @Bool.rec (fun _ => Bool) true
  (bnd (Nat.ble 1 (Nat.mod (Nat.sub a 100) 32)) (bnd (Nat.ble (Nat.mod (Nat.sub a 100) 32) 30)
    (bnd (Nat.ble 1 (Nat.div (Nat.sub a 100) 32)) (Nat.ble (Nat.div (Nat.sub a 100) 32) 30)))) (Nat.ble 100 a)

theorem code_spec {c : ℕ} (h : Nat.mod (Nat.shiftRight 1599 c) 2 = 1) : c ∈ codes ∧ c ≠ 6 ∧ c ≠ 13 ∧ c < 16 := by
  have h0 : (1599 >>> c) % 2 = 1 := h
  rcases Nat.lt_or_ge c 16 with h1 | h1
  · have key : ∀ c < 16, (1599 >>> c) % 2 = 1 → c ∈ codes ∧ c ≠ 6 ∧ c ≠ 13 ∧ c < 16 := by decide
    exact key c h1 h0
  · exfalso
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt] at h0
    · simp at h0
    · calc 1599 < 2 ^ 16 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) h1

theorem okD_spec {x y : ℕ} {l : Dif} (h : okD x y l = true) :
    l.In x y ∧ ∀ d ∈ l, (d.2.2 ∈ codes ∧ d.2.2 ≠ 6) ∧ d.2.2 ≠ 13 := by
  induction l with
  | nil => exact ⟨fun d hd => by simp at hd, fun d hd => by simp at hd⟩
  | cons d l ih =>
    have e : okD x y (d :: l) = bnd (Nat.ble (Nat.succ x) d.1) (bnd (Nat.ble d.1 (Nat.add x 30))
      (bnd (Nat.ble (Nat.succ y) d.2.1) (bnd (Nat.ble d.2.1 (Nat.add y 30))
        (bnd (Nat.beq (Nat.mod (Nat.shiftRight 1599 d.2.2) 2) 1) (okD x y l))))) := rfl
    rw [e] at h
    simp only [bnd_iff, beq_iff, ble_iff] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨h7, h8⟩ := ih h6
    obtain ⟨c1, c2, c3, c4⟩ := code_spec h5
    have h2 : d.1 ≤ x + 30 := h2
    have h4 : d.2.1 ≤ y + 30 := h4
    constructor
    · intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact ⟨h1, by omega, h3, by omega, c4⟩
      · exact h7 d' hd'
    · intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact ⟨⟨c1, c2⟩, c3⟩
      · exact h8 d' hd'

theorem okN_spec {x y a : ℕ} (h : okN a = true) : (qof x y a).In x y ∧ ∀ d ∈ qof x y a, d.2.2 ∈ codes ∧ d.2.2 ≠ 6 := by
  have e : okN a = sel (Nat.ble 100 a) (bnd (Nat.ble 1 ((a - 100) % 32)) (bnd (Nat.ble ((a - 100) % 32) 30)
    (bnd (Nat.ble 1 ((a - 100) / 32)) (Nat.ble ((a - 100) / 32) 30)))) true := rfl
  rw [e, sel_eq] at h
  unfold qof
  simp only [ble_iff] at h
  split_ifs at h ⊢ with h1
  · simp only [bnd_iff, ble_iff] at h
    obtain ⟨h2, h3, h4, h5⟩ := h
    constructor <;> intro d hd <;> rw [List.mem_singleton] at hd <;> subst hd
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · exact ⟨by simp [codes], by simp⟩
  · exact ⟨fun d hd => by simp at hd, fun d hd => by simp at hd⟩

/-- The list, the king and the queens may be used in the window. -/
def okT (x y : ℕ) (k : ℕ × ℕ) (l : Dif) (a b : ℕ) : Bool := bnd (okK x y k) (bnd (okN a) (bnd (okN b) (okD x y l)))

theorem okT_spec {x y : ℕ} {k : ℕ × ℕ} {l : Dif} {a b : ℕ} (h : okT x y k l a b = true) :
    Dif.Ok x y (qof x y a ++ (qof x y b ++ l)) k ∧ ∀ d ∈ l, d.2.2 ≠ 13 := by
  unfold okT okK at h
  simp only [bnd_iff, ble_iff] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  have h2 : k.1 ≤ x + 30 := h2
  have h4 : k.2 ≤ y + 30 := h4
  obtain ⟨a1, a2⟩ := okN_spec (x := x) (y := y) h5
  obtain ⟨b1, b2⟩ := okN_spec (x := x) (y := y) h6
  obtain ⟨d1, d2⟩ := okD_spec h7
  refine ⟨⟨?_, ?_⟩, fun d hd => (d2 d hd).2⟩
  · intro d hd
    simp only [List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | hd | hd | hd
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · exact a1 d hd
    · exact b1 d hd
    · exact d1 d hd
  · intro d hd
    simp only [List.mem_append] at hd
    rcases hd with hd | hd | hd
    · exact a2 d hd
    · exact b2 d hd
    · exact (d2 d hd).1

/-! ### Places and lines -/

def LT.eqF : LT → LT → Bool
  | .col x u, .col x' u' => bnd (Bool.beq x x') (Bool.beq u u')
  | .row x c, .row x' c' => bnd (Bool.beq x x') (Nat.beq c c')
  | .blk x c p, .blk x' c' p' => bnd (Bool.beq x x') (bnd (Nat.beq c c') (Nat.beq p p'))
  | _, _ => false

theorem bbeq_iff {a b : Bool} : Bool.beq a b = true ↔ a = b := by cases a <;> cases b <;> decide

theorem LT.eqF_iff {a b : LT} : LT.eqF a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [LT.eqF, bnd_iff, bbeq_iff]

def QK.eqF : QK → QK → Bool
  | .home, .home => true
  | .dead, .dead => true
  | .loc a b, .loc a' b' => bnd (Nat.beq a a') (Nat.beq b b')
  | .l1 c, .l1 c' => Nat.beq c c'
  | .dn c, .dn c' => Nat.beq c c'
  | .l2 a b, .l2 a' b' => bnd (Nat.beq a a') (Nat.beq b b')
  | .sh a b, .sh a' b' => bnd (Nat.beq a a') (Nat.beq b b')
  | .ap l n, .ap l' n' => bnd (LT.eqF l l') (Nat.beq n n')
  | _, _ => false

theorem QK.eqF_spec {a b : QK} (h : QK.eqF a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [QK.eqF, bnd_iff, LT.eqF_iff]

def pickF (p : ℕ × LT → Bool) (ls : TLines) : ℕ → ℕ :=
  @List.rec (ℕ × LT) (fun _ => ℕ → ℕ) (fun _ => 1) (fun e _ r i => @Bool.rec (fun _ => ℕ) (r (Nat.succ i)) i (p e)) ls

theorem pickF_eq {p : ℕ × LT → Bool} : ∀ {ls : TLines} {i : ℕ},
    pickF p ls i = if ls.findIdx p < ls.length then ls.findIdx p + i else 1 := by
  intro ls
  induction ls with
  | nil => intro i; rfl
  | cons e ls ih =>
    intro i
    have e1 : pickF p (e :: ls) i = sel (p e) i (pickF p ls (i + 1)) := rfl
    rw [e1, sel_eq, List.findIdx_cons, ih]
    cases h : p e
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right]
      split_ifs <;> omega
    · simp

def colF (g : Geo) (z : Bool) : ℕ := @Bool.rec (fun _ => ℕ) g.s g.t z

theorem colF_eq (g : Geo) (z : Bool) : colF g z = g.col z := by cases z <;> rfl

def onF (g : Geo) (x y : ℕ) (a b : ℕ) (e : ℕ × LT) : Bool :=
  match e.2 with
  | .col z up => bnd (Nat.beq a (colF g z)) (sel up (Nat.ble (Nat.add y (Nat.div e.1 32)) b) (Nat.ble b (Nat.add y (Nat.div e.1 32))))
  | .row left c => bnd (Nat.beq b c) (sel left (Nat.ble a (Nat.add x (Nat.mod e.1 32))) (Nat.ble (Nat.add x (Nat.mod e.1 32)) a))
  | .blk left c p => bnd (Nat.beq b c) (sel left (bnd (Nat.ble a (Nat.add x (Nat.mod e.1 32))) (Nat.ble (Nat.succ p) a))
      (bnd (Nat.ble (Nat.add x (Nat.mod e.1 32)) a) (Nat.ble (Nat.succ a) p)))

theorem onF_eq (g : Geo) (x y a b : ℕ) (e : ℕ × LT) : onF g x y a b e = onSeg g x y e a b := by
  obtain ⟨n, l⟩ := e
  rw [Bool.eq_iff_iff]
  cases l with
  | col z up =>
    simp only [onF, onSeg, bnd_iff, beq_iff, colF_eq, decide_eq_true_eq]
    cases up <;> simp only [sel, ble_iff, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | row left c =>
    simp only [onF, onSeg, bnd_iff, beq_iff, decide_eq_true_eq]
    cases left <;> simp only [sel, ble_iff, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | blk left c p =>
    simp only [onF, onSeg, bnd_iff, beq_iff, decide_eq_true_eq]
    cases left <;> simp only [sel, ble_iff, bnd_iff, Bool.false_eq_true, ↓reduceIte] <;> rfl

def inF (x y a b : ℕ) : Bool :=
  bnd (Nat.ble (Nat.succ x) a) (bnd (Nat.ble a (Nat.add x 30)) (bnd (Nat.ble (Nat.succ y) b) (Nat.ble b (Nat.add y 30))))

theorem inF_iff {x y a b : ℕ} : inF x y a b = true ↔ InWin x y a b := by
  unfold inF InWin
  simp only [bnd_iff, ble_iff]
  have h1 : Nat.add x 30 = x + 30 := rfl
  have h2 : Nat.add y 30 = y + 30 := rfl
  omega

/-- The line of a far place is this one. -/
def farF (z : Bool) (q : QK) (e : LT) : Bool := @Option.rec LT (fun _ => Bool) false (fun l => LT.eqF l e) (QK.line z q)

theorem farF_eq {z : Bool} {q : QK} {e : LT} : farF z q e = decide (q.line z = some e) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold farF
  cases q.line z with
  | none => simp
  | some l => simp only [LT.eqF_iff, Option.some.injEq]

def numF (g : Geo) (x y : ℕ) (ls : TLines) (z : Bool) (q : QK) : ℕ :=
  match q with
  | .dead => 0
  | .loc a b => @Bool.rec (fun _ => ℕ) (pickF (onF g x y a b) ls 2)
      (Nat.add 100 (Nat.add (Nat.mul (Nat.sub b y) 32) (Nat.sub a x))) (inF x y a b)
  | q => pickF (fun e => farF z q e.2) ls 2

theorem numF_eq (g : Geo) (x y : ℕ) (ls : TLines) (z : Bool) (q : QK) : numF g x y ls z q = num g x y ls z q := by
  have key : ∀ p, pickF p ls 2 = pick ls p := fun p => by rw [pickF_eq]; rfl
  cases q with
  | dead => rfl
  | loc a b =>
    have e : numF g x y ls z (.loc a b) = sel (inF x y a b) (100 + ((b - y) * 32 + (a - x))) (pickF (onF g x y a b) ls 2) := rfl
    rw [e, sel_eq, key]
    simp only [num, inF_iff]
    congr 2
    funext e
    exact onF_eq g x y a b e
  | _ =>
    simp only [numF, num, key]
    congr 1
    funext e
    exact farF_eq

/-- A place may be used in the window. `R`: the rows of the picture, `n` rows. -/
def placeF (g : Geo) (R : Tr ℕ) (n x y : ℕ) (k : ℕ × ℕ) (q : QK) : Bool :=
  match q with
  | .home => true
  | .dead => true
  | .loc a b => bnd (Nat.ble (Nat.succ a) g.m) (bnd (Nat.ble (Nat.succ b) n)
      (bnd (@Bool.rec (fun _ => Bool) true (@Bool.rec (fun _ => Bool) true false (Nat.beq b k.2)) (Nat.beq a k.1))
        (bor (inF x y a b) (getK (fun r => Nat.beq (cellF r a) 0) R b))))
  | .l1 c => Nat.ble (Nat.succ c) n
  | .dn c => Nat.ble (Nat.succ c) n
  | .l2 c c' => bnd (Nat.ble (Nat.succ c) n) (Nat.ble (Nat.succ c') n)
  | .sh c c' => bnd (Nat.ble (Nat.succ c) n) (Nat.ble (Nat.succ c') n)
  | .ap (.row _ c) m => bnd (Nat.ble (Nat.succ c) n) (Nat.ble m 40)
  | .ap _ m => Nat.ble m 40

theorem placeF_spec {g : Geo} {E : Pic} {R : Tr ℕ} {n : ℕ} (hn : E.length = n)
    (hR : ∀ y < E.length, ∀ r, R.get y = some r → E.getD y 0 = r) {x y : ℕ} {k : ℕ × ℕ} {q : QK} (h : placeF g R n x y k q = true) :
    placeOk g E x y k q := by
  subst hn
  cases q with
  | home => trivial
  | dead => trivial
  | loc a b =>
    simp only [placeF, bnd_iff, bor_iff, ble_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, ?_, fun h5 => ?_⟩
    · rintro rfl
      have e1 : Nat.beq a a = true := beq_iff.2 rfl
      have e2 : Nat.beq b b = true := beq_iff.2 rfl
      simp only [e1, e2] at h3
      exact Bool.noConfusion h3
    · rcases h4 with h4 | h4
      · exact absurd (inF_iff.1 h4) h5
      · obtain ⟨r, h6, h7⟩ := getK_spec h4
        unfold Pic.sq
        rw [hR _ h2 _ h6]
        exact beq_iff.1 h7
  | l1 c => exact ble_iff.1 h
  | dn c => exact ble_iff.1 h
  | l2 c c' => simp only [placeF, bnd_iff, ble_iff] at h; exact h
  | sh c c' => simp only [placeF, bnd_iff, ble_iff] at h; exact h
  | ap l m =>
    cases l with
    | row left c => simp only [placeF, bnd_iff, ble_iff] at h; exact h
    | col a u => simp only [placeF, ble_iff] at h; exact h
    | blk a b c => simp only [placeF, ble_iff] at h; exact h

def wkF (g : Geo) (R : Tr ℕ) (n : ℕ) (z : Bool) (q q' : QK) : Bool :=
  bor (QK.eqF q q') (match q' with
    | .ap (.col a up) m => bnd (placeF g R n 0 0 (0, 0) q) (bnd (farF z q (.col a up)) (Nat.ble q.lvl m))
    | .ap (.row a c) m => bnd (placeF g R n 0 0 (0, 0) q) (bnd (farF z q (.row a c)) (Nat.ble q.lvl m))
    | _ => false)

theorem wkF_spec {g : Geo} {E : Pic} {R : Tr ℕ} {n : ℕ} (hn : E.length = n)
    (hR : ∀ y < E.length, ∀ r, R.get y = some r → E.getD y 0 = r) {z : Bool} {q q' : QK} (h : wkF g R n z q q' = true) :
    QK.wk g E z q q' = true := by
  unfold wkF at h
  unfold QK.wk
  rw [bor_iff] at h
  rw [Bool.or_eq_true, decide_eq_true_eq]
  rcases h with h | h
  · exact Or.inl (QK.eqF_spec h)
  · right
    split at h
    · simp only [bnd_iff, farF_eq, decide_eq_true_eq, ble_iff] at h
      exact decide_eq_true ⟨placeF_spec hn hR h.1, h.2.1, h.2.2⟩
    · simp only [bnd_iff, farF_eq, decide_eq_true_eq, ble_iff] at h
      exact decide_eq_true ⟨placeF_spec hn hR h.1, h.2.1, h.2.2⟩
    · simp at h

/-! ### Labels and steps -/

def portN : Port → ℕ
  | .s => 0
  | .a => 1
  | .b => 2
  | .r => 3

theorem portN_inj {p q : Port} (h : portN p = portN q) : p = q := by cases p <;> cases q <;> simp_all [portN]

def labF : Lab → Lab → Bool
  | .at u d p, .at u' d' p' => bnd (Bool.beq u u') (bnd (Nat.beq d d') (Nat.beq (portN p) (portN p')))
  | .broken, .broken => true
  | .meet, .meet => true
  | _, _ => false

theorem labF_spec {a b : Lab} (h : labF a b = true) : a = b := by
  cases a <;> cases b <;> simp only [labF, bnd_iff, bbeq_iff, beq_iff, Bool.false_eq_true] at h
  · rfl
  · rfl
  · obtain ⟨rfl, rfl, h⟩ := h; rw [portN_inj h]

def brk : Lab → Bool
  | .broken => true
  | _ => false

abbrev Edges := List (Lab × Option Slab × Lab)

/-- A step without a queen operation. -/
def goF (ed : Edges) (a b : Lab) : Bool := bor (brk b) (bor (labF a b)
  (anyK (fun e => bnd (labF a e.1) (bnd (labF b e.2.2) (@Option.rec Slab (fun _ => Bool) true (fun _ => false) e.2.1))) ed))

theorem goF_spec {u : UK} {ed : Edges} (hd : u.edges = ed) {a b : Lab} (h : goF ed a b = true) : Lab.go u none a b = true := by
  subst hd
  unfold goF at h
  unfold Lab.go
  rw [decide_eq_true_eq]
  rw [bor_iff, bor_iff, anyK_eq, List.any_eq_true] at h
  rcases h with h | h | ⟨⟨a', o, b'⟩, h1, h2⟩
  · left; cases b <;> simp_all [brk]
  · exact Or.inr (Or.inl ⟨rfl, labF_spec h⟩)
  · simp only [bnd_iff] at h2
    obtain ⟨h2, h3, h4⟩ := h2
    obtain rfl := labF_spec h2
    obtain rfl := labF_spec h3
    cases o with
    | none => exact Or.inr (Or.inr h1)
    | some o => exact Bool.noConfusion h4

def difF (l : Dif) : Dif → Bool :=
  @List.rec (ℕ × ℕ × ℕ) (fun _ => Dif → Bool) (fun l' => @List.rec (ℕ × ℕ × ℕ) (fun _ => Bool) true (fun _ _ _ => false) l')
    (fun d _ r l' => @List.rec (ℕ × ℕ × ℕ) (fun _ => Bool) false (fun d' t _ =>
      bnd (Nat.beq d.1 d'.1) (bnd (Nat.beq d.2.1 d'.2.1) (bnd (Nat.beq d.2.2 d'.2.2) (r t)))) l') l

theorem difF_spec : ∀ {l l' : Dif}, difF l l' = true → l = l' := by
  intro l
  induction l with
  | nil => intro l' h; cases l' with
    | nil => rfl
    | cons d t => exact Bool.noConfusion h
  | cons d l ih =>
    intro l' h
    cases l' with
    | nil => exact Bool.noConfusion h
    | cons d' t =>
      have e : difF (d :: l) (d' :: t) = bnd (Nat.beq d.1 d'.1) (bnd (Nat.beq d.2.1 d'.2.1) (bnd (Nat.beq d.2.2 d'.2.2) (difF l t))) := rfl
      rw [e] at h
      simp only [bnd_iff, beq_iff] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      rw [ih h4, Prod.ext h1 (Prod.ext h2 h3)]

def fitF (g : Geo) (E : Pic) (R : Tr ℕ) (n D : ℕ) (zr : List (Bool × ℕ)) (u : UK) (ed : Edges) (lab : Lab) (X Y : QK) (t : Tgt)
    (X' Y' : QK) (p : Pos) : Bool :=
  bnd (Nat.beq p.k.1 t.k.1) (bnd (Nat.beq p.k.2 t.k.2) (bnd (difF p.l t.l)
    (bor (bnd (goF ed lab p.lab) (bnd (wkF g R n true X' p.X) (wkF g R n false Y' p.Y)))
      (fit g E D zr u lab X Y t X' Y' p))))

theorem fitF_spec {g : Geo} {E : Pic} {R : Tr ℕ} {n : ℕ} (hn : E.length = n) (hR : ∀ y < E.length, ∀ r, R.get y = some r → E.getD y 0 = r)
    {D : ℕ} {zr : List (Bool × ℕ)} {u : UK} {ed : Edges} (hd : u.edges = ed) {lab : Lab} {X Y : QK} {t : Tgt} {X' Y' : QK} {p : Pos}
    (h : fitF g E R n D zr u ed lab X Y t X' Y' p = true) : fit g E D zr u lab X Y t X' Y' p = true := by
  unfold fitF at h
  simp only [bnd_iff, beq_iff, bor_iff] at h
  obtain ⟨h1, h2, h3, h4 | h4⟩ := h
  · unfold fit
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨Prod.ext h1 h2, difF_spec h3⟩, ?_⟩
    rw [Bool.or_eq_true]
    left
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨wkF_spec hn hR h4.2.1, wkF_spec hn hR h4.2.2⟩, Or.inl (goF_spec hd h4.1)⟩
  · exact h4

/-! ### One entry -/

/-- What the fast check needs of a kit: the height of the picture, its rows as a tree, the windows of the views,
the positions outside, the steps of the unit. -/
structure Quick where
  n : ℕ
  R : Tr ℕ
  W : Tr ℕ
  O : List Pos
  ed : Edges

structure Quick.Ok (C : Ctx) (K : Kit) (q : Quick) : Prop where
  n : K.E.length = q.n
  R : ∀ y < K.E.length, ∀ r, q.R.get y = some r → K.E.getD y 0 = r
  W : ∀ i v w, K.views.get i = some v → q.W.get i = some w → K.E.win v.x v.y = w
  O : K.outs C = q.O
  ed : K.u.edges = q.ed

/-- The position number `j` has the property. -/
def lookF (K : Kit) (q : Quick) (f : Pos → Bool) (j : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (getK (fun e : Ent => f e.p) K.tab j) (nthK f q.O (Nat.sub j 100000)) (Nat.ble 100000 j)

theorem lookF_spec {C : Ctx} {K : Kit} {q : Quick} (hq : q.Ok C K) {f : Pos → Bool} {j : ℕ} (h : lookF K q f j = true) :
    ∃ p, K.look C j = some p ∧ f p = true := by
  have e : lookF K q f j = sel (Nat.ble 100000 j) (nthK f q.O (j - 100000)) (getK (fun e : Ent => f e.p) K.tab j) := rfl
  rw [e, sel_eq] at h
  unfold Kit.look
  simp only [ble_iff] at h
  split_ifs at h with h1
  · rw [ite_eq_right (by omega), hq.O]; exact nthK_spec h
  · obtain ⟨a, h2, h3⟩ := getK_spec h
    rw [ite_eq_left (by omega), h2]
    exact ⟨a.p, rfl, h3⟩

def deadF : QK → Bool
  | .dead => true
  | _ => false

/-- The place of a queen that has not moved. -/
def stay (X : QK) (a : ℕ) : QK := @Bool.rec (fun _ => QK) X .dead (Nat.beq a 0)

/-- All positions after one known position of the plan are in the table. -/
def goalF (C : Ctx) (K : Kit) (q : Quick) (e : Pos) (v : View) (t : Tgt) (js : List ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Option.rec (List (QK × QK)) (fun _ => Bool) false (fun G => @List.rec (QK × QK) (fun _ => Bool) true (fun z _ r =>
      bnd (anyK (lookF K q (fitF C.g K.E q.R q.n C.D K.zr K.u q.ed e.lab e.X e.Y t z.1 z.2)) js) r) G)
        (goals C.g K.E v.x v.y v.ls e.X e.Y t))
    (bnd (bor (Nat.beq t.a 0) (Bool.not (deadF e.X))) (bnd (bor (Nat.beq t.b 0) (Bool.not (deadF e.Y)))
      (anyK (lookF K q (fitF C.g K.E q.R q.n C.D K.zr K.u q.ed e.lab e.X e.Y t (stay e.X t.a) (stay e.Y t.b))) js)))
    (Nat.beq t.u 0)

theorem stay_spec {X : QK} {a : ℕ} (h : bor (Nat.beq a 0) (Bool.not (deadF X)) = true) : possS X a = some [stay X a] := by
  have e : stay X a = sel (Nat.beq a 0) .dead X := rfl
  rw [e, sel_eq]
  rw [bor_iff] at h
  unfold possS
  simp only [beq_iff] at h ⊢
  split_ifs with h1 h2
  · rfl
  · subst h2; simp [deadF, h1] at h
  · rfl

theorem goalF_spec {C : Ctx} {K : Kit} {q : Quick} (hq : q.Ok C K) {e : Pos} {v : View} {t : Tgt} {js : List ℕ}
    (h : goalF C K q e v t js = true) :
    (match goals C.g K.E v.x v.y v.ls e.X e.Y t with
    | none => false
    | some G => G.all fun q => js.any fun j => match K.look C j with
      | none => false
      | some p => fit C.g K.E C.D K.zr K.u e.lab e.X e.Y t q.1 q.2 p) = true := by
  have step : ∀ X' Y', anyK (lookF K q (fitF C.g K.E q.R q.n C.D K.zr K.u q.ed e.lab e.X e.Y t X' Y')) js = true →
      (js.any fun j => match K.look C j with
      | none => false
      | some p => fit C.g K.E C.D K.zr K.u e.lab e.X e.Y t X' Y' p) = true := by
    intro X' Y' h1
    rw [anyK_eq, List.any_eq_true] at h1
    obtain ⟨j, h2, h3⟩ := h1
    obtain ⟨p, h4, h5⟩ := lookF_spec hq h3
    rw [List.any_eq_true]
    refine ⟨j, h2, ?_⟩
    rw [h4]
    exact fitF_spec hq.n hq.R hq.ed h5
  cases h0 : Nat.beq t.u 0 with
  | true =>
    unfold goalF at h
    rw [h0] at h
    replace h : bnd (bor (Nat.beq t.a 0) (Bool.not (deadF e.X))) (bnd (bor (Nat.beq t.b 0) (Bool.not (deadF e.Y)))
      (anyK (lookF K q (fitF C.g K.E q.R q.n C.D K.zr K.u q.ed e.lab e.X e.Y t (stay e.X t.a) (stay e.Y t.b))) js)) = true := h
    rw [bnd_iff, bnd_iff] at h
    have h1 : goals C.g K.E v.x v.y v.ls e.X e.Y t = some [(stay e.X t.a, stay e.Y t.b)] := by
      unfold goals
      rw [ite_eq_left (beq_iff.1 h0), stay_spec h.1, stay_spec h.2.1]
      rfl
    rw [h1]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact step _ _ h.2.2
  | false =>
    unfold goalF at h
    rw [h0] at h
    cases h1 : goals C.g K.E v.x v.y v.ls e.X e.Y t with
    | none => rw [h1] at h; exact Bool.noConfusion h
    | some G =>
      rw [h1] at h
      simp only at h ⊢
      clear h1
      induction G with
      | nil => rfl
      | cons z G ih =>
        replace h : bnd (anyK (lookF K q (fitF C.g K.E q.R q.n C.D K.zr K.u q.ed e.lab e.X e.Y t z.1 z.2)) js) _ = true := h
        rw [bnd_iff] at h
        rw [List.all_cons, Bool.and_eq_true]
        exact ⟨step _ _ h.1, ih h.2⟩

/-- The known positions of the plan. -/
def tgtsF (C : Ctx) (K : Kit) (q : Quick) (e : Pos) (v : View) (w : ℕ) (T : List (Tgt × List ℕ)) : List St → Bool :=
  @List.rec (Tgt × List ℕ) (fun _ => List St → Bool) (fun S => @List.rec St (fun _ => Bool) true (fun _ _ _ => false) S)
    (fun t _ r S => @List.rec St (fun _ => Bool) false (fun s S' _ =>
      bnd (okT v.x v.y t.1.k t.1.l t.1.a t.1.b) (bnd (stF s w v.x v.y t.1.k t.1.l t.1.a t.1.b t.1.u)
        (bnd (goalF C K q e v t.1 t.2) (r S')))) S) T

theorem tgtsF_spec {C : Ctx} {K : Kit} {q : Quick} (hq : q.Ok C K) {e : Pos} {v : View} {w : ℕ} (hw : K.E.win v.x v.y = w) :
    ∀ {T : List (Tgt × List ℕ)} {S : List St}, tgtsF C K q e v w T S = true →
    S = T.map (fun t => t.1.st K.E v.x v.y) ∧ (T.all fun t => (t.1.Ok v.x v.y : Bool) && match goals C.g K.E v.x v.y v.ls e.X e.Y t.1 with
    | none => false
    | some G => G.all fun q => t.2.any fun j => match K.look C j with
      | none => false
      | some p => fit C.g K.E C.D K.zr K.u e.lab e.X e.Y t.1 q.1 q.2 p) = true := by
  intro T
  induction T with
  | nil => intro S h; cases S with
    | nil => exact ⟨rfl, rfl⟩
    | cons s S => exact Bool.noConfusion h
  | cons t T ih =>
    intro S h
    cases S with
    | nil => exact Bool.noConfusion h
    | cons s S =>
      replace h : bnd (okT v.x v.y t.1.k t.1.l t.1.a t.1.b) (bnd (stF s w v.x v.y t.1.k t.1.l t.1.a t.1.b t.1.u)
        (bnd (goalF C K q e v t.1 t.2) (tgtsF C K q e v w T S))) = true := h
      simp only [bnd_iff] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨h5, h6⟩ := ih h4
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, ← h5, stF_spec hw h2]; rfl
      · rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨decide_eq_true (okT_spec h1), goalF_spec hq h3⟩, h6⟩

def rawF (ls : TLines) : Lines → Bool :=
  @List.rec (ℕ × LT) (fun _ => Lines → Bool) (fun L => @List.rec (ℕ × Dir) (fun _ => Bool) true (fun _ _ _ => false) L)
    (fun e _ r L => @List.rec (ℕ × Dir) (fun _ => Bool) false (fun l L' _ =>
      bnd (Nat.beq l.1 e.1) (bnd (Nat.beq l.2.1 e.2.dir.1) (bnd (Nat.beq l.2.2 e.2.dir.2) (r L')))) L) ls

theorem rawF_spec : ∀ {ls : TLines} {L : Lines}, rawF ls L = true → L = ls.raw := by
  intro ls
  induction ls with
  | nil => intro L h; cases L with
    | nil => rfl
    | cons d t => exact Bool.noConfusion h
  | cons e ls ih =>
    intro L h
    cases L with
    | nil => exact Bool.noConfusion h
    | cons l L =>
      replace h : bnd (Nat.beq l.1 e.1) (bnd (Nat.beq l.2.1 e.2.dir.1) (bnd (Nat.beq l.2.2 e.2.dir.2) (rawF ls L))) = true := h
      simp only [bnd_iff, beq_iff] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      rw [ih h4]
      show l :: _ = (e.1, e.2.dir) :: _
      rw [show l = (e.1, e.2.dir) from Prod.ext h1 (Prod.ext h2 h3)]
      rfl

/-- The fast check of an entry with its window `v`, the number `w` of the window, and its plan. -/
def bodyF (C : Ctx) (K : Kit) (q : Quick) (e : Ent) (v : View) (w : ℕ) (P : Plan) : Bool :=
  bnd (placeF C.g q.R q.n v.x v.y e.p.k e.p.X) (bnd (placeF C.g q.R q.n v.x v.y e.p.k e.p.Y) (bnd (rawF v.ls P.1)
    (bnd (okT v.x v.y e.p.k e.p.l (numF C.g v.x v.y v.ls true e.p.X) (numF C.g v.x v.y v.ls false e.p.Y))
      (bnd (stF P.2.1 w v.x v.y e.p.k e.p.l (numF C.g v.x v.y v.ls true e.p.X) (numF C.g v.x v.y v.ls false e.p.Y) 0)
        (tgtsF C K q e.p v w e.T P.2.2)))))

/-- **The fast check of an entry.** -/
def entF (C : Ctx) (K : Kit) (q : Quick) (e : Ent) : Bool :=
  bor (getK (fun v => getK (fun P => getK (fun w => bodyF C K q e v w P) q.W e.v) C.lib e.c) K.views e.v) (e.atMate K.u)

theorem entF_sound {C : Ctx} {K : Kit} {q : Quick} (hq : q.Ok C K) {e : Ent} (h : entF C K q e = true) : entOk C K e = true := by
  unfold entF at h
  unfold entOk
  rw [bor_iff] at h
  rw [Bool.or_eq_true]
  rcases h with h | h
  · right
    obtain ⟨v, hv, h⟩ := getK_spec h
    obtain ⟨P, hP, h⟩ := getK_spec h
    obtain ⟨w, hw, h⟩ := getK_spec h
    rw [hv, hP]
    have hw := hq.W _ _ _ hv hw
    unfold bodyF at h
    simp only [bnd_iff, numF_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨h7, h8⟩ := tgtsF_spec hq hw h6
    simp only [Bool.and_eq_true]
    refine ⟨?_, h8⟩
    unfold Ent.shown
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨placeF_spec hq.n hq.R h1, placeF_spec hq.n hq.R h2, okT_spec h4⟩, rawF_spec h3, stF_spec hw h5, h7⟩
  · exact Or.inl h

/-! ### The preparation -/

/-- A property of all elements of a tree. -/
def allF {α : Type} (p : α → Bool) (t : Tr α) : Bool :=
  @Tr.rec α (fun _ => Bool) true (fun a _ _ hl hr => bnd (p a) (bnd hl hr)) t

theorem allF_spec {α : Type} {p : α → Bool} {t : Tr α} (h : allF p t = true) : t.All fun a => p a = true := by
  induction t with
  | lf => trivial
  | nd a l r hl hr =>
    replace h : bnd (p a) (bnd (allF p l) (allF p r)) = true := h
    rw [bnd_iff, bnd_iff] at h
    exact ⟨h.1, hl h.2.1, hr h.2.2⟩

/-- A part of the table is right. -/
theorem entF_all {C : Ctx} {K : Kit} {q : Quick} (hq : q.Ok C K) {t : Tr Ent} (h : allF (entF C K q) t = true) :
    t.All fun e => entOk C K e = true := (allF_spec h).mono fun _ => entF_sound hq

/-- The tree `R` holds the rows of the list, from number `n` on. -/
def sameF (R : Tr ℕ) (E : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true) (fun r _ h n => bnd (getK (fun a => Nat.beq a r) R n) (h (Nat.succ n))) E

theorem sameF_spec {R : Tr ℕ} : ∀ {E : List ℕ} {n : ℕ}, sameF R E n = true → ∀ y < E.length, ∀ r, R.get (n + y) = some r →
    E.getD y 0 = r := by
  intro E
  induction E with
  | nil => intro n _ y hy; simp at hy
  | cons a E ih =>
    intro n h y hy r hr
    replace h : bnd (getK (fun b => Nat.beq b a) R n) (sameF R E (n + 1)) = true := h
    rw [bnd_iff] at h
    rcases y with _ | y
    · obtain ⟨b, h1, h2⟩ := getK_spec h.1
      rw [Nat.add_zero, h1] at hr
      rw [← Option.some.inj hr, beq_iff.1 h2]; rfl
    · rw [List.getD_cons_succ]
      exact ih h.2 y (by simpa using hy) r (by rw [← hr]; congr 1; omega)

/-- The border of the window, a one in each square. -/
def rimB : ℕ := 0x1111111111111111111111111111111110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000110000000000000000000000000000001100000000000000000000000000000011000000000000000000000000000000111111111111111111111111111111111

def rimF (w : ℕ) : ℕ := Nat.lor w (Nat.shiftLeft (Nat.xor (Nat.land (Nat.lor (Nat.lor w (Nat.shiftRight w 1))
  (Nat.lor (Nat.shiftRight w 2) (Nat.shiftRight w 3))) rimB) rimB) 3)

theorem rimB_bit (i m : ℕ) (hm : m < 4) : rimB.testBit (4 * i + m) = decide (m = 0 ∧ i ∈ edge) := by
  rcases Nat.lt_or_ge i 1024 with hi | hi
  · have key : ∀ i < 1024, ∀ m < 4, rimB.testBit (4 * i + m) = decide (m = 0 ∧ i ∈ edge) := by decide +kernel
    exact key i hi m hm
  · have h1 : ∀ i ∈ edge, i < 1024 := by decide +kernel
    have h2 : ¬ i ∈ edge := fun h => absurd (h1 i h) (by omega)
    have h3 : rimB < 2 ^ 4096 := by decide +kernel
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [h2]

theorem rimF_eq (w : ℕ) : rimF w = rim w edge := by
  have e : rimF w = w ||| ((((w ||| w >>> 1) ||| (w >>> 2 ||| w >>> 3)) &&& rimB) ^^^ rimB) <<< 3 := rfl
  apply Nat.eq_of_testBit_eq
  intro j
  obtain ⟨i, m, hm, rfl⟩ : ∃ i m, m < 4 ∧ j = 4 * i + m := ⟨j / 4, j % 4, by omega, by omega⟩
  have h1 : (rim w edge).testBit (4 * i + m) = (cell (rim w edge) i).testBit m := by rw [testBit_cell]; simp [hm]
  have hb : ∀ m < 4, w.testBit (4 * i + m) = (cell w i).testBit m := fun m hm => by rw [testBit_cell]; simp [hm]
  rw [h1, cell_rim, e]
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num); have b2 := hb 2 (by norm_num); have b3 := hb 3 (by norm_num)
  have hc : cell w i < 16 := cell_lt w i
  rcases (by omega : m = 3 ∨ m < 3) with rfl | h3
  · have r0 := rimB_bit i 0 (by norm_num)
    rw [show 4 * i + 3 - 3 = 4 * i + 0 by omega, r0, b3]
    rw [show 1 + (4 * i + 0) = 4 * i + 1 by omega, show 2 + (4 * i + 0) = 4 * i + 2 by omega,
      show 3 + (4 * i + 0) = 4 * i + 3 by omega, b0, b1, b2, b3]
    by_cases h : i ∈ edge
    · have key : ∀ c < 16, (c.testBit 3 || (decide (3 ≤ 4 * i + 3) && (((c.testBit 0 || c.testBit 1) || (c.testBit 2 || c.testBit 3)) &&
          true ^^ true))) = (if True ∧ c = 0 then 8 else c).testBit 3 := by
        rw [decide_eq_true (by omega : 3 ≤ 4 * i + 3)]; decide
      simpa [h] using key _ hc
    · simp [h]
  · have hz : (decide (4 * i + m ≥ 3) && rimB.testBit (4 * i + m - 3)) = false := by
      by_cases h4 : 3 ≤ 4 * i + m
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [show 4 * (i' + 1) + m - 3 = 4 * i' + (m + 1) by omega, rimB_bit _ _ (by omega)]
        simp
      · simp [h4]
    rw [hb m hm]
    have h8 : ∀ m < 3, Nat.testBit 8 m = false := by decide
    split_ifs with h5
    · rw [h5.2, h8 m h3]
      simp only [Nat.zero_testBit, Bool.false_or]
      revert hz
      cases decide (4 * i + m ≥ 3) <;> cases rimB.testBit (4 * i + m - 3) <;> simp
    · revert hz
      cases decide (4 * i + m ≥ 3) <;> cases rimB.testBit (4 * i + m - 3) <;> simp

/-- The rows from number `y` on. -/
def dropF (E : List ℕ) (y : ℕ) : List ℕ :=
  @Nat.rec (fun _ => List ℕ) E (fun _ r => @List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) r) y

theorem dropF_eq (E : List ℕ) (y : ℕ) : dropF E y = E.drop y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have e : dropF E (y + 1) = (dropF E y).tail := by
      show @List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) (dropF E y) = _
      cases dropF E y <;> rfl
    rw [e, ih, List.tail_drop]

def stackF (x n : ℕ) : List ℕ → ℕ :=
  @Nat.rec (fun _ => List ℕ → ℕ) (fun _ => 0) (fun _ h R => @List.rec ℕ (fun _ => ℕ) 0 (fun r t _ =>
    Nat.add (Nat.mul 0x100000000000000000000000000000000 (h t))
      (Nat.mod (Nat.shiftRight r (Nat.mul 4 x)) 0x100000000000000000000000000000000)) R) n

theorem stackF_eq (x : ℕ) : ∀ (n : ℕ) (R : List ℕ), stackF x n R = stack x n R := by
  intro n
  induction n with
  | zero => intro R; rfl
  | succ n ih =>
    intro R
    cases R with
    | nil => rfl
    | cons r R => unfold stack; rw [← ih R]; rfl

/-- The trees fit together: the window of the view is the number. -/
def winsF (E : Pic) (V : Tr View) : Tr ℕ → Bool :=
  @Tr.rec View (fun _ => Tr ℕ → Bool) (fun _ => true) (fun v _ _ hl hr W => @Tr.rec ℕ (fun _ => Bool) true (fun w l r _ _ =>
    bnd (Nat.beq (rimF (stackF v.x 32 (dropF E v.y))) w) (bnd (hl l) (hr r))) W) V

theorem winsF_spec {E : Pic} : ∀ {V : Tr View} {W : Tr ℕ}, winsF E V W = true → ∀ i v w, V.get i = some v → W.get i = some w →
    E.win v.x v.y = w := by
  intro V
  induction V with
  | lf => intro W _ i v w h; simp [Tr.get] at h
  | nd a l r hl hr =>
    intro W h i v w hv hw
    cases W with
    | lf => simp [Tr.get] at hw
    | nd b l' r' =>
      replace h : bnd (Nat.beq (rimF (stackF a.x 32 (dropF E a.y))) b) (bnd (winsF E l l') (winsF E r r')) = true := h
      rw [bnd_iff, bnd_iff, beq_iff, rimF_eq, stackF_eq, dropF_eq] at h
      unfold Tr.get at hv hw
      split_ifs at hv hw with h1 h2
      · rw [← Option.some.inj hv, ← Option.some.inj hw]; exact h.1
      · exact hl h.2.1 _ _ _ hv hw
      · exact hr h.2.2 _ _ _ hv hw

/-- The preparation is right. -/
theorem Quick.ok {C : Ctx} {K : Kit} {q : Quick} (h1 : Nat.beq K.E.length q.n = true) (h2 : sameF q.R K.E 0 = true)
    (h3 : winsF K.E K.views q.W = true) (h4 : K.outs C = q.O) (h5 : K.u.edges = q.ed) : q.Ok C K :=
  ⟨beq_iff.1 h1, fun y hy r hr => sameF_spec h2 y hy r (by rwa [Nat.zero_add]), winsF_spec h3, h4, h5⟩

end

end Fast
end InfiniteChess
