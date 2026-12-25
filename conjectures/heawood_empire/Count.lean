import conjectures.heawood_empire.Head

/-! # Counting the copies of an empire in the ladder and its head -/

open Function

namespace HeawoodEmpire
namespace Head

/-- What a function on the sides that is constant on every country looks like on the ladder:
the upper rail and the turned squares have one value, the lower rail one, every other square one. -/
theorem ladder_inv {α : Type*} {N J : ℕ} (h0 : 0 < N) (hJ : 2 * J < N) (L : LS N → α)
    (hL : ∀ x y, lg x = .inl y → L y = L (lnx J x)) :
    ∃ X : ℕ → α, (∀ q, 1 ≤ q → q ≤ 2 * J → X q = L (⟨0, h0⟩, true, 0)) ∧
      (∀ i, L (i, true, 0) = L (⟨0, h0⟩, true, 0)) ∧ (∀ i, L (i, true, 1) = X i) ∧
      (∀ i, L (i, true, 2) = X (i + 1)) ∧ (∀ i, L (i, false, 0) = X i) ∧
      (∀ i, L (i, false, 1) = L (⟨0, h0⟩, false, 1)) ∧ (∀ i, L (i, false, 2) = X (i + 1)) := by
  have a1 : ∀ i, L (i, false, 2) = L (lnx J (i, true, 1)) := fun i => hL _ _ rfl
  have a2 : ∀ i, L (i, true, 1) = L (i, false, 0) := fun i => hL (i, false, 2) _ rfl
  have a3 : ∀ i (h : i + 1 < N), L (⟨i + 1, h⟩, true, 0) = L (lnx J (⟨i, by omega⟩, true, 2)) :=
    fun i h => hL _ _ (by simp [lg, h])
  have a4 : ∀ i (h : i + 1 < N), L (⟨i, by omega⟩, true, 2) = L (lnx J (⟨i + 1, h⟩, true, 0)) :=
    fun i h => hL _ _ (by simp [lg])
  have a5 : ∀ i (h : i + 1 < N), L (⟨i + 1, h⟩, false, 0) = L (⟨i, by omega⟩, false, 2) :=
    fun i h => hL (⟨i, by omega⟩, false, 1) _ (by simp [lg, h])
  have a6 : ∀ i (h : i + 1 < N), L (⟨i, by omega⟩, false, 1) = L (⟨i + 1, h⟩, false, 1) :=
    fun i h => hL (⟨i + 1, h⟩, false, 0) _ (by simp [lg])
  let X : ℕ → α := fun q => if h : q < N then L (⟨q, h⟩, false, 0) else L (⟨N - 1, by omega⟩, false, 2)
  have x1 : ∀ i, L (i, false, 0) = X i := fun i => by simp [X]
  have x2 : ∀ i, L (i, false, 2) = X (i + 1) := by
    rintro ⟨i, hi⟩
    by_cases h : i + 1 < N
    · simp only [X, h, dite_true]; exact (a5 i h).symm
    · have : i = N - 1 := by omega
      subst this; simp only [X, h, dite_false]
  have x3 : ∀ i, L (i, true, 1) = X i := fun i => (a2 i).trans (x1 i)
  have x4 : ∀ i, L (i, false, 1) = L (⟨0, h0⟩, false, 1) := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => rfl
    | succ i ih => rw [← a6 i hi, ih]
  have un : ∀ i : Fin N, turned J i = false → L (i, true, 2) = X (i + 1) := fun i h => by
    rw [← x2, a1]; simp [lnx, h]
  have tu : ∀ i (hi : i < N), turned J i = true → X i = X (i + 1) ∧
      L (⟨i, hi⟩, true, 2) = X (i + 1) ∧ L (⟨i, hi⟩, true, 0) = X (i + 1) := by
    intro i hi h
    have h' := h
    simp only [turned, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e1 : L (⟨i + 1, hi⟩, true, 0) = X (i + 1 + 1) := by
      rw [← x2 ⟨i + 1, hi⟩, a1]; simp only [lnx, h, ite_true]; rfl
    have h2 : i + 1 + 1 < N := by omega
    have u2 : turned J (i + 1 + 1) = false := by simp [turned]; omega
    have u0 : turned J i = false := by simp [turned]; omega
    have e2 : L (⟨i + 1, hi⟩, true, 2) = X (i + 1 + 1) := by
      rw [a4 (i + 1) h2, ← x3 ⟨i + 1 + 1, h2⟩]; simp only [lnx, u2]; rfl
    have e3 := un ⟨i, by omega⟩ u0
    rw [a4 i hi] at e3
    simp only [lnx, h, ite_true] at e3
    exact ⟨e3.symm.trans e2, e2, e1⟩
  have x5 : ∀ i, L (i, true, 2) = X (i + 1) := fun i => by
    rcases h : turned J i with _ | _
    · exact un i h
    · exact (tu i i.2 h).2.1
  have x6 : ∀ i, L (i, true, 0) = L (⟨0, h0⟩, true, 0) := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [a3 i hi, ← ih (by omega)]
      rcases h : turned J i with _ | _
      · simp only [lnx, h]; rfl
      · obtain ⟨e1, e2, e3⟩ := tu i (by omega) h
        rw [e3, ← e1, ← x3 ⟨i, by omega⟩]; simp only [lnx, h]; rfl
  refine ⟨X, fun q h1 h2 => ?_, x6, x3, x5, x1, x4, x2⟩
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · obtain ⟨q, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    rw [← (tu q (by omega) (by simp [turned]; omega)).2.2, x6]
  · obtain ⟨e1, e2, e3⟩ := tu q (by omega) (by simp [turned]; omega)
    rw [e1, ← e3, x6]

/-! ### The countries of one empire, named by numbers

The corners of the head and the four long pieces of the ladder (upper rail, lower rail, the two end
squares) are the nodes; `kap` says which nodes belong to the same country. -/

abbrev Node (k : ℕ) := Fin (3 * k + 4)

def nd {k : ℕ} (s : HS k) : Node k := ⟨s, by omega⟩
def nP (k : ℕ) : Node k := ⟨3 * k, by omega⟩
def nQ (k : ℕ) : Node k := ⟨3 * k + 1, by omega⟩
def nS (k : ℕ) : Node k := ⟨3 * k + 2, by omega⟩
def nE (k : ℕ) : Node k := ⟨3 * k + 3, by omega⟩
/-- start and end of the four loose sides of the ladder -/
def tl (k : ℕ) : Fin 4 → Node k := ![nP k, nE k, nS k, nQ k]
def hd (k : ℕ) : Fin 4 → Node k := ![nS k, nP k, nQ k, nE k]

variable (H : Head)

/-- The country at the start of side `b` goes on across this side and across the one before it. -/
def link (b : HS H.k) : Bool → Node H.k
  | true => match H.hg b with
    | .inl s => if H.tw b then nd s else nd (hnx s)
    | .inr j => if H.tw b then tl _ j else hd _ j
  | false => match H.hg (hnx (hnx b)) with
    | .inl s => if H.tw (hnx (hnx b)) then nd (hnx s) else nd s
    | .inr j => if H.tw (hnx (hnx b)) then hd _ j else tl _ j

def kapN (a : Node H.k) : ℕ := H.kap.getD a 0
def rkN (a : Node H.k) : ℕ := H.rk.getD a 0

/-- node `a` has a neighbour of smaller rank -/
def Down (a : Node H.k) : Prop :=
  ∃ c : Bool, (∃ h : a.1 < 3 * H.k, H.rkN (H.link ⟨a, h⟩ c) < H.rkN a) ∨
    ∃ h : H.par.getD a 0 < 3 * H.k, H.link ⟨_, h⟩ c = a ∧ H.rkN (nd ⟨_, h⟩) < H.rkN a

instance (a) : Decidable (H.Down a) := by unfold Down; infer_instance

structure Counted : Prop where
  lt : ∀ a, H.kapN a < H.hc
  link : ∀ b c, H.kapN (H.link b c) = H.kapN (nd b)
  down : ∀ a, H.rkN a = 0 ∨ H.Down a
  root : ∀ a, H.rkN a = 0 → H.roots.getD (H.kapN a) 0 = a.1
  sur : ∀ c : Fin H.hc, ∃ h : H.roots.getD c 0 < 3 * H.k + 4, H.kapN ⟨_, h⟩ = c

variable {H}

theorem Counted.sep (K : H.Counted) {α : Type*} (G : Node H.k → α)
    (hG : ∀ b c, G (H.link b c) = G (nd b)) {a b : Node H.k} (h : H.kapN a = H.kapN b) :
    G a = G b := by
  have key : ∀ r, ∀ a, H.rkN a = r → ∃ a', H.rkN a' = 0 ∧ H.kapN a' = H.kapN a ∧ G a' = G a := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro a ha
      rcases K.down a with h0 | ⟨c, ⟨h, h1⟩ | ⟨h, h1, h2⟩⟩
      · exact ⟨a, h0, rfl, rfl⟩
      · obtain ⟨a', e1, e2, e3⟩ := ih _ (ha ▸ h1) _ rfl
        exact ⟨a', e1, e2.trans (K.link _ _), e3.trans (hG _ _)⟩
      · obtain ⟨a', e1, e2, e3⟩ := ih _ (ha ▸ h2) _ rfl
        exact ⟨a', e1, e2.trans ((K.link _ c).symm.trans (congrArg H.kapN h1)),
          e3.trans ((hG _ c).symm.trans (congrArg G h1))⟩
  obtain ⟨a', e1, e2, e3⟩ := key _ a rfl
  obtain ⟨b', f1, f2, f3⟩ := key _ b rfl
  have : a' = b' := by
    ext; rw [← K.root a' e1, ← K.root b' f1, e2, f2, h]
  rw [← e3, ← f3, this]

/-- the node or the inner square at the start of a side -/
def sq (k N J q : ℕ) : Node k ⊕ ℕ :=
  if q = 0 then .inl (nS k) else if q = N then .inl (nE k) else if q ≤ 2 * J then .inl (nP k)
  else .inr q

def place (k J : ℕ) {N : ℕ} : LS N → Node k ⊕ ℕ
  | (_, true, 0) => .inl (nP k)
  | (i, true, 1) => sq k N J i
  | (i, true, 2) => sq k N J (i + 1)
  | (i, false, 0) => sq k N J i
  | (_, false, 1) => .inl (nQ k)
  | (i, false, 2) => sq k N J (i + 1)

variable (H) in
def num (J : ℕ) : Node H.k ⊕ ℕ → ℕ
  | .inl a => H.kapN a
  | .inr q => H.hc + (q - (2 * J + 1))

variable (H) in
def knum (N J : ℕ) : Side H N → ℕ
  | .inl x => H.num J (place H.k J x)
  | .inr s => H.kapN (nd s)

theorem place_nx (k J : ℕ) {N : ℕ} (hJ : 2 * J < N) {x y : LS N} (h : lg x = .inl y) :
    place k J y = place k J (lnx J x) := by
  have t0 : ∀ i, 1 ≤ i → i ≤ 2 * J → sq k N J i = .inl (nP k) := fun i h1 h2 => by
    simp [sq, h2, show i ≠ 0 by omega, show i ≠ N by omega]
  have t1 : ∀ i, turned J i = true → 1 ≤ i ∧ i + 1 ≤ 2 * J := fun i h => by
    simp only [turned, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  refine lg_ind (P := fun x y => place k J y = place k J (lnx J x)) (fun i => ?_) (fun i => rfl)
    (fun i h => ?_) (fun i h => ?_) (fun i h => rfl) (fun i h => rfl) h
  · rcases e : turned J i with _ | _ <;> simp only [lnx, e]
    · rfl
    · exact t0 _ (by omega) (t1 i e).2
  · rcases e : turned J i with _ | _ <;> simp only [lnx, e]
    · rfl
    · exact (t0 _ (t1 i e).1 (by have := (t1 i e).2; omega)).symm
  · rcases e : turned J (i + 1) with _ | _ <;> simp only [lnx, e]
    · rfl
    · have := t1 _ e
      exact (t0 _ this.1 (by omega)).trans (t0 _ (by omega) this.2).symm

theorem place_ll (k J : ℕ) {N : ℕ} (h0 : 0 < N) (j) : place k J (ll h0 j) = .inl (tl k j) := by
  have : N - 1 + 1 = N := by omega
  fin_cases j <;> simp [ll, place, tl, sq, this] <;> omega

theorem place_nx_ll (k J : ℕ) {N : ℕ} (h0 : 0 < N) (hJ : 2 * J < N) (j) :
    place k J (lnx J (ll h0 j)) = .inl (hd k j) := by
  have e1 : N - 1 + 1 = N := by omega
  have e2 : turned J 0 = false := rfl
  have e3 : turned J (N - 1) = false := by simp [turned]; omega
  fin_cases j <;> simp [ll, place, hd, sq, e1, e2, e3, lnx] <;> omega

section
variable (G : H.Good) (K : H.Counted) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N)
  (hJ : 2 * J < N)

/-- the next side of a triangle -/
abbrev cnx (J : ℕ) : Side H N → Side H N := Sum.map (lnx J) hnx

/-- `φ` is constant on every country. -/
structure Inv {β : Type*} (J : ℕ) (φ : Side H N → β) : Prop where
  r0 : ∀ s, ctw G s = false → φ (cg G h0 s) = φ (cnx J s)
  r1 : ∀ s, ctw G s = true → φ (cg G h0 s) = φ s
  r2 : ∀ s, ctw G s = true → φ (cnx J (cg G h0 s)) = φ (cnx J s)

theorem link_true_inl {s s' : HS H.k} (h : H.hg s = .inl s') :
    H.link s true = if H.tw s then nd s' else nd (hnx s') := by simp only [link, h]
theorem link_true_inr {s : HS H.k} {j} (h : H.hg s = .inr j) :
    H.link s true = if H.tw s then tl _ j else hd _ j := by simp only [link, h]
theorem link_false_inl {s s' : HS H.k} (h : H.hg s = .inl s') :
    H.link (hnx s) false = if H.tw s then nd (hnx s') else nd s' := by simp only [link, hnx3, h]
theorem link_false_inr {s : HS H.k} {j} (h : H.hg s = .inr j) :
    H.link (hnx s) false = if H.tw s then hd _ j else tl _ j := by simp only [link, hnx3, h]

include K hJ in
theorem knum_inv : Inv G h0 J (H.knum N J) := by
  have e1 : ∀ j, H.knum N J (.inl (ll h0 j)) = H.kapN (tl _ j) := fun j => by
    simp only [knum, place_ll, num]
  have e2 : ∀ j, H.knum N J (cnx J (.inl (ll h0 j))) = H.kapN (hd _ j) := fun j => by
    simp only [knum, cnx, Sum.map_inl, place_nx_ll _ J h0 hJ, num]
  refine ⟨side_cases G h0 (fun x y h _ => ?_) (fun j ht => ?_) (fun s s' h ht => ?_) fun j ht => ?_,
    side_cases G h0 (fun x y h ht => ?_) (fun j ht => ?_) (fun s s' h ht => ?_) fun j ht => ?_,
    side_cases G h0 (fun x y h ht => ?_) (fun j ht => ?_) (fun s s' h ht => ?_) fun j ht => ?_⟩
  · rw [cg_ll G h0 h]; simp only [knum, cnx, Sum.map_inl, place_nx _ J hJ h]
  · rw [ctw_lr] at ht
    rw [cg_lr, e2]
    have := K.link (H.hl G.k0 j) true
    rw [link_true_inr (G.fit_l j).1, ht] at this
    exact this.symm
  · replace ht : H.tw s = false := ht
    rw [cg_rr G h0 h]
    have := K.link (hnx s) false
    rw [link_false_inl h, ht] at this
    exact this
  · replace ht : H.tw (H.hl G.k0 j) = false := ht
    rw [cg_rl, e1]
    have := K.link (hnx (H.hl G.k0 j)) false
    rw [link_false_inr (G.fit_l j).1, ht] at this
    exact this
  · rw [ctw_ll G h] at ht; cases ht
  · rw [ctw_lr] at ht
    rw [cg_lr, e1]
    have := K.link (H.hl G.k0 j) true
    rw [link_true_inr (G.fit_l j).1, ht] at this
    exact this.symm
  · replace ht : H.tw s = true := ht
    rw [cg_rr G h0 h]
    have := K.link s true
    rw [link_true_inl h, ht] at this
    exact this
  · replace ht : H.tw (H.hl G.k0 j) = true := ht
    rw [cg_rl, e1]
    have := K.link (H.hl G.k0 j) true
    rw [link_true_inr (G.fit_l j).1, ht] at this
    exact this
  · rw [ctw_ll G h] at ht; cases ht
  · rw [ctw_lr] at ht
    rw [cg_lr, e2]
    have := K.link (hnx (H.hl G.k0 j)) false
    rw [link_false_inr (G.fit_l j).1, ht] at this
    exact this.symm
  · replace ht : H.tw s = true := ht
    rw [cg_rr G h0 h]
    have := K.link (hnx s) false
    rw [link_false_inl h, ht] at this
    exact this
  · replace ht : H.tw (H.hl G.k0 j) = true := ht
    rw [cg_rl, e2]
    have := K.link (hnx (H.hl G.k0 j)) false
    rw [link_false_inr (G.fit_l j).1, ht] at this
    exact this

include hJ in
/-- Such a function is known from its values at the nodes and on the inner squares. -/
theorem Inv.nodes {β : Type*} {φ : Side H N → β} (I : Inv G h0 J φ) :
    ∃ (Gn : Node H.k → β) (X : ℕ → β), (∀ b c, Gn (H.link b c) = Gn (nd b)) ∧
      (∀ s, φ (.inr s) = Gn (nd s)) ∧
      ∀ x, φ (.inl x) = Sum.elim Gn X (place H.k J x) := by
  obtain ⟨X, x0, x1, x2, x3, x4, x5, x6⟩ := ladder_inv h0 hJ (fun x => φ (.inl x)) (fun x y h => by
    have := I.r0 (.inl x) (ctw_ll G h)
    rwa [cg_ll G h0 h] at this)
  let Gn : Node H.k → β := fun a => if h : a.1 < 3 * H.k then φ (.inr ⟨a, h⟩)
    else if a.1 = 3 * H.k then φ (.inl (⟨0, h0⟩, true, 0))
    else if a.1 = 3 * H.k + 1 then φ (.inl (⟨0, h0⟩, false, 1))
    else if a.1 = 3 * H.k + 2 then X 0 else X N
  have gn : ∀ s, Gn (nd s) = φ (.inr s) := fun s => by simp [Gn, nd]
  have gP : Gn (nP _) = φ (.inl (⟨0, h0⟩, true, 0)) := by simp [Gn, nP]
  have gQ : Gn (nQ _) = φ (.inl (⟨0, h0⟩, false, 1)) := by simp [Gn, nQ]
  have gS : Gn (nS _) = X 0 := by simp [Gn, nS]
  have gE : Gn (nE _) = X N := by simp [Gn, nE]
  have hsq : ∀ q, Sum.elim Gn X (sq H.k N J q) = X q := fun q => by
    unfold sq
    split_ifs with h1 h2 h3
    · rw [Sum.elim_inl, gS, h1]
    · rw [Sum.elim_inl, gE, h2]
    · rw [Sum.elim_inl, gP, x0 q (by omega) h3]
    · rfl
  have hpl : ∀ x, φ (.inl x) = Sum.elim Gn X (place H.k J x)
    | (i, true, 0) => by rw [place, Sum.elim_inl, gP]; exact x1 i
    | (i, true, 1) => by rw [place, hsq]; exact x2 i
    | (i, true, 2) => by rw [place, hsq]; exact x3 i
    | (i, false, 0) => by rw [place, hsq]; exact x4 i
    | (i, false, 1) => by rw [place, Sum.elim_inl, gQ]; exact x5 i
    | (i, false, 2) => by rw [place, hsq]; exact x6 i
  have gt : ∀ j, Gn (tl _ j) = φ (.inl (ll h0 j)) := fun j => by rw [hpl, place_ll, Sum.elim_inl]
  have gh : ∀ j, Gn (hd _ j) = φ (.inl (lnx J (ll h0 j))) := fun j => by
    rw [hpl, place_nx_ll _ J h0 hJ, Sum.elim_inl]
  refine ⟨Gn, X, ?_, fun s => (gn s).symm, hpl⟩
  intro b c
  cases c
  · obtain ⟨s, rfl⟩ : ∃ s, b = hnx s := ⟨hnx (hnx b), (hnx3 b).symm⟩
    rw [gn]
    rcases h : H.hg s with s' | j
    · rw [link_false_inl h]
      rcases ht : H.tw s with _ | _
      · have := I.r0 (.inr s) ht
        rw [cg_rr G h0 h] at this
        exact (gn s').trans this
      · have := I.r2 (.inr s) ht
        rw [cg_rr G h0 h] at this
        exact (gn _).trans this
    · obtain rfl : s = H.hl G.k0 j := by have := G.fit s; rwa [Fit, h] at this
      rw [link_false_inr h]
      rcases ht : H.tw (H.hl G.k0 j) with _ | _
      · have := I.r0 (.inr (H.hl G.k0 j)) ht
        rw [cg_rl] at this
        exact (gt j).trans this
      · have := I.r2 (.inr (H.hl G.k0 j)) ht
        rw [cg_rl] at this
        exact (gh j).trans this
  · rw [gn]
    rcases h : H.hg b with s' | j
    · rw [link_true_inl h]
      rcases ht : H.tw b with _ | _
      · have := I.r0 (.inr s') ((fit_inl G h).2.1.trans ht)
        rw [cg_rr G h0 (fit_inl G h).1] at this
        exact (gn _).trans this.symm
      · have := I.r1 (.inr b) ht
        rw [cg_rr G h0 h] at this
        exact (gn _).trans this
    · obtain rfl : b = H.hl G.k0 j := by have := G.fit b; rwa [Fit, h] at this
      rw [link_true_inr h]
      rcases ht : H.tw (H.hl G.k0 j) with _ | _
      · have := I.r0 (.inl (ll h0 j)) ((ctw_lr G h0 j).trans ht)
        rw [cg_lr] at this
        exact (gh j).trans this.symm
      · have := I.r1 (.inl (ll h0 j)) ((ctw_lr G h0 j).trans ht)
        rw [cg_lr] at this
        exact (gt j).trans this.symm

theorem sq_cases (k q : ℕ) (hq : q ≤ N) : (∃ a, sq k N J q = .inl a) ∨
    sq k N J q = .inr q ∧ 2 * J < q ∧ q < N := by
  unfold sq; split_ifs with h1 h2 h3
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨rfl, by omega, by omega⟩

theorem place_cases (k : ℕ) : ∀ x : LS N, (∃ a, place k J x = .inl a) ∨
    ∃ q, place k J x = .inr q ∧ 2 * J < q ∧ q < N
  | (_, true, 0) => .inl ⟨_, rfl⟩
  | (i, true, 1) => (sq_cases k i i.2.le).imp id fun h => ⟨_, h⟩
  | (i, true, 2) => (sq_cases k (i + 1) i.2).imp id fun h => ⟨_, h⟩
  | (i, false, 0) => (sq_cases k i i.2.le).imp id fun h => ⟨_, h⟩
  | (_, false, 1) => .inl ⟨_, rfl⟩
  | (i, false, 2) => (sq_cases k (i + 1) i.2).imp id fun h => ⟨_, h⟩

include K hJ in
theorem Inv.sep {β : Type*} {φ : Side H N → β} (I : Inv G h0 J φ) (s s' : Side H N)
    (h : H.knum N J s = H.knum N J s') : φ s = φ s' := by
  obtain ⟨Gn, X, g1, g2, g3⟩ := I.nodes G h0 hJ
  have key : ∀ s, (∃ a, H.knum N J s = H.kapN a ∧ φ s = Gn a) ∨
      ∃ q, H.knum N J s = H.hc + (q - (2 * J + 1)) ∧ 2 * J < q ∧ φ s = X q := by
    rintro (x | s)
    · rw [knum, g3]
      rcases place_cases (J := J) H.k x with ⟨a, e⟩ | ⟨q, e, e1, e2⟩
      · rw [e]; exact .inl ⟨a, rfl, rfl⟩
      · rw [e]; exact .inr ⟨q, rfl, e1, rfl⟩
    · exact .inl ⟨nd s, rfl, g2 s⟩
  rcases key s with ⟨a, e1, e2⟩ | ⟨q, e1, e2, e3⟩ <;>
    rcases key s' with ⟨a', f1, f2⟩ | ⟨q', f1, f2, f3⟩
  · rw [e2, f2]; exact K.sep Gn g1 (by rw [← e1, ← f1, h])
  · have := K.lt a; omega
  · have := K.lt a'; omega
  · rw [e3, f3]; congr 1; omega

include K hJ in
theorem knum_lt (s : Side H N) : H.knum N J s < H.hc + (N - 1 - 2 * J) := by
  rcases s with x | s
  · rw [knum]
    rcases place_cases (J := J) H.k x with ⟨a, e⟩ | ⟨q, e, e1, e2⟩
    · rw [e, num]; have := K.lt a; omega
    · rw [e, num]; omega
  · rw [knum]; have := K.lt (nd s); omega

include K hJ h0 in
theorem knum_sur (c : ℕ) (hc : c < H.hc + (N - 1 - 2 * J)) : ∃ s, H.knum N J s = c := by
  by_cases h : c < H.hc
  · obtain ⟨h1, h2⟩ := K.sur ⟨c, h⟩
    generalize H.roots.getD (⟨c, h⟩ : Fin H.hc).1 0 = a at h1 h2
    simp only at h2
    by_cases h3 : a < 3 * H.k
    · exact ⟨.inr ⟨a, h3⟩, h2⟩
    · have h4 : a = 3 * H.k ∨ a = 3 * H.k + 1 ∨ a = 3 * H.k + 2 ∨ a = 3 * H.k + 3 := by omega
      rw [← h2]
      rcases h4 with rfl | rfl | rfl | rfl
      · exact ⟨.inl (ll h0 0), by rw [knum, place_ll]; rfl⟩
      · exact ⟨.inl (ll h0 3), by rw [knum, place_ll]; rfl⟩
      · exact ⟨.inl (ll h0 2), by rw [knum, place_ll]; rfl⟩
      · exact ⟨.inl (ll h0 1), by rw [knum, place_ll]; rfl⟩
  · refine ⟨.inl (⟨c - H.hc + (2 * J + 1), by omega⟩, false, 0), ?_⟩
    simp only [knum, place, sq]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), num]
    omega

end

end Head
end HeawoodEmpire
