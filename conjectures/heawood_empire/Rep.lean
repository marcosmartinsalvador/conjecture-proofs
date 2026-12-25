import conjectures.heawood_empire.Turn

/-!
# Repairs that stay when corners elsewhere are turned

`Rep` collects what is asked of the flips, the tubes and the glued borders.  It only sees the
corners in `U`.  So the corners outside `U` may be turned one after the other, and each turn takes
two countries away from every empire.
-/

open Function

namespace HeawoodEmpire
namespace Cyc
open TubeTab
variable {n : ℕ} {S : Type} {K ι κ μ : Type}

structure Rep (E : Cyc n S) (k : S → K) (U : K → Prop) (f : ι → ZMod n × S) (a b : κ → ZMod n × S)
    (s : κ → Fin 3) (w e : μ → ZMod n × S) : Prop where
  nx : ∀ s, k (E.nx s) = k s
  uf : ∀ i, U (k (f i).2) ∧ U (k (E.g (f i).2))
  ut : ∀ i, U (k (a i).2) ∧ U (k (b i).2)
  uw : ∀ i, U (k (w i).2) ∧ U (k (E.g (w i).2)) ∧ U (k (e i).2)
  hf : Injective fun p : ι × Bool => E.tri k (if p.2 then E.rv (f p.1) else f p.1)
  ht : Injective fun p : κ × Bool => E.tri k (if p.2 then b p.1 else a p.1)
  hd : ∀ i j, E.tri k (f i) ≠ E.tri k (a j) ∧ E.tri k (f i) ≠ E.tri k (b j) ∧
      E.tri k (E.rv (f i)) ≠ E.tri k (a j) ∧ E.tri k (E.rv (f i)) ≠ E.tri k (b j)
  hw : Injective fun p : μ × Fin 3 => E.tri k (![w p.1, E.rv (w p.1), e p.1] p.2)
  hwf : ∀ i j l, E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (f j) ∧
      E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (E.rv (f j))
  hwt : ∀ i j l, E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (a j) ∧
      E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (b j)
  h0 : ∀ i, (e i).1 = E.tipA (w i) ∧ (e i).1 + E.c (e i).2 = E.tipB (w i)
  src : ∀ i, E.MadeM f a b s w e (f i).1 ((f i).1 + E.c (f i).2)
  srw : ∀ i, E.MadeM f a b s w e (w i).1 ((w i).1 + E.c (w i).2)
  cov : ∀ x y, x ≠ y → (∃ s, E.c s = y - x) ∨ (∃ s, E.c s = x - y) ∨ E.MadeM f a b s w e x y

variable [Fintype S] [DecidableEq S] {E : Cyc n S} {k : S → K} {U : K → Prop} {f : ι → ZMod n × S}
  {a b : κ → ZMod n × S} {s : κ → Fin 3} {w e : μ → ZMod n × S}

theorem Rep.turn (R : E.Rep k U f a b s w e) (x : S) (hx : ¬ U (k x)) :
    (E.turn x).Rep k U f a b s w e := by
  have t1 : ∀ z, U (k z) → (E.turn x).nx z = E.nx z := fun z hz => by
    change (if _ then _ else _) = _
    rw [ite_eq_right]
    rintro (h | h | h) <;> refine hx ?_
    · rwa [← h]
    · rwa [h, R.nx] at hz
    · rwa [h, R.nx, R.nx] at hz
  have t2 : ∀ z, U (k z) → (E.turn x).pos z = E.pos z := fun z hz => by
    change (if _ then _ else _) = _
    rw [ite_eq_right]
    rintro (h | h | h) <;> refine hx ?_
    · rwa [← h]
    · rwa [h, R.nx] at hz
    · rwa [h, R.nx, R.nx] at hz
  have t3 : ∀ z, U (k z) → (E.turn x).nx ((E.turn x).nx z) = E.nx (E.nx z) := fun z hz => by
    rw [t1 z hz, t1 _ (by rw [R.nx]; exact hz)]
  have q1 : ∀ d : ZMod n × S, U (k d.2) → (E.turn x).tri k d = E.tri k d := fun d hd => by
    simp only [tri, t2 _ hd]
  have qr : ∀ d, (E.turn x).rv d = E.rv d := fun _ => rfl
  have q2 : ∀ d : ZMod n × S, U (k d.2) → (E.turn x).tipA d = E.tipA d := fun d hd => by
    simp only [tipA, t3 _ hd]; rfl
  have q3 : ∀ d : ZMod n × S, U (k (E.g d.2)) → (E.turn x).tipB d = E.tipB d := fun d hd => by
    have : (E.turn x).g = E.g := rfl
    simp only [tipB, this, t3 _ hd]; rfl
  have q4 : ∀ i, (E.turn x).pt (a i) (b i) = E.pt (a i) (b i) := fun i => by
    simp only [pt, q2 _ (R.ut i).1, q2 _ (R.ut i).2]; rfl
  have q5 : ∀ i l, (E.turn x).tri k (![w i, (E.turn x).rv (w i), e i] l) = E.tri k (![w i, E.rv (w i), e i] l) :=
    fun i l => by
    rw [qr]
    refine q1 _ ?_
    fin_cases l
    · exact (R.uw i).1
    · exact (R.uw i).2.1
    · exact (R.uw i).2.2
  have q6 : ∀ i, (E.turn x).tri k ((E.turn x).rv (f i)) = E.tri k (E.rv (f i)) := fun i => q1 _ (R.uf i).2
  have M : (E.turn x).MadeM f a b s w e = E.MadeM f a b s w e := by
    funext y z
    simp only [MadeM, Made, q4, q2 _ (R.uf _).1, q3 _ (R.uf _).2, q2 _ (R.uw _).2.2]
  refine ⟨fun z => ?_, R.uf, R.ut, R.uw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change k (if _ then _ else _) = _
    split_ifs
    · rw [R.nx, R.nx]
    · exact R.nx z
  · convert R.hf using 1
    funext p
    rcases p with ⟨i, _ | _⟩
    · exact q1 _ (R.uf i).1
    · exact q6 i
  · convert R.ht using 1
    funext p
    rcases p with ⟨i, _ | _⟩
    · exact q1 _ (R.ut i).1
    · exact q1 _ (R.ut i).2
  · intro i j
    rw [q6, q1 _ (R.uf i).1, q1 _ (R.ut j).1, q1 _ (R.ut j).2]; exact R.hd i j
  · convert R.hw using 1
    funext p
    exact q5 p.1 p.2
  · intro i j l
    rw [q5, q6, q1 _ (R.uf j).1]; exact R.hwf i j l
  · intro i j l
    rw [q5, q1 _ (R.ut j).1, q1 _ (R.ut j).2]; exact R.hwt i j l
  · intro i
    rw [q2 _ (R.uw i).1, q3 _ (R.uw i).2.1]; exact R.h0 i
  · rw [M]; exact R.src
  · rw [M]; exact R.srw
  · rw [M]; exact R.cov

/-- The countries of an empire, numbered. -/
theorem Fac.num {E : Cyc n S} {c : S → ℕ} {m : ℕ} (F : E.Fac c m) : ∃ kap : S → Fin m,
    (∀ s s', kap s = kap s' ↔ c s = c s') ∧ Surjective kap := by
  let q := (Finset.univ.image c).equivFinOfCardEq F.card
  refine ⟨fun s => q ⟨c s, Finset.mem_image_of_mem c (Finset.mem_univ s)⟩, fun s s' => ?_, fun j => ?_⟩
  · rw [q.injective.eq_iff, Subtype.mk.injEq]
  · obtain ⟨⟨v, hv⟩, h⟩ := q.surjective j
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨s, h⟩

theorem Rep.tq0 [NeZero n] [Fintype ι] [Fintype κ] [IsEmpty μ] {c : S → ℕ} {m : ℕ}
    (R : E.Rep k U f a b s w e) (htw : ∀ s, E.tw s = false) (F : E.Fac c m) :
    Tq (n * Fintype.card S + 12 * Fintype.card κ) m n (n * m) := by
  obtain ⟨kap, h1, h2⟩ := F.num
  have M : ∀ x y, E.MadeM f a b s w e x y → E.Made f a b s x y := fun x y h =>
    h.resolve_right fun ⟨i, _⟩ => isEmptyElim i
  exact (E.two k R.nx htw F.conn kap (fun s => (h1 _ _).2 (F.v s)) h2
    (fun G hG s s' h => F.sep G hG s s' ((h1 _ _).1 h)) f a b s R.hf R.ht R.hd (fun i => M _ _ (R.src i))
    fun x y h => (R.cov x y h).imp id (Or.imp id (M x y))).tq

theorem Rep.tq1 [NeZero n] [Fintype ι] [Fintype κ] [Fintype μ] {c : S → ℕ} {m : ℕ}
    (R : E.Rep k U f a b s w e) (htw : ∀ s, E.tw s = false) (F : E.Fac c (m + 1))
    (hiw : Injective fun p : μ × Fin 4 => (![((e p.1).1, c (e p.1).2), (E.tipA (w p.1), c (E.nx (E.nx (w p.1).2))),
      ((e p.1).1 + E.c (e p.1).2, c (E.g (e p.1).2)),
      (E.tipB (w p.1), c (E.nx (E.nx (E.g (w p.1).2))))] p.2 : ZMod n × ℕ))
    (hcov : ∀ x, ∃ i, x = (e i).1 ∨ x = (e i).1 + E.c (e i).2) :
    Tq (n * Fintype.card S + 12 * Fintype.card κ) m n (n * (m + 1) - 2 * Fintype.card μ) := by
  obtain ⟨kap, h1, h2⟩ := F.num
  refine E.twoMm k R.nx htw F.conn kap (fun s => (h1 _ _).2 (F.v s)) h2
    (fun G hG s s' h => F.sep G hG s s' ((h1 _ _).1 h)) f a b s w e R.hf R.ht R.hd R.hw R.hwf R.hwt ?_ R.h0 hcov
    R.src R.srw R.cov
  rintro ⟨i, l⟩ ⟨j, l'⟩ h
  refine hiw ?_
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  fin_cases l <;> fin_cases l' <;> exact Prod.ext e1 ((h1 _ _).1 e2)

/-- One step of a list of turns: the side, and the three countries at its corner. -/
structure Tn (S : Type) where
  s : S
  x : ℕ
  y : ℕ
  z : ℕ

/-- The countries after some turns. -/
def after (c : S → ℕ) : List (Tn S) → S → ℕ
  | [] => c
  | t :: l => after (fun s => mrg1 t.x t.y t.z (c s)) l

/-- The turns are good: the corners are apart, unused, and each one touches three countries. -/
def Turns (E : Cyc n S) (k : S → K) (U : K → Prop) : (S → ℕ) → List (Tn S) → Prop
  | _, [] => True
  | c, t :: l => (¬ U (k t.s) ∧ c t.s = t.x ∧ c (E.nx t.s) = t.y ∧ c (E.nx (E.nx t.s)) = t.z ∧ t.x ≠ t.y ∧
      t.y ≠ t.z ∧ t.x ≠ t.z ∧ ∀ u ∈ l, k t.s ≠ k u.s) ∧ Turns E k U (fun s => mrg1 t.x t.y t.z (c s)) l

theorem Rep.turns {E0 : Cyc n S} (l : List (Tn S)) : ∀ (E : Cyc n S) (c : S → ℕ) (m : ℕ), E.Rep k U f a b s w e →
    (∀ s, E.tw s = false) → (∀ s, k (E0.nx s) = k s) → E.g = E0.g → E.c = E0.c → E.Fac c m → (∀ z, (U (k z) ∨ ∃ t ∈ l, k t.s = k z) → E.nx z = E0.nx z) →
    E0.Turns k U c l → ∀ j ≤ l.length, ∃ E' : Cyc n S, E'.Rep k U f a b s w e ∧ (∀ s, E'.tw s = false) ∧
      E'.g = E0.g ∧ E'.c = E0.c ∧ (∀ z, U (k z) → E'.nx z = E0.nx z) ∧
      E'.Fac (after c (l.take j)) (m - 2 * j) := by
  induction l with
  | nil =>
    intro E c m R htw _ hg hc F hE _ j hj
    obtain rfl : j = 0 := by simpa using hj
    exact ⟨E, R, htw, hg, hc, fun z hz => hE z (.inl hz), F⟩
  | cons t l ih =>
    intro E c m R htw h0 hg hc F hE hT j hj
    cases j with
    | zero => exact ⟨E, R, htw, hg, hc, fun z hz => hE z (.inl hz), F⟩
    | succ j =>
      obtain ⟨⟨u, e1, e2, e3, n1, n2, n3, ap⟩, hT⟩ := hT
      have g1 : E.nx t.s = E0.nx t.s := hE _ (.inr ⟨t, by simp, rfl⟩)
      have g2 : E.nx (E.nx t.s) = E0.nx (E0.nx t.s) := by
        rw [g1, hE _ (.inr ⟨t, by simp, (h0 _).symm⟩)]
      have F' := F.turn htw t.s (by rw [g1, e1, e2]; exact n1) (by rw [g2, g1, e2, e3]; exact n2)
        (by rw [g2, e1, e3]; exact n3)
      rw [g2, g1, e1, e2, e3] at F'
      obtain ⟨E', a1, a2, a3, a4, a5, a6⟩ := ih (E.turn t.s) _ _ (R.turn t.s u) htw h0 hg hc F' (fun z hz => by
        rw [← hE z (hz.imp id fun ⟨t', h, h'⟩ => ⟨t', by simp [h], h'⟩)]
        change (if _ then _ else _) = _
        rw [ite_eq_right]
        have key : k z ≠ k t.s := by
          rcases hz with hz | ⟨t', h, h'⟩
          · exact fun e => u (e ▸ hz)
          · rw [← h']; exact (ap t' h).symm
        rintro (h | h | h) <;> refine key ?_
        · rw [h]
        · rw [h, R.nx]
        · rw [h, R.nx, R.nx]) hT j (by simpa using hj)
      refine ⟨E', a1, a2, a3, a4, a5, ?_⟩
      rw [List.take_succ_cons, after, show m - 2 * (j + 1) = m - 2 - 2 * j by omega]
      exact a6

end Cyc
end HeawoodEmpire
