import conjectures.posa_square_cycle.Check

/-!
**The clauses and the rows of the checker.** Places `0 .. n-1` in a round; pair `{x, y}` with
`x < y`, `x < m` has number `n * x + y`. The pair `{s, t}` is the one that is not joined although it
is one or two places apart.
-/

namespace Posa.Cert

open Finset

/-- one or two places apart, and not the pair `{s, t}` -/
def nearE (n e x y s t : ℕ) : Bool :=
  cond (cond (Nat.beq e 1) true (cond (Nat.beq e 2) true (cond (Nat.beq (Nat.add e 1) n) true
    (Nat.beq (Nat.add e 2) n))))
    (cond (Nat.beq x s) (cond (Nat.beq y t) false true)
      (cond (Nat.beq x t) (cond (Nat.beq y s) false true) true)) false

def near (n s t x y : ℕ) : Bool := nearE n (Nat.mod (Nat.sub (Nat.add y n) x) n) x y s t

/-- add the pair `{x, y}` to `acc` and go on -/
def addp (n m s t x y acc : ℕ) (k : ℕ → Bool) : Bool :=
  cond (near n s t x y) (k acc) (cond (Nat.ble (Nat.add x 1) y)
    (cond (Nat.ble (Nat.add x 1) m)
      (cond (Nat.ble (Nat.add y 1) n) (k (Nat.add acc (dig (Nat.add (Nat.mul n x) y)))) false) false)
    (cond (Nat.ble (Nat.add y 1) x) (cond (Nat.ble (Nat.add y 1) m)
      (cond (Nat.ble (Nat.add x 1) n) (k (Nat.add acc (dig (Nat.add (Nat.mul n y) x)))) false) false)
      false))

/-- go round the cycle: `len` points left, packed in `C`, last points `x`, `y`, first `a`, `b`;
with `fl` the pair of the last point and `b` is left out -/
def go (n m s t : ℕ) (fl : Bool) (a b M : ℕ) (len : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ x y acc => addp n m s t x y acc fun acc => addp n m s t x a acc fun acc =>
      addp n m s t y a acc fun acc => cond fl (Nat.beq acc M)
        (addp n m s t y b acc fun acc => Nat.beq acc M))
    (fun _ ih C x y acc => addp n m s t x y acc fun acc =>
      addp n m s t x (Nat.mod C 32) acc fun acc => ih (Nat.div C 32) y (Nat.mod C 32) acc) len

/-- all different, below `n` -/
def nd (n len : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih C seen => cond (Nat.ble (Nat.add (Nat.mod C 32) 1) n)
      (cond (Nat.beq (Nat.mod (Nat.div seen (Nat.pow 2 (Nat.mod C 32))) 2) 0)
        (ih (Nat.div C 32) (Nat.lor seen (Nat.pow 2 (Nat.mod C 32)))) false) false) len

def unp (len : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih C => (C % 32) :: ih (C / 32)) len

/-- `D` packs `fl`, the length and the cycle; `M` is the clause. With `al`, cycles through all
points with one missing pair, two places apart, are allowed too. -/
def ck (al : Bool) (n m s t lo one H M D : ℕ) : Bool :=
  cond (cond (Nat.beq (Nat.div (Nat.mod D 64) 32) 1) (cond al (Nat.beq (Nat.mod D 32) n) false)
      (Nat.ble (Nat.add lo 1) (Nat.mod D 32))) (cond (nd n (Nat.mod D 32) (Nat.div D 64) 0)
    (cond (go n m s t (Nat.beq (Nat.div (Nat.mod D 64) 32) 1) (Nat.mod (Nat.div D 64) 32)
        (Nat.mod (Nat.div D 2048) 32) M (Nat.sub (Nat.mod D 32) 2) (Nat.div D 65536)
        (Nat.mod (Nat.div D 64) 32) (Nat.mod (Nat.div D 2048) 32) 0)
      (Nat.beq (Nat.land (Nat.sub (Nat.add one H) M) H) H) false) false) false

/-- all leaves of the two trees -/
noncomputable def ckT (al : Bool) (n m s t lo one H : ℕ) (a : MT) : MT → Bool :=
  MT.rec (motive := fun _ => MT → Bool)
    (fun X b => MT.casesOn (motive := fun _ => Bool) b
      (fun D => ck al n m s t lo one H (expd X) D)
      fun _ _ => false)
    (fun _ _ ia ib b => MT.casesOn (motive := fun _ => Bool) b (fun _ => false)
      fun p q => cond (ia p) (ib q) false) a

/-- the row of place `r`: all pairs `{r, y}`, `y < j`, that are not near -/
def rowm (n s t r j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun y ih => cond (Nat.beq y r) ih (cond (near n s t r y) ih
    (Nat.add ih (dig (cond (Nat.ble (Nat.add y 1) r) (Nat.add (Nat.mul n y) r)
      (Nat.add (Nat.mul n r) y)))))) j

section
open Classical
variable {V : Type*} {G : SimpleGraph V} {n m s t : ℕ} {f : ℕ → V}

/-- pair number `v` is not joined -/
def Y (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (v : ℕ) : Prop := ¬ G.Adj (f (v / n)) (f (v % n))

theorem Y_code {x y : ℕ} (hy : y < n) : Y G n f (n * x + y) ↔ ¬ G.Adj (f x) (f y) := by
  unfold Y
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hy]

/-- every pair one or two places apart but `{s, t}` is joined -/
def Round (G : SimpleGraph V) (n s t : ℕ) (f : ℕ → V) : Prop :=
  ∀ x y, x < n → y < n → near n s t x y = true → G.Adj (f x) (f y)

/-- packed numbers with total weight of the pairs that are not joined -/
def Pt (n m : ℕ) (M : ℕ) (vs : List ℕ) : Prop :=
  (∀ v ∈ vs, v < n * m) ∧ M = (vs.map dig).sum

theorem addp_sound {x y acc : ℕ} {k : ℕ → Bool} (hG : Round G n s t f) (hx : x < n) (hy : y < n)
    (h : addp n m s t x y acc k = true) {vs : List ℕ} (hv : Pt n m acc vs) :
    ∃ acc' vs', Pt n m acc' vs' ∧ k acc' = true ∧ vs'.length ≤ vs.length + 1 ∧ vs ⊆ vs' ∧
      ((∀ v ∈ vs', ¬ Y G n f v) → G.Adj (f x) (f y)) := by
  unfold addp at h
  by_cases h1 : near n s t x y = true
  · rw [h1] at h
    exact ⟨acc, vs, hv, h, by omega, List.Subset.refl _, fun _ => hG x y hx hy h1⟩
  · rw [Bool.not_eq_true] at h1
    rw [h1] at h
    have key : ∀ a b, a < m → b < n → k (acc + dig (n * a + b)) = true →
        ∃ acc' vs', Pt n m acc' vs' ∧ k acc' = true ∧ vs'.length ≤ vs.length + 1 ∧ vs ⊆ vs' ∧
          ((∀ v ∈ vs', ¬ Y G n f v) → G.Adj (f a) (f b)) := by
      intro a b ha hb hk
      refine ⟨_, (n * a + b) :: vs, ⟨?_, ?_⟩, hk, by simp, List.subset_cons_self _ _, fun h => ?_⟩
      · intro v hv'
        rcases List.mem_cons.1 hv' with rfl | h
        · calc n * a + b < n * a + n := by omega
            _ = n * (a + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ ha
        · exact hv.1 v h
      · rw [List.map_cons, List.sum_cons, hv.2, add_comm]
      · have := h _ List.mem_cons_self
        rw [Y_code hb, not_not] at this
        exact this
    by_cases h2 : Nat.ble (Nat.add x 1) y = true
    · simp only [h2, Bool.cond_true, Bool.cond_false] at h
      obtain ⟨h3, h⟩ := cond_true h
      obtain ⟨h4, h⟩ := cond_true h
      exact key x y (Nat.le_of_ble_eq_true h3) hy h
    · rw [Bool.not_eq_true] at h2
      simp only [h2, Bool.cond_false] at h
      obtain ⟨-, h⟩ := cond_true h
      obtain ⟨h3, h⟩ := cond_true h
      obtain ⟨h4, h⟩ := cond_true h
      obtain ⟨a, b, c, d, e0, e, g⟩ := key y x (Nat.le_of_ble_eq_true h3) hx h
      exact ⟨a, b, c, d, e0, e, fun h => (g h).symm⟩

theorem sub_ny {vs vs' : List ℕ} (h : vs ⊆ vs') (h' : ∀ v ∈ vs', ¬ Y G n f v) :
    ∀ v ∈ vs, ¬ Y G n f v := fun v hv => h' v (h hv)

theorem go_sound {fl : Bool} {a b M : ℕ} (hG : Round G n s t f) (ha : a < n) (hb : b < n)
    (len : ℕ) : ∀ C x y acc vs, x < n → y < n → (∀ z ∈ unp len C, z < n) → Pt n m acc vs →
      go n m s t fl a b M len C x y acc = true →
      ∃ vs', Pt n m M vs' ∧ vs'.length ≤ vs.length + 2 * len + 4 ∧ vs ⊆ vs' ∧
        ((∀ v ∈ vs', ¬ Y G n f v) → G.Adj (f x) (f y) ∧
          SqP G ((x :: y :: (unp len C ++ [a])).map f) ∧ (fl = false → G.Adj (f a) (f b) →
            SqP G ((x :: y :: (unp len C ++ [a, b])).map f))) := by
  induction len with
  | zero =>
    intro C x y acc vs hx hy _ hv h
    change addp n m s t x y acc (fun acc => addp n m s t x a acc fun acc =>
      addp n m s t y a acc fun acc => cond fl (Nat.beq acc M)
        (addp n m s t y b acc fun acc => Nat.beq acc M)) = true at h
    obtain ⟨_, v1, p1, h, l1, s1, a1⟩ := addp_sound hG hx hy h hv
    obtain ⟨_, v2, p2, h, l2, s2, a2⟩ := addp_sound hG hx ha h p1
    obtain ⟨_, v3, p3, h, l3, s3, a3⟩ := addp_sound hG hy ha h p2
    cases fl with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      refine ⟨v3, p3, by omega, List.Subset.trans s1 (List.Subset.trans s2 s3), fun h3 => ?_⟩
      have h2 := sub_ny s3 h3
      have h1 := sub_ny s2 h2
      exact ⟨a1 h1, ⟨a1 h1, a2 h2, a3 h3⟩, fun h => absurd h (by simp)⟩
    | false =>
      change addp n m s t y b _ (fun acc => Nat.beq acc M) = true at h
      obtain ⟨_, v4, p4, h, l4, s4, a4⟩ := addp_sound hG hy hb h p3
      obtain rfl := Nat.eq_of_beq_eq_true h
      refine ⟨v4, p4, by omega,
        List.Subset.trans s1 (List.Subset.trans s2 (List.Subset.trans s3 s4)), fun h4 => ?_⟩
      have h3 := sub_ny s4 h4
      have h2 := sub_ny s3 h3
      have h1 := sub_ny s2 h2
      exact ⟨a1 h1, ⟨a1 h1, a2 h2, a3 h3⟩, fun _ h => ⟨a1 h1, a2 h2, a3 h3, a4 h4, h⟩⟩
  | succ len ih =>
    intro C x y acc vs hx hy hC hv h
    change addp n m s t x y acc (fun acc => addp n m s t x (C % 32) acc fun acc =>
      go n m s t fl a b M len (C / 32) y (C % 32) acc) = true at h
    have hz : C % 32 < n := hC _ List.mem_cons_self
    obtain ⟨_, v1, p1, h, l1, s1, a1⟩ := addp_sound hG hx hy h hv
    obtain ⟨_, v2, p2, h, l2, s2, a2⟩ := addp_sound hG hx hz h p1
    obtain ⟨v3, p3, l3, s3, a3⟩ := ih (C / 32) y (C % 32) _ v2 hy hz
      (fun z hz => hC z (List.mem_cons_of_mem _ hz)) p2 h
    refine ⟨v3, p3, by omega, List.Subset.trans s1 (List.Subset.trans s2 s3), fun h3 => ?_⟩
    have h2 := sub_ny s3 h3
    obtain ⟨-, b2, b3⟩ := a3 h3
    exact ⟨a1 (sub_ny s2 h2), ⟨a1 (sub_ny s2 h2), a2 h2, b2⟩,
      fun e h => ⟨a1 (sub_ny s2 h2), a2 h2, b3 e h⟩⟩

theorem nd_sound (len : ℕ) : ∀ C seen, nd n len C seen = true →
    (unp len C).Nodup ∧ ∀ z ∈ unp len C, z < n ∧ seen.testBit z = false := by
  induction len with
  | zero => intro C seen _; exact ⟨List.nodup_nil, by simp [unp]⟩
  | succ len ih =>
    intro C seen h
    obtain ⟨h1, h⟩ := cond_true h
    obtain ⟨h2, h⟩ := cond_true h
    obtain ⟨i1, i2⟩ := ih _ _ h
    have hz : C % 32 < n := Nat.le_of_ble_eq_true h1
    have h3 : seen / 2 ^ (C % 32) % 2 = 0 := Nat.eq_of_beq_eq_true h2
    have h4 : seen.testBit (C % 32) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, h3]; rfl
    have h5 : ∀ z, (seen ||| 2 ^ (C % 32)).testBit z = (seen.testBit z || decide (C % 32 = z)) := by
      intro z
      rw [Nat.testBit_or, Nat.testBit_two_pow]
    change ∀ z ∈ unp len (C / 32), z < n ∧ (seen ||| 2 ^ (C % 32)).testBit z = false at i2
    refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, i1⟩, fun z hz' => ?_⟩
    · have := (i2 _ hm).2
      rw [h5] at this
      simp at this
    · rcases List.mem_cons.1 hz' with rfl | h
      · exact ⟨hz, h4⟩
      · have := i2 _ h
        rw [h5, Bool.or_eq_false_iff] at this
        exact ⟨this.1, this.2.1⟩

end

end Posa.Cert
