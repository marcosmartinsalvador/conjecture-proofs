import conjectures.hibbard_deletion_coin.Moments

/-! The textbook rule: two walkers `u` and `v` that bound an old stamp from one side `e`. When no
key is between them, the deletion of the key of `u`, or a hop of `v` towards `u`, sends the pair to
the next two keys on the side `e`. Every update of a slot with a walker reveals both neighbours of
its key and the next key of `v`. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reveal both neighbours of `x`, and the next key of `y` on the side `e`. -/
noncomputable def rv (x y : ℤ) (e : Bool) (A : Fin n → Finset (Fin M))
    (F : (Fin n → Finset (Fin M)) → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  hopE x e A fun A1 zp => hopE x (!e) A1 fun A2 zm => hopE y e A2 fun A3 zv => F A3 zp zm zv

/-- What is known then. -/
structure L3 (x y : ℤ) (e : Bool) (A A3 : Fin n → Finset (Fin M)) (zp zm zv : ℕ) : Prop where
  ex : ∃ A1 A2, Leaf x e A A1 zp ∧ Leaf x (!e) A1 A2 zm ∧ Leaf y e A2 A3 zv

lemma Leaf.occ {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ} (h : Leaf p b A A' z)
    {x : ℤ} (hx : A (slot n x) = {lev n M x}) : A' (slot n x) = {lev n M x} :=
  sub_singleton (h.sub _) hx (h.ne _)

lemma rv_mono (hn : 2 ≤ n) {x y : ℤ} {e : Bool} {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (hx : A (slot n x) = {lev n M x}) (hy : A (slot n y) = {lev n M y})
    {F G : (Fin n → Finset (Fin M)) → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ A3 zp zm zv, L3 x y e A A3 zp zm zv → F A3 zp zm zv ≤ G A3 zp zm zv) :
    rv x y e A F ≤ rv x y e A G :=
  hopE_mono hn hA hx fun A1 zp h1 => hopE_mono hn h1.ne (h1.occ hx) fun A2 zm h2 =>
    hopE_mono hn h2.ne (h2.occ (h1.occ hy)) fun A3 zv h3 => h _ _ _ _ ⟨A1, A2, h1, h2, h3⟩

lemma rv_add (x y : ℤ) (e : Bool) (A : Fin n → Finset (Fin M))
    (F G : (Fin n → Finset (Fin M)) → ℕ → ℕ → ℕ → ℝ) :
    rv x y e A (fun A3 a b c => F A3 a b c + G A3 a b c) = rv x y e A F + rv x y e A G := by
  simp only [rv, hopE_add]

lemma rv_mul (x y : ℤ) (e : Bool) (A : Fin n → Finset (Fin M)) (r : ℝ)
    (F : (Fin n → Finset (Fin M)) → ℕ → ℕ → ℕ → ℝ) :
    rv x y e A (fun A3 a b c => r * F A3 a b c) = r * rv x y e A F := by
  simp only [rv, hopE_mul]

lemma rv_const (x y : ℤ) (e : Bool) (A : Fin n → Finset (Fin M)) (r : ℝ) :
    rv x y e A (fun _ _ _ _ => r) = r := by
  simp only [rv, hopE_const]

/-- Averages over the unknown keys go along. -/
lemma rv_cav (x y : ℤ) (e : Bool) (A : Fin n → Finset (Fin M))
    (G : (Fin n → Fin M) → ℕ → ℕ → ℕ → ℝ) :
    rv x y e A (fun A3 zp zm zv => cav A3 fun c => G c zp zm zv) =
      cav A fun c => G c (dist c x (sg e) (n * M) 1) (dist c x (sg (!e)) (n * M) 1)
        (dist c y (sg e) (n * M) 1) := by
  rw [cav_hop x e A fun c zp => G c zp (dist c x (sg (!e)) (n * M) 1) (dist c y (sg e) (n * M) 1)]
  unfold rv
  congr 1
  funext A1 zp
  rw [cav_hop x (!e) A1 fun c zm => G c zp zm (dist c y (sg e) (n * M) 1)]
  congr 1
  funext A2 zm
  rw [cav_hop y e A2 fun c zv => G c zp zm zv]

/-- A contact: no key is between `u` and `v`, and `u` has to go, or `v` has to go towards `u`. The
coin `b` is `true` for the side `e`. -/
def isC (u v : ι) (e : Bool) (j : Fin n) (b : Bool) (zp zm : ℕ) (s : ι → Walker) : Prop :=
  slot n (s u).loc = j ∧ (s u).loc + sg e * zp = (s v).loc ∨
  slot n (s v).loc = j ∧ b = false ∧ (s v).loc - sg e * zm = (s u).loc

instance (u v : ι) (e : Bool) (j : Fin n) (b : Bool) (zp zm : ℕ) (s : ι → Walker) :
    Decidable (isC u v e j b zp zm s) := by unfold isC; infer_instance

/-- The fair move: `zp` is the way to the next key on the side `e`, `zm` on the other side. -/
def mvf (out : ℤ → Bool) (e : Bool) (j : Fin n) (b : Bool) (zp zm : ℕ) (s : ι → Walker) :
    ι → Walker := mv out j (if b then sg e * zp else -(sg e * zm)) s

/-- The move of the textbook rule (`tr = true`), or the fair move. -/
def stt (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool) (j : Fin n) (b : Bool) (zp zm zv : ℕ)
    (s : ι → Walker) : ι → Walker :=
  if tr = true ∧ isC u v e j b zp zm s then fun i =>
    if i = u then (if slot n (s u).loc = j then (s u).go out (sg e * zp) else s u)
    else if i = v then (s v).go out (sg e *
      (if slot n (s u).loc = j ∧ (s u).loc + sg e * zp = (s v).loc then zv else zp : ℕ))
    else mvf out e j b zp zm s i
  else mvf out e j b zp zm s

open Classical in
/-- One update for functions of what is known: `κ1` is the weight of a contact, `κ0` of all the
rest. -/
noncomputable def TT (κ0 κ1 : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : ℝ :=
  (∑ j, if h : ∃ a, slot n (s a).loc = j then
      rv (s h.choose).loc (s v).loc e A fun A3 zp zm zv =>
        (∑ b, (if isC u v e j b zp zm s then κ1 else κ0) *
          B (update A3 j univ) (stt tr out u v e j b zp zm zv s)) / 2
    else κ0 * B (update A j univ) s) / n

/-- One update for functions of all keys. -/
noncomputable def QQ (κ0 κ1 : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) (c : Fin n → Fin M) (s : ι → Walker) : ℝ :=
  (∑ j, (∑ b, (∑ x, (if isC u v e j b (next c j e) (next c j (!e)) s then κ1 else κ0) *
    F (update c j x) (stt tr out u v e j b (next c j e) (next c j (!e))
      (dist c (s v).loc (sg e) (n * M) 1) s)) / M) / 2) / n

omit [Fintype ι] in
lemma isC_free {u v : ι} {e : Bool} {j : Fin n} {b : Bool} {zp zm : ℕ} {s : ι → Walker}
    (h : ¬ ∃ a, slot n (s a).loc = j) : ¬ isC u v e j b zp zm s := by
  rintro (h1 | h1)
  · exact h ⟨u, h1.1⟩
  · exact h ⟨v, h1.1⟩

omit [Fintype ι] in
lemma stt_free {tr : Bool} (out : ℤ → Bool) {u v : ι} {e : Bool} {j : Fin n} {b : Bool}
    {zp zm zv : ℕ} {s : ι → Walker} (h : ¬ ∃ a, slot n (s a).loc = j) :
    stt tr out u v e j b zp zm zv s = s := by
  unfold stt
  rw [if_neg fun h' => isC_free h h'.2]
  exact mv_eq_self out h _

/-- The average over the unknown keys goes along with an update. -/
lemma cav_QQ (hn : 2 ≤ n) (κ0 κ1 : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) :
    cav A (fun c => QQ κ0 κ1 tr out u v e F c s) =
      TT κ0 κ1 tr out u v e (fun A s => cav A fun c => F c s) A s := by
  unfold QQ TT
  rw [cav_div, cav_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · have h1 := hj.choose_spec
    have h2 := h.occ hj.choose
    set x := (s hj.choose).loc with hx
    have key : ∀ A3 zp zm zv, L3 x (s v).loc e A A3 zp zm zv →
        (∑ b, (if isC u v e j b zp zm s then κ1 else κ0) *
          cav (update A3 j univ) (fun c => F c (stt tr out u v e j b zp zm zv s))) / 2 =
        cav A3 fun c => (∑ b, (∑ x, (if isC u v e j b zp zm s then κ1 else κ0) *
          F (update c j x) (stt tr out u v e j b zp zm zv s)) / M) / 2 := by
      rintro A3 zp zm zv ⟨A1, A2, l1, l2, l3⟩
      rw [cav_div, cav_sum]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [← cav_fresh (l3.ne j), ← cav_const_mul]
      refine cav_congr fun c _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [le_antisymm (rv_mono hn h.ne h2 (h.occ v) fun A3 zp zm zv hl => (key A3 zp zm zv hl).le)
      (rv_mono hn h.ne h2 (h.occ v) fun A3 zp zm zv hl => (key A3 zp zm zv hl).ge),
      rv_cav x (s v).loc e A fun c zp zm zv =>
        (∑ b, (∑ x, (if isC u v e j b zp zm s then κ1 else κ0) *
          F (update c j x) (stt tr out u v e j b zp zm zv s)) / M) / 2]
    refine cav_congr fun c hc => ?_
    have h4 : c j = lev n M x := by
      have := hc (slot n x)
      rw [h2, mem_singleton, h1] at this
      exact this
    have h5 : ∀ b, next c j b = dist c x (sg b) (n * M) 1 := by
      intro b
      unfold next
      exact dist_congr c _ (by rw [slot_pos, h1]) (by rw [lev_pos, h4]) _ _
    rw [h5, h5]
  · simp only [if_neg (isC_free hj), stt_free out hj]
    rw [cav_div, cav_sum]
    have h1 : cav A (fun c => (∑ x, κ0 * F (update c j x) s) / M) =
        κ0 * cav (update A j univ) (fun c => F c s) := by
      rw [← cav_fresh (h.ne j), ← cav_const_mul]
      refine cav_congr fun c _ => ?_
      rw [← mul_sum, mul_div_assoc]
    simp only [h1, Fintype.sum_bool]
    ring

lemma TT_add (κ0 κ1 : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : TT κ0 κ1 tr out u v e (fun A s => B A s + B' A s) A s =
      TT κ0 κ1 tr out u v e B A s + TT κ0 κ1 tr out u v e B' A s := by
  unfold TT
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← rv_add]
    congr 1
    funext A3 zp zm zv
    rw [← add_div, ← sum_add_distrib]
    simp only [mul_add]
  · ring

lemma TT_mul (κ0 κ1 : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool) (r : ℝ)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : TT κ0 κ1 tr out u v e (fun A s => r * B A s) A s =
      r * TT κ0 κ1 tr out u v e B A s := by
  unfold TT
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← rv_mul]
    congr 1
    funext A3 zp zm zv
    rw [← mul_div_assoc, mul_sum]
    simp only [mul_left_comm]
  · ring

lemma TT_const (r : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    TT 1 1 tr out u v e (fun _ _ => r) A s = r := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero n).ne'
  unfold TT
  have h2 : (Fintype.card Bool : ℝ) * r / 2 = r := by rw [Fintype.card_bool]; push_cast; ring
  simp only [ite_self, one_mul, rv_const, dite_eq_ite, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, h2]
  field_simp

/-- The parts with and without a contact add up. -/
lemma TT_split (κ0 κ1 : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : TT κ0 κ1 tr out u v e B A s =
      TT κ0 0 tr out u v e B A s + TT 0 κ1 tr out u v e B A s := by
  unfold TT
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← rv_add]
    congr 1
    funext A3 zp zm zv
    rw [← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  · ring

/-- Without a contact both rules agree. -/
lemma TT_kill (κ0 : ℝ) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : TT κ0 0 true out u v e B A s = TT κ0 0 false out u v e B A s := by
  unfold TT
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · congr 1
    funext A3 zp zm zv
    congr 1
    refine sum_congr rfl fun b _ => ?_
    by_cases hc : isC u v e j b zp zm s
    · simp [hc]
    · simp [hc, stt]
  · rfl

end Coin
