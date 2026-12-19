import conjectures.tight_triples_lift.Cover

/-!
# Sevenfold: the orders built on a ring

Each group has seven vertices `(g, x)`, `x : ZMod 7`. On a ring `ρ` of `t` groups (`t` odd)
a template `(p, h, d)`, a slope `s` and a shift `c` give the order of length `7t` that runs
through blocks `u = 0, …, t-1` and slots `j = 0, …, 6` and uses, at block `u` and slot `j`,
the group at ring position `i = d u + h_j` with the label `p_j + s f(i) + c`. Heights are
stored plus one (so `0, 1, 2` stand for `-1, 0, 1`), and the ring position is written
`d u + (h_j + 1) + (t - 1)`, which is the same modulo `t`.
-/

namespace TightLift

/-- A template: the seven labels `p`, the seven heights plus one, the advance `d`. -/
structure Template where
  p : List ℕ
  h : List ℕ
  d : ℕ

/-- The phase: `0, 1, 2, …` up to position `(t+7)/2`, then down by one per step. -/
def fseq (t i : ℕ) : ZMod 7 :=
  if i % t ≤ (t + 7) / 2 then ((i % t : ℕ) : ZMod 7) else ((t + 7 - i % t : ℕ) : ZMod 7)

/-- The ring position used at position `pos` of the order. -/
def tmplIdx (t : ℕ) (τ : Template) (pos : ℕ) : ℕ :=
  τ.d * (pos / 7) + τ.h.getD (pos % 7) 0 + (t - 1)

/-- The order of a template with slope `s` and shift `c` on the ring `ρ`. -/
def tmplOrder {G : Type*} (t : ℕ) (ρ : ℕ → G) (τ : Template) (s c : ZMod 7) (pos : ℕ) :
    G × ZMod 7 :=
  (ρ (tmplIdx t τ pos),
    ((τ.p.getD (pos % 7) 0 : ℕ) : ZMod 7) + s * fseq t (tmplIdx t τ pos) + c)

/-- The ordinary table: four rows, the first two with both slopes. -/
def ordRows : List (Template × ZMod 7) :=
  [(⟨[0, 5, 4, 3, 2, 6, 1], [1, 0, 1, 0, 1, 1, 2], 1⟩, 1),
   (⟨[0, 5, 4, 3, 2, 6, 1], [1, 0, 1, 0, 1, 1, 2], 1⟩, -1),
   (⟨[0, 2, 1, 3, 6, 4, 5], [1, 0, 0, 1, 1, 2, 2], 2⟩, 1),
   (⟨[0, 2, 1, 3, 6, 4, 5], [1, 0, 0, 1, 1, 2, 2], 2⟩, -1),
   (⟨[0, 5, 4, 6, 3, 1, 2], [1, 0, 1, 1, 0, 1, 1], 1⟩, 0),
   (⟨[0, 6, 1, 3, 5, 2, 4], [1, 0, 0, 1, 1, 2, 2], 2⟩, 0)]

/-- The first four rows of the special table, the first two with both slopes. -/
def spcRows : List (Template × ZMod 7) :=
  [(⟨[0, 1, 3, 5, 4, 6, 2], [1, 0, 1, 1, 0, 1, 1], 1⟩, 1),
   (⟨[0, 1, 3, 5, 4, 6, 2], [1, 0, 1, 1, 0, 1, 1], 1⟩, -1),
   (⟨[0, 6, 1, 3, 4, 2, 5], [1, 0, 0, 1, 0, 1, 1], 1⟩, 1),
   (⟨[0, 6, 1, 3, 4, 2, 5], [1, 0, 0, 1, 0, 1, 1], 1⟩, -1),
   (⟨[0, 4, 1, 6, 2, 5, 3], [1, 0, 1, 1, 1, 1, 1], 1⟩, 0),
   (⟨[0, 2, 4, 6, 5, 3, 1], [1, 0, 1, 0, 1, 1, 1], 1⟩, 0)]

/-- The last five rows of the special table, used once each (slope and shift zero). -/
def singles : List Template :=
  [⟨[1, 2, 3, 4, 5, 6, 0], [1, 0, 1, 0, 1, 1, 1], 1⟩,
   ⟨[4, 5, 6, 0, 1, 2, 3], [1, 0, 1, 0, 1, 1, 1], 1⟩,
   ⟨[5, 6, 0, 1, 2, 3, 4], [1, 0, 1, 1, 1, 2, 2], 2⟩,
   ⟨[2, 3, 4, 5, 6, 0, 1], [1, 0, 1, 1, 2, 2, 2], 2⟩,
   ⟨[0, 1, 2, 3, 4, 5, 6], [1, 0, 1, 1, 1, 1, 1], 1⟩]

/-- The shifted rows of a ring: the special table on the special ring. -/
def rows (special : Bool) : List (Template × ZMod 7) := if special then spcRows else ordRows

/-- What the proof that an order is Hamiltonian needs from a template. -/
def Template.Good (τ : Template) : Prop :=
  τ.p.Perm [0, 1, 2, 3, 4, 5, 6] ∧ τ.h.length = 7 ∧ (τ.d = 1 ∨ τ.d = 2)


private lemma tmpl_cast_add_one (a b : ℕ) (h : a % 7 = (b + 1) % 7) :
    ((a : ℕ) : ZMod 7) = ((b : ℕ) : ZMod 7) + 1 := by
  have e : ((b + 1 : ℕ) : ZMod 7) = ((b : ℕ) : ZMod 7) + 1 := by push_cast; rfl
  rw [← e, ZMod.natCast_eq_natCast_iff' a (b + 1) 7]
  exact h

private lemma tmpl_cast_sub_one (a b : ℕ) (h : (a + 1) % 7 = b % 7) :
    ((a : ℕ) : ZMod 7) = ((b : ℕ) : ZMod 7) - 1 := by
  rw [eq_sub_iff_add_eq]
  have e : ((a + 1 : ℕ) : ZMod 7) = ((a : ℕ) : ZMod 7) + 1 := by push_cast; rfl
  rw [← e, ZMod.natCast_eq_natCast_iff' (a + 1) b 7]
  exact h

theorem rows_good (special : Bool) : ∀ r ∈ rows special, r.1.Good := by
  cases special <;>
  · simp only [rows, ordRows, spcRows, Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Template.Good]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      decide

theorem singles_good : ∀ τ ∈ singles, τ.Good := by
  simp only [singles, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Template.Good]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide

/-- The phase changes by plus or minus one at every step, also from the last position back
to the first. -/
theorem fseq_step (t : ℕ) (ht : Odd t) (h7 : 7 ≤ t) (I : ℕ) :
    fseq t (I + 1) = fseq t I + 1 ∨ fseq t (I + 1) = fseq t I - 1 := by
  obtain ⟨k, hk⟩ := ht
  have hr : I % t < t := Nat.mod_lt _ (by omega)
  have hnext : (I % t + 1 < t ∧ (I + 1) % t = I % t + 1) ∨
      (I % t + 1 = t ∧ (I + 1) % t = 0) := by
    have e : (I + 1) % t = (I % t + 1) % t := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < t by omega)]
    rcases Nat.lt_or_ge (I % t + 1) t with h | h
    · left; exact ⟨h, by rw [e, Nat.mod_eq_of_lt h]⟩
    · right
      have h' : I % t + 1 = t := by omega
      exact ⟨h', by rw [e, h', Nat.mod_self]⟩
  unfold fseq
  generalize I % t = r at hr hnext ⊢
  generalize (I + 1) % t = r' at hnext ⊢
  rcases hnext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h2 <;> split_ifs <;>
    first
    | (left; apply tmpl_cast_add_one; omega)
    | (right; apply tmpl_cast_sub_one; omega)
    | (rcases Nat.lt_or_ge t 8 with h8 | h8
       · left; apply tmpl_cast_add_one; omega
       · right; apply tmpl_cast_sub_one; omega)

theorem fseq_per (t i : ℕ) : fseq t (i + t) = fseq t i := by
  unfold fseq
  rw [Nat.add_mod_right]


private lemma tmpl_rho_mod {G : Type*} (t : ℕ) (ρ : ℕ → G) (hρ : IsHam t ρ) (x : ℕ) :
    ρ (x % t) = ρ x := by
  have key : ∀ n y, ρ (y + t * n) = ρ y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Nat.mul_succ, ← Nat.add_assoc, hρ.1, ih]
  conv_rhs => rw [← Nat.mod_add_div x t]
  rw [key]

private lemma tmpl_fseq_mod (t x : ℕ) : fseq t (x % t) = fseq t x := by
  unfold fseq
  rw [Nat.mod_mod]

private lemma tmpl_perm_facts (τ : Template) (hτ : τ.Good) :
    (∀ j < 7, τ.p.getD j 0 < 7) ∧
      ∀ j < 7, ∀ j' < 7, τ.p.getD j 0 = τ.p.getD j' 0 → j = j' := by
  obtain ⟨hp, -, -⟩ := hτ
  have hlen : τ.p.length = 7 := by rw [hp.length_eq]; rfl
  have hnd : τ.p.Nodup := hp.nodup_iff.mpr (by decide)
  constructor
  · intro j hj
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hm : τ.p[j]'(by omega) ∈ [0, 1, 2, 3, 4, 5, 6] := hp.mem_iff.mp (List.getElem_mem _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · intro j hj j' hj' he
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
    exact (hnd.getElem_inj_iff).mp he

/-- Each such order uses every vertex once. -/
theorem tmplOrder_ham {G : Type*} (t : ℕ) (ht : Odd t) (ρ : ℕ → G) (hρ : IsHam t ρ)
    (τ : Template) (hτ : τ.Good) (s c : ZMod 7) : IsHam (7 * t) (tmplOrder t ρ τ s c) := by
  have htpos : 0 < t := ht.pos
  have hd : τ.d = 1 ∨ τ.d = 2 := hτ.2.2
  obtain ⟨hlt7, hinj7⟩ := tmpl_perm_facts τ hτ
  constructor
  · intro j
    have e1 : (j + 7 * t) % 7 = j % 7 := Nat.add_mul_mod_self_left _ _ _
    have e2 : (j + 7 * t) / 7 = j / 7 + t := Nat.add_mul_div_left _ _ (by norm_num)
    have hidx : tmplIdx t τ (j + 7 * t) = tmplIdx t τ j + t * τ.d := by
      unfold tmplIdx
      rw [e1, e2]
      ring
    have hr : ρ (tmplIdx t τ (j + 7 * t)) = ρ (tmplIdx t τ j) := by
      rw [hidx, ← tmpl_rho_mod t ρ hρ, Nat.add_mul_mod_self_left, tmpl_rho_mod t ρ hρ]
    have hf : fseq t (tmplIdx t τ (j + 7 * t)) = fseq t (tmplIdx t τ j) := by
      rw [hidx, ← tmpl_fseq_mod, Nat.add_mul_mod_self_left, tmpl_fseq_mod]
    unfold tmplOrder
    rw [hr, hf, e1]
  · intro i hi j hj hij
    unfold tmplOrder at hij
    obtain ⟨h1, h2⟩ := Prod.mk.inj hij
    have hmod : tmplIdx t τ i % t = tmplIdx t τ j % t := by
      rw [← tmpl_rho_mod t ρ hρ (tmplIdx t τ i), ← tmpl_rho_mod t ρ hρ (tmplIdx t τ j)] at h1
      exact hρ.2 _ (Nat.mod_lt _ htpos) _ (Nat.mod_lt _ htpos) h1
    have hf : fseq t (tmplIdx t τ i) = fseq t (tmplIdx t τ j) := by
      rw [← tmpl_fseq_mod, hmod, tmpl_fseq_mod]
    rw [hf] at h2
    have h3 : ((τ.p.getD (i % 7) 0 : ℕ) : ZMod 7) = ((τ.p.getD (j % 7) 0 : ℕ) : ZMod 7) := by
      have := congrArg (fun z => z - (s * fseq t (tmplIdx t τ j) + c)) h2
      simp only [add_assoc, add_sub_cancel_right] at this
      exact this
    rw [ZMod.natCast_eq_natCast_iff' _ _ 7,
      Nat.mod_eq_of_lt (hlt7 _ (Nat.mod_lt _ (by norm_num))),
      Nat.mod_eq_of_lt (hlt7 _ (Nat.mod_lt _ (by norm_num)))] at h3
    have hjj : i % 7 = j % 7 :=
      hinj7 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h3
    have hm : Nat.ModEq t (τ.d * (i / 7) + (τ.h.getD (j % 7) 0 + (t - 1)))
        (τ.d * (j / 7) + (τ.h.getD (j % 7) 0 + (t - 1))) := by
      unfold Nat.ModEq
      unfold tmplIdx at hmod
      rw [hjj] at hmod
      simpa only [Nat.add_assoc] using hmod
    have hm2 := Nat.ModEq.add_right_cancel' _ hm
    have hu : i / 7 = j / 7 := by
      have hm3 : Nat.ModEq t (i / 7) (j / 7) := by
        rcases hd with hd | hd
        · rw [hd, Nat.one_mul, Nat.one_mul] at hm2; exact hm2
        · rw [hd] at hm2
          have hg : Nat.gcd t 2 = 1 := by
            rw [Nat.gcd_comm, Nat.gcd_rec, Nat.odd_iff.mp ht]; rfl
          exact Nat.ModEq.cancel_left_of_coprime hg hm2
      exact Nat.ModEq.eq_of_lt_of_lt hm3 (by omega) (by omega)
    omega

end TightLift
