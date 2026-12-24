import conjectures.meir_moser_squares.SoundRows

/-!
**The checker is right, part 5**: what a state of the machine means, and the steps other than the grid.
-/

namespace MeirMoser.Check

open Finset

/-! Plain signs for the operations of `Check.lean`. -/
theorem n_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem n_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem n_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem n_div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem n_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem n_succ (a : ℕ) : Nat.succ a = a + 1 := rfl

/-! ### The table -/

/-- The entry `i`: first label, number of labels, place in the order of use. -/
def Tab.ent : Tab → ℕ → ℕ × ℕ × ℕ
  | .lf lo bs pw fw d, i =>
    let y := d >>> (fw * (i - lo)) % (pw * pw * P21)
    (bs + y % pw, y / pw / P21 - y % pw, y / pw % P21)
  | .nd m l r, i => if Nat.ble m i then r.ent i else l.ent i

theorem look_eq (T : Tab) (i : ℕ) (c : ℕ → ℕ → ℕ → Bool) : T.look i c = c (T.ent i).1 (T.ent i).2.1 (T.ent i).2.2 := by
  induction T with
  | lf lo bs pw fw d => rfl
  | nd m l r ihl ihr =>
    show br (Nat.ble m i) (r.look i c) (l.look i c) = _
    rw [br_eq, Tab.ent]; split_ifs <;> assumption

/-- The labels of the entry `i`. -/
def Tab.lab (T : Tab) (i : ℕ) : Finset ℕ := Ico (T.ent i).1 ((T.ent i).1 + (T.ent i).2.1)

/-- The table is in order: only the entries below `N` have a place, their intervals are short and follow each other from 2000 to `2^33`. -/
structure TabOk (T : Tab) (N : ℕ) : Prop where
  ok : ∀ i, (T.ent i).2.2 ≠ 0 → i < N
  lo : ∀ i < N, 2000 ≤ (T.ent i).1
  pos : ∀ i < N, 1 ≤ (T.ent i).2.1
  short : ∀ i < N, (T.ent i).2.1 ≤ 2 ^ 28
  hi : ∀ i < N, (T.ent i).1 + (T.ent i).2.1 ≤ 2 ^ 33
  ord : ∀ i j, i < j → j < N → (T.ent i).1 + (T.ent i).2.1 ≤ (T.ent j).1
  cov : ∀ m, 2000 ≤ m → m < 2 ^ 33 → ∃ i < N, m ∈ T.lab i

theorem TabOk.disj {T : Tab} {N i j : ℕ} (h : TabOk T N) (hi : i < N) (hj : j < N) (hij : i ≠ j) : Disjoint (T.lab i) (T.lab j) := by
  rw [disjoint_left]
  intro m h1 h2
  simp only [Tab.lab, mem_Ico] at h1 h2
  rcases Nat.lt_or_ge i j with k | k
  · have := h.ord i j k hj; omega
  · have := h.ord j i (by omega) hi; omega

/-- `La` are the labels of the entries with places below `t`. -/
def Used (T : Tab) (t : ℕ) (La : Finset ℕ) : Prop :=
  ∃ idx : ℕ → ℕ, (∀ t', 1 ≤ t' → t' < t → (T.ent (idx t')).2.2 = t') ∧ La = (Ico 1 t).biUnion fun t' => T.lab (idx t')

theorem Used.succ {T : Tab} {N t i : ℕ} {La : Finset ℕ} (hT : TabOk T N) (h : Used T t La) (ht : 1 ≤ t) (hi : (T.ent i).2.2 = t) :
    Disjoint La (T.lab i) ∧ Used T (t + 1) (La ∪ T.lab i) := by
  obtain ⟨idx, h1, rfl⟩ := h
  have hiN : i < N := hT.ok i (by omega)
  constructor
  · rw [disjoint_biUnion_left]
    intro t' ht'
    have := mem_Ico.1 ht'
    have e := h1 t' this.1 this.2
    refine hT.disj (hT.ok _ (by omega)) hiN fun hc => ?_
    rw [hc] at e; omega
  · refine ⟨fun t' => if t' = t then i else idx t', fun t' a1 a2 => ?_, ?_⟩
    · beta_reduce
      split_ifs with hc
      · rw [hi, hc]
      · exact h1 t' a1 (by omega)
    · have e : Ico 1 (t + 1) = insert t (Ico 1 t) := by ext m; simp only [mem_Ico, mem_insert]; omega
      rw [e, biUnion_insert, union_comm]
      congr 1
      · simp
      · refine biUnion_congr rfl fun t' ht' => ?_
        have := mem_Ico.1 ht'
        beta_reduce; rw [ite_eq_right (by omega)]

/-- When all places are used, all labels are. -/
theorem Used.all {T : Tab} {N : ℕ} {La : Finset ℕ} (hT : TabOk T N) (h : Used T (N + 1) La) : La = Ico 2000 (2 ^ 33) := by
  obtain ⟨idx, h1, rfl⟩ := h
  have hinj : Set.InjOn idx (Ico 1 (N + 1) : Finset ℕ) := fun a ha b hb hab => by
    have ha := mem_Ico.1 (mem_coe.1 ha); have hb := mem_Ico.1 (mem_coe.1 hb)
    have e1 := h1 a ha.1 ha.2
    have e2 := h1 b hb.1 hb.2
    rw [hab] at e1; omega
  have himg : (Ico 1 (N + 1)).image idx = range N := by
    refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨t', ht', rfl⟩ := mem_image.1 hi
      have := mem_Ico.1 ht'
      exact mem_range.2 (hT.ok _ (by have := h1 t' this.1 this.2; omega))
    · rw [card_image_of_injOn hinj]; simp
  ext m
  simp only [mem_biUnion]
  constructor
  · rintro ⟨t', ht', hm⟩
    have hN : idx t' < N := mem_range.1 (himg ▸ mem_image_of_mem idx ht')
    have := mem_Ico.1 hm
    have := hT.lo _ hN; have := hT.hi _ hN
    exact mem_Ico.2 (by omega)
  · intro hm
    have := mem_Ico.1 hm
    obtain ⟨i, hi, hmi⟩ := hT.cov m this.1 this.2
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (himg.symm ▸ mem_range.2 hi : i ∈ (Ico 1 (N + 1)).image idx)
    exact ⟨t', ht', hmi⟩

/-! ### The state -/

/-- The free boxes `S` are those of the stack. -/
def StkR : Stk → Multiset (ℝ × ℝ) → Prop
  | .nil, S => S = 0
  | .box w h e s, S => ∃ W H S', Near e w W ∧ Near e h H ∧ 0 ≤ W ∧ 0 ≤ H ∧ StkR s S' ∧ S = (W, H) ::ₘ S'

/-- Good rows. -/
def RowsOk (R : Multiset (ℝ × ℝ)) : Prop := ∀ r ∈ R, 0 < r.1 ∧ 61 / 2 ^ 48 ≤ r.2 ∧ r.2 ≤ 1 / 2 ^ 33
/-- Good ends. -/
def EndsOk (E : Multiset (ℝ × ℝ)) : Prop := ∀ e ∈ E, 0 ≤ e.2 ∧ e.2 ≤ e.1 ∧ e.2 ≤ 1 / 2 ^ 33

theorem RowsOk.add {R R'} (h : RowsOk R) (h' : RowsOk R') : RowsOk (R + R') := fun r hr => (Multiset.mem_add.1 hr).elim (h r) (h' r)
theorem EndsOk.add {R R'} (h : EndsOk R) (h' : EndsOk R') : EndsOk (R + R') := fun r hr => (Multiset.mem_add.1 hr).elim (h r) (h' r)

/-- The books: rows `Rw` (with those of earlier parts, whose load is at most `C`) and ends `E`, and what the numbers say about them. -/
def Bk (C : ℕ → ℝ) (Rw E : Multiset (ℝ × ℝ)) (A V : ℕ) (L : Ld) : Prop :=
  ∃ (R₀ R : Multiset (ℝ × ℝ)), Rw = R₀ + R ∧ RowsOk R₀ ∧ RowsOk R ∧ EndsOk E ∧
    U * (((R₀ + R).map Prod.snd).sum + (E.map Prod.fst).sum) ≤ A ∧ (∀ l, 2 ^ 15 ≤ l → widthIn R₀ l ≤ C l) ∧ LOk R L V V

/-- From the free boxes `S₀` the machine has come to the free boxes `S`, rows and ends. -/
def Inv (T : Tab) (S₀ : Multiset (ℝ × ℝ)) (C : ℕ → ℝ) (S : Multiset (ℝ × ℝ)) (t A V : ℕ) (L : Ld) : Prop :=
  1 ≤ t ∧ ∃ (Rw E : Multiset (ℝ × ℝ)) (La : Finset ℕ), Move S₀ La (S + (Rw + E)) ∧ Used T t La ∧ Bk C Rw E A V L

variable {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {C : ℕ → ℝ}

/-- New rows in the books. -/
theorem Bk.rows {Rw E Rn : Multiset (ℝ × ℝ)} {A V a v : ℕ} {L L' : Ld} (h : Bk C Rw E A V L) (hR : RowsOk Rn) (ha : U * (Rn.map Prod.snd).sum ≤ a)
    (hL : LOk Rn L' v v) : Bk C (Rw + Rn) E (A + a) (V + v) (L + L') := by
  obtain ⟨R₀, R, rfl, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨R₀, R + Rn, by abel, h3, h4.add hR, h5, ?_, h7, h8.add hL⟩
  simp only [Multiset.map_add, Multiset.sum_add] at h6 ⊢; push_cast; linarith

theorem Bk.ends {Rw E En : Multiset (ℝ × ℝ)} {A V a : ℕ} {L : Ld} (h : Bk C Rw E A V L) (hE : EndsOk En) (ha : U * (En.map Prod.fst).sum ≤ a) :
    Bk C Rw (E + En) (A + a) V L := by
  obtain ⟨R₀, R, rfl, h3, h4, h5, h6, h7⟩ := h
  refine ⟨R₀, R, rfl, h3, h4, h5.add hE, ?_, h7⟩
  simp only [Multiset.map_add, Multiset.sum_add] at h6 ⊢; push_cast; linarith

theorem Inv.move {S S' : Multiset (ℝ × ℝ)} {t A V : ℕ} {L : Ld} (h : Inv T S₀ C S t A V L) (hm : Mv S ∅ S') : Inv T S₀ C S' t A V L := by
  obtain ⟨ht, Rw, E, La, h1, h2⟩ := h
  exact ⟨ht, Rw, E, La, by simpa using h1.trans (hm _) (by simp), h2⟩

theorem Inv.lab {S S' : Multiset (ℝ × ℝ)} {t A V i : ℕ} {L : Ld} (hT : TabOk T N) (h : Inv T S₀ C S t A V L) (hi : (T.ent i).2.2 = t)
    (hm : Mv S (T.lab i) S') : Inv T S₀ C S' (t + 1) A V L := by
  obtain ⟨ht, Rw, E, La, h1, h2, h3⟩ := h
  obtain ⟨d, h2'⟩ := h2.succ hT ht hi
  exact ⟨by omega, Rw, E, _, h1.trans (hm _) d, h2', h3⟩

/-- Some of the free boxes become rows. -/
theorem Inv.rows {S Rn : Multiset (ℝ × ℝ)} {t A V a v : ℕ} {L L' : Ld}
    (h : Inv T S₀ C (S + Rn) t A V L) (hR : RowsOk Rn) (ha : U * (Rn.map Prod.snd).sum ≤ a) (hL : LOk Rn L' v v) :
    Inv T S₀ C S t (A + a) (V + v) (L + L') := by
  obtain ⟨ht, Rw, E, La, h1, h2, h3⟩ := h
  exact ⟨ht, Rw + Rn, E, La, by convert h1 using 1; abel, h2, h3.rows hR ha hL⟩

/-- Some of the free boxes become ends. -/
theorem Inv.ends {S En : Multiset (ℝ × ℝ)} {t A V a : ℕ} {L : Ld} (h : Inv T S₀ C (S + En) t A V L) (hE : EndsOk En)
    (ha : U * (En.map Prod.fst).sum ≤ a) : Inv T S₀ C S t (A + a) V L := by
  obtain ⟨ht, Rw, E, La, h1, h2, h3⟩ := h
  exact ⟨ht, Rw, E + En, La, by convert h1 using 1; abel, h2, h3.ends hE ha⟩

/-- The meaning of a state with a box in hand. -/
def Good (T : Tab) (S₀ : Multiset (ℝ × ℝ)) (C : ℕ → ℝ) (w h e : ℕ) (s : Stk) (t A V : ℕ) (tr : Tr) : Prop :=
  ∃ W H S L, TrOk tr L ∧ Near e w W ∧ Near e h H ∧ 0 ≤ W ∧ 0 ≤ H ∧ StkR s S ∧ Inv T S₀ C ((W, H) ::ₘ S) t A V L

/-- `K` accepts some state that can be reached. -/
def Reach (T : Tab) (S₀ : Multiset (ℝ × ℝ)) (C : ℕ → ℝ) (K : Mc) : Prop :=
  ∃ w h e s t A cur tp V tr, K w h e s t A cur tp V tr = true ∧ Good T S₀ C w h e s t A V tr

theorem mv_swap (a b : ℝ) : Mv {(a, b)} ∅ {(b, a)} := fun R => Move.swap a b R

theorem Good.turn {w h e : ℕ} {s : Stk} {t A V : ℕ} {tr : Tr} (g : Good T S₀ C w h e s t A V tr) : Good T S₀ C h w e s t A V tr := by
  obtain ⟨W, H, S, L, hL, h1, h2, h3, h4, h5, h6⟩ := g
  exact ⟨H, W, S, L, hL, h2, h1, h4, h3, h5, h6.move fun R => by simpa using Move.swap W H (S + R)⟩

theorem pop_sound {K : Mc} {cur tp s t A V tr S L} (hs : StkR s S) (hL : TrOk tr L) (hi : Inv T S₀ C S t A V L) (h : pop K s t A cur tp V tr = true) :
    Reach T S₀ C K := by
  cases s with
  | nil => exact absurd h (by simp [pop])
  | box w h' e s' =>
    obtain ⟨W, H, S', a1, a2, a3, a4, a5, rfl⟩ := hs
    exact ⟨w, h', e, s', t, A, cur, tp, V, tr, h, W, H, S', L, hL, a1, a2, a3, a4, a5, hi⟩

theorem TT_le {x : ℝ} {a : ℕ} (h : U * x ≤ a) (ha : a ≤ TT) : x ≤ 1 / 2 ^ 33 := by
  have h1 : (a : ℝ) ≤ TT := by exact_mod_cast ha
  have h2 : (TT : ℝ) = U * (1 / 2 ^ 33) := by norm_num [TT, U]
  exact le_of_mul_le_mul_left (by linarith) U_pos
theorem LO_le {x : ℝ} {a : ℕ} (h : (a : ℝ) ≤ U * x) (ha : LO ≤ a) : 61 / 2 ^ 48 ≤ x := by
  have h1 : (LO : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (LO : ℝ) = U * (61 / 2 ^ 48) := by norm_num [LO, U]
  exact le_of_mul_le_mul_left (by linarith) U_pos

/-- One box becomes an end. -/
theorem Inv.fin {S : Multiset (ℝ × ℝ)} {W H : ℝ} {t A V a b : ℕ} {L : Ld} (h : Inv T S₀ C ((W, H) ::ₘ S) t A V L) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H)
    (hW : U * W ≤ b) (hH : U * H ≤ a) (hb : b ≤ TT) (hba : b ≤ a) : Inv T S₀ C S t (A + a) V L := by
  have hb' : (b : ℝ) ≤ a := by exact_mod_cast hba
  rcases le_total W H with k | k
  · have h' : Inv T S₀ C (S + {(H, W)}) t A V L := h.move fun R => by
      rw [Multiset.cons_add, add_assoc, Multiset.singleton_add, Multiset.add_cons]; exact Move.swap W H (S + R)
    refine h'.ends (fun e he => ?_) ?_
    · rw [Multiset.mem_singleton.1 he]; exact ⟨hW0, k, TT_le hW hb⟩
    · simpa using hH
  · have h' : Inv T S₀ C (S + {(W, H)}) t A V L := by rwa [add_comm, Multiset.singleton_add]
    refine h'.ends (fun e he => ?_) ?_
    · rw [Multiset.mem_singleton.1 he]; exact ⟨hH0, k, k.trans (TT_le hW hb)⟩
    · simpa using hW.trans hb'

theorem fin_sound {K : Mc} {cur tp w h e s t A V tr} (g : Good T S₀ C w h e s t A V tr) (hc : fin K w h e s t A cur tp V tr = true) :
    Reach T S₀ C K := by
  unfold fin fin1 at hc
  simp only [n_add] at hc
  rw [br_eq] at hc
  split_ifs at hc with hle
  · obtain ⟨W, H, S, L, hL, h1, h2, h3, h4, h5, h6⟩ := g
    rw [br_and] at hc
    have hle := ble_iff.1 hle
    exact pop_sound h5 hL (h6.fin h3 h4 (by have := h1.hi; push_cast; exact this) (by have := h2.hi; push_cast; exact this) (ble_iff.1 hc.1) (by omega)) hc.2
  · obtain ⟨H, W, S, L, hL, h2, h1, h4, h3, h5, h6⟩ := g.turn
    rw [br_and] at hc
    rw [ble_iff] at hle
    exact pop_sound h5 hL (h6.fin h4 h3 (by have := h2.hi; push_cast; exact this) (by have := h1.hi; push_cast; exact this) (ble_iff.1 hc.1) (by omega)) hc.2

theorem cut_sound {K : Mc} {x cur tp w h e s t A V tr} (g : Good T S₀ C w h e s t A V tr) (hc : cut K w h e s t A V tr cur tp x = true) :
    Reach T S₀ C K := by
  obtain ⟨W, H, S, L, hL, h1, h2, h3, h4, h5, h6⟩ := g
  unfold cut at hc
  simp only [n_add, n_sub] at hc
  rw [br_and, ble_iff] at hc
  obtain ⟨hx, hc⟩ := hc
  have hx0 : (0 : ℝ) ≤ x / U := div_nonneg (Nat.cast_nonneg x) U_pos.le
  have hxe : ((x + e : ℕ) : ℝ) ≤ w := by exact_mod_cast hx
  have hxW : (x : ℝ) / U ≤ W := by
    rw [div_le_iff₀ U_pos]; have := h1.lo; push_cast at hxe; linarith
  refine ⟨_, _, _, _, _, _, _, _, _, _, hc, x / U, H, (W - x / U, H) ::ₘ S, L, hL, (Near.exact x).mono (Nat.zero_le e), h2, hx0, h4,
    ⟨W - x / U, H, S, ?_, h2, by linarith, h4, h5, rfl⟩, h6.move fun R => by simpa using Move.cutW hx0 hxW (S + R)⟩
  have := h1.sub (Near.exact x) (by omega : x ≤ w)
  simpa using this

/-! ### Cutting into rows -/

/-- The box is cut into `q` rows of the height `W / q`. -/
theorem mv_dump (W H : ℝ) (hW : 0 ≤ W) (q : ℕ) (hq : 1 ≤ q) : Mv {(W, H)} ∅ (fams q (fun _ => H) (fun _ => W / q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have key : ∀ k : ℕ, k ≤ q → Mv {(W, H)} ∅ ({(W - k * (W / q), H)} + fams k (fun _ => H) (fun _ => W / q)) := by
    intro k
    induction k with
    | zero => intro _; simpa using Mv.refl _
    | succ k ih =>
      intro hk R
      have h1 := ih (by omega) R
      have h0 : 0 ≤ W / q := by positivity
      have h2 : W / q ≤ W - k * (W / q) := by
        have : ((k : ℝ) + 1) * (W / q) ≤ q * (W / q) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h0
        rw [mul_div_cancel₀ _ hq0.ne'] at this; linarith
      have h3 := Move.cutW (H := H) h0 h2 (fams k (fun _ => H) (fun _ => W / q) + R)
      have h4 := Move.swap (W / q) H ((W - k * (W / q) - W / q, H) ::ₘ (fams k (fun _ => H) (fun _ => W / q) + R))
      have h5 := (by simpa [Multiset.singleton_add, add_assoc] using h1 : Move ((W, H) ::ₘ R) ∅ _)
      have h6 := (h5.trans h3 (by simp)).trans h4 (by simp)
      rw [fams_succ]
      have e : W - ((k + 1 : ℕ) : ℝ) * (W / q) = W - k * (W / q) - W / q := by push_cast; ring
      rw [e]
      convert h6 using 1
      · simp [Multiset.singleton_add]
      · simp
      · rw [← Multiset.singleton_add (H, W / q), ← Multiset.singleton_add (W - k * (W / q) - W / q, H)]; abel
  intro R
  have h1 := key q le_rfl R
  rw [mul_div_cancel₀ _ hq0.ne', sub_self] at h1
  have h2 := Move.drop (W := 0) (H := H) (zero_mul H) (fams q (fun _ => H) (fun _ => W / q) + R)
  have h3 := h1.trans (by simpa [Multiset.singleton_add, add_assoc] using h2) (by simp)
  simpa using h3

theorem fams_const_sum (k : ℕ) (W : ℕ → ℝ) (x : ℝ) : ((fams k W fun _ => x).map Prod.snd).sum = k * x := by
  simp [fams]

theorem P52_eq : (U : ℝ) = P44 * P52 := by norm_num [U, P44, P52]
theorem P52_pos : (0 : ℝ) < P52 := by norm_num [P52]

/-- `x / d + 1` is above the true quotient. -/
theorem lt_div_succ (x d : ℕ) (hd : 0 < d) : (x : ℝ) / d < ((x / d + 1 : ℕ) : ℝ) := by
  rw [div_lt_iff₀ (by exact_mod_cast hd), mul_comm]; exact_mod_cast Nat.lt_mul_div_succ x hd

theorem dump_sound {K : Mc} {q cur tp w h e s t A V tr} (g : Good T S₀ C w h e s t A V tr) (hc : dump K q w h e s t A cur tp V tr = true) :
    Reach T S₀ C K := by
  obtain ⟨W, H, S, L, hL, h1, h2, h3, h4, h5, h6⟩ := g
  unfold dump at hc
  obtain ⟨x, cur', tp', hc⟩ := rd_sound hc
  obtain ⟨J, J₁, hc, j1, j2⟩ := bin_sound hc
  unfold dump1 at hc
  simp only [n_add, n_sub, n_div, n_mul, n_succ] at hc
  rw [br_and, br_and, ble_iff, ble_iff] at hc
  obtain ⟨c1, c2, hc⟩ := hc
  have hlo1 : 1 ≤ (w - e) / q := le_trans (by norm_num [LO]) c1
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hlo1
    · exact h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  -- the height of the rows
  have b1 : (((w - e) / q : ℕ) : ℝ) ≤ U * (W / q) := by
    have a1 : (((w - e) / q : ℕ) : ℝ) ≤ ((w - e : ℕ) : ℝ) / q := Nat.cast_div_le
    have a2 : ((w - e : ℕ) : ℝ) ≤ U * W := by
      have hle : e ≤ w := by
        by_contra hh
        rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div] at hlo1; omega
      rw [Nat.cast_sub hle]; exact h1.lo
    rw [← mul_div_assoc]; exact a1.trans (div_le_div_of_nonneg_right a2 hq0.le)
  have b2 : U * (W / q) ≤ (((w + e) / q + 1 : ℕ) : ℝ) := by
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right ?_ hq0.le).trans (lt_div_succ (w + e) q hq).le
    have := h1.hi; push_cast; exact this
  have hv : (q : ℝ) * H ≤ ((q * (h + e) / P52 + 1 : ℕ) : ℝ) / P44 := by
    rw [le_div_iff₀ P44_pos]
    refine le_trans ?_ (lt_div_succ (q * (h + e)) P52 (by norm_num [P52])).le
    rw [le_div_iff₀ P52_pos]
    have := mul_le_mul_of_nonneg_left h2.hi hq0.le
    push_cast
    calc (q : ℝ) * H * P44 * P52 = q * (U * H) := by rw [P52_eq]; ring
      _ ≤ _ := this
  generalize q * (h + e) / P52 + 1 = v at hc hv
  have hc' : fml ((w - e) / q) ((w + e) / q + 1) tr J J₁ v (v + 0 * Y ^ 64) (pop K s t (A + (w + e)) cur' tp' (V + v)) = true := by rw [← ch_eq]; exact hc
  obtain ⟨hb, tr', hc, hL'⟩ := fml_sound j1 j2 hL hc'
  have hb := hb _ b1 b2
  have hJ : J₁ ≤ J - 1 + 1 := by
    by_contra hc
    have := b_anti (show 1 ≤ J - 1 + 1 by omega) (show J - 1 + 1 ≤ J₁ by omega)
    linarith
  have hL1 : LOk (fams q (fun _ => H) (fun _ => W / q)) (famL J₁ (J - 1) v 0) v v := by
    refine LOk.mono (LOk.fam (w := q * H) (d := 0) hJ ?_ hv (by simp)) (fun _ => le_rfl) le_rfl (Nat.zero_le _)
    refine (Acc.short h4 (fun _ _ => le_rfl) fun _ _ => hb).mono (fun j _ => ?_) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    split_ifs <;> exact le_rfl
  have h6' : Inv T S₀ C (S + fams q (fun _ => H) (fun _ => W / q)) t A V L := h6.move fun R => by
    have := mv_dump W H h3 q hq (S + R)
    convert this using 1
    · simp [Multiset.singleton_add]
    · abel
  have hsum : U * ((fams q (fun _ => H) (fun _ => W / q)).map Prod.snd).sum ≤ ((w + e : ℕ) : ℝ) := by
    rw [fams_const_sum, mul_div_cancel₀ _ hq0.ne']; have := h1.hi; push_cast; exact this
  rcases h4.eq_or_lt with h0 | h0
  · -- a box without area: nothing is counted
    subst h0
    have h7 : Inv T S₀ C (S + 0) t A V L := h6.move fun R => by simpa using Move.drop (mul_zero W) (S + R)
    have hw0 : ∀ l, widthIn 0 l ≤ widthIn (fams q (fun _ => (0 : ℝ)) (fun _ => W / q)) l := fun l => by
      rw [widthIn_zero, fams, widthIn_family]; simp
    exact pop_sound h5 hL' (h7.rows (a := w + e) (Rn := 0) (fun r hr => absurd hr (Multiset.notMem_zero r)) (by simp; positivity) (hL1.mono hw0 le_rfl le_rfl)) hc
  · exact pop_sound h5 hL' (h6'.rows (fun r hr => by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hr
      exact ⟨h0, LO_le b1 c1, TT_le b2 c2⟩) hsum hL1) hc

theorem tail_sound {K : Mc} {tl cur tp w h e s t A V tr} (g : Good T S₀ C w h e s t A V tr) (hc : tail K tl w h e s t A cur tp V tr = true) :
    Reach T S₀ C K := by
  unfold tail at hc
  rw [br_eq, br_eq] at hc
  split_ifs at hc
  · exact ⟨_, _, _, _, _, _, _, _, _, _, hc, g⟩
  · exact fin_sound g hc
  · exact dump_sound g hc

end MeirMoser.Check
