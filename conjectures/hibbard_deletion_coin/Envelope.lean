import conjectures.hibbard_deletion_coin.PairRun
import conjectures.hibbard_deletion_coin.SparseSum

/-! Two pairs, one for each side, enclose an old stamp for as long as there is one. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The pair on the side `e` of the stamp at `W`. -/
def Side (e : Bool) (c : Fin n → Fin M) (b : Fin n → ℕ) (W : Fin n) (s : Fin 2 → Walker) : Prop :=
  ∃ u v, At c u (s 0) ∧ At c v (s 1) ∧ KK e (ky c) u < KK e (ky c) v ∧
    KK e (ky c) W ≤ KK e (ky c) u ∧
    ∀ x, KK e (ky c) u < KK e (ky c) x → KK e (ky c) x < KK e (ky c) v → b W < b x

/-- An outer walker has left the line, or there is a stamp below `r` between the pairs. -/
def Env (r : ℕ) (c : Fin n → Fin M) (b : Fin n → ℕ) (s : Bool → Fin 2 → Walker) : Prop :=
  Past n M false (s false 1) ∨ Past n M true (s true 1) ∨ ∃ W, b W < r ∧ ∀ e, Side e c b W (s e)

/-- The move of the pair in one update. -/
def pmove (e : Bool) (c : Fin n → Fin M) (p : Fin n × Bool × Fin M) (s : Fin 2 → Walker) :
    Fin 2 → Walker :=
  stt true (outR n M) 0 1 e p.1 (p.2.1 == e) (next c p.1 e) (next c p.1 (!e))
    (dist c (s 1).loc (sg e) (n * M) 1) s

lemma ky_up {c : Fin n → Fin M} {j x : Fin n} (y : Fin M) (h : x ≠ j) :
    ky (update c j y) x = ky c x := by unfold ky; rw [update_of_ne h]

lemma jump_side (e : Bool) {c : Fin n → ℕ} {b : Fin n → ℕ} {j : Fin n} (d : Bool) {W W' : Fin n} :
    Jump (KK e c) b j (d == e) W W' ↔ (W ≠ j ∧ W' = W) ∨
      (W = j ∧ IsNb d c j W' ∧ ∃ u, IsNb (!d) c j u ∧ b j < b u) ∨
      (W = j ∧ IsNb (!d) c j W' ∧ b W' ≤ b j) := by
  have h : ((!d) == e) = !(d == e) := by cases d <;> cases e <;> rfl
  unfold Jump
  simp only [nb_KK d e, nb_KK (!d) e, h]

lemma Past.step {e : Bool} {s : Fin 2 → Walker} (h : Past n M e (s 1)) (c : Fin n → Fin M)
    (p : Fin n × Bool × Fin M) : Past n M e (pmove e c p s 1) := by
  unfold pmove
  rcases stt_cases true (outR n M) (0 : Fin 2) 1 e p.1 (p.2.1 == e) (next c p.1 e) (next c p.1 (!e))
    (dist c (s 1).loc (sg e) (n * M) 1) s 1 with
    ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, -, -, -, -, h1⟩ <;> rw [h1]
  all_goals first | exact h | exact h.go _ _

lemma Side.step (hn : 2 ≤ n) {e : Bool} {c : Fin n → Fin M} {b : Fin n → ℕ} {W W' : Fin n}
    {s : Fin 2 → Walker} (h : Side e c b W s) {θ : ℕ} (p : Fin n × Bool × Fin M)
    (hp : ∃ x, KK e (ky c) x < KK e (ky c) W) (hJ : Jump (KK e (ky c)) b p.1 (p.2.1 == e) W W')
    (hW : W' ≠ p.1) (hθ : b W < θ) (hb : bstepT θ (ky c) b p.1 p.2.1 W' ≤ b W) :
    Past n M e (pmove e c p s 1) ∨
      Side e (update c p.1 p.2.2) (bstepT θ (ky c) b p.1 p.2.1) W' (pmove e c p s) := by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨x, hx⟩ := hp
  rcases stt_slots hn h1 h2 h3 ⟨x, by omega⟩ p.1 (p.2.1 == e) with h6 | ⟨u', v', g1, g2, g3⟩
  · exact Or.inl h6
  right
  obtain ⟨g4, g5, -⟩ := g3.order (KK_inj (ky_inj c)) h3 h4 h5 hJ
  have hK' : ∀ x, x ≠ p.1 → KK e (ky (update c p.1 p.2.2)) x = KK e (ky c) x := by
    intro x hx; unfold KK; rw [ky_up _ hx]
  obtain ⟨f1, f2, f3⟩ := g3.env (KK_inj (ky_inj c)) (b' := bstepT θ (ky c) b p.1 p.2.1) (θ := θ) hK'
    (by unfold bstepT; simp) (by
      intro x hx
      unfold bstepT
      rw [ite_eq_right hx]
      split_ifs with hh
      · exact Or.inr ⟨(nb_KK _ _ _ _ _).1 hh.1, rfl⟩
      · exact Or.inl rfl) h3 h4 hW hθ h5 hJ hb
  refine ⟨u', v', ?_, ?_, f1, f2, f3⟩
  · unfold At; rw [ky_up _ g4]; exact g1
  · unfold At; rw [ky_up _ g5]; exact g2

lemma Env.step (hn : 2 ≤ n) {r θ : ℕ} (hθ : r ≤ θ) {c : Fin n → Fin M} {b : Fin n → ℕ}
    {s : Bool → Fin 2 → Walker} (h : Env r c b s) (p : Fin n × Bool × Fin M) :
    Env r (update c p.1 p.2.2) (bstepT θ (ky c) b p.1 p.2.1) fun e => pmove e c p (s e) := by
  rcases h with h | h | ⟨W, hW, h⟩
  · exact Or.inl (h.step c p)
  · exact Or.inr (Or.inl (h.step c p))
  have key : ∀ e, ∃ x, KK e (ky c) W < KK e (ky c) x := by
    intro e
    obtain ⟨u, v, -, -, h3, h4, -⟩ := h e
    exact ⟨v, by omega⟩
  have hsw : ∀ e x, KK e (ky c) x = -KK (!e) (ky c) x := by
    intro e x; unfold KK; cases e <;> simp
  have key' : ∀ e, ∃ x, KK e (ky c) x < KK e (ky c) W := by
    intro e
    obtain ⟨x, hx⟩ := key (!e)
    refine ⟨x, ?_⟩
    rw [hsw e x, hsw e W]; omega
  obtain ⟨W', w1, w2, w3⟩ := exists_jump (K := KK true (ky c)) (b := b)
    (b' := bstepT θ (ky c) b p.1 p.2.1) (j := p.1) (t := p.2.1 == true) (by
      intro x hx; unfold bstepT; rw [ite_eq_right hx]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl) (by
      intro x u hx hu hbu
      have e1 : (!(p.2.1 == true)) = ((!p.2.1) == true) := by cases p.2.1 <;> rfl
      rw [e1] at hu
      have hx' := (nb_KK _ _ _ _ _).2 hx
      have hu' := (nb_KK _ _ _ _ _).2 hu
      unfold bstepT
      rw [ite_eq_right hx.ne, ite_eq_left ⟨hx', u, hu', hbu⟩]
      exact min_le_right _ _) (key' true) (key true)
  have w4 : ∀ e, Jump (KK e (ky c)) b p.1 (p.2.1 == e) W W' := fun e =>
    (jump_side e p.2.1).2 ((jump_side true p.2.1).1 w3)
  have w5 : ∀ e, _ := fun e => (h e).step hn (θ := θ) p (key' e) (w4 e) w1 (by omega) w2
  rcases w5 false with g1 | g1
  · exact Or.inl g1
  rcases w5 true with g2 | g2
  · exact Or.inr (Or.inl g2)
  · refine Or.inr (Or.inr ⟨W', by omega, fun e => ?_⟩)
    cases e
    · exact g1
    · exact g2

lemma Env.run (hn : 2 ≤ n) {r : ℕ} (l : List (Fin n × Bool × Fin M)) :
    ∀ {θ : ℕ} {c : Fin n → Fin M} {b : Fin n → ℕ} {s : Bool → Fin 2 → Walker}, r ≤ θ →
      Env r c b s → Env r (crun c l) (brunT θ (ky c) b (l.map gk))
        fun e => srun (outR n M) 0 1 e c (s e) l := by
  induction l with
  | nil => intro θ c b s _ h; exact h
  | cons p l ih =>
    intro θ c b s hθ h
    simp only [List.map_cons, brunT, crun, srun, ← ky_update]
    exact ih (by omega) (h.step hn hθ p)

/-- At the end: no key without an old stamp on both sides of the line. -/
lemma Env.away {r : ℕ} {c : Fin n → Fin M} {b : Fin n → ℕ} {s : Bool → Fin 2 → Walker}
    (h : Env r c b s) {i v : Fin n}
    (hiv : ∀ x, ky c i ≤ ky c x → ky c x ≤ ky c v → r ≤ b x) :
    (s false 1).rest < ky c i ∨ (ky c v : ℤ) < (s true 1).rest := by
  rcases h with h | h | ⟨W, hW, h⟩
  · left; have := h.2; simp only [Bool.false_eq_true, ite_false] at this; omega
  · right; have := h.2; simp only [ite_true] at this; have := ky_lt c v; omega
  · obtain ⟨u, v1, -, h2, h3, h4, -⟩ := h false
    obtain ⟨u', v1', -, g2, g3, g4, -⟩ := h true
    rw [h2.2.2, g2.2.2]
    unfold KK at h3 h4 g3 g4
    simp only [Bool.false_eq_true, ite_false, ite_true] at h3 h4 g3 g4
    by_contra h5
    push Not at h5
    have := hiv W (by omega) (by omega)
    omega

/-- The first key of `O` after `p` on the side `b`. -/
lemma distB_first {O : Finset (Fin n)} (hO : O.Nonempty) (c : Fin n → Fin M) (p : ℤ) (b : Bool) :
    let d := distB O c p (sg b) (n * M) 1
    1 ≤ d ∧ slot n (p + sg b * d) ∈ O ∧ c (slot n (p + sg b * d)) = lev n M (p + sg b * d) ∧
      ∀ y : ℕ, 1 ≤ y → y < d → slot n (p + sg b * y) ∈ O →
        c (slot n (p + sg b * y)) ≠ lev n M (p + sg b * y) := by
  intro d
  have hs : ∀ k : ℕ, ∀ z : ℕ, z ≤ distB O c p (sg b) k z ∧
      (∀ y : ℕ, z ≤ y → y < distB O c p (sg b) k z → ¬ (slot n (p + sg b * y) ∈ O ∧
        c (slot n (p + sg b * y)) = lev n M (p + sg b * y))) ∧
      (distB O c p (sg b) k z < z + k → slot n (p + sg b * distB O c p (sg b) k z) ∈ O ∧
        c (slot n (p + sg b * distB O c p (sg b) k z)) =
          lev n M (p + sg b * distB O c p (sg b) k z)) := by
    intro k
    induction k with
    | zero => intro z; exact ⟨le_rfl, fun y h1 h2 => absurd h2 (by simp only [distB]; omega),
        fun h => absurd h (by simp only [distB]; omega)⟩
    | succ k ih =>
      intro z
      rw [distB]
      split_ifs with h
      · exact ⟨le_rfl, fun y h1 h2 => absurd h2 (by omega), fun _ => h⟩
      · obtain ⟨h1, h2, h3⟩ := ih (z + 1)
        refine ⟨by omega, fun y hy hy' => ?_, fun h' => h3 (by omega)⟩
        rcases hy.eq_or_lt with rfl | hy
        · exact h
        · exact h2 y hy hy'
  obtain ⟨h1, h2, h3⟩ := hs (n * M) 1
  obtain ⟨o, ho⟩ := hO
  have hN := nM_pos (n := n) (M := M)
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y : ℕ, 1 ≤ y ∧ y ≤ n * M ∧ slot n (p + sg b * y) = o ∧
      lev n M (p + sg b * y) = c o := by
    by_cases h : o = slot n p ∧ c o = lev n M p
    · refine ⟨n * M, by zify; omega, le_rfl, ?_, ?_⟩
      · rw [h.1]
        have : p + sg b * ((n * M : ℕ) : ℤ) = p + n * M * sg b := by push_cast; ring
        rw [this, slot_add_mul]
      · rw [h.2]
        have : p + sg b * ((n * M : ℕ) : ℤ) = p + n * M * sg b := by push_cast; ring
        rw [this, lev_add_mul]
    · obtain ⟨y, y1, y2, y3, y4⟩ := exists_step p b o (c o) h
      exact ⟨y, y1, y2.le, y3, y4⟩
  have h5 : d ≤ y := by
    by_contra h
    exact h2 y y1 (by omega) ⟨by rw [y3]; exact ho, by rw [y3, y4]⟩
  obtain ⟨g1, g2⟩ := h3 (by omega)
  exact ⟨h1, g1, g2, fun y hy hy' h h' => h2 y hy hy' ⟨h, h'⟩⟩

/-- The start: the pairs of the first old stamp after `z`. -/
lemma Env.start {O : Finset (Fin n)} (hO : O.Nonempty) (c : Fin n → Fin M) {b : Fin n → ℕ} {r : ℕ}
    (hb : ∀ x, x ∈ O ↔ b x < r) {z : ℤ} (hz : 0 ≤ z) :
    Env r c b fun e => pairB O (outR n M) e c z := by
  obtain ⟨h1, h2, h3, h4⟩ := distB_first hO c (z - 1) true
  set U := firstB O c z with hU
  have hU' : U = z - 1 + sg true * distB O c (z - 1) (sg true) (n * M) 1 := by
    rw [hU]; unfold firstB; simp [sg]
  rw [← hU'] at h2 h3
  have hU0 : 0 ≤ U := by rw [hU']; simp only [sg, ite_true] at h1 ⊢; omega
  have e1 : ∀ e, pairB O (outR n M) e c z 1 =
      mk (outR n M) (U + sg e * distB O c U (sg e) (n * M) 1) := fun e => rfl
  have e0 : ∀ e, pairB O (outR n M) e c z 0 = mk (outR n M) U := fun e => rfl
  have at_mk : ∀ q : ℤ, 0 ≤ q → q < n * M → c (slot n q) = lev n M q →
      At c (slot n q) (mk (outR n M) q) := by
    intro q q0 q1 q2
    have q3 := eq_ky q0 q1 q2
    refine ⟨?_, q3, q3⟩
    have := (outR_iff (n := n) (M := M) q).2 ⟨q0, q1⟩
    simp [mk, this]
  have hdie : ∀ e, ¬ (0 ≤ U + sg e * distB O c U (sg e) (n * M) 1 ∧
      U + sg e * distB O c U (sg e) (n * M) 1 < n * M) → (e = true ∨ U < n * M) →
      Past n M e (pairB O (outR n M) e c z 1) := by
    intro e he hor
    rw [e1]
    refine ⟨?_, ?_⟩
    · have : outR n M (U + sg e * distB O c U (sg e) (n * M) 1) = true := by
        by_contra h7
        exact he ((outR_iff _).1 (by simpa using h7))
      simp [mk, this]
    · unfold mk
      cases e
      · simp only [sg, Bool.false_eq_true, ite_false, false_or] at he hor ⊢; omega
      · simp only [sg, ite_true] at he ⊢; omega
  by_cases hU1 : U < n * M
  swap
  · refine Or.inr (Or.inl (hdie true ?_ (Or.inl rfl)))
    simp only [sg, ite_true]; omega
  by_cases hL : 0 ≤ U + sg false * distB O c U (sg false) (n * M) 1 ∧
      U + sg false * distB O c U (sg false) (n * M) 1 < n * M
  swap
  · exact Or.inl (hdie false hL (Or.inr hU1))
  by_cases hR : 0 ≤ U + sg true * distB O c U (sg true) (n * M) 1 ∧
      U + sg true * distB O c U (sg true) (n * M) 1 < n * M
  swap
  · exact Or.inr (Or.inl (hdie true hR (Or.inr hU1)))
  refine Or.inr (Or.inr ⟨slot n U, (hb _).1 h2, fun e => ?_⟩)
  have hUk := eq_ky hU0 hU1 h3
  obtain ⟨g1, g2, g3, g4⟩ := distB_first hO c U e
  set d := distB O c U (sg e) (n * M) 1 with hd
  have hV : 0 ≤ U + sg e * d ∧ U + sg e * d < n * M := by
    cases e
    · exact hL
    · exact hR
  have hVk := eq_ky hV.1 hV.2 g3
  have hKU : KK e (ky c) (slot n U) = sg e * U := by
    unfold KK; rw [← hUk]; cases e <;> simp [sg]
  have hKV : KK e (ky c) (slot n (U + sg e * d)) = sg e * U + d := by
    unfold KK; rw [← hVk]; cases e <;> simp [sg, add_comm]
  refine ⟨slot n U, slot n (U + sg e * d), ?_, ?_, ?_, le_rfl, ?_⟩
  · change At c _ (pairB O (outR n M) e c z 0); rw [e0]; exact at_mk U hU0 hU1 h3
  · change At c _ (pairB O (outR n M) e c z 1); rw [e1]; exact at_mk _ hV.1 hV.2 g3
  · rw [hKU, hKV]; omega
  · intro x hx1 hx2
    rw [hKU] at hx1
    rw [hKV] at hx2
    have hx : ¬ x ∈ O := by
      intro hx
      have h5 : U + sg e * ((KK e (ky c) x - sg e * U).toNat : ℤ) = ky c x := by
        rw [Int.toNat_of_nonneg (by omega)]
        unfold KK; cases e <;> simp [sg]
      refine g4 (KK e (ky c) x - sg e * U).toNat (by omega) (by omega) ?_ ?_
      · rw [h5, slot_ky]; exact hx
      · rw [h5, slot_ky, lev_ky]
    have h6 := (hb (slot n U)).1 h2
    have h7 := mt (hb x).2 hx
    omega

end Coin
