import conjectures.dudeney_round_table.Count

/-! Two fixed-point-free involutions that connect everything give one round table. -/

namespace DudeneyRoundTable

/-- `F` and `M` together connect all of `X`. -/
def Conn {X : Type} (F M : X → X) : Prop :=
  ∀ r : X → X → Prop, Equivalence r → (∀ v, r v (F v)) → (∀ v, r v (M v)) → ∀ v w, r v w

theorem Conn.closed {X : Type} {F M : X → X} (h : Conn F M) (hF : ∀ v, F (F v) = v) (hM : ∀ v, M (M v) = v)
    (s : Set X) {x : X} (hx : x ∈ s) (h1 : ∀ v ∈ s, F v ∈ s) (h2 : ∀ v ∈ s, M v ∈ s) (v : X) : v ∈ s := by
  have := h (fun a b => a ∈ s ↔ b ∈ s) ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    (fun v => ⟨h1 v, fun hv => by simpa [hF] using h1 _ hv⟩)
    (fun v => ⟨h2 v, fun hv => by simpa [hM] using h2 _ hv⟩) x v
  exact this.1 hx

section
variable {X : Type} (F M : X → X) (x₀ : X)

/-- Walk from `x₀`: first `F`, then `M`, then `F`, ... -/
def walk (j : ℕ) : X := if j % 2 = 0 then (M ∘ F)^[j / 2] x₀ else F ((M ∘ F)^[j / 2] x₀)

theorem walk_even (i : ℕ) : walk F M x₀ (2 * i) = (M ∘ F)^[i] x₀ := by
  simp [walk]

theorem walk_odd (i : ℕ) : walk F M x₀ (2 * i + 1) = F ((M ∘ F)^[i] x₀) := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [walk, this]

theorem walk_F (i : ℕ) : walk F M x₀ (2 * i + 1) = F (walk F M x₀ (2 * i)) := by
  rw [walk_odd, walk_even]

theorem walk_M (i : ℕ) : walk F M x₀ (2 * i + 2) = M (walk F M x₀ (2 * i + 1)) := by
  rw [walk_odd, show 2 * i + 2 = 2 * (i + 1) by ring, walk_even, Function.iterate_succ_apply']
  rfl

variable {F M x₀}

theorem iter_F (hF : ∀ v, F (F v) = v) (hM : ∀ v, M (M v) = v) (i : ℕ) :
    (M ∘ F)^[i] (F ((M ∘ F)^[i] x₀)) = F x₀ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (f := M ∘ F) (n := i) (x := x₀)]
    simp only [Function.comp_apply, hF, hM]
    exact ih

/-- The walk never comes back on the wrong foot. -/
theorem iter_ne (hF : ∀ v, F (F v) = v) (hM : ∀ v, M (M v) = v) (fF : ∀ v, F v ≠ v) (fM : ∀ v, M v ≠ v)
    (l : ℕ) : ∀ x, (M ∘ F)^[l] x ≠ F x := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro x h
    match l, ih, h with
    | 0, _, h => exact fF x h.symm
    | 1, _, h =>
      simp only [Function.iterate_one, Function.comp_apply] at h
      exact fM _ h
    | l + 2, ih, h =>
      refine ih l (by omega) (M (F x)) ?_
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
      simp only [Function.comp_apply] at h ⊢
      have := congrArg F (congrArg M h)
      rw [hM, hF] at this
      exact this

theorem walk_main [Fintype X] {k : ℕ} (hF : ∀ v, F (F v) = v) (hM : ∀ v, M (M v) = v)
    (fF : ∀ v, F v ≠ v) (fM : ∀ v, M v ≠ v) (hc : Conn F M) (hk : Fintype.card X = 2 * k) (x₀ : X) :
    (∀ i < 2 * k, ∀ j < 2 * k, walk F M x₀ i = walk F M x₀ j → i = j) ∧ (M ∘ F)^[k] x₀ = x₀ := by
  classical
  let g : X → X := M ∘ F
  have hg : Function.Injective g := fun a b h => by
    have := congrArg F (congrArg M h)
    simpa [g, hF, hM] using this
  have hper : x₀ ∈ Function.periodicPts g := by
    have := Function.Injective.mem_periodicPts hg x₀
    exact this
  set p := Function.minimalPeriod g x₀ with hp
  have p0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hgp : g^[p] x₀ = x₀ := Function.iterate_minimalPeriod
  have ginj : ∀ i < p, ∀ j < p, g^[i] x₀ = g^[j] x₀ → i = j := by
    intro i hi j hj h
    exact (Function.iterate_injOn_Iio_minimalPeriod (f := g) (x := x₀)) hi hj h
  have cross : ∀ i j, g^[i] x₀ ≠ F (g^[j] x₀) := by
    intro i j h
    have h1 := iter_F (x₀ := x₀) hF hM j
    have h2 : g^[j] (g^[i] x₀) = F x₀ := by rw [h]; exact h1
    rw [← Function.iterate_add_apply] at h2
    exact iter_ne hF hM fF fM _ _ h2
  let b : Fin p × Bool → X := fun q => if q.2 then g^[q.1] x₀ else F (g^[q.1] x₀)
  have binj : Function.Injective b := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    cases s <;> cases t <;> simp only [b, ite_true, ite_false, Bool.false_eq_true] at h
    · have := congrArg F h
      rw [hF, hF] at this
      simp [Fin.ext_iff, ginj i i.2 j j.2 this]
    · exact absurd h.symm (cross _ _)
    · exact absurd h (cross _ _)
    · simp [Fin.ext_iff, ginj i i.2 j j.2 h]
  have bsurj : Function.Surjective b := by
    have mem : ∀ i, g^[i] x₀ ∈ Set.range b := fun i =>
      ⟨(⟨i % p, Nat.mod_lt _ p0⟩, true), by simp [b, hp, Function.iterate_mod_minimalPeriod_eq]⟩
    have mem' : ∀ i, F (g^[i] x₀) ∈ Set.range b := fun i =>
      ⟨(⟨i % p, Nat.mod_lt _ p0⟩, false), by simp [b, hp, Function.iterate_mod_minimalPeriod_eq]⟩
    have pre : ∀ i, ∃ j, g^[j + 1] x₀ = g^[i] x₀ := fun i => ⟨i + p - 1, by
      rw [show i + p - 1 + 1 = i + p by omega, Function.iterate_add_apply, hgp]⟩
    refine hc.closed hF hM (Set.range b) (x := x₀) (mem 0) ?_ ?_
    · rintro _ ⟨⟨i, s⟩, rfl⟩
      cases s
      · simpa [b, hF] using mem i
      · simpa [b] using mem' i
    · rintro _ ⟨⟨i, s⟩, rfl⟩
      cases s
      · have := mem (i + 1)
        rw [Function.iterate_succ_apply'] at this
        simpa [b, g] using this
      · obtain ⟨j, hj⟩ := pre i
        have : M (g^[i] x₀) = F (g^[j] x₀) := by
          rw [← hj, Function.iterate_succ_apply']
          simp [g, hM]
        simpa [b, this] using mem' j
  have hcard := Fintype.card_of_bijective ⟨binj, bsurj⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hk] at hcard
  have hpk : p = k := by omega
  refine ⟨?_, by rw [← hpk]; exact hgp⟩
  intro i hi j hj h
  obtain ⟨a, ha⟩ := Nat.even_or_odd' i
  obtain ⟨c, hc'⟩ := Nat.even_or_odd' j
  rcases ha with rfl | rfl <;> rcases hc' with rfl | rfl
  · rw [walk_even, walk_even] at h
    rw [ginj a (by omega) c (by omega) h]
  · rw [walk_even, walk_odd] at h
    exact absurd h (cross _ _)
  · rw [walk_even, walk_odd] at h
    exact absurd h.symm (cross _ _)
  · rw [walk_odd, walk_odd] at h
    have := congrArg F h
    rw [hF, hF] at this
    rw [ginj a (by omega) c (by omega) this]

/-- A periodic sequence without repetitions is a round table. -/
theorem seat_of_seq [Fintype X] {n : ℕ} (hn : 0 < n) (hX : Fintype.card X = n) (c : ℕ → X)
    (hper : ∀ j, c (j + n) = c j) (hinj : ∀ i < n, ∀ j < n, c i = c j → i = j) :
    ∃ s : ZMod n ≃ X, ∀ j : ℕ, s (j : ZMod n) = c j := by
  have : NeZero n := ⟨by omega⟩
  let f : ZMod n → X := fun i => c i.val
  have hf : Function.Injective f := fun i j h =>
    ZMod.val_injective n (hinj _ (ZMod.val_lt i) _ (ZMod.val_lt j) h)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [ZMod.card, hX]⟩
  refine ⟨Equiv.ofBijective f hb, fun j => ?_⟩
  have hp : ∀ j q, c (j + n * q) = c j := by
    intro j q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  simp only [Equiv.ofBijective_apply, f, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div j n]
  rw [hp]

theorem sits_of_seq {n : ℕ} {s : ZMod n ≃ X} {c : ℕ → X} (h : ∀ j : ℕ, s (j : ZMod n) = c j) (j : ℕ) :
    SitsBetween s (c j) (c (j + 1)) (c (j + 2)) := by
  refine ⟨((j + 1 : ℕ) : ZMod n), h _, Or.inl ⟨?_, ?_⟩⟩
  · rw [← h j]; congr 1; push_cast; ring
  · rw [← h (j + 2)]; congr 1; push_cast; ring

theorem SitsBetween.symm {n : ℕ} {s : ZMod n ≃ X} {x y z : X} (h : SitsBetween s x y z) : SitsBetween s z y x := by
  obtain ⟨i, hi, h | h⟩ := h
  · exact ⟨i, hi, Or.inr h⟩
  · exact ⟨i, hi, Or.inl h⟩

/-- The table on `X` itself: `v` sits between `F v` and `M v`. -/
theorem table_plain [Fintype X] {k : ℕ} (hk0 : 0 < k) (hF : ∀ v, F (F v) = v) (hM : ∀ v, M (M v) = v)
    (fF : ∀ v, F v ≠ v) (fM : ∀ v, M v ≠ v) (hc : Conn F M) (hk : Fintype.card X = 2 * k) :
    ∃ s : ZMod (2 * k) ≃ X, ∀ v, SitsBetween s (F v) v (M v) := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨hinj, hper⟩ := walk_main hF hM fF fM hc hk x₀
  have hper' : ∀ j, walk F M x₀ (j + 2 * k) = walk F M x₀ j := by
    intro j
    rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
    · rw [show 2 * a + 2 * k = 2 * (a + k) by ring, walk_even, walk_even, Function.iterate_add_apply, hper]
    · rw [show 2 * a + 1 + 2 * k = 2 * (a + k) + 1 by ring, walk_odd, walk_odd, Function.iterate_add_apply, hper]
  obtain ⟨s, hs⟩ := seat_of_seq (by omega) hk _ hper' hinj
  refine ⟨s, fun v => ?_⟩
  obtain ⟨i, rfl⟩ := s.surjective v
  have : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ZMod (2 * k)) = i := ⟨i.val, ZMod.natCast_zmod_val i⟩
  rw [hs, ← hper']
  obtain ⟨q, hq⟩ : ∃ q, j + 2 * k = q + 1 := ⟨j + 2 * k - 1, by omega⟩
  rw [hq]
  have := sits_of_seq hs q
  rcases Nat.even_or_odd' q with ⟨a, rfl | rfl⟩
  · rw [walk_M, walk_F] at this
    rw [walk_F, hF]
    exact this
  · have e : walk F M x₀ (2 * a + 1 + 2) = F (walk F M x₀ (2 * a + 1 + 1)) := by
      rw [show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by ring, walk_F]
      rfl
    have e' : walk F M x₀ (2 * a + 1) = M (walk F M x₀ (2 * a + 1 + 1)) := by
      rw [walk_M, hM]
    rw [e] at this
    nth_rewrite 1 [e'] at this
    exact this.symm

/-- The table on `X` and one more person, who is put between `x₀` and `M x₀`. -/
theorem table_insert [Fintype X] {k : ℕ} (hk0 : 0 < k) (hF : ∀ v, F (F v) = v) (hM : ∀ v, M (M v) = v)
    (fF : ∀ v, F v ≠ v) (fM : ∀ v, M v ≠ v) (hc : Conn F M) (hk : Fintype.card X = 2 * k) (x₀ : X) :
    ∃ s : ZMod (2 * k + 1) ≃ Option X,
      (∀ v, v ≠ x₀ → v ≠ M x₀ → SitsBetween s (some (F v)) (some v) (some (M v))) ∧
      SitsBetween s (some (F x₀)) (some x₀) none ∧
      SitsBetween s (some (F (M x₀))) (some (M x₀)) none ∧
      SitsBetween s (some x₀) none (some (M x₀)) := by
  classical
  obtain ⟨hinj, hper⟩ := walk_main hF hM fF fM hc hk x₀
  have hlast : walk F M x₀ (2 * k - 1) = M x₀ := by
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    have h1 := walk_M F M x₀ q
    rw [show 2 * q + 2 = 2 * (q + 1) by ring, walk_even, hper] at h1
    rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega]
    conv_rhs => rw [h1]
    rw [hM]
  let n := 2 * k + 1
  let c : ℕ → Option X := fun j => if j % n = 2 * k then none else some (walk F M x₀ (j % n))
  have c1 : ∀ j < 2 * k, c j = some (walk F M x₀ j) := by
    intro j hj
    have : j % n = j := Nat.mod_eq_of_lt (by omega)
    simp only [c, this, if_neg (show j ≠ 2 * k by omega)]
  have c2 : c (2 * k) = none := by
    have : 2 * k % n = 2 * k := Nat.mod_eq_of_lt (by omega)
    simp only [c, this, ite_true]
  have cper : ∀ j, c (j + n) = c j := fun j => by simp only [c, Nat.add_mod_right]
  have cinj : ∀ i < n, ∀ j < n, c i = c j → i = j := by
    intro i hi j hj h
    rcases Nat.lt_or_ge i (2 * k) with h1 | h1 <;> rcases Nat.lt_or_ge j (2 * k) with h2 | h2
    · rw [c1 i h1, c1 j h2] at h
      exact hinj i h1 j h2 (Option.some.inj h)
    · rw [c1 i h1, show j = 2 * k by omega, c2] at h
      exact absurd h (by simp)
    · rw [c1 j h2, show i = 2 * k by omega, c2] at h
      exact absurd h (by simp)
    · omega
  obtain ⟨s, hs⟩ := seat_of_seq (n := n) (by omega) (by rw [Fintype.card_option, hk]) c cper cinj
  have w0 : walk F M x₀ 0 = x₀ := by simp [walk]
  have w1 : walk F M x₀ 1 = F x₀ := by simp [walk]
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro v hv0 hv1
    -- find `v` on the walk
    have hsurj : ∃ j < 2 * k, walk F M x₀ j = v := by
      obtain ⟨i, hi⟩ := s.surjective (some v)
      have : NeZero n := ⟨by omega⟩
      have hi' : s ((i.val : ℕ) : ZMod n) = some v := by rw [ZMod.natCast_zmod_val]; exact hi
      rw [hs] at hi'
      have hlt : i.val < n := ZMod.val_lt i
      rcases Nat.lt_or_ge i.val (2 * k) with h1 | h1
      · rw [c1 _ h1] at hi'
        exact ⟨_, h1, Option.some.inj hi'⟩
      · rw [show i.val = 2 * k by omega, c2] at hi'
        exact absurd hi' (by simp)
    obtain ⟨j, hj, rfl⟩ := hsurj
    have j0 : j ≠ 0 := by rintro rfl; exact hv0 w0
    have j1 : j ≠ 2 * k - 1 := by rintro rfl; exact hv1 hlast
    obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
    have h := sits_of_seq hs q
    rw [c1 q (by omega), c1 (q + 1) hj, c1 (q + 2) (by omega)] at h
    rcases Nat.even_or_odd' q with ⟨a, rfl | rfl⟩
    · rw [walk_M, walk_F] at h
      rw [walk_F, hF]
      exact h
    · have e : walk F M x₀ (2 * a + 1 + 2) = F (walk F M x₀ (2 * a + 1 + 1)) := by
        rw [show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by ring, walk_F]
        rfl
      have e' : walk F M x₀ (2 * a + 1) = M (walk F M x₀ (2 * a + 1 + 1)) := by
        rw [walk_M, hM]
      rw [e] at h
      nth_rewrite 1 [e'] at h
      exact h.symm
  · have h := sits_of_seq hs (2 * k)
    rw [c2, show 2 * k + 1 = 0 + n by omega, cper, show 2 * k + 2 = 1 + n by omega, cper, c1 0 (by omega),
      c1 1 (by omega), w0, w1] at h
    exact h.symm
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    have h := sits_of_seq hs (2 * q)
    rw [c1 (2 * q) (by omega), c1 (2 * q + 1) (by omega), show 2 * q + 2 = 2 * (q + 1) by ring, c2] at h
    have h2 : walk F M x₀ (2 * q + 1) = M x₀ := by rw [← hlast]; congr 1
    have h3 : walk F M x₀ (2 * q) = F (M x₀) := by rw [← h2, walk_F, hF]
    rw [h2, h3] at h
    exact h
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    have h := sits_of_seq hs (2 * q + 1)
    have h2 : walk F M x₀ (2 * q + 1) = M x₀ := by rw [← hlast]; congr 1
    rw [c1 (2 * q + 1) (by omega), h2, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, c2,
      show 2 * q + 1 + 2 = 0 + n by omega, cper, c1 0 (by omega), w0] at h
    exact h.symm

end

end DudeneyRoundTable
