import conjectures.large_sets_kirkman.Rec

/-! A large set of Kirkman systems given with any names for points, members and classes. -/
namespace Kirk

/-- `r x y z m c`: the triple belongs to the system `m`, class `c` -/
structure Raw (P M C : Type) (r : P → P → P → M → C → Prop) : Prop where
  sw1 : ∀ {x y z m c}, r x y z m c → r y x z m c
  sw2 : ∀ {x y z m c}, r x y z m c → r x z y m c
  ne : ∀ {x y z m c}, r x y z m c → x ≠ y
  ex : ∀ {x y z}, x ≠ y → x ≠ z → y ≠ z → ∃ m c, r x y z m c
  un : ∀ {x y z m c m' c'}, r x y z m c → r x y z m' c' → m = m' ∧ c = c'
  pex : ∀ {x y} m, x ≠ y → ∃ z c, r x y z m c
  pun : ∀ {x y z z' m c c'}, r x y z m c → r x y z' m c' → z = z'
  cex : ∀ x m c, ∃ y z, r x y z m c
  cun : ∀ {x y z y' z' m c}, r x y z m c → r x y' z' m c → y' = y ∨ y' = z

/-- the names of the classes that the member `m` has -/
def Lab (n : ℕ) : Option (Pt (Fin n)) → (Fin n × Fin 3) ⊕ Fin 4 → Prop
  | some p, .inl c => c.1 ≠ p.1
  | some _, .inr _ => True
  | none, .inl _ => True
  | none, .inr j => j = 0

theorem lab_card {n : ℕ} (hn : 1 ≤ n) (m : Option (Pt (Fin n))) : Nat.card {l // Lab n m l} = 3 * n + 1 := by
  rcases m with _ | p
  · rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    have h1 : Nat.card {a : Fin n × Fin 3 // Lab n none (.inl a)} = 3 * n := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun a => Lab n none (.inl a)) fun _ => trivial)]; simp [mul_comm]
    have h2 : Nat.card {b : Fin 4 // Lab n none (.inr b)} = 1 := by
      have : Nat.card {b : Fin 4 // b = 0} = 1 := by simp
      exact this
    rw [h1, h2]
  · rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    have h1 : Nat.card {a : Fin n × Fin 3 // Lab n (some p) (.inl a)} = 3 * (n - 1) := by
      have e : {c : Fin n × Fin 3 // c.1 ≠ p.1} ≃ {i : Fin n // i ≠ p.1} × Fin 3 := Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i => i ≠ p.1)
      have : Nat.card {i : Fin n // i ≠ p.1} = n - 1 := by simp
      calc _ = Nat.card ({i : Fin n // i ≠ p.1} × Fin 3) := Nat.card_congr e
        _ = _ := by rw [Nat.card_prod, this]; simp [mul_comm]
    have h2 : Nat.card {b : Fin 4 // Lab n (some p) (.inr b)} = 4 := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun b => Lab n (some p) (.inr b)) fun _ => trivial)]; simp
    rw [h1, h2]; omega

/-- a bijection with some prescribed values -/
theorem equiv_with {A P : Type} [Finite A] [Finite P] (h : Nat.card A = Nat.card P) {k : ℕ} (f : Fin k → A) (g : Fin k → P)
    (hf : Function.Injective f) (hg : Function.Injective g) : ∃ e : A ≃ P, ∀ i, e (f i) = g i := by
  classical
  let e0 : A ≃ P := (Finite.card_eq.mp h).some
  have hf' : Function.Injective (fun i => e0 (f i)) := e0.injective.comp hf
  let s : {x // x ∈ Set.range fun i => e0 (f i)} ≃ {x // x ∈ Set.range g} := (Equiv.ofInjective _ hf').symm.trans (Equiv.ofInjective _ hg)
  refine ⟨e0.trans s.extendSubtype, fun i => ?_⟩
  have hm : e0 (f i) ∈ Set.range fun i => e0 (f i) := ⟨i, rfl⟩
  have := Equiv.extendSubtype_apply_of_mem s (e0 (f i)) hm
  rw [Equiv.trans_apply, this]
  have h2 : (Equiv.ofInjective _ hf').symm ⟨e0 (f i), hm⟩ = i := by
    rw [Equiv.symm_apply_eq]; rfl
  change ((Equiv.ofInjective _ hg) ((Equiv.ofInjective _ hf').symm ⟨e0 (f i), hm⟩) : P) = g i
  rw [h2]; rfl

variable {P M C : Type} [Finite P] [Finite M] [Finite C] {r : P → P → P → M → C → Prop}

theorem Raw.L {n : ℕ} (hn : 1 ≤ n) (h : Raw P M C r) (hP : Nat.card P = 6 * n + 3) (hM : Nat.card M = 6 * n + 1)
    (hC : Nat.card C = 3 * n + 1) : L n := by
  classical
  -- three points and their class
  obtain ⟨g0, hg0⟩ : ∃ g : Fin 3 → P, Function.Injective g := by
    have : Nonempty (Fin 3 ↪ P) := by
      have := Fintype.ofFinite P
      rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
    exact ⟨this.some, this.some.injective⟩
  obtain ⟨m0, c0, h0⟩ := h.ex (hg0.ne (by decide : (0 : Fin 3) ≠ 1)) (hg0.ne (by decide : (0 : Fin 3) ≠ 2)) (hg0.ne (by decide : (1 : Fin 3) ≠ 2))
  obtain ⟨e, he⟩ : ∃ e : Q (Fin n) ≃ P, ∀ i, e (.inr i) = g0 i :=
    equiv_with (by rw [hP, Nat.card_sum, Nat.card_prod]; simp; omega) _ _ Sum.inr_injective hg0
  obtain ⟨u, hu⟩ : ∃ u : Option (Pt (Fin n)) ≃ M, u none = m0 := by
    obtain ⟨u, hu⟩ := equiv_with (A := Option (Pt (Fin n))) (P := M) (k := 1) (by rw [hM, Finite.card_option, Nat.card_prod]; simp; omega)
      (fun _ => none) (fun _ => m0) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    exact ⟨u, hu 0⟩
  have hw : ∀ m : Option (Pt (Fin n)), ∃ w : {l // Lab n m l} ≃ C, ∀ hm : m = none, w ⟨.inr 0, hm ▸ rfl⟩ = c0 := by
    intro m
    have hc : Nat.card {l // Lab n m l} = Nat.card C := by rw [lab_card hn, hC]
    rcases m with _ | p
    · obtain ⟨w, hw⟩ := equiv_with (k := 1) hc (fun _ => ⟨.inr 0, rfl⟩) (fun _ => c0) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
      exact ⟨w, fun _ => hw 0⟩
    · exact ⟨(Finite.card_eq.mp hc).some, fun hm => absurd hm (by simp)⟩
  choose w hw using hw
  have lb : ∀ m c, ∃ l, ∃ hl : Lab n m l, w m ⟨l, hl⟩ = c := fun m c => ⟨((w m).symm c).1, ((w m).symm c).2, by simp⟩
  refine ⟨fun x y z m c => ∃ hl : Lab n m c, r (e x) (e y) (e z) (u m) (w m ⟨c, hl⟩), ?_⟩
  exact {
    sw1 := fun ⟨a, b⟩ => ⟨a, h.sw1 b⟩
    sw2 := fun ⟨a, b⟩ => ⟨a, h.sw2 b⟩
    inB := fun _ _ _ => trivial
    memB := fun _ => trivial
    clB := fun _ => trivial
    ne := fun ⟨_, b⟩ k => h.ne b (congrArg e k)
    cl1 := fun ⟨a, _⟩ => a
    fr2 := fun ⟨a, _⟩ => a
    ex := fun _ _ _ a b c => by
      obtain ⟨m, c, k⟩ := h.ex (e.injective.ne a) (e.injective.ne b) (e.injective.ne c)
      obtain ⟨m, rfl⟩ := u.surjective m
      obtain ⟨l, hl, rfl⟩ := lb m c
      exact ⟨m, l, hl, k⟩
    un := fun {x y z m c m' c'} ⟨a, b⟩ ⟨a', b'⟩ => by
      obtain ⟨k1, k2⟩ := h.un b b'
      obtain rfl := u.injective k1
      exact ⟨rfl, congrArg Subtype.val ((w m).injective k2)⟩
    pex := fun {x y p} _ _ _ a => by
      obtain ⟨z, c, k⟩ := h.pex (u (some p)) (e.injective.ne a)
      obtain ⟨z, rfl⟩ := e.surjective z
      obtain ⟨l, hl, rfl⟩ := lb (some p) c
      exact ⟨z, l, hl, k⟩
    pexF := fun {x y} _ _ a => by
      obtain ⟨z, c, k⟩ := h.pex (u none) (e.injective.ne a)
      obtain ⟨z, rfl⟩ := e.surjective z
      obtain ⟨l, hl, rfl⟩ := lb none c
      exact ⟨z, l, hl, k⟩
    pun := fun ⟨_, b⟩ ⟨_, b'⟩ => e.injective (h.pun b b')
    cex1 := fun {x p c} _ _ _ a => by
      obtain ⟨y, z, k⟩ := h.cex (e x) (u (some p)) (w (some p) ⟨.inl c, a⟩)
      obtain ⟨y, rfl⟩ := e.surjective y
      obtain ⟨z, rfl⟩ := e.surjective z
      exact ⟨y, z, a, k⟩
    cex3 := fun {x p j} _ _ => by
      obtain ⟨y, z, k⟩ := h.cex (e x) (u (some p)) (w (some p) ⟨.inr j, trivial⟩)
      obtain ⟨y, rfl⟩ := e.surjective y
      obtain ⟨z, rfl⟩ := e.surjective z
      exact ⟨y, z, trivial, k⟩
    cexF := fun {x c} _ _ => by
      obtain ⟨y, z, k⟩ := h.cex (e x) (u none) (w none ⟨.inl c, trivial⟩)
      obtain ⟨y, rfl⟩ := e.surjective y
      obtain ⟨z, rfl⟩ := e.surjective z
      exact ⟨y, z, trivial, k⟩
    cexF' := fun {x} _ => by
      obtain ⟨y, z, k⟩ := h.cex (e x) (u none) (w none ⟨.inr 0, rfl⟩)
      obtain ⟨y, rfl⟩ := e.surjective y
      obtain ⟨z, rfl⟩ := e.surjective z
      exact ⟨y, z, rfl, k⟩
    cun := fun ⟨_, b⟩ ⟨_, b'⟩ => (h.cun b b').imp (fun k => e.injective k) (fun k => e.injective k)
    st := ⟨rfl, by rw [he, he, he, hu, hw none rfl]; exact h0⟩ }

end Kirk
