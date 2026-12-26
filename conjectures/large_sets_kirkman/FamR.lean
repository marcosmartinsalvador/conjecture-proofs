import conjectures.large_sets_kirkman.Fam

/-! Blocks of the second kind written with whole numbers. -/
namespace Kirk
namespace FamR
variable {k : ℕ}

/-- the number of a point; the stem comes last -/
def eq : Q (Fin k) → ℕ
  | .inl p => enc p
  | .inr i => 6 * k + i
def em : Option (Pt (Fin k)) → ℕ
  | some p => enc p
  | none => 6 * k
def ec : (Fin k × Fin 3) ⊕ Fin 4 → ℕ
  | .inl c => enc c
  | .inr j => 3 * k + j

theorem eq_lt (x : Q (Fin k)) : eq x < 6 * k + 3 := by
  rcases x with p | i
  · have := enc_lt p; simp only [eq]; omega
  · simp only [eq]; omega
theorem em_lt (m : Option (Pt (Fin k))) : em m < 6 * k + 1 := by
  rcases m with _ | p
  · simp only [em]; omega
  · have := enc_lt p; simp only [em]; omega
theorem eq_inj {x y : Q (Fin k)} (h : eq x = eq y) : x = y := by
  rcases x with p | i <;> rcases y with q | j <;> simp only [eq] at h
  · rw [enc_inj h]
  · have := enc_lt p; omega
  · have := enc_lt q; omega
  · exact congrArg _ (Fin.ext (by omega))
theorem em_inj {x y : Option (Pt (Fin k))} (h : em x = em y) : x = y := by
  rcases x with _ | p <;> rcases y with _ | q <;> simp only [em] at h
  · rfl
  · have := enc_lt q; omega
  · have := enc_lt p; omega
  · rw [enc_inj h]
theorem ec_inj {x y : (Fin k × Fin 3) ⊕ Fin 4} (h : ec x = ec y) : x = y := by
  rcases x with p | i <;> rcases y with q | j <;> simp only [ec] at h
  · rw [enc_inj h]
  · have := enc_lt p; omega
  · have := enc_lt q; omega
  · exact congrArg _ (Fin.ext (by omega))
theorem eq_ex {n : ℕ} (h : n < 6 * k + 3) : ∃ x : Q (Fin k), eq x = n := by
  by_cases h' : n < 6 * k
  · obtain ⟨x, hx⟩ := enc_ex h'; exact ⟨.inl x, hx⟩
  · exact ⟨.inr ⟨n - 6 * k, by omega⟩, by simp only [eq]; omega⟩
theorem ec_ex {n : ℕ} (h : n < 3 * k + 4) : ∃ x : (Fin k × Fin 3) ⊕ Fin 4, ec x = n := by
  by_cases h' : n < 3 * k
  · obtain ⟨x, hx⟩ := enc_ex h'; exact ⟨.inl x, hx⟩
  · exact ⟨.inr ⟨n - 3 * k, by omega⟩, by simp only [ec]; omega⟩

/-- the number of the group -/
def gr : Q (Fin k) → ℕ
  | .inl p => p.1
  | .inr _ => k
theorem eq_div (x : Q (Fin k)) : eq x / 6 = gr x := by
  rcases x with p | i
  · exact enc_div p
  · simp only [eq, gr]; omega
theorem Ho_iff (a : Fin k) (x : Q (Fin k)) : Ho id a x ↔ gr x = a ∨ gr x = k := by
  rcases x with p | i
  · simp only [Ho, grp, gr, Option.some.injEq, id, forall_eq']
    have := p.1.2
    constructor
    · rintro h; exact .inl (congrArg _ h)
    · rintro (h | h); exacts [Fin.ext h, by omega]
  · simp [Ho, grp, gr]
theorem Sep_iff (x y : Q (Fin k)) : Sep id x y ↔ gr x ≠ k ∧ gr y ≠ k ∧ gr x ≠ gr y := by
  rcases x with p | i <;> rcases y with q | j <;> simp only [Sep, grp, gr, Option.some.injEq, id, reduceCtorEq, false_and, and_false, exists_false, ne_eq,
    not_true_eq_false]
  have := p.1.2; have := q.1.2
  constructor
  · rintro ⟨a, b, rfl, rfl, h⟩; exact ⟨by omega, by omega, fun e => h (Fin.ext e)⟩
  · rintro ⟨_, _, h⟩; exact ⟨_, _, rfl, rfl, fun e => h (congrArg _ e)⟩

/-- the group of a member -/
def mr : Option (Pt (Fin k)) → ℕ
  | some p => p.1
  | none => k
theorem em_div (m : Option (Pt (Fin k))) : em m / 6 = mr m := by
  rcases m with _ | p
  · simp only [em, mr]; omega
  · exact enc_div p
theorem ty_em (m : Option (Pt (Fin k))) : ty 3 k 3 (em m) = m.isSome := by
  unfold ty; rw [show 2 * 3 = 6 from rfl, em_div]
  rcases m with _ | p
  · simp [mr]
  · have := p.1.2; exact decide_eq_true ⟨by omega, by simp only [mr]; omega⟩

section
variable (x y : Q (Fin k)) (p : Pt (Fin k)) (c : Fin k × Fin 3) (j : Fin 4)
theorem alS : Al 3 k true (mr (some p)) (eq x) (eq y) ↔ x ≠ y ∧ ¬ (Ho id p.1 x ∧ Ho id p.1 y) := by
  simp only [Al, ite_true, show 2 * 3 = 6 from rfl, eq_div, Ho_iff, mr]
  exact and_congr_left' ⟨fun h e => h (congrArg _ e), fun h e => h (eq_inj e)⟩
theorem alN : Al 3 k false (mr (none : Option (Pt (Fin k)))) (eq x) (eq y) ↔ Sep id x y := by
  simp only [Al, Bool.false_eq_true, ite_false, show 2 * 3 = 6 from rfl, eq_div, Sep_iff, mr]
theorem msS : Ms 3 k true (mr (some p)) (ec (.inl c)) (eq x) ↔ c.1 = p.1 := by
  have := enc_lt c
  simp only [Ms, ite_true, ec, mr, enc_div, Fin.ext_iff]
  constructor
  · rintro (h | h); exacts [h.2, by omega]
  · intro h; exact .inl ⟨this, h⟩
theorem msS' : Ms 3 k true (mr (some p)) (ec (.inr j : (Fin k × Fin 3) ⊕ Fin 4)) (eq x) ↔ Ho id p.1 x := by
  simp only [Ms, ite_true, ec, mr, show 2 * 3 = 6 from rfl, eq_div, Ho_iff]
  constructor
  · rintro (h | h); exacts [by omega, h.2]
  · intro h; exact .inr ⟨by omega, h⟩
theorem msN : Ms 3 k false (mr (none : Option (Pt (Fin k)))) (ec (.inl c)) (eq x) ↔ Ho id c.1 x := by
  have := c.1.2
  simp only [Ms, Bool.false_eq_true, ite_false, ec, mr, show 2 * 3 = 6 from rfl, eq_div, Ho_iff, enc_div]
  omega
end

/-- the relation of the block -/
def Rl (P : ℕ → ℕ → ℕ → ℕ) : Rel (Fin k) := fun x y z m c => Tr 3 k 3 m.isSome (mr m) (P (em m)) (ec c) (eq x) (eq y) (eq z)

/-- the two sides of a count -/
theorem cnt {x y : Q (Fin k)} (h : x ≠ y) : Nat.card {z : Q (Fin k) // z ≠ x ∧ z ≠ y} = Nat.card (Option (Pt (Fin k))) := by
  classical
  have e : Nat.card {z : Q (Fin k) // z ≠ x ∧ z ≠ y} = (Finset.univ \ {x, y} : Finset (Q (Fin k))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext z; simp
  rw [e, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair h]
  simp [Finset.card_univ]

theorem RP_of {P Z} (H : Fam 3 k 3 P Z) : RP (Set.univ : Set (Fin k)) id (Rl P) := by
  have hm : ∀ m : Option (Pt (Fin k)), Mem 3 k 3 m.isSome (mr m) (P (em m)) (Z (em m)) := fun m => by
    have := H.mem (m := em m) (by simpa using em_lt m)
    rwa [ty_em, show 2 * 3 = 6 from rfl, em_div] at this
  have lt : ∀ x : Q (Fin k), eq x < 2 * 3 * k + 3 := fun x => eq_lt x
  have al : ∀ {x y z : Q (Fin k)} {m c}, Rl P x y z m c → Al 3 k m.isSome (mr m) (eq x) (eq y) := fun h => h.al (hm _)
  have sw1 : ∀ {x y z : Q (Fin k)} {m c}, Rl P x y z m c → Rl P y x z m c := fun h => h.sw1 (hm _)
  have sw2 : ∀ {x y z : Q (Fin k)} {m c}, Rl P x y z m c → Rl P x z y m c := fun h => h.sw2
  have mm : ∀ {x y z z' : Q (Fin k)} {m m' c c'}, Rl P x y z m c → Rl P x y z' m' c' → z = z' → m = m' ∧ c = c' := by
    rintro x y z z' m m' c c' h h' rfl
    have e : em m = em m' := H.un (lt x) (lt y) (by simpa using em_lt m) (by simpa using em_lt m')
      (by rw [ty_em, show 2 * 3 = 6 from rfl, em_div]; exact al h) (by rw [ty_em, show 2 * 3 = 6 from rfl, em_div]; exact al h')
      ((h.z_eq (hm _)).trans (h'.z_eq (hm _)).symm)
    obtain rfl := em_inj e
    exact ⟨rfl, ec_inj (h.cla (hm _) h')⟩
  have pun : ∀ {x y z z' : Q (Fin k)} {m c c'}, Rl P x y z m c → Rl P x y z' m c' → z = z' := fun h h' =>
    eq_inj ((h.z_eq (hm _)).symm.trans (h'.z_eq (hm _)))
  have pex : ∀ {x y : Q (Fin k)} {m : Option (Pt (Fin k))}, Al 3 k m.isSome (mr m) (eq x) (eq y) → ∃ z c, Rl P x y z m c := by
    intro x y m h
    obtain ⟨c, h⟩ := (hm m).ex' (lt x) (lt y) h
    obtain ⟨c, rfl⟩ := ec_ex (k := k) (n := c) (by have := h.1; unfold Kc at this; split at this <;> omega)
    obtain ⟨z, hz⟩ := eq_ex (h.ltz (hm _))
    exact ⟨z, c, by unfold Rl; rw [hz]; exact h⟩
  have pS : ∀ {x y : Q (Fin k)} {p : Pt (Fin k)}, x ≠ y → ¬ (Ho id p.1 x ∧ Ho id p.1 y) → ∃ z c, Rl P x y z (some p) c := fun h h' => pex ((alS _ _ _).mpr ⟨h, h'⟩)
  have pN : ∀ {x y : Q (Fin k)}, Sep id x y → ∃ z c, Rl P x y z none c := fun h => pex ((alN _ _).mpr h)
  have ne : ∀ {x y z : Q (Fin k)} {m c}, Rl P x y z m c → x ≠ y := fun h e => h.ne (hm _) (congrArg _ e)
  have aS : ∀ {x y z : Q (Fin k)} {p c}, Rl P x y z (some p) c → ¬ (Ho id p.1 x ∧ Ho id p.1 y) := fun h => ((alS _ _ _).mp (al h)).2
  have aN : ∀ {x y z : Q (Fin k)} {c}, Rl P x y z none c → Sep id x y := fun h => (alN _ _).mp (al h)
  have cex : ∀ {x : Q (Fin k)} {m : Option (Pt (Fin k))} {c : (Fin k × Fin 3) ⊕ Fin 4}, ec c < Kc 3 k m.isSome → ¬ Ms 3 k m.isSome (mr m) (ec c) (eq x) → ∃ y z, Rl P x y z m c := by
    intro x m c hc h
    have h : Tr 3 k 3 m.isSome (mr m) (P (em m)) (ec c) (eq x) (P (em m) (ec c) (eq x)) (P (em m) (ec c) (P (em m) (ec c) (eq x))) :=
      ⟨hc, lt x, h, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨y, hy⟩ := eq_ex (h.lty (hm _))
    obtain ⟨z, hz⟩ := eq_ex (h.ltz (hm _))
    exact ⟨y, z, by unfold Rl; rw [hz, hy]; exact h⟩
  have k1 : ∀ (c : Fin k × Fin 3) (b : Bool), ec (.inl c) < Kc 3 k b := fun c b => by
    have := enc_lt c; simp only [ec]; unfold Kc; split <;> omega
  -- three points, two of them in different groups
  have ex0 : ∀ {x y z : Q (Fin k)}, x ≠ y → x ≠ z → y ≠ z → Sep id x y → ∃ m c, Rl P x y z m c := by
    intro x y z h1 h2 h3 hs
    have h : ∀ m : Option (Pt (Fin k)), ∃ z : {z : Q (Fin k) // z ≠ x ∧ z ≠ y}, ∃ c, Rl P x y z.1 m c := by
      intro m
      have : ∃ z c, Rl P x y z m c := by
        rcases m with _ | p
        · exact pN hs
        · refine pS h1 fun h => ?_
          rw [Ho_iff, Ho_iff] at h; rw [Sep_iff] at hs; omega
      obtain ⟨z, c, h⟩ := this
      exact ⟨⟨z, (ne (sw2 h)).symm, (ne (sw2 (sw1 h))).symm⟩, c, h⟩
    choose f hf using h
    have fi : Function.Injective f := by
      intro m m' e
      obtain ⟨c, h⟩ := hf m
      obtain ⟨c', h'⟩ := hf m'
      exact (mm h h' (congrArg _ e)).1
    have fb := (Nat.bijective_iff_injective_and_card f).mpr ⟨fi, (cnt h1).symm⟩
    obtain ⟨m, hm⟩ := fb.2 ⟨z, h2.symm, h3.symm⟩
    obtain ⟨c, h⟩ := hf m
    exact ⟨m, c, by rw [hm] at h; exact h⟩
  -- a pair that is not in different groups: all triples through it are good
  have ex1 : ∀ {x y z : Q (Fin k)} {p : Pt (Fin k)} {c}, Rl P x y z (some p) c → ¬ Sep id x y → gr y ≠ k → Sep id y z := by
    intro x y z p c h hs hy
    rw [Sep_iff] at hs
    have hp := aS h
    rw [Ho_iff, Ho_iff] at hp
    have h1 : ∀ q : {q : Pt (Fin k) // (q.1 : ℕ) ≠ gr y}, ∃ m : {q : Pt (Fin k) // (q.1 : ℕ) ≠ gr y}, ∃ c, Rl P x y (.inl q.1) (some m.1) c := by
      rintro ⟨q, hq⟩
      have hq' : gr (.inl q : Q (Fin k)) = q.1 := rfl
      have := q.1.2
      obtain ⟨m, c, h'⟩ := ex0 (x := y) (y := .inl q) (z := x) (fun e => hq (by rw [e, hq'])) (ne (sw1 h)) (fun e => by rw [← e] at hs; omega)
        ((Sep_iff _ _).mpr ⟨hy, by omega, by omega⟩)
      have h' := sw1 (sw2 h')
      rcases m with _ | m
      · have := (Sep_iff _ _).mp (aN h'); omega
      · have a := aS h'
        rw [Ho_iff, Ho_iff] at a
        exact ⟨⟨m, by omega⟩, c, h'⟩
    choose f hf using h1
    have fi : Function.Injective f := by
      intro q q' e
      obtain ⟨c, h⟩ := hf q
      obtain ⟨c', h'⟩ := hf q'
      rw [e] at h
      have := pun h h'
      exact Subtype.ext (Sum.inl.inj this)
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective fi ⟨p, by omega⟩
    obtain ⟨c', h'⟩ := hf q
    rw [hq] at h'
    obtain rfl := pun h h'
    have := q.1.1.2
    have e : gr (.inl q.1 : Q (Fin k)) = q.1.1 := rfl
    exact (Sep_iff _ _).mpr ⟨hy, by omega, by rw [e]; exact q.2.symm⟩
  exact {
    sw1 := sw1
    sw2 := sw2
    inB := fun _ _ _ => trivial
    memB := fun _ => trivial
    clB := fun _ => trivial
    ne := ne
    good := by
      intro x y z m c h
      rcases m with _ | p
      · exact .inl (aN h)
      · by_cases h1 : Sep id x y
        · exact .inl h1
        by_cases h2 : gr y = k
        · have a := aS h
          rw [Ho_iff, Ho_iff] at a
          exact .inr (.inl (ex1 (sw1 h) (fun h => h1 (by rw [Sep_iff] at *; omega)) (by omega)))
        · exact .inr (.inr (ex1 h h1 h2))
    hole := aS
    cl1 := fun h e => h.2.2.1 ((msS _ _ _).mpr e)
    cl1' := fun h e _ => h.2.2.1 ((msS _ _ _).mpr e)
    cl2 := fun h e => h.2.2.1 ((msS' _ _ _).mpr e)
    fr := aN
    fr1 := fun h e => h.2.2.1 ((msN _ _).mpr e)
    fr2 := by
      intro x y z j h
      have := h.1; simp [ec, Kc] at this
    ex := by
      intro x y z _ _ _ h1 h2 h3 h
      rcases h with h | h | h
      · exact ex0 h1 h2 h3 h
      · obtain ⟨m, c, h⟩ := ex0 h2 h1 h3.symm h; exact ⟨m, c, sw2 h⟩
      · obtain ⟨m, c, h⟩ := ex0 h3 h1.symm h2.symm h; exact ⟨m, c, sw1 (sw2 h)⟩
    un := fun h h' => mm h h' rfl
    pex := fun _ _ _ h h' => pS h h'
    pexF := fun _ _ h => pN h
    pun := pun
    cex1 := fun _ _ _ h => cex (k1 _ _) fun e => h ((msS _ _ _).mp e)
    cex2 := fun _ _ _ h _ _ => cex (k1 _ _) fun e => h ((msS _ _ _).mp e)
    cex3 := fun {x p j} _ _ h => cex (by simp [ec, Kc]) fun e => h ((msS' _ _ _).mp e)
    cexF := fun _ _ h => cex (k1 _ _) fun e => h ((msN _ _).mp e)
    cun := fun h h' => (h.cun h').imp eq_inj eq_inj }
end FamR
theorem Fam.F2 {P Z} {k : ℕ} (H : Fam 3 k 3 P Z) : Kirk.F2 k := ⟨_, FamR.RP_of H⟩
end Kirk
