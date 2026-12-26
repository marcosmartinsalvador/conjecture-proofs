import conjectures.large_sets_kirkman.Rec

/-! The two smallest large sets, 3 points and 9 points, and the way from the second kind to large sets. -/
namespace Kirk

namespace Nine
def T : ℕ := 0x63c78f1e3c78f1e3c78cc0e2e04487278cc630c206922a0f18e0d8c01028645e32e20063083c89ac604690098cd8a2d8c492283cde304171872a6488a058c663260c59a2c14663c78cc0e2e04487278f1e3c78f1e3c78cc63c644114082c78ec647185100cb1b2f8c105c66480d1407194106718c24184e3080c80cc668a87c62cb0d246b180278c79b1418a80c78cc630c206922a0cc63c644114082c7e3c78f1e3c78f1e30c471e318685012e20163198c996361c694c6689e30014492098c516018c7192a2f1813614763200c7e32e1c499218f18e0d8c010286458ec647185100cb1b0c471e318685012f8f1e3c78f1e3c78c005198f1953024910106b195c61c782280c563301f1931a64b01c624793c61059b2f8c9021a131e32e20063083c89a2f8c105c66480d1420163198c996361c005198f1953024963c78f1e3c78f1e30864995c78c5831c3c816318c5e30c0488d36271830d8ca1a141c9631c04a63c604690098cd8a2c07194106718c2418694c6689e30014490106b195c61c7820864995c78c5831d8f1e3c78f1e3c78cd8c001c5e3c65c88a2414783c65f1982c184821d8c898c78c492283cde304144e3080c80cc668a92098c516018c719280c563301f1931a3c816318c5e30c04d8c001c5e3c65c8e3c78f1e3c78f1e304687130c5f1e31014a991a048e3118f1872a6488a058c607c62cb0d246b1802a2f18136147632064b01c624793c61088d36271830d8ca0a2414783c65f19804687130c5f1e3118f1e3c78f1e3c78c6002010a18118f1e3260c59a2c14663278c79b1418a80c60c7e32e1c499218c59b2f8c9021a1319a141c9631c04a632c184821d8c898c614a991a048e3118c6002010a18118f1e3c78f1e3c78f1e3
def q : Q (Fin 1) → ℕ
  | .inl p => p.2.1
  | .inr j => 6 + j.1
/-- 4 * system + class, or 99 -/
def tab (x y z : Q (Fin 1)) : ℕ := (T >>> (7 * (81 * q x + 9 * q y + q z))) % 128
def em : Option (Pt (Fin 1)) → (Fin 1 × Fin 3) ⊕ Fin 4 → ℕ
  | some _, .inl _ => 100
  | some p, .inr j => 4 * p.2.1 + j.1
  | none, .inl c => 25 + c.2.1
  | none, .inr j => if j = 0 then 24 else 101
def R : Rel (Fin 1) := fun x y z m c => tab x y z = em m c
instance (x y z m c) : Decidable (R x y z m c) := inferInstanceAs (Decidable (tab x y z = em m c))

theorem inU (x : Q (Fin 1)) : In Set.univ x := fun _ _ => trivial
theorem le99 : ∀ x y z, tab x y z ≤ 99 := by decide +kernel
theorem t1 : ∀ x y z, tab y x z = tab x y z := by decide +kernel
theorem t2 : ∀ x y z, tab x z y = tab x y z := by decide +kernel
theorem t3 : ∀ x y z, tab x y z ≠ 99 → x ≠ y := by decide +kernel
theorem e1 : ∀ m c, em m c ≠ 99 := by decide +kernel
theorem e2 : ∀ m c m' c', em m c ≤ 99 → em m c = em m' c' → m = m' ∧ c = c' := by decide +kernel
theorem ex : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∃ m c, R x y z m c := by decide +kernel
theorem pex : ∀ x y m, x ≠ y → ∃ z c, R x y z m c := by decide +kernel
theorem pun : ∀ x y z z', tab x y z ≠ 99 → tab x y z / 4 = tab x y z' / 4 → z = z' := by decide +kernel
theorem ed : ∀ m c c', em m c ≤ 99 → em m c' ≤ 99 → em m c / 4 = em m c' / 4 := by decide +kernel
theorem cex3 : ∀ x (p : Pt (Fin 1)) j, ∃ y z, R x y z (some p) (.inr j) := by decide +kernel
theorem cexF : ∀ x c, ∃ y z, R x y z none (.inl c) := by decide +kernel
theorem cexF' : ∀ x, ∃ y z, R x y z none (.inr 0) := by decide +kernel
theorem cun : ∀ x y z y' z', tab x y z ≠ 99 → tab x y z = tab x y' z' → y' = y ∨ y' = z := by decide +kernel
theorem fr2 : ∀ j : Fin 4, em none (.inr j) ≤ 99 → j = 0 := by decide

theorem lk : LK Set.univ R where
  sw1 := fun h => (t1 _ _ _).trans h
  sw2 := fun h => (t2 _ _ _).trans h
  inB := fun _ => inU _
  memB := fun _ => trivial
  clB := fun _ => trivial
  ne := fun h => t3 _ _ _ (fun e => e1 _ _ (h.symm.trans e))
  cl1 := fun {x y z p c} h => absurd (le99 x y z) (by rw [show tab x y z = 100 from h]; decide)
  fr2 := fun {x y z j} h => fr2 j (h ▸ le99 x y z)
  ex := fun _ _ _ => ex _ _ _
  un := fun {x y z m c m' c'} h h' => e2 _ _ _ _ (h ▸ le99 x y z) (h.symm.trans h')
  pex := fun _ _ _ h => pex _ _ _ h
  pexF := fun _ _ h => pex _ _ _ h
  pun := fun {x y z z' m c c'} h h' => pun x y z z' (fun e => e1 _ _ (h.symm.trans e)) (by
    rw [show tab x y z = _ from h, show tab x y z' = _ from h']; exact ed _ _ _ (h ▸ le99 x y z) (h' ▸ le99 x y z'))
  cex1 := fun {_ p c} _ _ _ h => absurd (Subsingleton.elim c.1 p.1) h
  cex3 := fun _ _ => cex3 _ _ _
  cexF := fun _ _ => cexF _ _
  cexF' := fun _ => cexF' _
  cun := fun h h' => cun _ _ _ _ _ (fun e => e1 _ _ (h.symm.trans e)) (h.trans h'.symm)
  st := by decide +kernel
end Nine

theorem L1 : L 1 := ⟨_, Nine.lk⟩

theorem L0 : L 0 := by
  have g : ∀ x : Q (Fin 0), ∃ i, x = .inr i := fun x => by rcases x with p | i; exacts [p.1.elim0, ⟨i, rfl⟩]
  refine ⟨fun x y z m c => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ m = none ∧ c = .inr 0, ?_⟩
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
  have t4 : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k = l := by decide
  have t5 : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  have t6 : ∀ i j k j' : Fin 3, i ≠ j → i ≠ k → j ≠ k → i ≠ j' → j' = j ∨ j' = k := by decide
  have inj : ∀ {i j : Fin 3}, i ≠ j → (.inr i : Q (Fin 0)) ≠ .inr j := fun h e => h (Sum.inr.inj e)
  have inj' : ∀ {i j : Fin 3}, (.inr i : Q (Fin 0)) ≠ .inr j → i ≠ j := fun h e => h (e ▸ rfl)
  exact {
    sw1 := fun ⟨a, b, c, d⟩ => ⟨a.symm, c, b, d⟩
    sw2 := fun ⟨a, b, c, d⟩ => ⟨b, a, c.symm, d⟩
    inB := fun _ _ _ => trivial
    memB := fun _ => trivial
    clB := fun _ => trivial
    ne := fun h => h.1
    cl1 := fun {_ _ _ p _} _ => p.1.elim0
    fr2 := fun ⟨_, _, _, _, h⟩ => Sum.inr.inj h
    ex := fun _ _ _ a b c => ⟨none, .inr 0, a, b, c, rfl, rfl⟩
    un := fun ⟨_, _, _, a, b⟩ ⟨_, _, _, a', b'⟩ => ⟨a.trans a'.symm, b.trans b'.symm⟩
    pex := fun {_ _ p} _ _ _ _ => p.1.elim0
    pexF := fun {x y} _ _ h => by
      obtain ⟨i, rfl⟩ := g x; obtain ⟨j, rfl⟩ := g y; obtain ⟨k, a, b⟩ := third i j (inj' h)
      exact ⟨.inr k, .inr 0, h, inj a, inj b, rfl, rfl⟩
    pun := fun {x y z z' _ _ _} ⟨a, b, c, _⟩ ⟨_, b', c', _⟩ => by
      obtain ⟨i, rfl⟩ := g x; obtain ⟨j, rfl⟩ := g y; obtain ⟨k, rfl⟩ := g z; obtain ⟨l, rfl⟩ := g z'
      rw [t4 i j k l (inj' a) (inj' b) (inj' c) (inj' b') (inj' c')]
    cex1 := fun {_ p _} _ _ _ _ => p.1.elim0
    cex3 := fun {_ p _} _ _ => p.1.elim0
    cexF := fun {_ c} _ _ => c.1.elim0
    cexF' := fun {x} _ => by
      obtain ⟨i, rfl⟩ := g x; obtain ⟨j, k, a, b, c⟩ := t5 i
      exact ⟨.inr j, .inr k, inj a, inj b, inj c, rfl, rfl⟩
    cun := fun {x y z y' z' _ _} ⟨a, b, c, _⟩ ⟨a', _⟩ => by
      obtain ⟨i, rfl⟩ := g x; obtain ⟨j, rfl⟩ := g y; obtain ⟨k, rfl⟩ := g z; obtain ⟨l, rfl⟩ := g y'
      rcases t6 i j k l (inj' a) (inj' b) (inj' c) (inj' a') with e | e
      exacts [.inl (by rw [e]), .inr (by rw [e])]
    st := ⟨inj (by decide), inj (by decide), inj (by decide), rfl, rfl⟩ }

/-- the second kind gives a large set -/
theorem F2.L {n : ℕ} (hn : 0 < n) (h : F2 n) : L n := by
  obtain ⟨R, hR⟩ := h
  have := fill_sizes hR ⟨0, hn⟩ (fun i => by
    have : lay (id : Fin n → Fin n) i = {i} := by ext a; simp [lay]
    rw [this, Set.ncard_singleton]; exact L1)
  simpa using this

end Kirk
