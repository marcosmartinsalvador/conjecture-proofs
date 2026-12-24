import conjectures.berge_fulkerson_surfaces.Outer
import conjectures.berge_fulkerson_surfaces.Check

/-!
The checker of `Check.lean` is right, part one: permutations of the colours, symmetries of the patch, one look into the table.
-/

namespace BFS

open Finset

variable {V : Type} {n k : ℕ}

theorem fr_eq {α : Type} (n : ℕ) (f : ℕ → α) : fr n f = f n := by cases n <;> rfl
theorem br_eq (b x y : Bool) : br b x y = if b then x else y := by cases b <;> rfl
theorem an_eq (b x : Bool) : an b x = (b && x) := by cases b <;> rfl
theorem an_true {b x : Bool} : an b x = true ↔ b = true ∧ x = true := by cases b <;> cases x <;> decide

/-- `M` has the type `T` on the ends of the patch. -/
def HasTy {F : Frame n k} {G : Cubic V} (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) (T : ℕ) : Prop :=
  (∀ c : Fin 6, T.testBit (10 * c.val + 9) = true) ∧ ∀ (e : Fin k) (c : Fin 6), M (E.d (F.en e)) c = T.testBit (10 * c.val + e.val)

/-- The type `T` is good: whenever a labelling outside the patch has this type, `G` has six perfect matchings. -/
def Win (F : Frame n k) (G : Cubic V) (T : ℕ) : Prop :=
  ∀ (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool), Outer E M → HasTy E M T → G.BF

/-- all marks are set -/
def Mk (T : ℕ) : Prop := ∀ c : Fin 6, T.testBit (10 * c.val + 9) = true

/-- a type with its marks that is good -/
def Good (F : Frame n k) (G : Cubic V) (T : ℕ) : Prop := Mk T ∧ Win F G T

/-! ### Permutations of the colours -/

theorem mask_testBit (c q : ℕ) (hc : c < 6) : (Nat.shiftLeft 0x3ff (10 * c)).testBit q = (decide (10 * c ≤ q) && decide (q < 10 * c + 10)) := by
  have : (0x3ff : ℕ) = 2 ^ 10 - 1 := by norm_num
  rw [this]
  change ((2 ^ 10 - 1) <<< (10 * c)).testBit q = _
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : 10 * c ≤ q
  · simp only [h, decide_true, Bool.true_and, ge_iff_le]
    congr 1; rw [eq_iff_iff]; omega
  · simp [h]

/-- one field, moved -/
theorem fld_testBit (x c s q : ℕ) (hc : c < 6) : (Nat.shiftLeft (Nat.land x (Nat.shiftLeft 0x3ff (10 * c))) s).testBit q = true ↔
    s ≤ q ∧ 10 * c ≤ q - s ∧ q - s < 10 * c + 10 ∧ x.testBit (q - s) = true := by
  change ((x &&& (Nat.shiftLeft 0x3ff (10 * c))) <<< s).testBit q = true ↔ _
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, mask_testBit _ _ hc]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  tauto

theorem perm_testBit (x k q : ℕ) : (perm x k).testBit q = true ↔
    ∃ c < 6, sh c k ≤ q ∧ 10 * c ≤ q - sh c k ∧ q - sh c k < 10 * c + 10 ∧ x.testBit (q - sh c k) = true := by
  have h0 : (0x3ff : ℕ) = Nat.shiftLeft 0x3ff (10 * 0) := by decide
  have h1 : (0xffc00 : ℕ) = Nat.shiftLeft 0x3ff (10 * 1) := by decide
  have h2 : (0x3ff00000 : ℕ) = Nat.shiftLeft 0x3ff (10 * 2) := by decide
  have h3 : (0xffc0000000 : ℕ) = Nat.shiftLeft 0x3ff (10 * 3) := by decide
  have h4 : (0x3ff0000000000 : ℕ) = Nat.shiftLeft 0x3ff (10 * 4) := by decide
  have h5 : (0xffc000000000000 : ℕ) = Nat.shiftLeft 0x3ff (10 * 5) := by decide
  have e : perm x k = (Nat.shiftLeft (Nat.land x (Nat.shiftLeft 0x3ff (10 * 0))) (sh 0 k)) |||
      ((Nat.shiftLeft (Nat.land x (Nat.shiftLeft 0x3ff (10 * 1))) (sh 1 k)) ||| ((Nat.shiftLeft (Nat.land x (Nat.shiftLeft 0x3ff (10 * 2))) (sh 2 k)) |||
      ((Nat.shiftLeft (Nat.land x (Nat.shiftLeft 0x3ff (10 * 3))) (sh 3 k)) ||| ((Nat.shiftLeft (Nat.land x (Nat.shiftLeft 0x3ff (10 * 4))) (sh 4 k)) |||
      (Nat.shiftLeft (Nat.land x (Nat.shiftLeft 0x3ff (10 * 5))) (sh 5 k)))))) := by
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]; rfl
  rw [e]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [fld_testBit _ _ _ _ (by norm_num), fld_testBit _ _ _ _ (by norm_num), fld_testBit _ _ _ _ (by norm_num), fld_testBit _ _ _ _ (by norm_num),
    fld_testBit _ _ _ _ (by norm_num), fld_testBit _ _ _ _ (by norm_num)]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
    · exact ⟨3, by norm_num, h⟩
    · exact ⟨4, by norm_num, h⟩
    · exact ⟨5, by norm_num, h⟩
  · rintro ⟨c, hc, h⟩
    interval_cases c
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- If moving the fields of `x` gives `U` and `U` has all marks, the fields of `U` are those of `x` in another order. -/
theorem perm_fields (x U k : ℕ) (h : perm x k = Nat.shiftLeft U 50) (hU : ∀ c : Fin 6, U.testBit (10 * c.val + 9) = true) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ c : Fin 6, ∀ e < 10, U.testBit (10 * (σ c).val + e) = x.testBit (10 * c.val + e) := by
  have key : ∀ i < 6, ∀ e < 10, U.testBit (10 * i + e) = true ↔
      ∃ c < 6, ∃ d, sh c k = 10 * d ∧ d + c = i + 5 ∧ x.testBit (10 * c + e) = true := by
    intro i hi e he
    have h1 : U.testBit (10 * i + e) = (perm x k).testBit (10 * i + e + 50) := by
      rw [h]; change _ = (U <<< 50).testBit _
      rw [Nat.testBit_shiftLeft]; simp
    rw [h1, perm_testBit]
    constructor
    · rintro ⟨c, hc, a1, a2, a3, a4⟩
      obtain ⟨d, hd⟩ : ∃ d, sh c k = 10 * d := ⟨_, rfl⟩
      rw [hd] at a1 a2 a3 a4
      refine ⟨c, hc, d, hd, by omega, ?_⟩
      have : 10 * i + e + 50 - 10 * d = 10 * c + e := by omega
      rwa [this] at a4
    · rintro ⟨c, hc, d, hd, a1, a2⟩
      have : 10 * i + e + 50 - 10 * d = 10 * c + e := by omega
      refine ⟨c, hc, ?_, ?_, ?_, ?_⟩
      · rw [hd]; omega
      · rw [hd]; omega
      · rw [hd]; omega
      · rw [hd, this]; exact a2
  -- the place of `c`
  have hτ : ∀ i : Fin 6, ∃ c : Fin 6, ∃ d, sh c k = 10 * d ∧ d + c.val = i.val + 5 := by
    intro i
    obtain ⟨c, hc, d, h1, h2, -⟩ := (key i.val i.isLt 9 (by norm_num)).1 (hU i)
    exact ⟨⟨c, hc⟩, d, h1, h2⟩
  choose τ d h1 h2 using hτ
  have hinj : Function.Injective τ := by
    intro i j hij
    have a := h2 i; have b := h2 j
    have c := h1 i; have c' := h1 j
    rw [hij] at a c
    apply Fin.ext; omega
  have hbij : Function.Bijective τ := Finite.injective_iff_bijective.1 hinj
  refine ⟨(Equiv.ofBijective τ hbij).symm, ?_⟩
  intro c e he
  set i := (Equiv.ofBijective τ hbij).symm c with hi
  have hc : τ i = c := by rw [hi]; exact (Equiv.ofBijective τ hbij).apply_symm_apply c
  rw [Bool.eq_iff_iff, key i.val i.isLt e he]
  constructor
  · rintro ⟨c', hc', d', a1, a2, a3⟩
    obtain ⟨j, hj⟩ := hbij.2 ⟨c', hc'⟩
    have b1 := h1 j; have b2 := h2 j
    rw [hj] at b1 b2
    simp only at b1 b2
    have : j = i := by apply Fin.ext; omega
    subst this
    rw [← hc, hj]; exact a3
  · intro h3
    have b1 := h1 i; have b2 := h2 i
    rw [hc] at b1 b2
    exact ⟨c.val, c.isLt, _, b1, b2, h3⟩

theorem win_perm {F : Frame n k} {G : Cubic V} (hk : k ≤ 9) (x U : ℕ) (σ : Equiv.Perm (Fin 6))
    (h : ∀ c : Fin 6, ∀ e < 10, U.testBit (10 * (σ c).val + e) = x.testBit (10 * c.val + e)) (hU : Win F G U) : Win F G x := by
  intro E M hM hT
  refine hU E (fun d c => M d (σ.symm c)) ⟨?_, ?_, ?_⟩ ⟨?_, ?_⟩
  · intro d hd; rw [hM.mate d hd]
  · intro d hd
    rw [← hM.card d hd]
    apply Finset.card_bij (fun c _ => σ.symm c)
    · intro c hc; simpa using hc
    · intro a _ b _ hab; exact σ.symm.injective hab
    · intro b hb; exact ⟨σ b, by simpa using hb, by simp⟩
  · intro v hv c; exact hM.vtx v hv _
  · intro c
    have := h (σ.symm c) 9 (by norm_num)
    rw [Equiv.apply_symm_apply] at this
    rw [this]; exact hT.1 _
  · intro e c
    have := h (σ.symm c) e.val (by omega)
    rw [Equiv.apply_symm_apply] at this
    rw [this]; exact hT.2 _ _

/-! ### Symmetries of the patch -/

/-- A symmetry of the patch: `f` moves types as the embedding `E` is moved. -/
def SymOK (F : Frame n k) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} {G : Cubic V} (E : F.P.Emb G), ∃ E' : F.P.Emb G, ∀ M, Outer E M → Outer E' M ∧ ∀ x, HasTy E M x → HasTy E' M (f x)

theorem symOK_id (F : Frame n k) : SymOK F (fun x => x) := fun E => ⟨E, fun _ h => ⟨h, fun _ h' => h'⟩⟩

/-- A symmetry from a table: the new embedding is the old one after `φ` on the vertices and `ψ` on the darts. -/
theorem symOK_of (F : Frame n k) (f : ℕ → ℕ) (φ φ' : Fin n → Fin n) (ψ : Fin n → Equiv.Perm (Fin 3)) (a : Fin k → Fin k)
    (h1 : ∀ p, φ (φ' p) = p) (h1' : ∀ p, φ' (φ p) = p) (h2 : ∀ p i q j, F.P.pm p i = some (q, j) → F.P.pm (φ p) (ψ p i) = some (φ q, ψ q j))
    (h3 : ∀ e, (φ (F.en e).1, ψ (F.en e).1 (F.en e).2) = F.en (a e))
    (h4 : ∀ x (c : Fin 6), (f x).testBit (10 * c.val + 9) = x.testBit (10 * c.val + 9))
    (h5 : ∀ x (c : Fin 6) (e : Fin k), (f x).testBit (10 * c.val + e.val) = x.testBit (10 * c.val + (a e).val)) : SymOK F f := by
  intro V G E
  let E' : F.P.Emb G := ⟨fun p => E.f (φ p), fun p q h => by
      have := E.inj h
      rw [← h1' p, this, h1'], fun p => (ψ p).trans (E.g (φ p)), fun p i q j h => E.edge _ _ _ _ (h2 p i q j h)⟩
  have hd : ∀ x, E'.d x = E.d (φ x.1, ψ x.1 x.2) := fun x => rfl
  have hr : Set.range E'.f = Set.range E.f := by
    ext v; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨φ' p, by change E.f (φ (φ' p)) = _; rw [h1]⟩
  -- an inner dart for the old embedding is one for the new embedding
  have hin : ∀ d, E.Inner d → E'.Inner d := by
    rintro d ⟨⟨p, i⟩, h, h'⟩
    refine ⟨(φ' p, (ψ (φ' p)).symm i), ?_, ?_⟩
    · rw [hd]; simp only [Equiv.apply_symm_apply, h1]; exact h
    · intro h6
      obtain ⟨e, he⟩ := (F.out _ _).1 h6
      have h7 := h3 e
      rw [he] at h7
      simp only [Equiv.apply_symm_apply, h1] at h7
      exact h' ((F.out _ _).2 ⟨_, h7.symm⟩)
  refine ⟨E', fun M hM => ⟨⟨fun d hd' => hM.mate d fun h => hd' (hin d h), fun d hd' => hM.card d fun h => hd' (hin d h), fun v hv => hM.vtx v (by rwa [← hr])⟩, ?_⟩⟩
  intro x hx
  refine ⟨fun c => by rw [h4]; exact hx.1 c, fun e c => ?_⟩
  rw [h5, ← hx.2, hd, h3]

/-! ### Looking into the table -/

theorem hit_sound {F : Frame n k} {G : Cubic V} (hk : k ≤ 9) (C : Prm) (hsym : ∀ a, SymOK F (C.am a)) (B x r : ℕ)
    (hB : ∀ j < B, Good F G (tab C.t j)) (h : hit C B x r = true) : Win F G x := by
  unfold hit at h
  rw [an_true, fr_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : Nat.mod r 0x40000 < B := Nat.le_of_ble_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := hB _ h1
  intro E M hM hT
  obtain ⟨E', hE'⟩ := hsym (Nat.mod (Nat.shiftRight r 28) (Nat.pow 2 C.wa)) E
  obtain ⟨a1, a2⟩ := hE' M hM
  have a3 := a2 x hT
  obtain ⟨σ, hσ⟩ := perm_fields _ _ _ h2 h3.1
  exact win_perm hk _ _ σ hσ h3.2 E' M a1 a3

end BFS
