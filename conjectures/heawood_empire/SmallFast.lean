import conjectures.heawood_empire.SmallRows

/-! # The same check as in `SmallRows.lean`, made fast: the joins and the triangles are given as plain numbers -/

namespace HeawoodEmpire
namespace Num
open Head (HS hnx)
variable (T : Num)

/-- Two labels as one number. -/
def cd (x y : ℤ) : ℕ := (x % T.n).toNat * T.n + (y % T.n).toNat

variable {T} in
theorem cd_inj (n0 : 0 < T.n) {x y x' y' : ℤ} (h : T.cd x y = T.cd x' y') :
    x % T.n = x' % T.n ∧ y % T.n = y' % T.n := by
  unfold cd at h
  have hn : (0 : ℤ) < T.n := by exact_mod_cast n0
  have a1 := Int.emod_nonneg x hn.ne'
  have a2 := Int.emod_nonneg y hn.ne'
  have a3 := Int.emod_nonneg x' hn.ne'
  have a4 := Int.emod_nonneg y' hn.ne'
  have b2 := Int.emod_lt_of_pos y hn
  have b4 := Int.emod_lt_of_pos y' hn
  generalize x % T.n = p at *
  generalize y % T.n = q at *
  generalize x' % T.n = p' at *
  generalize y' % T.n = q' at *
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le a1
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le a2
  obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le a3
  obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le a4
  simp only [Int.toNat_natCast] at h
  have c2 : q < T.n := by exact_mod_cast b2
  have c4 : q' < T.n := by exact_mod_cast b4
  have e1 := congrArg (· % T.n) h
  have e2 := congrArg (· / T.n) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c2, Nat.mod_eq_of_lt c4] at e1
  rw [Nat.mul_comm p, Nat.mul_comm p', Nat.mul_add_div n0, Nat.mul_add_div n0, Nat.div_eq_of_lt c2,
    Nat.div_eq_of_lt c4] at e2
  simp only [Nat.add_zero] at e2
  subst e1 e2; exact ⟨rfl, rfl⟩

/-- A list of numbers as one number: bit `a` is set when `a` is in the list. -/
def bits : List ℕ → ℕ → ℕ
  | [], m => m
  | a :: l, m => bits l (m ||| 1 <<< a)
theorem of_bits {a : ℕ} : ∀ {J : List ℕ} {m : ℕ}, (bits J m).testBit a = true → m.testBit a = true ∨ a ∈ J
  | [], _, h => .inl h
  | b :: J, m, h => by
    rcases of_bits (J := J) h with h | h
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      refine h.imp_right fun h => ?_
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      simp [of_decide_eq_true h]
    · exact .inr (List.mem_cons_of_mem _ h)
theorem of_bits0 {a : ℕ} {J : List ℕ} (h : (bits J 0).testBit a = true) : a ∈ J :=
  (of_bits h).resolve_left (by simp)

/-- No number twice, and none with its bit in `m`. -/
def once : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, m => !m.testBit a && once l (m ||| 1 <<< a)
theorem of_once : ∀ {K : List ℕ} {m : ℕ}, once K m = true → K.Nodup ∧ ∀ a ∈ K, m.testBit a = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | a :: K, m, h => by
    rw [once, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := of_once h.2
    have key : ∀ b ∈ K, m.testBit b = false ∧ b ≠ a := by
      intro b hb
      have := h2 b hb
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow] at this
      exact ⟨this.1, fun e => of_decide_eq_false this.2 e.symm⟩
    refine ⟨List.nodup_cons.2 ⟨fun ha => (key a ha).2 rfl, h1⟩, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact (key b hb).1

/-- The labels `x` and `y` are joined, read off the number `B`. -/
def At (B : ℕ) (x y : ℤ) : Prop := B.testBit (T.cd x y) = true ∨ B.testBit (T.cd y x) = true
instance (B x y) : Decidable (T.At B x y) := by unfold At; infer_instance

/-- `J` are the joins, `K` the triangles that are used, `B` is `J` as one number. -/
def Lists (F S : List (ℤ × ℕ)) (J K : List ℕ) (k0 : 0 < T.k) : Prop :=
  (T.mds k0 F S).map (fun d => T.cd d.1 d.2) = J ∧
    (F.flatMap (T.flT k0) ++ S.flatMap (T.stT k0)).map (fun d => d.1.toNat * T.k + d.2) = K
instance (F S J K k0) : Decidable (T.Lists F S J K k0) := by unfold Lists; infer_instance
def Flat (F : List (ℤ × ℕ)) (B : ℕ) (k0 : 0 < T.k) : Prop :=
  ∀ a ∈ F, T.tw (T.st k0 a) = false ∧ T.At B a.1 (a.1 + T.cu (T.st k0 a))
instance (F B k0) : Decidable (T.Flat F B k0) := by unfold Flat; infer_instance

/-- Every step is there. -/
def Steps (B : ℕ) : Prop :=
  ∀ x < T.n / 2, (∃ s, (T.cu s - (x + 1 : ℕ)) % T.n = 0) ∨ (∃ s, (T.cu s + (x + 1 : ℕ)) % T.n = 0) ∨
    ∀ y < T.n, T.At B (y : ℕ) ((y : ℕ) + (x + 1 : ℕ))
instance (J) : Decidable (T.Steps J) := by unfold Steps; infer_instance

/-- Everything to be checked. -/
def OkQ (F S : List Row) (J K : List ℕ) (B : ℕ) : Prop := (0 < T.n ∧ T.M = 1) ∧ T.Ok1 ∧ T.Ok2 ∧ T.Ok3 ∧
  (∃ k0 : 0 < T.k, T.Lists (ex F) (ex S) J K k0 ∧ T.Flat (ex F) B k0) ∧ once K 0 = true ∧ bits J 0 = B ∧ T.Steps B ∧
  0 < (ex S).length ∧ T.n * (3 * T.k) + 6 * (ex S).length < T.n * (T.n - 1) + 6
instance (F S J K B) : Decidable (T.OkQ F S J K B) := by unfold OkQ; infer_instance

variable {T}
theorem OkQ.okS {F S J K B} (h : T.OkQ F S J K B) : T.OkS F S := by
  obtain ⟨⟨n0, h1⟩, o1, o2, o3, ⟨k0, ⟨a1, a2⟩, a3⟩, a4, a5, a6, a7, a8⟩ := h
  have key : ∀ x y : ℤ, B.testBit (T.cd x y) = true → (x % T.n, y % T.n) ∈ T.mds k0 (ex F) (ex S) := by
    intro x y h
    rw [← a5] at h
    replace h := of_bits0 h
    rw [← a1, List.mem_map] at h
    obtain ⟨d, h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := cd_inj n0 h2
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1
    simp only [Int.emod_emod_of_dvd _ dvd_rfl] at e1 e2
    rw [← e1, ← e2]; exact h1
  refine ⟨⟨n0, h1⟩, o1, o2, o3, ⟨k0, ⟨fun a ha => (a3 a ha).1, fun a ha => ?_⟩, ?_, fun x hx => ?_⟩, ?_, a8⟩
  · exact (a3 a ha).2.imp (key _ _) (key _ _)
  · have a4 := (of_once a4).1
    rw [← a2] at a4; exact a4.of_map _
  · refine (a6 x hx).imp_right (Or.imp_right fun h y hy => ?_)
    exact (h y hy).imp (key _ _) (key _ _)
  · exact List.length_pos_iff.1 a7

end Num
end HeawoodEmpire
