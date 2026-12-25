import Mathlib

/-! # Sets of numbers as the binary digits of one number, so that the kernel checks long lists fast -/

namespace HeawoodEmpire

/-- The numbers of the list as binary digits, put together with "or" and with "plus". -/
def orM (l : List ℕ) : ℕ := l.foldr (fun c a => 2 ^ c ||| a) 0
def adM (l : List ℕ) : ℕ := l.foldr (fun c a => 2 ^ c + a) 0

theorem testBit_orM (l : List ℕ) (c : ℕ) : (orM l).testBit c = true ↔ c ∈ l := by
  induction l with
  | nil => simp [orM]
  | cons d l ih =>
    have : orM (d :: l) = 2 ^ d ||| orM l := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons]
    simp [eq_comm]

theorem or_add_and (a : ℕ) : ∀ b, (a ||| b) + (a &&& b) = a + b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h := ih (a / 2) (by omega) (b / 2)
      have h1 := Nat.or_div_two (a := a) (b := b)
      have h2 := Nat.and_div_two (a := a) (b := b)
      have h3 := Nat.or_mod_two_eq_one (a := a) (b := b)
      have h4 := Nat.and_mod_two_eq_one (a := a) (b := b)
      rw [← h1, ← h2] at h
      omega

theorem or_le_add (a b : ℕ) : a ||| b ≤ a + b := by
  have := or_add_and a b
  omega

theorem orM_le (l : List ℕ) : orM l ≤ adM l := by
  induction l with
  | nil => exact le_rfl
  | cons d l ih => exact (or_le_add _ _).trans (Nat.add_le_add_left ih _)

theorem nodup_of_mask {l : List ℕ} (h : orM l = adM l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons d l ih =>
    have e1 : orM (d :: l) = 2 ^ d ||| orM l := rfl
    have e2 : adM (d :: l) = 2 ^ d + adM l := rfl
    rw [e1, e2] at h
    have h1 := or_le_add (2 ^ d) (orM l)
    have h2 := orM_le l
    refine List.nodup_cons.2 ⟨fun hd => ?_, ih (by omega)⟩
    have h3 : 2 ^ d &&& orM l = 0 := by have := or_add_and (2 ^ d) (orM l); omega
    have h4 := congrArg (Nat.testBit · d) h3
    simp [Nat.testBit_and, (testBit_orM l d).2 hd] at h4

theorem sub_of_mask {l l' : List ℕ} (h : orM l ||| orM l' = orM l') {c : ℕ} (hc : c ∈ l) : c ∈ l' := by
  rw [← testBit_orM, ← h, Nat.testBit_or, (testBit_orM l c).2 hc, Bool.true_or]

/-- In a list of lists without repetition a number tells where it comes from. -/
theorem pick {α : Type} {L : List α} {h : α → List ℕ} (hn : (L.flatMap h).Nodup) {x y : α} (hx : x ∈ L)
    (hy : y ∈ L) {c : ℕ} (h1 : c ∈ h x) (h2 : c ∈ h y) : x = y := by
  by_contra hne
  have := (List.nodup_flatMap.1 hn).2
  have key : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (h a).Disjoint (h b) := by
    clear hx hy hne h1 h2 hn
    induction L with
    | nil => intro a ha; simp at ha
    | cons d L ih =>
      obtain ⟨p1, p2⟩ := List.pairwise_cons.1 this
      intro a ha b hb hab
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact p1 b hb'
      · exact (p1 a ha').symm
      · exact ih p2 a ha' b hb' hab
  exact key x hx y hy hne h1 h2

end HeawoodEmpire
