import conjectures.heawood_empire.CycMerge2

/-!
# Turning a corner that touches three different countries

The three countries become one.  So one drawing with a list of such corners gives a drawing for
`m`, `m - 2`, `m - 4`, ... countries to an empire.
-/

open Function

namespace HeawoodEmpire
namespace Cyc
variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- `κ` tells the countries of an empire apart, there are `m` of them, and the surface is in one piece. -/
structure Fac (E : Cyc n S) (κ : S → ℕ) (m : ℕ) : Prop where
  v : ∀ s, κ (E.g s) = κ (E.nx s)
  sep : ∀ G : S → Prop, (∀ s, G (E.g s) = G (E.nx s)) → ∀ s s', κ s = κ s' → G s = G s'
  card : (Finset.univ.image κ).card = m
  conn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root)

/-- The corner of the side `a` turned over. -/
def turn (E : Cyc n S) (a : S) : Cyc n S where
  c := E.c
  nx := fun s => if s = a ∨ s = E.nx a ∨ s = E.nx (E.nx a) then E.nx (E.nx s) else E.nx s
  nx3 := fun s => by
    by_cases h : s = a ∨ s = E.nx a ∨ s = E.nx (E.nx a)
    · have h1 : E.nx (E.nx s) = a ∨ E.nx (E.nx s) = E.nx a ∨ E.nx (E.nx s) = E.nx (E.nx a) := by
        rcases h with rfl | rfl | rfl <;> simp [E.nx3]
      have h2 : E.nx s = a ∨ E.nx s = E.nx a ∨ E.nx s = E.nx (E.nx a) := by
        rcases h with rfl | rfl | rfl <;> simp [E.nx3]
      simp only [ite_eq_left h, ite_eq_left h1, E.nx3, ite_eq_left h2]
    · have h1 : ¬ (E.nx s = a ∨ E.nx s = E.nx a ∨ E.nx s = E.nx (E.nx a)) := by
        rintro (e | e | e)
        · exact h (.inr (.inr (by rw [← e, E.nx3])))
        · exact h (.inl (by rw [← E.nx3 s, e, E.nx3]))
        · exact h (.inr (.inl (by rw [← E.nx3 s, e, E.nx3])))
      have h2 : ¬ (E.nx (E.nx s) = a ∨ E.nx (E.nx s) = E.nx a ∨ E.nx (E.nx s) = E.nx (E.nx a)) := by
        rintro (e | e | e)
        · exact h (.inr (.inl (by rw [← e, E.nx3])))
        · exact h (.inr (.inr (by rw [← e, E.nx3])))
        · exact h (.inl (by rw [← E.nx3 s, e, E.nx3]))
      simp only [ite_eq_right h, ite_eq_right h1, ite_eq_right h2, E.nx3]
  nx_ne := fun s h => by
    split_ifs at h with h1
    · have := congrArg E.nx h
      rw [E.nx3] at this
      exact E.nx_ne s this.symm
    · exact E.nx_ne s h
  sum := fun s => by
    by_cases h : s = a ∨ s = E.nx a ∨ s = E.nx (E.nx a)
    · have h1 : E.nx (E.nx s) = a ∨ E.nx (E.nx s) = E.nx a ∨ E.nx (E.nx s) = E.nx (E.nx a) := by
        rcases h with rfl | rfl | rfl <;> simp [E.nx3]
      simp only [ite_eq_left h, ite_eq_left h1, E.nx3]
      linear_combination E.sum s
    · have h1 : ¬ (E.nx s = a ∨ E.nx s = E.nx a ∨ E.nx s = E.nx (E.nx a)) := by
        rintro (e | e | e)
        · exact h (.inr (.inr (by rw [← e, E.nx3])))
        · exact h (.inl (by rw [← E.nx3 s, e, E.nx3]))
        · exact h (.inr (.inl (by rw [← E.nx3 s, e, E.nx3])))
      simp only [ite_eq_right h, ite_eq_right h1]
      exact E.sum s
  g := E.g
  g_g := E.g_g
  tw := E.tw
  tw_g := E.tw_g
  c_g0 := E.c_g0
  c_g1 := E.c_g1
  g_ne := E.g_ne
  root := E.root
  pos := fun s => if s = a ∨ s = E.nx a ∨ s = E.nx (E.nx a) then - E.pos (E.nx s) else E.pos s
  pos_nx := fun s => by
    by_cases h : s = a ∨ s = E.nx a ∨ s = E.nx (E.nx a)
    · have h1 : E.nx (E.nx s) = a ∨ E.nx (E.nx s) = E.nx a ∨ E.nx (E.nx s) = E.nx (E.nx a) := by
        rcases h with rfl | rfl | rfl <;> simp [E.nx3]
      simp only [ite_eq_left h, ite_eq_left h1, E.nx3, E.pos_nx]
      ring
    · have h1 : ¬ (E.nx s = a ∨ E.nx s = E.nx a ∨ E.nx s = E.nx (E.nx a)) := by
        rintro (e | e | e)
        · exact h (.inr (.inr (by rw [← e, E.nx3])))
        · exact h (.inl (by rw [← E.nx3 s, e, E.nx3]))
        · exact h (.inr (.inl (by rw [← E.nx3 s, e, E.nx3])))
      simp only [ite_eq_right h, ite_eq_right h1, E.pos_nx]

omit [Fintype S] [DecidableEq S] in
/-- Going round from `b`, all the way to the one before it. -/
theorem run_back [Finite S] (p : Equiv.Perm S) (G : S → Prop) (b z : S) (hz : p z = b)
    (h : ∀ i : ℕ, (p ^ i) b ≠ z → G (p ((p ^ i) b)) = G ((p ^ i) b)) : G z = G b := by
  classical
  have ex : ∃ i : ℕ, (p ^ i) b = z := by
    obtain ⟨N, h0, hN⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite p)
    refine ⟨N - 1, p.injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h0, hN, hz]; rfl
  have key : ∀ i ≤ Nat.find ex, G ((p ^ i) b) = G b := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [pow_succ', Equiv.Perm.mul_apply, h i (Nat.find_min ex (by omega)), ih (by omega)]
  have := key _ le_rfl
  rwa [Nat.find_spec ex] at this

/-- The countries after the corner is turned. -/
def mrg1 (x y z v : ℕ) : ℕ := if v = x ∨ v = y then z else v

theorem Fac.turn {E : Cyc n S} {κ : S → ℕ} {m : ℕ} (f : E.Fac κ m) (htw : ∀ s, E.tw s = false) (a : S)
    (h1 : κ a ≠ κ (E.nx a)) (h2 : κ (E.nx a) ≠ κ (E.nx (E.nx a))) (h3 : κ a ≠ κ (E.nx (E.nx a))) :
    (E.turn a).Fac (fun s => mrg1 (κ a) (κ (E.nx a)) (κ (E.nx (E.nx a))) (κ s)) (m - 2) := by
  set b := E.nx a with hb
  set d := E.nx b with hd
  have nd : E.nx d = a := E.nx3 a
  have nx' : ∀ s, (E.turn a).nx s = if s = a ∨ s = b ∨ s = d then E.nx (E.nx s) else E.nx s := fun _ => rfl
  have hv : ∀ s, mrg1 (κ a) (κ b) (κ d) (κ (E.g s)) = mrg1 (κ a) (κ b) (κ d) (κ ((E.turn a).nx s)) := by
    intro s
    rw [f.v, nx']
    split_ifs with h
    · rcases h with rfl | rfl | rfl
      · rw [← hb, ← hd]; simp [mrg1]
      · rw [← hd, nd]; simp [mrg1]
      · rw [nd, ← hb]; simp [mrg1]
    · rfl
  have hsep : ∀ G : S → Prop, (∀ s, G (E.g s) = G ((E.turn a).nx s)) → ∀ s s',
      mrg1 (κ a) (κ b) (κ d) (κ s) = mrg1 (κ a) (κ b) (κ d) (κ s') → G s = G s' := by
    intro G hG
    let p : Equiv.Perm S := ⟨fun s => E.nx (E.g s), fun s => E.g (E.nx (E.nx s)),
      fun s => by simp [E.nx3, E.g_g], fun s => by simp [E.nx3, E.g_g]⟩
    have pv : ∀ s, p s = E.nx (E.g s) := fun _ => rfl
    have pκ : ∀ s, κ (p s) = κ s := fun s => by rw [pv, ← f.v, E.g_g]
    have piκ : ∀ (i : ℕ) s, κ ((p ^ i) s) = κ s := by
      intro i
      induction i with
      | zero => intro s; rfl
      | succ i ih => intro s; rw [pow_succ', Equiv.Perm.mul_apply, pκ, ih]
    have out : ∀ s, E.g s ≠ a → E.g s ≠ b → E.g s ≠ d → G (p s) = G s := by
      intro s e1 e2 e3
      have := hG (E.g s)
      rw [E.g_g, nx', ite_eq_right (by tauto)] at this
      exact this.symm
    have ga : G (E.g a) = G d := by rw [hG, nx', ite_eq_left (.inl rfl)]
    have gb : G (E.g b) = G a := by rw [hG, nx', ite_eq_left (.inr (.inl rfl)), ← hd, nd]
    have gd : G (E.g d) = G b := by rw [hG, nx', ite_eq_left (.inr (.inr rfl)), nd]
    have ka : κ (E.g a) = κ b := f.v a
    have kb : κ (E.g b) = κ d := f.v b
    have kd : κ (E.g d) = κ a := by rw [f.v, nd]
    have back : ∀ t, (t = a ∨ t = b ∨ t = d) → G (E.g t) = G (E.nx t) := by
      intro t ht
      refine run_back p G _ _ (by rw [pv, E.g_g]) fun i hi => ?_
      have hκ := piκ i (E.nx t)
      have inv : ∀ u, E.g ((p ^ i) (E.nx t)) = u → (p ^ i) (E.nx t) = E.g u := fun u e => by rw [← e, E.g_g]
      refine out _ ?_ ?_ ?_ <;> intro e <;>
      · rw [inv _ e] at hκ hi
        rcases ht with rfl | rfl | rfl
        all_goals first
          | exact hi rfl
          | (simp only [ka, kb, kd, nd, ← hb, ← hd] at hκ
             first | exact h1 hκ | exact h2 hκ | exact h3 hκ | exact h1 hκ.symm | exact h2 hκ.symm
                   | exact h3 hκ.symm)
    have lk : ∀ s, G (E.g s) = G (E.nx s) := by
      intro s
      by_cases h : s = a ∨ s = b ∨ s = d
      · exact back s h
      · rw [hG, nx', ite_eq_right h]
    have S0 := f.sep G lk
    have e1 : G b = G d := by rw [← ga, back a (.inl rfl)]
    have e2 : G d = G a := by rw [← gb, back b (.inr (.inl rfl))]
    intro s s' h
    have val : ∀ s, κ s = κ a ∨ κ s = κ b ∨ κ s = κ d → G s = G d := by
      rintro s (h | h | h)
      · rw [S0 _ _ h, e2]
      · rw [S0 _ _ h, e1]
      · exact S0 _ _ h
    unfold mrg1 at h
    split_ifs at h with u1 u2 u2
    · rw [val s (by tauto), val s' (by tauto)]
    · rw [val s (by tauto), val s' (.inr (.inr h.symm))]
    · rw [val s (.inr (.inr h)), val s' (by tauto)]
    · exact S0 _ _ h
  refine ⟨hv, hsep, ?_, ?_⟩
  · have : Finset.univ.image (fun s => mrg1 (κ a) (κ b) (κ d) (κ s)) =
        ((Finset.univ.image κ).erase (κ a)).erase (κ b) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨s, rfl⟩
        unfold mrg1
        split_ifs with h
        · exact ⟨h2.symm, h3.symm, d, rfl⟩
        · push Not at h
          exact ⟨h.2, h.1, s, rfl⟩
      · rintro ⟨e1, e2, s, rfl⟩
        exact ⟨s, by simp [mrg1, e1, e2]⟩
    rw [this, Finset.card_erase_of_mem, Finset.card_erase_of_mem, f.card]
    · omega
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact Finset.mem_erase.2 ⟨h1.symm, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro F hF
    have sh1 : ∀ s, (E.turn a).sh s = E.c s := fun s => by
      have : (E.turn a).tw s = false := htw s
      simp only [sh, this]; rfl
    have sh2 : ∀ s, E.sh s = E.c s := fun s => by simp [sh, htw s]
    have cg : ∀ s, E.c (E.g s) = -E.c s := fun s => E.c_g0 s (htw s)
    have H1 : ∀ x s, F (x + E.c s, (E.turn a).nx s) = F (x, s) := hF.1
    have H2 : ∀ x s, F (x + E.c s, E.g s) = F (x, s) := fun x s => by
      have := hF.2 x s
      rw [sh1, Bool.false_xor] at this; exact this
    refine f.conn F ⟨fun x s => ?_, fun x s => ?_⟩
    · have := hsep (fun s' => F (x + E.c s, s') = true) (fun s' => ?_) (E.nx s) (E.g s) (by rw [f.v])
      · rw [← H2 x s]; exact Bool.eq_iff_iff.2 (iff_of_eq this)
      · have q1 := H2 (x + E.c s - E.c s') s'
        have q2 := H1 (x + E.c s - E.c s') s'
        rw [sub_add_cancel] at q1 q2
        simp only [q1, q2]
    · rw [sh2, Bool.false_xor]; exact H2 x s

end Cyc
end HeawoodEmpire
