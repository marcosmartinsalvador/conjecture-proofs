import conjectures.tripartite_odd.Cover

/-!
# The sizes `r, r, k r` for even `k` and even `r` (PROOF.md, section 9, the case `b = 2`)

Write `k = 2 h + 2`, `r = 2 m`. Parts `A = B = Γ = ZMod 2 × ZMod m` and
`C = (Fin 4 × ZMod m) ⊕ (Fin (2 h) × Γ)`; one cycle of length `4 h + 5` for each pair
`(i, j) ∈ Γ × Γ` (`be_w`), with offsets `e l` (`l < h`) different from `0`, `δ = (1, 0)` and
each other. The checks of `decomp_of_cover`: `be_inj`, `be_part`, and the covering lemmas
`be_cov_*`.
-/

namespace TripartiteOdd

abbrev BeG (m : ℕ) : Type := ZMod 2 × ZMod m
abbrev BeC (h m : ℕ) : Type := (Fin 4 × ZMod m) ⊕ (Fin (2 * h) × BeG m)
abbrev BeV (h m : ℕ) : Type := BeG m ⊕ BeG m ⊕ BeC h m

def be_d (m : ℕ) : BeG m := (1, 0)

def be_zc (a b : ZMod 2) : Fin 4 := if a = b then 2 else if a = 0 then 3 else 0
def be_xc (a b : ZMod 2) : Fin 4 := if a = b then (if a = 0 then 0 else 3) else 1

lemma be_z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma be_zc_ne_xc (a b : ZMod 2) : be_zc a b ≠ be_xc a b := by
  revert a b; decide

lemma be_one_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma be_one_one : (1 : ZMod 2) + 1 = 0 := by decide

def be_w (h m : ℕ) (e : ℕ → BeG m) (k : BeG m × BeG m) (p : ℕ) : BeV h m :=
  if h0 : p % (4 * h + 5) = 0 then Sum.inr (Sum.inl k.2)
  else if hq : p % (4 * h + 5) < 4 * h + 1 then
    if (p % (4 * h + 5) - 1) % 4 = 0 then
      Sum.inr (Sum.inr (Sum.inr (⟨2 * ((p % (4 * h + 5) - 1) / 4), by omega⟩, k.1 + k.2)))
    else if (p % (4 * h + 5) - 1) % 4 = 1 then
      Sum.inl (k.1 + e ((p % (4 * h + 5) - 1) / 4))
    else if (p % (4 * h + 5) - 1) % 4 = 2 then
      Sum.inr (Sum.inr (Sum.inr (⟨2 * ((p % (4 * h + 5) - 1) / 4) + 1, by omega⟩, k.1 + k.2)))
    else Sum.inr (Sum.inl (k.2 + e ((p % (4 * h + 5) - 1) / 4)))
  else if p % (4 * h + 5) = 4 * h + 1 then Sum.inl k.1
  else if p % (4 * h + 5) = 4 * h + 2 then
    Sum.inr (Sum.inr (Sum.inl (be_zc k.1.1 k.2.1, k.1.2 + k.2.2)))
  else if p % (4 * h + 5) = 4 * h + 3 then
    (if k.1.1 = k.2.1 then Sum.inr (Sum.inl (k.2 + be_d m)) else Sum.inl (k.1 + be_d m))
  else Sum.inr (Sum.inr (Sum.inl (be_xc k.1.1 k.2.1, k.1.2 + k.2.2)))

section
variable {h m : ℕ} (e : ℕ → BeG m) (k : BeG m × BeG m) {p l : ℕ}

lemma be_w_0 (hp : p % (4 * h + 5) = 0) : be_w h m e k p = Sum.inr (Sum.inl k.2) := by
  simp [be_w, hp]

lemma be_w_1 (hl : l < h) (hp : p % (4 * h + 5) = 4 * l + 1) :
    be_w h m e k p = Sum.inr (Sum.inr (Sum.inr (⟨2 * l, by omega⟩, k.1 + k.2))) := by
  have h1 : (4 * l + 1 - 1) % 4 = 0 := by omega
  have h2 : (4 * l + 1 - 1) / 4 = l := by omega
  simp only [be_w, hp, h1, h2]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_w_2 (hl : l < h) (hp : p % (4 * h + 5) = 4 * l + 2) :
    be_w h m e k p = Sum.inl (k.1 + e l) := by
  have h1 : (4 * l + 2 - 1) % 4 = 1 := by omega
  have h2 : (4 * l + 2 - 1) / 4 = l := by omega
  simp only [be_w, hp, h1, h2]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_w_3 (hl : l < h) (hp : p % (4 * h + 5) = 4 * l + 3) :
    be_w h m e k p = Sum.inr (Sum.inr (Sum.inr (⟨2 * l + 1, by omega⟩, k.1 + k.2))) := by
  have h1 : (4 * l + 3 - 1) % 4 = 2 := by omega
  have h2 : (4 * l + 3 - 1) / 4 = l := by omega
  simp only [be_w, hp, h1, h2]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_w_4 (hl : l < h) (hp : p % (4 * h + 5) = 4 * l + 4) :
    be_w h m e k p = Sum.inr (Sum.inl (k.2 + e l)) := by
  have h1 : (4 * l + 4 - 1) % 4 = 3 := by omega
  have h2 : (4 * l + 4 - 1) / 4 = l := by omega
  simp only [be_w, hp, h1, h2]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_w_5 (hp : p % (4 * h + 5) = 4 * h + 1) : be_w h m e k p = Sum.inl k.1 := by
  simp only [be_w, hp]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_w_6 (hp : p % (4 * h + 5) = 4 * h + 2) :
    be_w h m e k p = Sum.inr (Sum.inr (Sum.inl (be_zc k.1.1 k.2.1, k.1.2 + k.2.2))) := by
  simp only [be_w, hp]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_w_7 (hp : p % (4 * h + 5) = 4 * h + 3) :
    be_w h m e k p = (if k.1.1 = k.2.1 then Sum.inr (Sum.inl (k.2 + be_d m))
      else Sum.inl (k.1 + be_d m)) := by
  simp only [be_w, hp]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_w_8 (hp : p % (4 * h + 5) = 4 * h + 4) :
    be_w h m e k p = Sum.inr (Sum.inr (Sum.inl (be_xc k.1.1 k.2.1, k.1.2 + k.2.2))) := by
  simp only [be_w, hp]
  split_ifs <;> first | rfl | contradiction | omega

lemma be_val (hp : p < 4 * h + 5) :
    (p = 0 ∧ be_w h m e k p = Sum.inr (Sum.inl k.2)) ∨
    (∃ l, ∃ hl : l < h, p = 4 * l + 1 ∧
      be_w h m e k p = Sum.inr (Sum.inr (Sum.inr (⟨2 * l, by omega⟩, k.1 + k.2)))) ∨
    (∃ l, l < h ∧ p = 4 * l + 2 ∧ be_w h m e k p = Sum.inl (k.1 + e l)) ∨
    (∃ l, ∃ hl : l < h, p = 4 * l + 3 ∧
      be_w h m e k p = Sum.inr (Sum.inr (Sum.inr (⟨2 * l + 1, by omega⟩, k.1 + k.2)))) ∨
    (∃ l, l < h ∧ p = 4 * l + 4 ∧ be_w h m e k p = Sum.inr (Sum.inl (k.2 + e l))) ∨
    (p = 4 * h + 1 ∧ be_w h m e k p = Sum.inl k.1) ∨
    (p = 4 * h + 2 ∧
      be_w h m e k p = Sum.inr (Sum.inr (Sum.inl (be_zc k.1.1 k.2.1, k.1.2 + k.2.2)))) ∨
    (p = 4 * h + 3 ∧ k.1.1 = k.2.1 ∧ be_w h m e k p = Sum.inr (Sum.inl (k.2 + be_d m))) ∨
    (p = 4 * h + 3 ∧ k.1.1 ≠ k.2.1 ∧ be_w h m e k p = Sum.inl (k.1 + be_d m)) ∨
    (p = 4 * h + 4 ∧
      be_w h m e k p = Sum.inr (Sum.inr (Sum.inl (be_xc k.1.1 k.2.1, k.1.2 + k.2.2)))) := by
  have hm : p % (4 * h + 5) = p := Nat.mod_eq_of_lt hp
  by_cases h0 : p = 0
  · exact Or.inl ⟨h0, be_w_0 e k (by omega)⟩
  by_cases hs : p ≤ 4 * h
  · have hl : (p - 1) / 4 < h := by omega
    have : (p - 1) % 4 = 0 ∨ (p - 1) % 4 = 1 ∨ (p - 1) % 4 = 2 ∨ (p - 1) % 4 = 3 := by omega
    rcases this with r | r | r | r
    · exact Or.inr (Or.inl ⟨_, hl, by omega, be_w_1 e k hl (by omega)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, hl, by omega, be_w_2 e k hl (by omega)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hl, by omega, be_w_3 e k hl (by omega)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hl, by omega, be_w_4 e k hl (by omega)⟩))))
  have : p = 4 * h + 1 ∨ p = 4 * h + 2 ∨ p = 4 * h + 3 ∨ p = 4 * h + 4 := by omega
  rcases this with r | r | r | r
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, be_w_5 e k (by omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, be_w_6 e k (by omega)⟩))))))
  · rw [be_w_7 e k (by omega)]
    by_cases hc : k.1.1 = k.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hc, by simp [hc]⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hc, by simp [hc]⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, be_w_8 e k (by omega)⟩))))))))

end

lemma be_d_ne {m : ℕ} : be_d m ≠ 0 := by
  intro hd
  have := congrArg Prod.fst hd
  exact be_one_ne this

lemma be_inj {h m : ℕ} (e : ℕ → BeG m)
    (he_inj : ∀ a b, a < h → b < h → e a = e b → a = b)
    (he0 : ∀ a, a < h → e a ≠ 0) (hed : ∀ a, a < h → e a ≠ be_d m)
    (k : BeG m × BeG m) (p q : ℕ) (hp : p < 4 * h + 5) (hq : q < 4 * h + 5)
    (heq : be_w h m e k p = be_w h m e k q) : p = q := by
  rcases be_val e k hp with ⟨r1, v1⟩ | ⟨l1, hl1, r1, v1⟩ | ⟨l1, hl1, r1, v1⟩ | ⟨l1, hl1, r1, v1⟩ |
      ⟨l1, hl1, r1, v1⟩ | ⟨r1, v1⟩ | ⟨r1, v1⟩ | ⟨r1, c1, v1⟩ | ⟨r1, c1, v1⟩ | ⟨r1, v1⟩ <;>
  rcases be_val e k hq with ⟨r2, v2⟩ | ⟨l2, hl2, r2, v2⟩ | ⟨l2, hl2, r2, v2⟩ | ⟨l2, hl2, r2, v2⟩ |
      ⟨l2, hl2, r2, v2⟩ | ⟨r2, v2⟩ | ⟨r2, v2⟩ | ⟨r2, c2, v2⟩ | ⟨r2, c2, v2⟩ | ⟨r2, v2⟩ <;>
  rw [v1, v2] at heq <;>
  simp at heq <;>
  first
  | omega
  | exact (he0 _ (by omega) heq).elim
  | exact (hed _ (by omega) heq).elim
  | exact (hed _ (by omega) heq.symm).elim
  | exact (be_d_ne heq).elim
  | exact (be_zc_ne_xc _ _ heq).elim
  | exact (be_zc_ne_xc _ _ heq.symm).elim
  | (have := he_inj _ _ (by omega) (by omega) heq; omega)

lemma be_w_mod {h m : ℕ} (e : ℕ → BeG m) (k : BeG m × BeG m) (p : ℕ) :
    be_w h m e k (p % (4 * h + 5)) = be_w h m e k p := by
  unfold be_w; simp only [Nat.mod_mod]

lemma be_succ_mod (L p : ℕ) (hL : 0 < L) :
    (p + 1) % L = if p % L + 1 = L then 0 else p % L + 1 := by
  have hd := Nat.div_add_mod p L
  have hlt := Nat.mod_lt p hL
  have : p + 1 = (p % L + 1) + L * (p / L) := by omega
  rw [this, Nat.add_mul_mod_self_left]
  split_ifs with hc
  · rw [hc, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma be_part {h m : ℕ} (e : ℕ → BeG m) (k : BeG m × BeG m) (p : ℕ) :
    prt (be_w h m e k p) ≠ prt (be_w h m e k (p + 1)) := by
  rw [← be_w_mod e k p, ← be_w_mod e k (p + 1), be_succ_mod _ _ (by omega)]
  have hq := Nat.mod_lt p (show 0 < 4 * h + 5 by omega)
  split_ifs with hc
  · rw [be_w_8 e k (p := p % (4 * h + 5)) (by rw [Nat.mod_mod]; omega), be_w_0 e k (by simp)]
    simp [prt]
  · rcases be_val e k hq with ⟨r1, v1⟩ | ⟨l1, hl1, r1, v1⟩ | ⟨l1, hl1, r1, v1⟩ | ⟨l1, hl1, r1, v1⟩ |
        ⟨l1, hl1, r1, v1⟩ | ⟨r1, v1⟩ | ⟨r1, v1⟩ | ⟨r1, c1, v1⟩ | ⟨r1, c1, v1⟩ | ⟨r1, v1⟩ <;>
    rcases be_val e k (show p % (4 * h + 5) + 1 < 4 * h + 5 by omega) with
        ⟨r2, v2⟩ | ⟨l2, hl2, r2, v2⟩ | ⟨l2, hl2, r2, v2⟩ | ⟨l2, hl2, r2, v2⟩ |
        ⟨l2, hl2, r2, v2⟩ | ⟨r2, v2⟩ | ⟨r2, v2⟩ | ⟨r2, c2, v2⟩ | ⟨r2, c2, v2⟩ | ⟨r2, v2⟩ <;>
    rw [v1, v2] <;>
    first
    | omega
    | simp [prt]
    | exact (c2 c1).elim
    | exact (c1 c2).elim

def be_cov (h m : ℕ) (e : ℕ → BeG m) (u v : BeV h m) : Prop :=
  ∃ k p, (be_w h m e k p = u ∧ be_w h m e k (p + 1) = v) ∨
    (be_w h m e k p = v ∧ be_w h m e k (p + 1) = u)

lemma be_cov_symm {h m : ℕ} {e : ℕ → BeG m} {u v : BeV h m} (hc : be_cov h m e u v) :
    be_cov h m e v u := by
  obtain ⟨k, p, hk⟩ := hc
  exact ⟨k, p, hk.symm⟩

lemma be_m {L p q : ℕ} (hp : p < L) (hq : p = q) : p % L = q := by
  rw [Nat.mod_eq_of_lt hp, hq]

lemma be_m0 {L p : ℕ} (hp : p = L) : p % L = 0 := by
  rw [hp, Nat.mod_self]

section
variable {h m : ℕ} (e : ℕ → BeG m)

lemma be_cov_AC0 (a : BeG m) (c : Fin 4) (x : ZMod m) :
    be_cov h m e (Sum.inl a) (Sum.inr (Sum.inr (Sum.inl (c, x)))) := by
  obtain ⟨a1, a2⟩ := a
  rcases be_z2 a1 with rfl | rfl <;> fin_cases c
  · refine ⟨((1, a2), (0, x - a2)), 4 * h + 2, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((1, a2), (0, x - a2)), 4 * h + 3, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((0, a2), (0, x - a2)), 4 * h + 1, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((0, a2), (1, x - a2)), 4 * h + 1, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((1, a2), (0, x - a2)), 4 * h + 1, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((0, a2), (1, x - a2)), 4 * h + 3, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((1, a2), (1, x - a2)), 4 * h + 1, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((0, a2), (1, x - a2)), 4 * h + 2, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]

lemma be_cov_BC0 (b : BeG m) (c : Fin 4) (x : ZMod m) :
    be_cov h m e (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr (Sum.inl (c, x)))) := by
  obtain ⟨b1, b2⟩ := b
  rcases be_z2 b1 with rfl | rfl <;> fin_cases c
  · refine ⟨((0, x - b2), (0, b2)), 4 * h + 4, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((1, x - b2), (0, b2)), 4 * h + 4, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((1, x - b2), (1, b2)), 4 * h + 2, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((1, x - b2), (1, b2)), 4 * h + 3, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((0, x - b2), (0, b2)), 4 * h + 3, Or.inl ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((0, x - b2), (1, b2)), 4 * h + 4, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((0, x - b2), (0, b2)), 4 * h + 2, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]
  · refine ⟨((1, x - b2), (1, b2)), 4 * h + 4, Or.inr ⟨?_, ?_⟩⟩ <;> (first | rw [be_w_0 e _ (be_m0 (by omega))] | rw [be_w_5 e _ (be_m (by omega) (by omega))] | rw [be_w_6 e _ (be_m (by omega) (by omega))] | rw [be_w_7 e _ (be_m (by omega) (by omega))] | rw [be_w_8 e _ (be_m (by omega) (by omega))]) <;>
      simp [be_zc, be_xc, be_d, be_one_one]

lemma be_cov_AB (hh : 1 ≤ h) (a b : BeG m) :
    be_cov h m e (Sum.inl a) (Sum.inr (Sum.inl b)) := by
  refine ⟨(a, b - e (h - 1)), 4 * h, Or.inr ⟨?_, ?_⟩⟩
  · rw [be_w_4 e _ (l := h - 1) (by omega) (be_m (by omega) (by omega))]
    simp
  · rw [be_w_5 e _ (be_m (by omega) (by omega))]

lemma be_cov_ACn (a : BeG m) (n : Fin (2 * h)) (γ : BeG m) :
    be_cov h m e (Sum.inl a) (Sum.inr (Sum.inr (Sum.inr (n, γ)))) := by
  obtain ⟨n, hn⟩ := n
  have hl : n / 2 < h := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  · refine ⟨(a - e (n / 2), γ - (a - e (n / 2))), 4 * (n / 2) + 1, Or.inr ⟨?_, ?_⟩⟩
    · rw [be_w_1 e _ hl (be_m (by omega) (by omega))]
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨by omega, by abel⟩
    · rw [be_w_2 e _ hl (be_m (by omega) (by omega))]
      simp
  · refine ⟨(a - e (n / 2), γ - (a - e (n / 2))), 4 * (n / 2) + 2, Or.inl ⟨?_, ?_⟩⟩
    · rw [be_w_2 e _ hl (be_m (by omega) (by omega))]
      simp
    · rw [be_w_3 e _ hl (be_m (by omega) (by omega))]
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨by omega, by abel⟩

lemma be_cov_BCn (b : BeG m) (n : Fin (2 * h)) (γ : BeG m) :
    be_cov h m e (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr (Sum.inr (n, γ)))) := by
  obtain ⟨n, hn⟩ := n
  have hl : n / 2 < h := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  · rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
    · refine ⟨(γ - b, b), 0, Or.inl ⟨?_, ?_⟩⟩
      · rw [be_w_0 e _ (by simp)]
      · rw [be_w_1 e _ (l := 0) (by omega) (be_m (by omega) (by omega))]
        simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
        exact ⟨by omega, by abel⟩
    · refine ⟨(γ - (b - e (n / 2 - 1)), b - e (n / 2 - 1)), 4 * (n / 2 - 1) + 4, Or.inl ⟨?_, ?_⟩⟩
      · rw [be_w_4 e _ (l := n / 2 - 1) (by omega) (be_m (by omega) (by omega))]
        simp
      · rw [be_w_1 e _ hl (be_m (by omega) (by omega))]
        simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
        exact ⟨by omega, by abel⟩
  · refine ⟨(γ - (b - e (n / 2)), b - e (n / 2)), 4 * (n / 2) + 3, Or.inr ⟨?_, ?_⟩⟩
    · rw [be_w_3 e _ hl (be_m (by omega) (by omega))]
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨by omega, by abel⟩
    · rw [be_w_4 e _ hl (be_m (by omega) (by omega))]
      simp

end

lemma be_card_G (m : ℕ) [NeZero m] : Fintype.card (BeG m) = 2 * m := by
  simp [BeG, Fintype.card_prod, ZMod.card]

lemma be_card_C (h m : ℕ) [NeZero m] : Fintype.card (BeC h m) = (2 * h + 2) * (2 * m) := by
  simp [BeC, BeG, Fintype.card_sum, Fintype.card_prod, ZMod.card]
  ring

lemma be_offsets (h m : ℕ) [NeZero m] (hh : h + 2 ≤ 2 * m) :
    ∃ e : ℕ → BeG m, (∀ a b, a < h → b < h → e a = e b → a = b) ∧
      (∀ a, a < h → e a ≠ 0) ∧ (∀ a, a < h → e a ≠ be_d m) := by
  classical
  have hc : Fintype.card {γ : BeG m // γ ≠ 0 ∧ γ ≠ be_d m} = 2 * m - 2 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun γ : BeG m => γ ≠ 0 ∧ γ ≠ be_d m) =
        (Finset.univ.erase (0 : BeG m)).erase (be_d m) := by
      ext γ; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [be_d_ne]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, be_card_G]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin h) (β := {γ : BeG m // γ ≠ 0 ∧ γ ≠ be_d m}) (by rw [hc, Fintype.card_fin]; omega)
  refine ⟨fun l => if hl : l < h then (f ⟨l, hl⟩).1 else 0, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    simp only [ha, hb, dite_true] at hab
    have := f.injective (Subtype.ext hab)
    simpa using this
  · intro a ha
    simp only [ha, dite_true]
    exact (f ⟨a, ha⟩).2.1
  · intro a ha
    simp only [ha, dite_true]
    exact (f ⟨a, ha⟩).2.2

lemma be_main (h m : ℕ) [NeZero m] (hh : 1 ≤ h) (hhm : h + 2 ≤ 2 * m) :
    HasCycleDecomposition (4 * h + 5) (2 * m) (2 * m) ((2 * h + 2) * (2 * m)) := by
  obtain ⟨e, he_inj, he0, hed⟩ := be_offsets h m hhm
  have key := decomp_of_cover (ι := BeG m × BeG m) (A := BeG m) (B := BeG m) (C := BeC h m)
    (4 * h + 5) (be_w h m e)
    (fun k i => by rw [← be_w_mod e k, Nat.add_mod_right, be_w_mod])
    (fun k i j hi hj hij => be_inj e he_inj he0 hed k i j hi hj hij)
    (fun k i => be_part e k i)
    (by rw [Fintype.card_prod, be_card_G, be_card_C]; ring)
    (by
      intro u v huv
      rcases u with a | b | (⟨c, x⟩ | ⟨n, γ⟩) <;> rcases v with a' | b' | (⟨c', x'⟩ | ⟨n', γ'⟩) <;>
        simp [prt] at huv
      · exact be_cov_AB e hh a b'
      · exact be_cov_AC0 e a c' x'
      · exact be_cov_ACn e a n' γ'
      · exact be_cov_symm (be_cov_AB e hh a' b)
      · exact be_cov_BC0 e b c' x'
      · exact be_cov_BCn e b n' γ'
      · exact be_cov_symm (be_cov_AC0 e a' c x)
      · exact be_cov_symm (be_cov_BC0 e b' c x)
      · exact be_cov_symm (be_cov_ACn e a' n γ)
      · exact be_cov_symm (be_cov_BCn e b' n γ))
  rwa [be_card_G, be_card_C] at key

theorem boundary_equal_even (k r : ℕ) (hk : 4 ≤ k) (heven : k % 2 = 0) (hr : 0 < r)
    (hr2 : r % 2 = 0) (h3 : k + 1 ≤ 2 * r) :
    HasCycleDecomposition (2 * k + 1) r r (k * r) := by
  obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h + 2 := ⟨k / 2 - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  have hL : 2 * (2 * h + 2) = 4 * h + 4 := by ring
  rw [hL]
  exact be_main h m (by omega) (by omega)

end TripartiteOdd
