import conjectures.hibbard_deletion_coin.Big
import conjectures.hibbard_deletion_coin.Reveal

/-! The three walkers of a new key and its two neighbours, averaged over the new key. -/

namespace Coin

open Finset Function

/-- `hopE_exp` for a larger exponent. -/
lemma hopE_exp' {n M : ℕ} [NeZero n] [NeZero M] (p : ℤ) (b : Bool) (S : Finset (Fin n))
    (A : Fin n → Finset (Fin M)) :
    hopE p b A (fun A' z => Real.exp (3 / 4 * D (insert (slot n (p + sg b * z)) S) A')) ≤
      4 * Real.exp (3 / 4 * D S A) := by
  refine hopE_D (f := fun x => Real.exp (3 / 4 * x)) (Ψ := fun x => 4 * Real.exp (3 / 4 * x))
    ?_ ?_ ?_ ?_ p b S A
  · intro x y h; dsimp only; gcongr
  · intro x y h; dsimp only; gcongr
  · intro x _; have := Real.exp_pos (3 / 4 * x); linarith
  · intro x hx
    have hM : (0 : ℝ) < 1 / M := by have := M_pos' (M := M); positivity
    have h1 : 1 ≤ Real.exp (3 / 4 * x) := Real.one_le_exp (by positivity)
    have h2 : Real.exp (3 / 4 * (x + 1 / M)) = Real.exp (3 / 4 * x) * Real.exp (3 / 4 * (1 / M)) := by
      rw [← Real.exp_add]; ring_nf
    set t : ℝ := 3 / 4 * (1 / M) with ht
    have ht0 : 0 ≤ t := by positivity
    have h3 : Real.exp t - 1 ≤ t * Real.exp t := by
      have := Real.add_one_le_exp (-t)
      have h5 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t]
    have h4 : 1 ≤ Real.exp t := Real.one_le_exp ht0
    rw [h2]
    have h6 : 4 * (Real.exp t - 1) ≤ 1 / M * (4 * Real.exp t - 1) := by
      have : t * Real.exp t = 1 / M * (3 / 4 * Real.exp t) := by rw [ht]; ring
      nlinarith
    calc _ = Real.exp (3 / 4 * x) * (4 * (Real.exp t - 1)) := by ring
      _ ≤ Real.exp (3 / 4 * x) * (1 / M * (4 * Real.exp t - 1)) := by gcongr
      _ = _ := by ring

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The walkers of the key in slot `a` and of its two neighbours. -/
def tr3 (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n) : Fin 3 → Walker :=
  ![mk out (pos a (c a) + sg false * next c a false), mk out (pos a (c a)),
    mk out (pos a (c a) + sg true * next c a true)]

/-- The same for a key that is known, when the distances of the neighbours are known. -/
def nb3 (out : ℤ → Bool) (p : ℤ) (z z' : ℕ) : Fin 3 → Walker :=
  ![mk out (p + sg false * z'), mk out p, mk out (p + sg true * z)]

/-- The average over a new key and what is known of its neighbours. -/
noncomputable def St (out : ℤ → Bool) (G : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ) : ℝ :=
  (∑ a : Fin n, (∑ u : Fin M, hopE (pos a u) true (update (fun _ => univ) a {u}) fun A' z =>
    hopE (pos a u) false A' fun A'' z' => G A'' (nb3 out (pos a u) z z')) / M) / n

/-- The average over the new key. -/
noncomputable def Bi (out : ℤ → Bool) (F : (Fin n → Fin M) → (Fin 3 → Walker) → ℝ) : ℝ :=
  (∑ a : Fin n, cav (fun _ => univ) fun c => F c (tr3 out c a)) / n

lemma Bi_eq (out : ℤ → Bool) (F : (Fin n → Fin M) → (Fin 3 → Walker) → ℝ) :
    Bi out F = St out fun A s => cav A fun c => F c s := by
  unfold Bi St
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [cav_reveal (fun _ => univ_nonempty) a, card_univ, Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  have h1 : ∀ (A' : Fin n → Finset (Fin M)) (z : ℕ),
      (hopE (pos a u) false A' fun A'' z' => cav A'' fun c => F c (nb3 out (pos a u) z z')) =
        cav A' fun c => F c (nb3 out (pos a u) z (dist c (pos a u) (sg false) (n * M) 1)) := fun A' z =>
    (cav_hop (pos a u) false A' fun c z' => F c (nb3 out (pos a u) z z')).symm
  simp only [h1]
  rw [← cav_hop (pos a u) true (update (fun _ => univ) a {u}) fun c z =>
    F c (nb3 out (pos a u) z (dist c (pos a u) (sg false) (n * M) 1))]
  refine cav_congr fun c hc => ?_
  have h2 := hc a
  rw [update_self, mem_singleton] at h2
  unfold tr3 nb3 next
  rw [h2]

omit [NeZero M] in
lemma one_known (a : Fin n) (u : Fin M) (i : Fin n) :
    (update (fun _ => univ) a {u} : Fin n → Finset (Fin M)) i |>.Nonempty := by
  by_cases hi : i = a
  · subst hi; simp
  · haveI : Nonempty (Fin M) := ⟨u⟩
    simp [hi]

/-- The state after both neighbours are found. -/
lemma nb3_state (out : ℤ → Bool) {a : Fin n} {u : Fin M}
    {A1 A2 : Fin n → Finset (Fin M)} {z z' : ℕ}
    (h1 : Leaf (pos a u) true (update (fun _ => univ) a {u}) A1 z)
    (h2 : Leaf (pos a u) false A1 A2 z') :
    Tr A2 (nb3 out (pos a u) z z') ∧
      slots n (nb3 out (pos a u) z z') = insert (slot n (pos a u + sg false * z'))
        (insert (slot n (pos a u + sg true * z)) {a}) := by
  have hsl : slots n (nb3 out (pos a u) z z') = insert (slot n (pos a u + sg false * z'))
      (insert (slot n (pos a u + sg true * z)) {a}) := by
    ext j
    rw [mem_slots]
    simp only [nb3, Fin.exists_fin_succ, IsEmpty.exists_iff]
    simp [mk, slot_pos, eq_comm]
    tauto
  refine ⟨⟨⟨h2.ne, ?_⟩, ?_, ?_, ?_⟩, hsl⟩
  · intro i
    fin_cases i
    · exact h2.land
    · have h3 : update (fun _ => (univ : Finset (Fin M))) a {u} a = {u} := update_self ..
      change A2 (slot n (pos a u)) = {lev n M (pos a u)}
      rw [slot_pos, lev_pos]
      exact sub_singleton ((h2.sub _).trans (h1.sub _)) h3 (h2.ne _)
    · exact sub_singleton (h2.sub _) h1.land (h2.ne _)
  · intro i
    fin_cases i <;> exact mk_wf _ _
  · change pos a u + sg false * z' ≤ pos a u
    simp [sg]
  · change pos a u ≤ pos a u + sg true * z
    simp [sg]

lemma St_mono (hn : 2 ≤ n) (out : ℤ → Bool) {G G' : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ}
    (h : ∀ A s, Tr A s → G A s ≤ G' A s) : St out G ≤ St out G' := by
  unfold St
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg n)
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg M)
  have h0 : (update (fun _ => univ) a {u} : Fin n → Finset (Fin M)) (slot n (pos a u)) =
      {lev n M (pos a u)} := by rw [slot_pos, lev_pos, update_self]
  refine hopE_mono hn (one_known a u) h0 fun A1 z hl => ?_
  refine hopE_mono hn hl.ne (sub_singleton (hl.sub _) h0 (hl.ne _)) fun A2 z' hl' => ?_
  exact h _ _ (nb3_state out hl hl').1

lemma St_add (out : ℤ → Bool) (G G' : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ) :
    St out (fun A s => G A s + G' A s) = St out G + St out G' := by
  unfold St
  simp only [hopE_add, sum_add_distrib, add_div]

lemma St_mul (out : ℤ → Bool) (r : ℝ) (G : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ) :
    St out (fun A s => r * G A s) = r * St out G := by
  unfold St
  simp only [hopE_mul, ← mul_sum, mul_div_assoc]

lemma St_sum {κ : Type*} (S : Finset κ) (out : ℤ → Bool)
    (G : κ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ) :
    St out (fun A s => ∑ k ∈ S, G k A s) = ∑ k ∈ S, St out (G k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    unfold St
    simp only [sum_empty, hopE_const, sum_const_zero, zero_div]
  | insert k S hk ih => simp only [sum_insert hk]; rw [St_add, ih]

lemma St_const (out : ℤ → Bool) (r : ℝ) : St (n := n) (M := M) out (fun _ _ => r) = r := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero n).ne'
  have hM0 := (M_pos' (M := M)).ne'
  unfold St
  simp only [hopE_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end

/-- The cost of the start is bounded on average. -/
lemma St_In : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 6 ≤ n → n ≤ M →
    ∀ out : ℤ → Bool, St (n := n) (M := M) out In ≤ C := by
  refine ⟨48 ^ 3 * 16, by norm_num, ?_⟩
  intro n M _ _ hn hnM out
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero n).ne'
  have hM := M_pos' (M := M)
  have key : ∀ (a : Fin n) (u : Fin M), (hopE (pos a u) true (update (fun _ => univ) a {u}) fun A' z =>
      hopE (pos a u) false A' fun A'' z' => In A'' (nb3 out (pos a u) z z')) ≤ 48 ^ 3 * 16 := by
    intro a u
    have h0 : (update (fun _ => univ) a {u} : Fin n → Finset (Fin M)) (slot n (pos a u)) =
        {lev n M (pos a u)} := by rw [slot_pos, lev_pos, update_self]
    have h1 : (hopE (pos a u) true (update (fun _ => univ) a {u}) fun A' z =>
        hopE (pos a u) false A' fun A'' z' => In A'' (nb3 out (pos a u) z z')) ≤
        hopE (pos a u) true (update (fun _ => univ) a {u}) fun A' z => (48 ^ 3 * 4) *
          Real.exp (3 / 4 * D (insert (slot n (pos a u + sg true * z)) {a}) A') := by
      refine hopE_mono (by omega) (one_known a u) h0 fun A1 z hl => ?_
      have h2 : (hopE (pos a u) false A1 fun A'' z' => In A'' (nb3 out (pos a u) z z')) ≤
          hopE (pos a u) false A1 fun A'' z' => 48 ^ 3 * Real.exp (3 / 4 *
            D (insert (slot n (pos a u + sg false * z')) (insert (slot n (pos a u + sg true * z)) {a})) A'') := by
        refine hopE_mono (by omega) hl.ne (sub_singleton (hl.sub _) h0 (hl.ne _)) fun A2 z' hl' => ?_
        obtain ⟨k1, k2⟩ := nb3_state out hl hl'
        have hc : 2 * (slots n (nb3 out (pos a u) z z')).card ≤ n := by
          have := card_slots_le (n := n) (nb3 out (pos a u) z z')
          rw [Fintype.card_fin] at this
          omega
        have d2 := hl'.dist_le hnM hc
        have d1 := (hl.dist_le hnM hc).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (D_mono_sub hl'.sub _) (by norm_num : (0 : ℝ) ≤ 2)))
        change (z' : ℝ) / M ≤ 1 + 2 * DD A2 (nb3 out (pos a u) z z') at d2
        change (z : ℝ) / M ≤ 1 + 2 * DD A2 (nb3 out (pos a u) z z') at d1
        rw [← k2]
        change _ ≤ 48 ^ 3 * Real.exp (3 / 4 * DD A2 (nb3 out (pos a u) z z'))
        have hD := DD_nonneg A2 (nb3 out (pos a u) z z')
        set d := DD A2 (nb3 out (pos a u) z z') with hd
        have hz : zz M (nb3 out (pos a u) z z') = 1 + ((z : ℝ) / M + z' / M) := by
          unfold zz nb3
          simp [mk, sg]
          ring
        have hz1 := k1.zz_ge
        have h3 : zz M (nb3 out (pos a u) z z') ≤ 48 * Real.exp (1 / 12 * d) := by
          have := Real.add_one_le_exp (1 / 12 * d)
          rw [hz]; linarith
        unfold In
        rw [← hd]
        calc _ ≤ (48 * Real.exp (1 / 12 * d)) ^ 3 * Real.exp (1 / 2 * d) := by gcongr
          _ = 48 ^ 3 * (Real.exp (1 / 4 * d) * Real.exp (1 / 2 * d)) := by
              rw [mul_pow, ← Real.exp_nat_mul]
              push_cast
              rw [show (3 : ℝ) * (1 / 12 * d) = 1 / 4 * d by ring]; ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
      refine h2.trans ?_
      rw [hopE_mul]
      have h3 := hopE_exp' (pos a u) false (insert (slot n (pos a u + sg true * z)) {a}) A1
      calc _ ≤ (48 : ℝ) ^ 3 * (4 * Real.exp (3 / 4 *
            D (insert (slot n (pos a u + sg true * z)) {a}) A1)) := by gcongr
        _ = _ := by ring
    refine h1.trans ?_
    rw [hopE_mul]
    have h3 := hopE_exp' (pos a u) true {a} (update (fun _ => univ) a {u} : Fin n → Finset (Fin M))
    have h4 : D {a} (update (fun _ => univ) a {u} : Fin n → Finset (Fin M)) = 0 := by
      rw [D_update_mem _ _ (mem_singleton_self a)]
      unfold D
      refine sum_eq_zero fun i _ => ?_
      unfold cj; rw [card_univ, Fintype.card_fin, div_self hM.ne', sub_self]
    rw [h4, mul_zero, Real.exp_zero, mul_one] at h3
    calc _ ≤ (48 : ℝ) ^ 3 * 4 * 4 := by gcongr
      _ = _ := by norm_num
  unfold St
  have h5 := sum_le_sum fun (a : Fin n) (_ : a ∈ univ) =>
    div_le_div_of_nonneg_right (sum_le_sum fun (u : Fin M) (_ : u ∈ univ) => key a u) hM.le
  refine (div_le_div_of_nonneg_right h5 (Nat.cast_nonneg n)).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Coin
