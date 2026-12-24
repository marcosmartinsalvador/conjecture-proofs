import conjectures.hibbard_deletion_coin.Far4
import conjectures.hibbard_deletion_coin.Reveal

/-! The pair and the walkers of a key and of the next key, averaged over the keys. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The pair, the walker of the key in slot `a` and that of the next key. -/
def quad (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n) (s : Fin 2 → Walker) : Fin 4 → Walker :=
  ![s 0, s 1, mk out (pos a (c a)), mk out (pos a (c a) + next c a true)]

lemma quad_avg {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) (out : Way)
    (a : Fin n) (s : Fin 2 → Walker) (F : (Fin n → Fin M) → (Fin 4 → Walker) → ℝ)
    {β : Fin M → ℝ}
    (h : ∀ u ∈ A a, hopE (pos a u) true (update A a {u}) (fun A' z => cav A' fun c =>
      F c ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * z)]) ≤ β u) :
    cav A (fun c => F c (quad out c a s)) ≤ (∑ u ∈ A a, β u) / ((A a).card : ℝ) := by
  rw [cav_reveal hA a]
  gcongr with u hu
  refine le_trans (le_of_eq ?_) (h u hu)
  rw [← cav_hop (pos a u) true (update A a {u})
    (fun c z => F c ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * z)])]
  refine cav_congr fun c hc => ?_
  have h1 := hc a
  rw [update_self, mem_singleton] at h1
  unfold quad next
  rw [h1]
  simp [sg]

/-- The state after the hop to the next key. -/
lemma quad_state (hn : 8 ≤ n) (hnM : n ≤ M) (out : Way) {A : Fin n → Finset (Fin M)}
    {a : Fin n} {u : Fin M} (hu : u ∈ A a) {s : Fin 2 → Walker} {e : Bool} (hs : PC 0 1 e A s)
    {A' : Fin n → Finset (Fin M)} {z : ℕ}
    (h : Leaf (pos a u) true (update A a {u}) A' z) :
    let s' : Fin 4 → Walker := ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * z)]
    PC 0 1 e A' s' ∧ (s' 2).loc ≤ (s' 3).loc ∧ gp M (s' ∘ g23) ≤ 1 + 2 * DD A' s' ∧
      slots n s' = insert (slot n (pos a u + sg true * z)) (insert a (slots n s)) := by
  intro s'
  have hsl : slots n s' = insert (slot n (pos a u + sg true * z)) (insert a (slots n s)) := by
    ext j
    rw [mem_slots, mem_insert, mem_insert, mem_slots]
    simp only [s', Fin.exists_fin_succ, IsEmpty.exists_iff]
    simp [mk, slot_pos, eq_comm]
    tauto
  have hocc : ∀ i, update A a {u} (slot n (s i).loc) = {lev n M (s i).loc} := by
    intro i
    have hx := hs.ok.occ i
    by_cases hi : slot n (s i).loc = a
    · rw [hi, update_self]
      rw [hi] at hx
      rw [hx, mem_singleton] at hu
      rw [hu]
    · rw [update_of_ne hi]; exact hx
  refine ⟨⟨⟨h.ne, ?_⟩, ?_, hs.pos, hs.le⟩, ?_, ?_, hsl⟩
  · intro i
    fin_cases i
    · exact sub_singleton (h.sub _) (hocc 0) (h.ne _)
    · exact sub_singleton (h.sub _) (hocc 1) (h.ne _)
    · have h2 : update A a {u} a = {u} := update_self ..
      change A' (slot n (pos a u)) = {lev n M (pos a u)}
      rw [slot_pos, lev_pos]
      exact sub_singleton (h.sub _) h2 (h.ne _)
    · exact h.land
  · intro i
    fin_cases i
    · exact hs.wf 0
    · exact hs.wf 1
    · exact mk_wf _ _
    · exact mk_wf _ _
  · change pos a u ≤ pos a u + sg true * z
    simp [sg]
  · have h3 := h.dist_le hnM (S := slots n s') (by
      have := card_slots_le (n := n) s'
      rw [Fintype.card_fin] at this
      omega)
    have h4 : gp M (s' ∘ g23) = (z : ℝ) / M := by
      unfold gp
      change (((pos a u + sg true * z : ℤ) : ℝ) - (pos a u : ℤ)) / M = _
      simp [sg]
    rw [h4]; exact h3

lemma G4_le {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker}
    (h : gp M (s ∘ g23) ≤ 1 + 2 * DD A s) : G4 A s ≤ 9 * Real.exp (1 / 4 * DD A s) := by
  have h1 := Real.add_one_le_exp (1 / 4 * DD A s)
  unfold G4; linarith

lemma H4_le {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker}
    (h : gp M (s ∘ g23) ≤ 1 + 2 * DD A s) : H4 A s ≤ 33 * e16 (DD A s) := by
  have h1 := Real.add_one_le_exp (1 / 16 * DD A s)
  unfold H4 e16; linarith

set_option maxHeartbeats 1000000 in
/-- What a cell contributes, seen from the time when the keys of the window are all there. -/
theorem phase2_far4 : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 1 ≤ C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], N ≤ n → n ≤ M → ∀ (out : Way) (e : Bool) (w : ℕ)
      (z : ℤ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
        cav A (fun c => ∑ a, (itr (fun o => QQ 1 1 true o 0 1 e) out w (farF4 (tt n w) z)) c (quad out c a s)) ≤
          C * (Real.exp (1 / 2 * DD A s) +
            (((s 1).rest : ℝ) / M - z / M) ^ 2 * ex (DD A s) / tt n w ^ 2) := by
  obtain ⟨N, C, hN, hC1, hE⟩ := E_far4
  refine ⟨N, 21120 * C, hN, by linarith, ?_⟩
  intro n M _ _ hNn hnM out e w z A s hs
  have hn := hN.trans hNn
  have hn7 : 8 ≤ n := by have := N0_ge'; omega
  have hC : 0 < C := by linarith
  have hA := hs.ok.ne
  set d := DD A s with hd
  have hd0 : 0 ≤ d := DD_nonneg _ _
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  have t0 : 0 < t := by linarith
  set W := (((s 1).rest : ℝ) / M - z / M) ^ 2 with hW
  have hW0 : 0 ≤ W := sq_nonneg _
  set R := C * (18 * t * Real.exp (1 / 4 * d) + 66 * W * e16 d / t) with hR
  have hR0 : 0 ≤ R := by have := e16_pos d; positivity
  rw [cav_sum]
  have h1 : ∀ a, cav A (fun c => (itr (fun o => QQ 1 1 true o 0 1 e) out w (farF4 t z)) c (quad out c a s)) ≤
      (∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + t ^ 2) * R) / ((A a).card : ℝ) := by
    intro a
    refine quad_avg hA out a s _ fun u hu => ?_
    set A1 := update A a {u} with hA1
    have hA1ne : ∀ i, (A1 i).Nonempty := by
      intro i
      by_cases hi : i = a
      · subst hi; simp [hA1]
      · simpa [hA1, hi] using hA i
    have h0 : A1 (slot n (pos a u)) = {lev n M (pos a u)} := by
      rw [slot_pos, lev_pos, hA1, update_self]
    set g := 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + t ^ 2) with hg
    have hg0 : 0 ≤ g := by positivity
    set S : Finset (Fin n) := insert a (slots n s) with hS
    have hDS : D S A1 ≤ d := by
      rw [hA1, D_update_mem A {u} (by simp [hS])]
      exact D_anti (by simp [hS]) A
    have h2 : hopE (pos a u) true A1 (fun A' y => cav A' fun c =>
        (itr (fun o => QQ 1 1 true o 0 1 e) out w (farF4 t z)) c
          ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * y)]) ≤
        hopE (pos a u) true A1 (fun A' y =>
          g * C * (9 * t) *
            Real.exp (1 / 4 * D (insert (slot n (pos a u + sg true * y)) S) A') +
          g * C * (33 * W / t) *
            Real.exp (1 / 16 * D (insert (slot n (pos a u + sg true * y)) S) A')) := by
      refine hopE_mono (by omega) hA1ne h0 fun A' y hl => ?_
      obtain ⟨k1, k3, k4, k5⟩ := quad_state hn7 hnM out hu hs hl
      have h3 := hE n M hNn hnM out e w z A' _ k1 k3
      refine h3.trans ?_
      rw [← ht]
      have k6 := G4_le k4
      have k7 := H4_le k4
      have e1 : wv (M := M) (z / M) ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * y)] =
          W := rfl
      rw [e1]
      change 1 / (((pos a u : ℤ) / M - z / M : ℝ) ^ 2 + t ^ 2) * _ ≤ _
      unfold e16 at k7
      unfold DD at k6 k7
      rw [k5] at k6 k7
      calc _ ≤ 1 / (((pos a u : ℤ) / M - z / M : ℝ) ^ 2 + t ^ 2) *
            (C * (t * (9 * Real.exp (1 / 4 *
              D (insert (slot n (pos a u + sg true * y)) S) A')) +
              W * (33 * Real.exp (1 / 16 *
              D (insert (slot n (pos a u + sg true * y)) S) A')) / t)) := by gcongr
        _ = _ := by rw [hg]; ring
    refine h2.trans ?_
    rw [hopE_add, hopE_mul, hopE_mul]
    have h4 := hopE_exp (θ := 1 / 4) (by norm_num) (by norm_num) (pos a u) true S A1
    have h5 := hopE_exp (θ := 1 / 16) (by norm_num) (by norm_num) (pos a u) true S A1
    have h6 : Real.exp (1 / 4 * D S A1) ≤ Real.exp (1 / 4 * d) := by gcongr
    have h7 : Real.exp (1 / 16 * D S A1) ≤ e16 d := by unfold e16; gcongr
    calc _ ≤ g * C * (9 * t) * (2 * Real.exp (1 / 4 * d)) +
          g * C * (33 * W / t) * (2 * e16 d) := by
          gcongr
          · exact h4.trans (by gcongr)
          · exact h5.trans (by gcongr)
      _ = g * R := by rw [hR]; ring
  refine (sum_le_sum fun a _ => h1 a).trans ?_
  have h2 : ∀ a, (∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + t ^ 2) * R) /
      ((A a).card : ℝ) = R * ((∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + t ^ 2)) /
      ((A a).card : ℝ)) := fun a => by rw [← sum_mul]; ring
  rw [sum_congr rfl fun a _ => h2 a, ← mul_sum]
  have h3 := sum_keys hnM t1 z hA
  have h4 : ∑ i, cj A i ≤ d + 2 := by
    have := sum_cj_le A s
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have h5 : (16 + 2 * ∑ i, cj A i) / t ≤ 20 * (1 + d) / t := by gcongr; linarith
  refine (mul_le_mul_of_nonneg_left (h3.trans h5) hR0).trans ?_
  have h6 : 1 + d ≤ 4 * Real.exp (1 / 4 * d) := by
    have := Real.add_one_le_exp (1 / 4 * d); linarith
  have h7 := one_add_le_e16 hd0
  have h8 : (1 + d) * Real.exp (1 / 4 * d) ≤ 4 * Real.exp (1 / 2 * d) := by
    calc _ ≤ 4 * Real.exp (1 / 4 * d) * Real.exp (1 / 4 * d) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h9 : (1 + d) * e16 d ≤ 16 * ex d := by
    have := e16_pos d
    calc _ ≤ 16 * e16 d * e16 d := by gcongr
      _ = _ := by rw [mul_assoc, e16_sq]
  have e1 : R * (20 * (1 + d) / t) = 20 * C * (18 * ((1 + d) * Real.exp (1 / 4 * d)) +
      66 * (W / t ^ 2) * ((1 + d) * e16 d)) := by rw [hR]; field_simp
  rw [e1]
  have hq : 0 ≤ W / t ^ 2 := by positivity
  calc _ ≤ 20 * C * (18 * (4 * Real.exp (1 / 2 * d)) +
        66 * (W / t ^ 2) * (16 * ex d)) := by gcongr
    _ ≤ 20 * C * (1056 * Real.exp (1 / 2 * d) + 1056 * (W / t ^ 2 * ex d)) := by
        have := Real.exp_pos (1 / 2 * d)
        gcongr ?_ * ?_
        linarith
    _ = _ := by ring

end Coin
