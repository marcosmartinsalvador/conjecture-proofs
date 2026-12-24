import conjectures.hibbard_deletion_coin.SumKeys

/-! The walkers of a key and of the next key, averaged over the keys. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- A walker that starts at `p`. -/
def mk (out : ℤ → Bool) (p : ℤ) : Walker := ⟨p, p, !out p⟩

lemma mk_wf (out : ℤ → Bool) (p : ℤ) : (mk out p).live = true → (mk out p).rest = (mk out p).loc :=
  fun _ => rfl

/-- The walker `x`, the walker of the key in slot `a` and that of the next key. -/
def trip (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n) (x : Walker) : Fin 3 → Walker :=
  ![x, mk out (pos a (c a)), mk out (pos a (c a) + next c a true)]

lemma trip_avg {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) (out : ℤ → Bool)
    (a : Fin n) (x : Fin M → Walker) (F : (Fin n → Fin M) → (Fin 3 → Walker) → ℝ)
    {β : Fin M → ℝ}
    (h : ∀ u ∈ A a, hopE (pos a u) true (update A a {u}) (fun A' z => cav A' fun c =>
      F c ![x u, mk out (pos a u), mk out (pos a u + sg true * z)]) ≤ β u) :
    cav A (fun c => F c (trip out c a (x (c a)))) ≤ (∑ u ∈ A a, β u) / ((A a).card : ℝ) := by
  rw [cav_reveal hA a]
  gcongr with u hu
  refine le_trans (le_of_eq ?_) (h u hu)
  rw [← cav_hop (pos a u) true (update A a {u})
    (fun c z => F c ![x u, mk out (pos a u), mk out (pos a u + sg true * z)])]
  refine cav_congr fun c hc => ?_
  have h1 := hc a
  rw [update_self, mem_singleton] at h1
  unfold trip next
  rw [h1]
  simp [sg]

lemma G1_le {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : gp M s ≤ 1 + 2 * DD A s) :
    G1 A s ≤ 9 * Real.exp (1 / 4 * DD A s) := by
  have h1 := Real.add_one_le_exp (1 / 4 * DD A s)
  unfold G1; linarith

lemma Ge_le {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : gp M s ≤ 1 + 2 * DD A s) :
    Ge A s ≤ 33 * e16 (DD A s) := by
  have h1 := Real.add_one_le_exp (1 / 16 * DD A s)
  unfold Ge e16; linarith

/-- The state after the hop to the next key. -/
lemma trip_state (hn : 6 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) {A : Fin n → Finset (Fin M)}
    {a : Fin n} {u : Fin M} (hu : u ∈ A a) {x : Walker}
    (hx : update A a {u} (slot n x.loc) = {lev n M x.loc}) (hw : x.live = true → x.rest = x.loc)
    {A' : Fin n → Finset (Fin M)} {z : ℕ}
    (h : Leaf (pos a u) true (update A a {u}) A' z) :
    let s : Fin 3 → Walker := ![x, mk out (pos a u), mk out (pos a u + sg true * z)]
    Ok A' s ∧ Wf s ∧ (s 1).loc ≤ (s 2).loc ∧ gp M s ≤ 1 + 2 * DD A' s ∧
      slots n s = insert (slot n (pos a u + sg true * z)) {slot n x.loc, a} := by
  intro s
  have hsl : slots n s = insert (slot n (pos a u + sg true * z)) {slot n x.loc, a} := by
    ext j
    rw [mem_slots]
    simp only [s, Fin.exists_fin_succ, IsEmpty.exists_iff]
    simp [mk, slot_pos, eq_comm]
    tauto
  refine ⟨⟨h.ne, ?_⟩, ?_, ?_, ?_, hsl⟩
  · intro i
    fin_cases i
    · exact sub_singleton (h.sub _) hx (h.ne _)
    · have h2 : update A a {u} a = {u} := update_self ..
      change A' (slot n (pos a u)) = {lev n M (pos a u)}
      rw [slot_pos, lev_pos]
      exact sub_singleton (h.sub _) h2 (h.ne _)
    · exact h.land
  · intro i
    fin_cases i
    · exact hw
    · exact mk_wf _ _
    · exact mk_wf _ _
  · change pos a u ≤ pos a u + sg true * z
    simp [sg]
  · have h3 := h.dist_le hnM (S := slots n s) (by
      have := card_slots_le (n := n) s
      rw [Fintype.card_fin] at this
      omega)
    have h4 : gp M s = (z : ℝ) / M := by
      unfold gp
      change (((pos a u + sg true * z : ℤ) : ℝ) - (pos a u : ℤ)) / M = _
      simp [sg]
    rw [h4]; exact h3

noncomputable def C2 : ℝ := 18 * 13824 * 1056 * Cz16

lemma C2_pos : 0 < C2 := by unfold C2; have := Cz16_pos; positivity

/-- What a cell contributes, seen from the time when the keys of the window are all there. -/
theorem phase2_far (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ) (z : ℤ)
    {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) {x : Walker}
    (hx : A (slot n x.loc) = {lev n M x.loc}) (hw : x.live = true → x.rest = x.loc) :
    cav A (fun c => ∑ a, ((Q out)^[w] (farF (tt n w) z)) c (trip out c a x)) ≤
      C2 * (Real.exp (1 / 2 * D {slot n x.loc} A) +
        ((x.rest : ℝ) / M - z / M) ^ 2 * ex (D {slot n x.loc} A) / tt n w ^ 2) := by
  have hn6 : 6 ≤ n := by unfold L0 at hn; omega
  set d := D {slot n x.loc} A with hd
  have hd0 : 0 ≤ d := D_nonneg _ _
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  have t0 : 0 < t := by linarith
  set W := ((x.rest : ℝ) / M - z / M) ^ 2 with hW
  have hW0 : 0 ≤ W := sq_nonneg _
  have hC := Cz16_pos
  set R := 13824 * (Cz16 * (18 * t * Real.exp (1 / 4 * d) + 66 * W * e16 d / t)) with hR
  have hR0 : 0 ≤ R := by have := e16_pos d; positivity
  rw [cav_sum]
  have h1 : ∀ a, cav A (fun c => ((Q out)^[w] (farF t z)) c (trip out c a x)) ≤
      (∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + t ^ 2) * R) / ((A a).card : ℝ) := by
    intro a
    refine trip_avg hA out a (fun _ => x) _ fun u hu => ?_
    set A1 := update A a {u} with hA1
    have hA1ne : ∀ i, (A1 i).Nonempty := by
      intro i
      by_cases hi : i = a
      · subst hi; simp [hA1]
      · simpa [hA1, hi] using hA i
    have hx1 : A1 (slot n x.loc) = {lev n M x.loc} := by
      by_cases hi : slot n x.loc = a
      · rw [hA1, hi, update_self]
        rw [hi] at hx
        rw [hx, mem_singleton] at hu
        rw [hu]
      · rw [hA1, update_of_ne hi]; exact hx
    have h0 : A1 (slot n (pos a u)) = {lev n M (pos a u)} := by
      rw [slot_pos, lev_pos, hA1, update_self]
    set g := 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + t ^ 2) with hg
    have hg0 : 0 ≤ g := by positivity
    set S : Finset (Fin n) := {slot n x.loc, a} with hS
    have hDS : D S A1 ≤ d := by
      rw [hA1, D_update_mem A {u} (by simp [hS])]
      exact D_anti (by simp [hS]) A
    have h2 : hopE (pos a u) true A1 (fun A' y => cav A' fun c =>
        ((Q out)^[w] (farF t z)) c ![x, mk out (pos a u), mk out (pos a u + sg true * y)]) ≤
        hopE (pos a u) true A1 (fun A' y =>
          g * 13824 * Cz16 * (9 * t) *
            Real.exp (1 / 4 * D (insert (slot n (pos a u + sg true * y)) S) A') +
          g * 13824 * Cz16 * (33 * W / t) *
            Real.exp (1 / 16 * D (insert (slot n (pos a u + sg true * y)) S) A')) := by
      refine hopE_mono (by omega) hA1ne h0 fun A' y hl => ?_
      obtain ⟨k1, k2, k3, k4, k5⟩ := trip_state hn6 hnM out hu hx1 hw hl
      have h3 := E_far hn hnM out w z k1 k2 k3
      refine h3.trans ?_
      rw [← ht]
      have k6 := G1_le k4
      have k7 := Ge_le k4
      have e1 : way (M := M) 0 (z / M) ![x, mk out (pos a u), mk out (pos a u + sg true * y)] =
          W := rfl
      rw [e1]
      change 13824 / (((pos a u : ℤ) / M - z / M : ℝ) ^ 2 + t ^ 2) * _ ≤ _
      unfold e16 at k7
      unfold DD at k6 k7
      rw [k5] at k6 k7
      calc _ ≤ 13824 / (((pos a u : ℤ) / M - z / M : ℝ) ^ 2 + t ^ 2) *
            (Cz16 * (t * (9 * Real.exp (1 / 4 *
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
    calc _ ≤ g * 13824 * Cz16 * (9 * t) * (2 * Real.exp (1 / 4 * d)) +
          g * 13824 * Cz16 * (33 * W / t) * (2 * e16 d) := by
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
  have h4 : ∑ i, cj A i ≤ d + 1 := by
    have := D_le_add {slot n x.loc} ∅ A
    unfold D at this
    rw [compl_empty, card_singleton] at this
    rw [hd]; unfold D; push_cast at this; linarith
  have h5 : (16 + 2 * ∑ i, cj A i) / t ≤ 18 * (1 + d) / t := by gcongr; linarith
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
  have e1 : R * (18 * (1 + d) / t) = 18 * 13824 * Cz16 * (18 * ((1 + d) * Real.exp (1 / 4 * d)) +
      66 * (W / t ^ 2) * ((1 + d) * e16 d)) := by rw [hR]; field_simp
  rw [e1]
  have hq : 0 ≤ W / t ^ 2 := by positivity
  calc _ ≤ 18 * 13824 * Cz16 * (18 * (4 * Real.exp (1 / 2 * d)) +
        66 * (W / t ^ 2) * (16 * ex d)) := by gcongr
    _ ≤ 18 * 13824 * Cz16 * (1056 * Real.exp (1 / 2 * d) + 1056 * (W / t ^ 2 * ex d)) := by
        have := Real.exp_pos (1 / 2 * d)
        gcongr ?_ * ?_
        linarith
    _ = _ := by unfold C2; ring

/-- A quantity that is bounded by the gap, summed over all keys. -/
theorem phase2_gen (hn : 6 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool)
    {F : (Fin n → Fin M) → (Fin 3 → Walker) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ A s, Ok A s → Wf s → (s 1).loc ≤ (s 2).loc → cav A (fun c => F c s) ≤ K * Ge A s) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a, F c
      (trip out c a (mk out (pos a (c a))))) ≤ n * (K * 66) := by
  have hA : ∀ i : Fin n, ((fun _ => univ : Fin n → Finset (Fin M)) i).Nonempty :=
    fun _ => univ_nonempty
  rw [cav_sum]
  have h1 : ∀ a : Fin n, cav (fun _ => univ) (fun c : Fin n → Fin M => F c
      (trip out c a (mk out (pos a (c a))))) ≤
      (∑ u ∈ (univ : Finset (Fin M)), K * 66) / ((univ : Finset (Fin M)).card : ℝ) := by
    intro a
    refine trip_avg hA out a (fun u => mk out (pos a u)) _ fun u hu => ?_
    set A1 : Fin n → Finset (Fin M) := update (fun _ => univ) a {u} with hA1
    have hA1ne : ∀ i, (A1 i).Nonempty := by
      intro i
      by_cases hi : i = a
      · subst hi; simp [hA1]
      · simp [hA1, hi]
    have h0 : A1 (slot n (pos a u)) = {lev n M (pos a u)} := by
      rw [slot_pos, lev_pos, hA1, update_self]
    set S : Finset (Fin n) := {slot n (mk out (pos a u)).loc, a} with hS
    have hDS : D S A1 = 0 := by
      rw [hA1, D_update_mem _ {u} (by simp [hS])]
      unfold D
      refine sum_eq_zero fun i _ => ?_
      have hM := M_pos' (M := M)
      unfold cj; rw [card_univ, Fintype.card_fin, div_self hM.ne', sub_self]
    have h2 : hopE (pos a u) true A1 (fun A' y => cav A' fun c => F c
          ![mk out (pos a u), mk out (pos a u), mk out (pos a u + sg true * y)]) ≤
        hopE (pos a u) true A1 (fun A' y => K * 33 *
            Real.exp (1 / 16 * D (insert (slot n (pos a u + sg true * y)) S) A')) := by
      refine hopE_mono (by omega) hA1ne h0 fun A' y hl => ?_
      obtain ⟨k1, k2, k3, k4, k5⟩ := trip_state (x := mk out (pos a u)) hn hnM out hu h0 (mk_wf out _) hl
      refine (hF _ _ k1 k2 k3).trans ?_
      have k7 := Ge_le k4
      unfold e16 DD at k7
      rw [k5] at k7
      have k8 := mul_le_mul_of_nonneg_left k7 hK
      refine k8.trans (le_of_eq ?_)
      ring
    refine h2.trans ?_
    rw [hopE_mul]
    have h5 := hopE_exp (θ := 1 / 16) (by norm_num) (by norm_num) (pos a u) true S A1
    rw [hDS] at h5
    simp only [mul_zero, Real.exp_zero, mul_one] at h5
    calc _ ≤ K * 33 * 2 := by gcongr
      _ = _ := by ring
  refine (sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  have hM := M_pos' (M := M)
  rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp

/-- What the keys near an old key contribute. -/
theorem phase2_near (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a, ((Q out)^[w] (nearF (tt n w))) c
      (trip out c a (mk out (pos a (c a))))) ≤ n * (256 * Cv16 * 66) :=
  phase2_gen (by unfold L0 at hn; omega) hnM out (by have := Cv16_pos; positivity)
    fun _ _ h hw hs => E_near hn hnM out w h hw hs

/-- The chance that neighbours have not met, summed over all keys. -/
theorem phase2_meet (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a, ((Q out)^[w] (fun _ s => uu n s)) c
      (trip out c a (mk out (pos a (c a))))) ≤ n * (16 * Cm / tt n w * 66) := by
  have hC := Cm_pos
  have ht := tt_pos n w
  refine phase2_gen (by unfold L0 at hn; omega) hnM out (by positivity) fun A s h hw hs => ?_
  have h1 := meet3 hn hnM out w h hw hs
  rw [T_iter_eq_E (by unfold L0 at hn; omega) out w (fun s => uu n s) A s h] at h1
  refine h1.trans ?_
  have h2 := (Ge_ge (A := A) hs).2
  calc _ ≤ Cm * (16 * Ge A s) / tt n w := by gcongr
    _ = _ := by ring

end Coin
