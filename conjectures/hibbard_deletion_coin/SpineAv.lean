import conjectures.hibbard_deletion_coin.Spine
import conjectures.hibbard_deletion_coin.Upper

/-! The average number of pairs of the left spine. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The constant for the edge. -/
noncomputable def Ce : ℝ := 34 * C2 + 16 * C1

lemma Ce_pos : 0 < Ce := by have := C1_pos; have := C2_pos; unfold Ce; positivity

/-- The pairs near the edge. -/
lemma edge_av (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => 2 * tt n w * ∑ a, (itr Q out w
      (farF (tt n w) (-(⌈tt n w⌉₊ * M : ℕ)))) c (trip out c a (dw (-(3 * ⌈tt n w⌉₊ * M : ℕ)) c))) ≤
      34 * C2 * tt n w := by
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  have t0 : 0 < t := by linarith
  have hM := M_pos' (M := M)
  have hC := C2_pos
  have hA : ∀ i : Fin n, ((fun _ => univ : Fin n → Finset (Fin M)) i).Nonempty :=
    fun _ => univ_nonempty
  set G : (Fin n → Fin M) → ℝ := fun c => ∑ a, (itr Q out w
      (farF t (-(⌈t⌉₊ * M : ℕ)))) c (trip out c a (dw (-(3 * ⌈t⌉₊ * M : ℕ)) c)) with hG
  have h1 : cav (fun _ => univ) G ≤ 17 * C2 := by
    rw [cav_reveal hA (0 : Fin n)]
    have h2 : ∀ u ∈ (univ : Finset (Fin M)), cav (update (fun _ => univ) (0 : Fin n) {u}) G ≤ 17 * C2 := by
      intro u _
      have h3 : cav (update (fun _ => univ) (0 : Fin n) {u}) G =
          cav (update (fun _ => univ) (0 : Fin n) {u}) (fun c => ∑ a, (itr Q out w
            (farF t (-(⌈t⌉₊ * M : ℕ)))) c (trip out c a ⟨pos (0 : Fin n) u, -(3 * ⌈t⌉₊ * M : ℕ), false⟩)) := by
        refine cav_congr fun c hc => ?_
        have h4 := hc 0
        rw [update_self, mem_singleton] at h4
        rw [hG]; unfold dw; beta_reduce; rw [h4]
      rw [h3]
      have hne : ∀ i, (update (fun _ => univ : Fin n → Finset (Fin M)) (0 : Fin n) {u} i).Nonempty := by
        intro i
        by_cases hi : i = 0
        · subst hi; simp
        · rw [update_of_ne hi]; exact univ_nonempty
      have h5 := phase2_far hn hnM out w (-(⌈t⌉₊ * M : ℕ)) hne
        (x := ⟨pos (0 : Fin n) u, -(3 * ⌈t⌉₊ * M : ℕ), false⟩) (by
          simp only [slot_pos, lev_pos, update_self]) (fun h => by simp at h)
      refine h5.trans ?_
      have h6 : D {slot n (pos (0 : Fin n) u)} (update (fun _ => univ : Fin n → Finset (Fin M)) (0 : Fin n) {u}) = 0 := by
        rw [slot_pos]
        unfold D
        refine sum_eq_zero fun i hi => ?_
        rw [mem_compl, mem_singleton] at hi
        unfold cj
        rw [update_of_ne hi, card_univ, Fintype.card_fin, div_self hM.ne', sub_self]
      simp only
      rw [h6]
      unfold ex
      rw [← ht, mul_zero, mul_zero, Real.exp_zero, mul_one]
      have c2' : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one t0.le
      have h7 : ((((-(3 * ⌈t⌉₊ * M : ℕ) : ℤ)) : ℝ) / M - (((-(⌈t⌉₊ * M : ℕ) : ℤ)) : ℝ) / M) ^ 2 / t ^ 2 ≤ 16 := by
        have e : (((-(3 * ⌈t⌉₊ * M : ℕ) : ℤ)) : ℝ) / M - (((-(⌈t⌉₊ * M : ℕ) : ℤ)) : ℝ) / M = -(2 * ⌈t⌉₊) := by
          push_cast; field_simp; ring
        rw [e, neg_sq, div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ ⌈t⌉₊ := Nat.cast_nonneg _
        nlinarith
      nlinarith
    calc _ ≤ (∑ u ∈ (univ : Finset (Fin M)), 17 * C2) / ((univ : Finset (Fin M)).card : ℝ) := by
          gcongr with u hu; exact h2 u hu
      _ = 17 * C2 := by
          rw [sum_const, nsmul_eq_mul]
          have : ((univ : Finset (Fin M)).card : ℝ) ≠ 0 := by rw [card_univ, Fintype.card_fin]; exact hM.ne'
          field_simp
  rw [cav_const_mul]
  calc _ ≤ 2 * t * (17 * C2) := by gcongr
    _ = _ := by ring

theorem swset_av (hn : N0 ≤ n) (hnM : n ≤ M) {β : ℝ} (hβ : 0 < β) (hl : 1 ≤ β * n / 4) (o : Way)
    (w m : ℕ) (hm : m ≤ w + n) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o m (fun l1 => lav n M (o.at m) w (fun l2 =>
      ((swset c l1 l2).card : ℝ)))) ≤ Ce * (tt n w + (β * n + 1) + tt n w / β) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  set near : (Fin n → Fin M) → ℝ := fun c => 2 * t * ∑ a, (itr Q ((o.at m).wi (outR n M)) w
      (farF t (-(⌈t⌉₊ * M : ℕ)))) c (trip (outR n M) c a (dw (-(3 * ⌈t⌉₊ * M : ℕ)) c)) with hnear
  have h1 : ∀ (c : Fin n → Fin M) (l1 : List (Fin n × Bool × Fin M)),
      lav n M (o.at m) w (fun l2 => ((swset c l1 l2).card : ℝ)) ≤ near (crun c l1) +
        (∑ k ∈ range (⌊β * n⌋₊ + 1), cell ((o.at m).wi (outR n M)) w ((k * M : ℕ) : ℤ) (crun c l1)
          (wrun (outR n M) c (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1) +
        ∑ k ∈ range n, cellL ((o.at m).wi (outR n M)) w (β * n / 4) ((k * M : ℕ) : ℤ) (crun c l1)
          (wrun (outR n M) c (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1)) := by
    intro c l1
    refine (lav_mono fun l2 _ => swset_le hn2 t1 hβ hl c l1 l2).trans (le_of_eq ?_)
    rw [lav_sum]
    simp only [lav_add, lav_sum]
    rw [sum_add_distrib, sum_add_distrib]
    congr 1
    · rw [hnear]
      simp only
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [lav_const_mul, Q_iter_eq_lav]; rfl
    · congr 1
      · rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        unfold cell
        refine sum_congr rfl fun a _ => ?_
        rw [Q_iter_eq_lav]; rfl
      · rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        unfold cellL
        refine sum_congr rfl fun a _ => ?_
        rw [Q_iter_eq_lav]; rfl
  have h2 : cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o m (fun l1 => lav n M (o.at m) w (fun l2 =>
      ((swset c l1 l2).card : ℝ)))) ≤ cav (fun _ => univ) (fun c : Fin n → Fin M =>
        lav n M o m (fun l1 => near (crun c l1)) + (∑ k ∈ range (⌊β * n⌋₊ + 1),
          (itr Q (o.wi (outR n M)) m (cell ((o.at m).wi (outR n M)) w ((k * M : ℕ) : ℤ))) c
            (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) + ∑ k ∈ range n,
          (itr Q (o.wi (outR n M)) m (cellL ((o.at m).wi (outR n M)) w (β * n / 4) ((k * M : ℕ) : ℤ))) c
            (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ))))) := by
    refine cav_mono fun c _ => ?_
    refine (lav_mono fun l1 _ => h1 c l1).trans (le_of_eq ?_)
    rw [lav_add, lav_add, lav_sum, lav_sum]
    congr 1
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [Q_iter_eq_lav]
    · refine sum_congr rfl fun k _ => ?_
      rw [Q_iter_eq_lav]
  refine h2.trans ?_
  rw [cav_add, cav_add, cav_sum, cav_sum, stat o m near]
  have h3 := edge_av hn hnM ((o.at m).wi (outR n M)) w
  have hC1 := C1_pos
  have hC2 := C2_pos
  have h4 : ∑ k ∈ range (⌊β * n⌋₊ + 1), cav (fun _ => univ) (fun c : Fin n → Fin M =>
      (itr Q (o.wi (outR n M)) m (cell ((o.at m).wi (outR n M)) w ((k * M : ℕ) : ℤ))) c
        (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ)))) ≤ (β * n + 1) * (2 * C1) := by
    calc _ ≤ ∑ _k ∈ range (⌊β * n⌋₊ + 1), 2 * C1 :=
          sum_le_sum fun k _ => E_cell hn hnM (o.wi (outR n M)) ((o.at m).wi (outR n M)) w m hm ((k * M : ℕ) : ℤ)
      _ ≤ _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          have := Nat.floor_le (a := β * n) (by positivity)
          push_cast
          gcongr
  have h5 : ∑ k ∈ range n, cav (fun _ => univ) (fun c : Fin n → Fin M =>
      (itr Q (o.wi (outR n M)) m (cellL ((o.at m).wi (outR n M)) w (β * n / 4) ((k * M : ℕ) : ℤ))) c
        (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ)))) ≤ 16 * C1 * (t / β) := by
    calc _ ≤ ∑ _k ∈ range n, 2 * (C1 * (2 * (t / (β * n / 4)))) :=
          sum_le_sum fun k _ => E_cell_l hn hnM (o.wi (outR n M)) ((o.at m).wi (outR n M)) w m hm hl ((k * M : ℕ) : ℤ)
      _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp; ring
  have h6 : 0 ≤ t / β := by positivity
  have h7 : 0 < β * n := by positivity
  unfold Ce
  rw [← ht] at h3
  have h8 := add_le_add h3 (add_le_add h4 h5)
  refine h8.trans ?_
  have g1 : 0 ≤ C1 * t := by positivity
  have g2 : 0 ≤ C2 * (β * n + 1) := by positivity
  have g3 : 0 ≤ C2 * (t / β) := by positivity
  have g4 : 0 ≤ C1 * (β * n + 1) := by positivity
  nlinarith

/-- The pairs of the left spine whose age has the property `P`. -/
noncomputable def spP (P : ℕ → Prop) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) : ℝ := by
  classical exact (((spine c l).filter fun q => P (stamp c l q.2)).card : ℝ)

lemma spP_le_add {P P1 P2 : ℕ → Prop} (h : ∀ y, P y → P1 y ∨ P2 y) (c : Fin n → Fin M)
    (l : List (Fin n × Bool × Fin M)) : spP P c l ≤ spP P1 c l + spP P2 c l := by
  classical
  unfold spP
  rw [← Nat.cast_add, Nat.cast_le]
  refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hq
  rw [mem_union, mem_filter, mem_filter]
  rcases h _ hq.2 with h1 | h1
  · exact Or.inl ⟨hq.1, h1⟩
  · exact Or.inr ⟨hq.1, h1⟩

lemma stamp_lt (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (v : Fin n) :
    stamp c l v < n + l.length := by
  have := brun_lt (θ := n) (c := ky c) (b := fun k => (k : ℕ)) (fun k => k.2) (l.map gk) v
  rwa [List.length_map] at this

lemma spP_zero {P : ℕ → Prop} (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M))
    (h : ∀ y, y < n + l.length → ¬ P y) : spP P c l = 0 := by
  classical
  unfold spP
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  exact fun q _ => h _ (stamp_lt c l q.2)

lemma spP_window (c : Fin n → Fin M) (l0 l1 l2 : List (Fin n × Bool × Fin M)) :
    spP (fun x => n + l0.length ≤ x ∧ x < n + (l0.length + l1.length)) c (l0 ++ (l1 ++ l2)) ≤
      (swset (crun c l0) l1 l2).card := by
  classical
  unfold spP
  rw [Nat.cast_le]
  refine card_le_card fun q hq => ?_
  have e : crun c (l0 ++ (l1 ++ l2)) = crun (crun (crun c l0) l1) l2 := by
    rw [crun_append, crun_append]
  simp only [mem_filter] at hq
  obtain ⟨hq, h2, h3⟩ := hq
  rw [spine, mem_filter, e] at hq
  obtain ⟨-, h1, -, h4, z, h5, h6⟩ := hq
  have key : ∀ u, stamp c (l0 ++ (l1 ++ l2)) u < n + (l0.length + l1.length) →
      ∃ a, tok (crun (crun c l0) l1) l2 a u := by
    intro u hu
    have := (stamp_split c (l0 ++ l1) l2 u).1 (by rw [List.append_assoc, List.length_append]; exact hu)
    rwa [crun_append] at this
  rw [swset, mem_filter]
  refine ⟨mem_univ _, h1, key _ h3, fun x hx1 hx => ?_, z, h5, key _ (h6.trans h3)⟩
  have h7 := (stamp_split c l0 (l1 ++ l2) x).2 hx
  have h8 := h4 x hx1
  omega

theorem spP_av (hn : N0 ≤ n) (hnM : n ≤ M) {β : ℝ} (hβ : 0 < β) (hl : 1 ≤ β * n / 4) (o : Way)
    (t m w : ℕ) (hm : m ≤ w + n) :
    av (n := n) (M := M) o (t + (m + w)) (spP fun x => n + t ≤ x ∧ x < n + (t + m)) ≤
      Ce * (tt n w + (β * n + 1) + tt n w / β) := by
  refine le_trans (av_mono (G := fun c l => (fun c l => ((swset c (l.take m) (l.drop m)).card : ℝ))
    (crun c (l.take t)) (l.drop t)) fun c l hl => ?_) ?_
  · have h1 : (l.take t).length = t := by rw [List.length_take]; omega
    have h2 : ((l.drop t).take m).length = m := by
      rw [List.length_take, List.length_drop]; omega
    have h3 := spP_window c (l.take t) ((l.drop t).take m) ((l.drop t).drop m)
    rw [List.take_append_drop, List.take_append_drop, h1, h2] at h3
    exact h3
  · rw [av_drop o t (m + w) (fun c l => ((swset c (l.take m) (l.drop m)).card : ℝ))]
    refine le_trans (le_of_eq ?_) (swset_av hn hnM hβ hl (o.at t) w m hm)
    unfold av
    refine cav_congr fun c _ => ?_
    rw [lav_append]
    refine lav_congr fun l hl => ?_
    have e1 : ∀ l', (l ++ l').take m = l := fun l' => by rw [← hl]; exact List.take_left
    have e2 : ∀ l', (l ++ l').drop m = l' := fun l' => by rw [← hl]; exact List.drop_left
    simp only [e1, e2]

end Coin
