import conjectures.hibbard_deletion_coin.Ages
import conjectures.hibbard_deletion_coin.Cell4
import conjectures.hibbard_deletion_coin.CountS

/-! The number of pairs with an age from a window, for the textbook rule. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The stamps at the end, with the textbook rule. -/
noncomputable def stampT (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) : Fin n → ℕ :=
  brunT n (ky c) (fun k => (k : ℕ)) (l.map gk)

omit [NeZero n] [NeZero M] in
lemma stampT_lt (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (a : Fin n) :
    stampT c l a < n + l.length := by
  have := brunT_lt (θ := n) (c := ky c) (b := fun k => (k : ℕ)) (fun k => k.2) (l.map gk) a
  rwa [List.length_map] at this

omit [NeZero n] [NeZero M] in
lemma stampT_append (c : Fin n → Fin M) (l l' : List (Fin n × Bool × Fin M)) :
    stampT c (l ++ l') = brunT (n + l.length) (ky (crun c l)) (stampT c l) (l'.map gk) := by
  unfold stampT
  rw [List.map_append, brunT_append, List.length_map, ky_crun]

omit [NeZero n] [NeZero M] in
lemma brunT_tok {θ : ℕ} (c : Fin n → Fin M) (b : Fin n → ℕ) (l : List (Fin n × Bool × Fin M))
    {u : Fin n} (h : brunT θ (ky c) b (l.map gk) u < θ) :
    ∃ a, tok c l a u ∧ brunT θ (ky c) b (l.map gk) u = b a :=
  trun_brunT (β := b) (l.map gk) θ (ky c) b (fun a u => a = u) le_rfl
    (fun u _ => ⟨u, rfl, rfl⟩) u h

/-- A stamp from the first updates is the stamp of an age from their end. -/
lemma stampT_tok (c : Fin n → Fin M) (l l' : List (Fin n × Bool × Fin M)) {u : Fin n}
    (h : stampT c (l ++ l') u < n + l.length) :
    ∃ a, tok (crun c l) l' a u ∧ stampT c (l ++ l') u = stampT c l a := by
  rw [stampT_append] at h ⊢
  exact brunT_tok _ _ _ h

lemma pairB_univ (out : ℤ → Bool) (e : Bool) (c : Fin n → Fin M) (z : ℤ) :
    pairB univ out e c z = pair out e c z := by
  unfold pairB pair firstB first
  simp only [distB_univ]

lemma tripB_univ (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n) (x : Walker) :
    tripB univ out c a x = trip out c a x := by
  unfold tripB trip next
  simp only [distB_univ, sg, ite_true, one_mul]

lemma quadB_univ (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n) (s : Fin 2 → Walker) :
    quadB univ out c a s = quad out c a s := by
  unfold quadB quad next
  simp only [distB_univ, sg, ite_true, one_mul]

/-- The four walkers together. -/
lemma far4_eq (S : Finset (Fin n)) (l' : ℝ) (z : ℤ) (e : Bool) (c cT : Fin n → Fin M) (a : Fin n)
    (s : Fin 2 → Walker) (x : Walker) (l : List (Fin n × Bool × Fin M)) :
    farF l' z cT ![srun (outR n M) 0 1 e c s l 1, afterS S c l a x 1, afterS S c l a x 2] =
      farF4 l' z cT (srun (outR n M) (0 : Fin 4) 1 e c (quadB S (outR n M) c a s) l) := by
  unfold farF4
  congr 1
  have h1 := srun_pair (outR n M) (by decide : (0 : Fin 4) ≠ 1) e l c (quadB S (outR n M) c a s)
  have h2 := srun_other (outR n M) (u := (0 : Fin 4)) (v := 1) e (g := ![(2 : Fin 4), 3])
    (by decide) l c (quadB S (outR n M) c a s)
  have e1 : quadB S (outR n M) c a s ∘ ![(0 : Fin 4), 1] = s := by
    funext i; fin_cases i <;> rfl
  rw [e1] at h1
  funext i
  fin_cases i
  · exact (congrFun h1 1).symm
  · have h3 := congrFun h2 0
    change afterS S c l a x 1 = srun (outR n M) (0 : Fin 4) 1 e c (quadB S (outR n M) c a s) l 2
    change srun (outR n M) (0 : Fin 4) 1 e c (quadB S (outR n M) c a s) l 2 = _ at h3
    rw [h3]; unfold afterS
    rw [wrun_apply, wrun_apply (i := (0 : Fin 2))]; rfl
  · have h3 := congrFun h2 1
    change afterS S c l a x 2 = srun (outR n M) (0 : Fin 4) 1 e c (quadB S (outR n M) c a s) l 3
    change srun (outR n M) (0 : Fin 4) 1 e c (quadB S (outR n M) c a s) l 3 = _ at h3
    rw [h3]; unfold afterS
    rw [wrun_apply, wrun_apply (i := (1 : Fin 2))]; rfl

/-- The bound for the pairs of a window. -/
noncomputable def winT (t : ℝ) (c : Fin n → Fin M) (l1 l2 : List (Fin n × Bool × Fin M)) : ℝ :=
  n + ∑ a, (nearF t (crun (crun c l1) l2) (wrun (outR n M) (crun c l1) (trip (outR n M) (crun c l1) a
      (mk (outR n M) (pos a (crun c l1 a)))) l2) +
    ∑ k ∈ range n, ∑ e : Bool, farF4 t ((k * M : ℕ) : ℤ) (crun (crun c l1) l2)
      (srun (outR n M) (0 : Fin 4) 1 e (crun c l1) (quad (outR n M) (crun c l1) a
        (srun (outR n M) 0 1 e c (pair (outR n M) e c ((k * M : ℕ) : ℤ)) l1)) l2))

lemma gone_set (P : ℕ → Prop) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    ∃ W : Finset (Fin n × Fin n), gone true P c l = W.card ∧ ∀ q ∈ W,
      ky (crun c l) q.1 ≤ ky (crun c l) q.2 ∧ P (stampT c l q.2) ∧
      ∀ x, ky (crun c l) q.1 ≤ ky (crun c l) x → ky (crun c l) x ≤ ky (crun c l) q.2 →
        stampT c l q.2 ≤ stampT c l x := by
  classical
  exact ⟨_, rfl, fun q hq => (mem_filter.1 hq).2⟩

lemma gone_windowT (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) (c : Fin n → Fin M)
    (l0 l1 l2 : List (Fin n × Bool × Fin M)) :
    gone true (fun x => n + l0.length ≤ x ∧ x < n + (l0.length + l1.length)) c
      (l0 ++ (l1 ++ l2)) ≤ winT t (crun c l0) l1 l2 := by
  classical
  obtain ⟨W, hW, hmem⟩ := gone_set (fun x => n + l0.length ≤ x ∧ x < n + (l0.length + l1.length)) c
    (l0 ++ (l1 ++ l2))
  rw [hW]
  have e : crun c (l0 ++ (l1 ++ l2)) = crun (crun (crun c l0) l1) l2 := by
    rw [crun_append, crun_append]
  simp only [e] at hmem
  set c0 := crun c l0 with hc0
  have henv : ∀ k : ℕ, Env (n + l0.length) (crun (crun c0 l1) l2) (stampT c (l0 ++ (l1 ++ l2)))
      fun e => srun (outR n M) 0 1 e c0 (pairB univ (outR n M) e c0 ((k * M : ℕ) : ℤ)) (l1 ++ l2) := by
    intro k
    have h1 := Env.start (O := (univ : Finset (Fin n))) univ_nonempty c0 (b := stampT c l0)
      (r := n + l0.length) (fun x => by simpa using stampT_lt c l0 x) (z := ((k * M : ℕ) : ℤ))
      (by positivity)
    have h2 := h1.run hn (l1 ++ l2) (θ := n + l0.length) le_rfl
    rw [← stampT_append, crun_append] at h2
    exact h2
  have key := pairs_le hn ht univ (crun c0 l1) l2 W (fun q hq => (hmem q hq).1)
    (fun q hq => by
      obtain ⟨a, ha, -⟩ := stampT_tok c (l0 ++ l1) l2 (u := q.2) (by
        rw [List.append_assoc, List.length_append]; exact (hmem q hq).2.1.2)
      rw [crun_append] at ha
      exact ⟨a, mem_univ _, ha⟩)
    (fun e k => srun (outR n M) 0 1 e c0 (pairB univ (outR n M) e c0 ((k * M : ℕ) : ℤ)) (l1 ++ l2) 1)
    (fun q hq k _ => (henv k).away fun x h1 h2 =>
      (hmem q hq).2.1.1.trans ((hmem q hq).2.2 x h1 h2))
    (fun a => mk (outR n M) (pos a (crun c0 l1 a)))
  refine key.trans (le_of_eq ?_)
  unfold winT
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 1
  · unfold afterS; rw [tripB_univ]
  · refine sum_congr rfl fun k _ => sum_congr rfl fun e _ => ?_
    simp only [srun_append]
    rw [far4_eq, quadB_univ, pairB_univ]

/-- The average of the bound. -/
theorem winT_av : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n ≤ M → ∀ (o : Way) (w m : ℕ), m ≤ w + n →
      cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o m (fun l1 => lav n M (o.at m) w (fun l2 =>
        winT (tt n w) c l1 l2))) ≤ C * n := by
  obtain ⟨N, C, hN, hC, h⟩ := E_cell4
  have hCv := Cv16_pos
  refine ⟨N, 1 + (256 * Cv16 * 66 + 2 * C), hN, by positivity, ?_⟩
  intro n M _ _ hn hnM o w m hm
  set near : (Fin n → Fin M) → ℝ := fun c => ∑ a, (itr Q ((o.at m).wi (outR n M)) w (nearF (tt n w))) c
    (trip (outR n M) c a (mk (outR n M) (pos a (c a)))) with hnear
  have h1 : ∀ (c : Fin n → Fin M) (l1 : List (Fin n × Bool × Fin M)),
      lav n M (o.at m) w (fun l2 => winT (tt n w) c l1 l2) = n + (near (crun c l1) +
        ∑ k ∈ range n, ∑ e : Bool, cell4 ((o.at m).wi (outR n M)) e w ((k * M : ℕ) : ℤ) (crun c l1)
          (srun (outR n M) 0 1 e c (pair (outR n M) e c ((k * M : ℕ) : ℤ)) l1)) := by
    intro c l1
    unfold winT
    rw [lav_add, lav_const, lav_sum]
    congr 1
    simp only [lav_add, lav_sum]
    rw [sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      rw [Q_iter_eq_lav]
    · rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      unfold cell4
      refine sum_congr rfl fun a _ => ?_
      rw [QQ_iter_eq_lav]
  have h2 : cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o m (fun l1 => lav n M (o.at m) w (fun l2 =>
      winT (tt n w) c l1 l2))) = cav (fun _ => univ) (fun c : Fin n → Fin M =>
        n + (lav n M o m (fun l1 => near (crun c l1)) + ∑ k ∈ range n, ∑ e : Bool,
          (itr (fun o => QQ 1 1 true o 0 1 e) (o.wi (outR n M)) m (cell4 ((o.at m).wi (outR n M)) e w ((k * M : ℕ) : ℤ))) c
            (pair (outR n M) e c ((k * M : ℕ) : ℤ)))) := by
    refine cav_congr fun c _ => ?_
    simp only [h1]
    rw [lav_add, lav_const, lav_add]
    congr 1
    congr 1
    rw [lav_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [lav_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [QQ_iter_eq_lav]
  rw [h2, cav_add, cav_const (fun _ : Fin n => (univ_nonempty : (univ : Finset (Fin M)).Nonempty)),
    cav_add, cav_sum, stat o m near]
  have h3 := phase2_near (hN.trans hn) hnM ((o.at m).wi (outR n M)) w
  have h4 : ∑ k ∈ range n, cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ e : Bool,
      (itr (fun o => QQ 1 1 true o 0 1 e) (o.wi (outR n M)) m (cell4 ((o.at m).wi (outR n M)) e w ((k * M : ℕ) : ℤ))) c
        (pair (outR n M) e c ((k * M : ℕ) : ℤ))) ≤ n * (2 * C) := by
    calc _ ≤ ∑ _k ∈ range n, 2 * C := by
          refine sum_le_sum fun k _ => ?_
          rw [cav_sum, Fintype.sum_bool]
          have a1 := h n M hn hnM (o.wi (outR n M)) ((o.at m).wi (outR n M)) true w m hm ((k * M : ℕ) : ℤ)
          have a2 := h n M hn hnM (o.wi (outR n M)) ((o.at m).wi (outR n M)) false w m hm ((k * M : ℕ) : ℤ)
          linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ (n : ℝ) + (n * (256 * Cv16 * 66) + n * (2 * C)) := by gcongr
    _ = _ := by ring

/-- The pairs with an age in a window. -/
theorem windowT_av : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], N ≤ n → n ≤ M → ∀ (o : Way) (t m w : ℕ), m ≤ w + n →
      av (n := n) (M := M) o (t + (m + w)) (gone true fun x => n + t ≤ x ∧ x < n + (t + m)) ≤
        C * n := by
  obtain ⟨N, C, hN, hC, h⟩ := winT_av
  refine ⟨N, C, hN, hC, ?_⟩
  intro n M _ _ hn hnM o t m w hm
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  refine le_trans (av_mono (G := fun c l => (fun c l => winT (tt n w) c (l.take m) (l.drop m))
    (crun c (l.take t)) (l.drop t)) fun c l hl => ?_) ?_
  · have h1 : (l.take t).length = t := by rw [List.length_take]; omega
    have h2 : ((l.drop t).take m).length = m := by
      rw [List.length_take, List.length_drop]; omega
    have h3 := gone_windowT hn2 (one_le_tt n w) c (l.take t) ((l.drop t).take m) ((l.drop t).drop m)
    rw [List.take_append_drop, List.take_append_drop, h1, h2] at h3
    exact h3
  · rw [av_drop o t (m + w) (fun c l => winT (tt n w) c (l.take m) (l.drop m))]
    refine le_trans (le_of_eq ?_) (h n M hn hnM (o.at t) w m hm)
    unfold av
    refine cav_congr fun c _ => ?_
    rw [lav_append]
    refine lav_congr fun l hl => ?_
    have e1 : ∀ l', (l ++ l').take m = l := fun l' => by rw [← hl]; exact List.take_left
    have e2 : ∀ l', (l ++ l').drop m = l' := fun l' => by rw [← hl]; exact List.drop_left
    simp only [e1, e2]

end Coin
