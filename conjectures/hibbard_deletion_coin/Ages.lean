import conjectures.hibbard_deletion_coin.Window

/-! The average number of pairs for a window of ages, and for the oldest ages. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The average over the first keys and all runs of a given length. -/
noncomputable def av (o : Way) (T : ℕ) (F : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) : ℝ :=
  cav (fun _ => univ) (fun c => lav n M o T (F c))

omit [NeZero n] [NeZero M] in
lemma av_mono {o : Way} {T : ℕ} {F G : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ}
    (h : ∀ c l, l.length = T → F c l ≤ G c l) : av o T F ≤ av o T G :=
  cav_mono fun c _ => lav_mono fun l hl => h c l hl

omit [NeZero n] [NeZero M] in
lemma av_add (o : Way) (T : ℕ) (F G : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) :
    av o T (fun c l => F c l + G c l) = av o T F + av o T G := by
  unfold av
  simp only [lav_add]
  exact cav_add _ _ _

omit [NeZero n] [NeZero M] in
lemma av_mul (o : Way) (T : ℕ) (a : ℝ) (F : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) :
    av o T (fun c l => a * F c l) = a * av o T F := by
  unfold av
  simp only [lav_const_mul]
  exact cav_const_mul _ _ _

omit [NeZero n] [NeZero M] in
lemma av_sum {κ : Type*} (o : Way) (T : ℕ) (s : Finset κ)
    (F : κ → (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) :
    av o T (fun c l => ∑ a ∈ s, F a c l) = ∑ a ∈ s, av o T (F a) := by
  unfold av
  simp only [lav_sum]
  exact cav_sum _ _ _

lemma av_const (o : Way) (T : ℕ) (a : ℝ) : av (n := n) (M := M) o T (fun _ _ => a) = a := by
  unfold av
  simp only [lav_const]
  exact cav_const (fun _ => univ_nonempty) a

/-- Only what happens after the first updates matters. -/
lemma av_drop (o : Way) (t T : ℕ) (F : (Fin n → Fin M) → List (Fin n × Bool × Fin M) → ℝ) :
    av o (t + T) (fun c l => F (crun c (l.take t)) (l.drop t)) = av (o.at t) T F := by
  unfold av
  rw [← stat_append o t T F]
  refine cav_congr fun c _ => ?_
  rw [lav_append]
  refine lav_congr fun l hl => ?_
  have e1 : ∀ l', (l ++ l').take t = l := fun l' => by rw [← hl]; exact List.take_left
  have e2 : ∀ l', (l ++ l').drop t = l' := fun l' => by rw [← hl]; exact List.drop_left
  simp only [e1, e2]

/-! ### Stamps and walkers -/

/-- The stamps at the end. -/
noncomputable def stamp (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) : Fin n → ℕ :=
  brun n (ky c) (fun k => (k : ℕ)) (l.map gk)

/-- A stamp is from the first updates if and only if an age from their end is there. -/
lemma stamp_split (c : Fin n → Fin M) (l l' : List (Fin n × Bool × Fin M)) (u : Fin n) :
    stamp c (l ++ l') u < n + l.length ↔ ∃ a, tok (crun c l) l' a u := by
  have h1 : ∀ a, stamp c l a < n + l.length := by
    intro a
    have := brun_lt (θ := n) (c := ky c) (b := fun k => (k : ℕ)) (fun k => k.2) (l.map gk) a
    rwa [List.length_map] at this
  have h2 : stamp c (l ++ l') = brun (n + l.length) (ky (crun c l)) (stamp c l) (l'.map gk) := by
    unfold stamp
    rw [List.map_append, brun_append, List.length_map, ky_crun]
  obtain ⟨h3, h4⟩ := trun_brun h1 (l'.map gk) (n + l.length) (ky (crun c l)) (stamp c l)
    (fun a u => a = u) le_rfl (by rintro a _ rfl; exact le_rfl) (fun u _ => ⟨u, rfl, rfl⟩)
  rw [h2]
  constructor
  · intro h
    obtain ⟨a, ha, _⟩ := h4 u h
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact (h3 a u ha).trans_lt (h1 a)

lemma gone_window (c : Fin n → Fin M) (l0 l1 l2 : List (Fin n × Bool × Fin M)) :
    gone false (fun x => n + l0.length ≤ x ∧ x < n + (l0.length + l1.length)) c (l0 ++ (l1 ++ l2)) ≤
      (wset (crun c l0) l1 l2).card := by
  classical
  unfold gone cnt wset
  rw [Nat.cast_le]
  refine card_le_card fun q hq => ?_
  simp only [mem_filter, mem_univ, true_and] at hq ⊢
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hq
  have e : crun c (l0 ++ (l1 ++ l2)) = crun (crun (crun c l0) l1) l2 := by
    rw [crun_append, crun_append]
  rw [e] at h1 h4
  change n + l0.length ≤ stamp c (l0 ++ (l1 ++ l2)) q.2 at h2
  change stamp c (l0 ++ (l1 ++ l2)) q.2 < _ at h3
  change ∀ x, _ → _ → stamp c (l0 ++ (l1 ++ l2)) q.2 ≤ stamp c (l0 ++ (l1 ++ l2)) x at h4
  refine ⟨h1, ?_, fun x hx1 hx2 hx => ?_⟩
  · have := (stamp_split c (l0 ++ l1) l2 q.2).1 (by
      rw [List.append_assoc, List.length_append]; exact h3)
    rwa [crun_append] at this
  · have h5 := (stamp_split c l0 (l1 ++ l2) x).2 hx
    have h6 := h4 x hx1 hx2
    omega

/-! ### A window of ages -/

noncomputable def Cwin : ℝ := 1 + 256 * Cv16 * 66 + 2 * C1

lemma Cwin_pos : 0 < Cwin := by
  have h1 := Cv16_pos
  have h2 := C1_pos
  unfold Cwin; positivity

theorem wset_av (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) (w m : ℕ) (hm : m ≤ w + n) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o m (fun l1 => lav n M (o.at m) w (fun l2 =>
      ((wset c l1 l2).card : ℝ)))) ≤ Cwin * n := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  set t := tt n w with ht
  set near : (Fin n → Fin M) → ℝ := fun c => ∑ a, (itr Q ((o.at m).wi (outR n M)) w (nearF t)) c
    (trip (outR n M) c a (mk (outR n M) (pos a (c a)))) with hnear
  have h1 : ∀ (c : Fin n → Fin M) (l1 : List (Fin n × Bool × Fin M)),
      lav n M (o.at m) w (fun l2 => ((wset c l1 l2).card : ℝ)) ≤ n + (near (crun c l1) +
        ∑ k ∈ range n, cell ((o.at m).wi (outR n M)) w ((k * M : ℕ) : ℤ) (crun c l1)
          (wrun (outR n M) c (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1)) := by
    intro c l1
    refine (lav_mono fun l2 _ => wset_le hn2 (one_le_tt n w) c l1 l2).trans (le_of_eq ?_)
    rw [lav_add, lav_const, lav_sum]
    congr 1
    simp only [lav_add, lav_sum]
    rw [sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      rw [Q_iter_eq_lav]; rfl
    · rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      unfold cell
      refine sum_congr rfl fun a _ => ?_
      rw [Q_iter_eq_lav]; rfl
  have h2 : cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o m (fun l1 => lav n M (o.at m) w (fun l2 =>
      ((wset c l1 l2).card : ℝ)))) ≤ cav (fun _ => univ) (fun c : Fin n → Fin M =>
        n + (lav n M o m (fun l1 => near (crun c l1)) + ∑ k ∈ range n,
          (itr Q (o.wi (outR n M)) m (cell ((o.at m).wi (outR n M)) w ((k * M : ℕ) : ℤ))) c
            (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ))))) := by
    refine cav_mono fun c _ => ?_
    refine (lav_mono fun l1 _ => h1 c l1).trans (le_of_eq ?_)
    rw [lav_add, lav_const, lav_add]
    congr 1
    congr 1
    rw [lav_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Q_iter_eq_lav]
  refine h2.trans ?_
  rw [cav_add, cav_const (fun _ : Fin n => (univ_nonempty : (univ : Finset (Fin M)).Nonempty)),
    cav_add, cav_sum, stat o m near]
  have h3 := phase2_near hn hnM ((o.at m).wi (outR n M)) w
  have h4 : ∑ k ∈ range n, cav (fun _ => univ) (fun c : Fin n → Fin M =>
      (itr Q (o.wi (outR n M)) m (cell ((o.at m).wi (outR n M)) w ((k * M : ℕ) : ℤ))) c
        (fun _ => mk (outR n M) (first c ((k * M : ℕ) : ℤ)))) ≤ n * (2 * C1) := by
    calc _ ≤ ∑ _k ∈ range n, 2 * C1 :=
          sum_le_sum fun k _ => E_cell hn hnM (o.wi (outR n M)) ((o.at m).wi (outR n M)) w m hm ((k * M : ℕ) : ℤ)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ (n : ℝ) + (n * (256 * Cv16 * 66) + n * (2 * C1)) := by
        gcongr
    _ = _ := by unfold Cwin; ring

/-- The pairs with an age in a window. -/
theorem window_av (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) (t m w : ℕ) (hm : m ≤ w + n) :
    av (n := n) (M := M) o (t + (m + w)) (gone false fun x => n + t ≤ x ∧ x < n + (t + m)) ≤
      Cwin * n := by
  refine le_trans (av_mono (G := fun c l => (fun c l => ((wset c (l.take m) (l.drop m)).card : ℝ))
    (crun c (l.take t)) (l.drop t)) fun c l hl => ?_) ?_
  · have h1 : (l.take t).length = t := by rw [List.length_take]; omega
    have h2 : ((l.drop t).take m).length = m := by
      rw [List.length_take, List.length_drop]; omega
    have h3 := gone_window c (l.take t) ((l.drop t).take m) ((l.drop t).drop m)
    rw [List.take_append_drop, List.take_append_drop, h1, h2] at h3
    exact h3
  · rw [av_drop o t (m + w) (fun c l => ((wset c (l.take m) (l.drop m)).card : ℝ))]
    refine le_trans (le_of_eq ?_) (wset_av hn hnM (o.at t) w m hm)
    unfold av
    refine cav_congr fun c _ => ?_
    rw [lav_append]
    refine lav_congr fun l hl => ?_
    have e1 : ∀ l', (l ++ l').take m = l := fun l' => by rw [← hl]; exact List.take_left
    have e2 : ∀ l', (l ++ l').drop m = l' := fun l' => by rw [← hl]; exact List.drop_left
    simp only [e1, e2]

/-! ### The oldest ages -/

lemma gone_old (hn : 2 ≤ n) (c : Fin n → Fin M) (l l' : List (Fin n × Bool × Fin M)) :
    gone false (fun x => x < n + l.length) c (l ++ l') ≤ n + n * ∑ a, uu n (after (crun c l) l' a
      (mk (outR n M) (pos a (crun c l a)))) := by
  classical
  obtain ⟨F, hF, hmem⟩ : ∃ F : Finset (Fin n × Fin n),
      gone false (fun x => x < n + l.length) c (l ++ l') = F.card ∧
      ∀ q ∈ F, stamp c (l ++ l') q.2 < n + l.length := by
    refine ⟨_, rfl, fun q hq => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hq
    exact hq.2.1
  have hsum : (F.card : ℝ) = ∑ v, ((F.filter fun q => q.2 = v).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    push_cast; rfl
  have hle : ∀ v, ((F.filter fun q => q.2 = v).card : ℝ) ≤ n := by
    intro v
    have : (F.filter fun q => q.2 = v).card ≤ (univ : Finset (Fin n)).card := by
      refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
      rintro ⟨i, v'⟩ hq ⟨i', v''⟩ hq' (rfl : i = i')
      rw [coe_filter] at hq hq'
      have h1 : v' = v := hq.2
      have h2 : v'' = v := hq'.2
      rw [h1, h2]
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [hF, hsum, mul_sum]
  refine count_ages hn (crun c l) l' ?_ hle (fun a => mul_nonneg (Nat.cast_nonneg n) (uu_nonneg _)) ?_
  · intro v hv
    rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, v'⟩ hq rfl
    exact hv ((stamp_split c l l' v').1 (hmem _ hq))
  · intro a v _ huu
    rw [huu, mul_one]
    exact hle v

noncomputable def Cold : ℝ := 1 + 16 * Cm * 66

lemma Cold_pos : 0 < Cold := by have := Cm_pos; unfold Cold; positivity

/-- The pairs with a very old age. -/
theorem old_av (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) (t w : ℕ) (hw : n ^ 3 ≤ w) :
    av (n := n) (M := M) o (t + w) (gone false fun x => x < n + t) ≤ Cold * n := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  refine le_trans (av_mono (G := fun c l => (fun c l => n + n * ∑ a, uu n (after c l a
    (mk (outR n M) (pos a (c a))))) (crun c (l.take t)) (l.drop t)) fun c l hl => ?_) ?_
  · have h1 : (l.take t).length = t := by rw [List.length_take]; omega
    have h3 := gone_old hn2 c (l.take t) (l.drop t)
    rw [List.take_append_drop, h1] at h3
    exact h3
  · rw [av_drop o t w (fun c l => n + n * ∑ a, uu n (after c l a
      (mk (outR n M) (pos a (c a))))), av_add, av_const, av_mul]
    have h1 := phase2_meet hn hnM ((o.at t).wi (outR n M)) w
    have h2 : av (o.at t) w (fun (c : Fin n → Fin M) l => ∑ a, uu n (after c l a
        (mk (outR n M) (pos a (c a))))) = cav (fun _ => univ) (fun c : Fin n → Fin M =>
        ∑ a, (itr Q ((o.at t).wi (outR n M)) w (fun _ s => uu n s)) c
          (trip (outR n M) c a (mk (outR n M) (pos a (c a))))) := by
      unfold av
      refine cav_congr fun c _ => ?_
      rw [lav_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Q_iter_eq_lav]; rfl
    rw [h2]
    have h3 : (n : ℝ) ≤ tt n w := by
      unfold tt
      refine Real.le_sqrt_of_sq_le ?_
      have : (n : ℝ) ^ 3 ≤ w := by exact_mod_cast hw
      have h4 : (n : ℝ) ^ 2 ≤ w / n := by rw [le_div_iff₀ hnp]; linarith [pow_succ (n : ℝ) 2]
      linarith
    have hC := Cm_pos
    have h5 : (n : ℝ) * (16 * Cm / tt n w * 66) ≤ 16 * Cm * 66 := by
      have ht := tt_pos n w
      calc _ = 16 * Cm * 66 * (n / tt n w) := by ring
        _ ≤ 16 * Cm * 66 * 1 := by gcongr; exact (div_le_one ht).2 h3
        _ = _ := by ring
    calc _ ≤ (n : ℝ) + n * (16 * Cm * 66) := by gcongr; exact h1.trans h5
      _ = _ := by unfold Cold; ring

end Coin
