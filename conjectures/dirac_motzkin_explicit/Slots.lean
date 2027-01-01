import conjectures.dirac_motzkin_explicit.Hexa
import conjectures.dirac_motzkin_explicit.Labels

/-! The finer count: every line that is not full twice hands its weight to its neighbours. -/

namespace DME

open Classical

variable {P : Finset V}

/-- the neighbour at a slot -/
noncomputable def nb (P : Finset V) (u : Finset V) (q : V × Bool) : Finset V := Classical.epsilon (fun v => Nd P q.2 q.1 u v)

lemma nb_spec (h : Cfg P) {u : Finset V} (hu : u ∈ Ls P) {q : V × Bool} (hq : q.1 ∈ u) : Nd P q.2 q.1 u (nb P u q) := by
  have hx := Ls_sub hu hq
  obtain ⟨v, n⟩ := Nd.ex h q.2 hx (mem_At.mpr ⟨hu, hq⟩)
  exact Classical.epsilon_spec (p := fun v => Nd P q.2 q.1 u v) ⟨v, n⟩

lemma nb_eq (h : Cfg P) {u v : Finset V} (hu : u ∈ Ls P) {q : V × Bool} (hq : q.1 ∈ u) (n : Nd P q.2 q.1 u v) : nb P u q = v :=
  Nd.uniq h (Ls_sub hu hq) (nb_spec h hu hq) n

lemma nb_mem (h : Cfg P) {u : Finset V} (hu : u ∈ Ls P) {q : V × Bool} (hq : q.1 ∈ u) : nb P u q ∈ Ls P ∧ q.1 ∈ nb P u q :=
  mem_At.mp (Nd.mem (Ls_sub hu hq) (nb_spec h hu hq)).2

lemma nb_inv (h : Cfg P) {u : Finset V} (hu : u ∈ Ls P) {q : V × Bool} (hq : q.1 ∈ u) : nb P (nb P u q) (q.1, !q.2) = u := by
  obtain ⟨h1, h2⟩ := nb_mem h hu hq
  exact nb_eq h h1 (q := (q.1, !q.2)) h2 (nb_spec h hu hq).symm

lemma nd_ne (h : Cfg P) {b : Bool} {x : V} (h3 : 3 ≤ (Sl P x).card) (hx : x ∈ P) {v : Finset V} : ¬ Nd P b x v v := by
  have key : ¬ Nb P x v v := by
    rintro ⟨y, hy, z, hz, h1, h2, e1, e2, s⟩
    have e3 := (ln_eq_iff h hx hy hz h1 h2).mp (e2.trans e1.symm)
    rw [e3] at s
    have := nx_iter_ne (mem_Sl hy h1) (j := 1) (by norm_num) (by omega)
    apply this; simpa using s.symm
  cases b <;> exact key

/-- a full neighbour, seen from the next slot -/
lemma nb_next (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) {v : Finset V} {s s' : V × Bool} (hv : v ∈ Ls P) (F : Fc P v s s')
    (G : Full P (nb P v s)) : v.card = 3 ∧ (nb P v s').card = 3 ∧ (Full2 P (nb P v s) → Full P (nb P v s')) ∧
      ∃ t : V × Bool, t.1 ≠ s.1 ∧ t.1 ∈ nb P v s ∧ nb P (nb P v s) t = nb P v s' := by
  obtain ⟨A, c, e, ⟨z, n, c1⟩, ⟨z', n', c1'⟩⟩ := F
  have hs : s.1 ∈ v := by rw [← e]; exact ln_self_left (hull_sub c.hx)
  have hs' : s'.1 ∈ v := by rw [← e]; exact ln_self_right (hull_sub c.hy)
  have a1 : nb P v s = ln P s.1 z := nb_eq h hv hs n
  have a2 : nb P v s' = ln P s'.1 z' := nb_eq h hv hs' n'
  have hL := (nb_mem h hv hs).1
  rw [a1] at G hL
  rw [a1, a2]
  obtain ⟨g1, g2⟩ := G.2 A s.1 z c1 rfl
  have hz : z ≠ s'.1 := by
    intro e1
    rw [e1, e] at n
    exact nd_ne h (h3 _ (hull_sub c.hx)) (hull_sub c.hx) n
  have hz' : z' ≠ s.1 := by
    intro e1
    rw [e1, ln_comm, e] at n'
    exact nd_ne h (h3 _ (hull_sub c.hy)) (hull_sub c.hy) n'
  have T : Tri P A s.1 s'.1 z := tri_of_card c g1 c1.hy c1.ne.symm hz
  have hzz : z' = z := by
    have := c1'.hy
    rw [T.hull] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e1 | e1 | e1
    · exact absurd e1 hz'
    · exact absurd e1 c1'.ne.symm
    · exact e1
  rw [hzz]
  obtain ⟨g3, g4⟩ := g2 s'.1 c.hy c.ne.symm hz.symm
  rw [e] at g3
  rw [ln_comm z] at g4
  refine ⟨g3, g4, fun G2 => ?_, ?_⟩
  · have := (G2.2 A s.1 z c1 rfl s'.1 c.hy c.ne.symm hz.symm).2
    rwa [ln_comm z] at this
  · obtain ⟨b, m⟩ := T.rot.rot.nd h
    rw [ln_comm z s.1, ln_comm z s'.1] at m
    have hzl : z ∈ ln P s.1 z := ln_self_right (hull_sub c1.hy)
    exact ⟨(z, b), c1.ne.symm, hzl, nb_eq h hL (q := (z, b)) hzl m⟩

/-- the number of neighbours that are not full -/
noncomputable def nf (P : Finset V) (u : Finset V) : ℕ := ((u ×ˢ Finset.univ).filter (fun q => ¬ Full P (nb P u q))).card
/-- the number of neighbours that are full twice -/
noncomputable def nd2 (P : Finset V) (u : Finset V) : ℕ := ((u ×ˢ Finset.univ).filter (fun q => Full2 P (nb P u q))).card
/-- the share for each neighbour that is not full -/
noncomputable def wt (P : Finset V) (p q : ℕ) (u : Finset V) : ℕ := if nf P u = 1 then p else q

lemma slot_sum {v : Finset V} {s : Fin 6 → V × Bool} (hi : Function.Injective s) (hs : Finset.univ.image s = v ×ˢ Finset.univ)
    (g : V × Bool → ℕ) : ∑ q ∈ v ×ˢ (Finset.univ : Finset Bool), g q = ∑ i, g (s i) := by
  rw [← hs, Finset.sum_image (fun a _ b _ e => hi e)]

lemma nb_two (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) {v : Finset V} {s s' : V × Bool} (hv : v ∈ Ls P) (F : Fc P v s s')
    (hF : ¬ Full P v) (G : Full P (nb P v s)) (G' : ¬ Full P (nb P v s')) : 2 ≤ nf P (nb P v s) := by
  obtain ⟨-, -, -, t, t1, t2, t3⟩ := nb_next h h3 hv F G
  have hs : s.1 ∈ v := by
    obtain ⟨A, c, e, -⟩ := F
    rw [← e]; exact ln_self_left (hull_sub c.hx)
  unfold nf
  refine Finset.one_lt_card.mpr ⟨(s.1, !s.2), ?_, t, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(nb_mem h hv hs).2, Finset.mem_univ _⟩, ?_⟩
    rw [nb_inv h hv hs]; exact hF
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨t2, Finset.mem_univ _⟩, ?_⟩
    rw [t3]; exact G'
  · intro e; exact t1 (by rw [← e])

lemma fin6 (f : Fin 6 → ℕ) (i : Fin 6) : ∑ j, f j = f i + f (i + 1) + f (i + 2) + f (i + 3) + f (i + 4) + f (i + 5) := by
  rw [Fin.sum_univ_six]
  fin_cases i <;> simp <;> ring

lemma fin6_ne {i j : Fin 6} (h : i ≠ j) : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
  revert i j; decide

/-- a full line that is not full twice -/
lemma us_side (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) {u : Finset V} (hu : u ∈ Us P) :
    1 ≤ nf P u ∧ nd2 P u ≤ 3 ∧ (2 ≤ nf P u → nd2 P u ≤ 2) := by
  obtain ⟨hl, F, hF⟩ := Finset.mem_filter.mp hu
  obtain ⟨s, hi, hs, s3, s1, sF⟩ := hexa h h3 hl F.1
  have hm : ∀ i, (s i).1 ∈ u := by
    intro i
    have : s i ∈ u ×ˢ (Finset.univ : Finset Bool) := by rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (Finset.mem_product.mp this).1
  set n : Fin 6 → ℕ := fun i => if ¬ Full P (nb P u (s i)) then 1 else 0 with hn
  set d : Fin 6 → ℕ := fun i => if Full2 P (nb P u (s i)) then 1 else 0 with hd
  have en : nf P u = ∑ i, n i := by unfold nf; rw [Finset.card_filter, slot_sum hi hs]
  have ed : nd2 P u = ∑ i, d i := by unfold nd2; rw [Finset.card_filter, slot_sum hi hs]
  have n1 : ∀ i, n i ≤ 1 := by intro i; simp only [hn]; split_ifs <;> omega
  have c0 : ∀ i, d i + n i ≤ 1 := by
    intro i; simp only [hn, hd]
    by_cases g : Full2 P (nb P u (s i))
    · simp [g, g.1]
    · simp only [g, ite_false]; split_ifs <;> omega
  have c1 : ∀ i, d i + n (i + 1) ≤ 1 := by
    intro i; simp only [hn, hd]
    by_cases g : Full2 P (nb P u (s i))
    · have := (nb_next h h3 hl (sF i) g.1).2.2.1 g
      simp [g, this]
    · simp only [g, ite_false]; split_ifs <;> omega
  have c2 : ∀ i, d (i + 1) + n i ≤ 1 := by
    intro i; simp only [hn, hd]
    by_cases g : Full2 P (nb P u (s (i + 1)))
    · have := (nb_next h h3 hl (sF i).symm g.1).2.2.1 g
      simp [g, this]
    · simp only [g, ite_false]; split_ifs <;> omega
  have c3 : ∀ i, d i + d (i + 3) ≤ 1 := by
    intro i; simp only [hd]
    by_cases g : Full2 P (nb P u (s i))
    · by_cases g' : Full2 P (nb P u (s (i + 3)))
      · exfalso
        have m1 := nb_spec h hl (hm i)
        have m2 := nb_spec h hl (hm (i + 3))
        rw [s3 i] at m2
        have hb : (s i).2 ≠ (s (i + 3)).2 := by
          intro e
          have := hi (Prod.ext (s3 i).symm e : s i = s (i + 3))
          exact (by decide : ∀ j : Fin 6, j ≠ j + 3) i this
        have hx := Ls_sub hl (hm i)
        have hA := mem_At.mpr ⟨hl, hm i⟩
        rcases Bool.eq_false_or_eq_true (s i).2 with b1 | b1 <;> rcases Bool.eq_false_or_eq_true (s (i + 3)).2 with b2 | b2
        · exact hb (b1.trans b2.symm)
        · rw [b1] at m1; rw [b2] at m2
          exact hF (both_full2 h hx hA F m1 m2 g g')
        · rw [b1] at m1; rw [b2] at m2
          exact hF (both_full2 h hx hA F m2 m1 g' g)
        · exact hb (b1.trans b2.symm)
      · simp [g, g']
    · simp only [g, ite_false]; split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · -- some neighbour is not full
    by_contra hc
    have hz : (u ×ˢ (Finset.univ : Finset Bool)).filter (fun q => ¬ Full P (nb P u q)) = ∅ := by
      rw [← Finset.card_eq_zero]; unfold nf at hc; omega
    have al : ∀ x ∈ u, ∀ b v, Nd P b x u v → Full P v := by
      intro x hx b v m
      by_contra hv
      have : (x, b) ∈ (u ×ˢ (Finset.univ : Finset Bool)).filter (fun q => ¬ Full P (nb P u q)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, by rw [nb_eq h hl (q := (x, b)) hx m]; exact hv⟩
      rw [hz] at this; simp at this
    apply hF
    refine ⟨F, fun A x y c e z hz h1 h2 => ?_⟩
    have T := tri_of_card c (F.2 A x y c e).1 hz h1 h2
    obtain ⟨b, m⟩ := T.nd h
    obtain ⟨b', m'⟩ := T.swap.nd h
    rw [ln_comm y x, e] at m'
    rw [e] at m
    exact ⟨al x (by rw [← e]; exact ln_self_left T.mem.1) b _ m, al y (by rw [← e]; exact ln_self_right T.mem.2.1) b' _ m'⟩
  · rw [ed, fin6 d 0]
    have a := c3 0; have b := c3 1; have c := c3 2
    simp at a b c ⊢; omega
  · intro h2
    rw [en, fin6 n 0] at h2
    rw [ed, fin6 d 0]
    have a0 := c0 0; have a1 := c0 1; have a2 := c0 2; have a3 := c0 3; have a4 := c0 4; have a5 := c0 5
    have b0 := c1 0; have b1 := c1 1; have b2 := c1 2; have b3 := c1 3; have b4 := c1 4; have b5 := c1 5
    have d0 := c2 0; have d1 := c2 1; have d2 := c2 2; have d3 := c2 3; have d4 := c2 4; have d5 := c2 5
    have e0 := c3 0; have e1 := c3 1; have e2 := c3 2
    simp at a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 d0 d1 d2 d3 d4 d5 e0 e1 e2 h2 ⊢
    have t0 := n1 0; have t1 := n1 1; have t2 := n1 2; have t3 := n1 3; have t4 := n1 4; have t5 := n1 5
    generalize n 0 = x0 at *; generalize n 1 = x1 at *; generalize n 2 = x2 at *
    generalize n 3 = x3 at *; generalize n 4 = x4 at *; generalize n 5 = x5 at *
    interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;> omega

/-- the lines with three points, not full, next to a line that has not three points -/
noncomputable def Wa (P : Finset V) : Finset (Finset V) :=
  (Ws P).filter (fun u => ∃ q ∈ u ×ˢ (Finset.univ : Finset Bool), (nb P u q).card ≠ 3)

lemma Wa_count (h : Cfg P) : (Wa P).card ≤ 2 * ∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), v.card := by
  set t : Finset (Σ _ : Finset V, V × Bool) := ((Ls P).filter (fun v => v.card ≠ 3)).sigma
    (fun v => v ×ˢ Finset.univ) with ht
  have ht' : t.card = 2 * ∑ v ∈ (Ls P).filter (fun v => v.card ≠ 3), v.card := by
    rw [ht, Finset.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_product]; simp [mul_comm]
  rw [← ht']
  apply rel_count (r := fun u (q : Σ _ : Finset V, V × Bool) => Nd P q.2.2 q.2.1 q.1 u)
  · intro u hu
    obtain ⟨hu1, q, hq, hc⟩ := Finset.mem_filter.mp hu
    have hl := (Finset.mem_filter.mp hu1).1
    have hq1 := (Finset.mem_product.mp hq).1
    obtain ⟨m1, m2⟩ := nb_mem h hl hq1
    refine ⟨⟨nb P u q, (q.1, !q.2)⟩, ?_, (nb_spec h hl hq1).symm⟩
    rw [ht, Finset.mem_sigma, Finset.mem_filter]
    exact ⟨⟨m1, hc⟩, Finset.mem_product.mpr ⟨m2, Finset.mem_univ _⟩⟩
  · rintro ⟨v, x, b⟩ hq a - a' - n n'
    rw [ht, Finset.mem_sigma, Finset.mem_filter] at hq
    exact Nd.uniq h (Ls_sub hq.1.1 (Finset.mem_product.mp hq.2).1) n n'

lemma Wab (h : Cfg P) : Ws P \ Wa P ⊆ Wb P := by
  intro w hw
  obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hl, h3, hF⟩ := Finset.mem_filter.mp hw1
  have no : ∀ x ∈ w, ∀ b v, Nd P b x w v → v.card = 3 := by
    intro x hx b v m
    by_contra hv
    exact hw2 (Finset.mem_filter.mpr ⟨hw1, (x, b), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩,
      by rw [nb_eq h hl (q := (x, b)) hx m]; exact hv⟩)
  obtain ⟨A, x, y, c, e, h4 | ⟨z, T, h4⟩⟩ := not_full h3 hF
  · exact Finset.mem_filter.mpr ⟨hl, h3, A, x, y, c, e, h4⟩
  · exfalso
    obtain ⟨b, m⟩ := T.nd h
    obtain ⟨b', m'⟩ := T.swap.nd h
    rw [ln_comm y x, e] at m'
    rw [e] at m
    rcases h4 with h4 | h4
    · exact h4 (no x (by rw [← e]; exact ln_self_left T.mem.1) b _ m)
    · exact h4 (no y (by rw [← e]; exact ln_self_right T.mem.2.1) b' _ m')

/-- what a line that is not full gets -/
noncomputable def got (P : Finset V) (p q : ℕ) (w : Finset V) : ℕ :=
  ∑ s ∈ w ×ˢ (Finset.univ : Finset Bool), if nb P w s ∈ Us P then wt P p q (nb P w s) else 0

lemma got_le (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) {p q : ℕ} (hpq : q ≤ p) {w : Finset V} (hw : w ∈ Ws P) :
    got P p q w ≤ 2 * q + 2 * p ∧ (w ∈ Wa P → got P p q w ≤ 2 * q + p) := by
  obtain ⟨hl, h3', hF⟩ := Finset.mem_filter.mp hw
  obtain ⟨s, hi, hs, s3, s1, sF⟩ := hexa h h3 hl h3'
  have hm : ∀ i, (s i).1 ∈ w := by
    intro i
    have : s i ∈ w ×ˢ (Finset.univ : Finset Bool) := by rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (Finset.mem_product.mp this).1
  have hsur : ∀ a ∈ w ×ˢ (Finset.univ : Finset Bool), ∃ i, s i = a := by
    intro a ha
    rw [← hs] at ha
    obtain ⟨i, -, e⟩ := Finset.mem_image.mp ha
    exact ⟨i, e⟩
  set f : Fin 6 → ℕ := fun i => if nb P w (s i) ∈ Us P then wt P p q (nb P w (s i)) else 0 with hf
  have eg : got P p q w = ∑ i, f i := by unfold got; rw [slot_sum hi hs]
  rw [eg]
  have wp : ∀ u, wt P p q u ≤ p := by intro u; unfold wt; split_ifs <;> omega
  have fp : ∀ i, f i ≤ p := by
    intro i; simp only [hf]; split_ifs
    · exact wp _
    · omega
  have f0 : ∀ i, ¬ Full P (nb P w (s i)) → f i = 0 := by
    intro i hN; simp only [hf]
    rw [if_neg]; intro hu; exact hN (Finset.mem_filter.mp hu).2.1
  have fq : ∀ i j, Fc P w (s i) (s j) → ¬ Full P (nb P w (s j)) → f i ≤ q := by
    intro i j Fij hN; simp only [hf]
    split_ifs with hu
    · have := nb_two h h3 hl Fij hF (Finset.mem_filter.mp hu).2.1 hN
      unfold wt; rw [if_neg (by omega)]
    · omega
  have r5 : ∀ i : Fin 6, i + 5 + 1 = i := by decide
  have r4 : ∀ i : Fin 6, i + 4 + 1 = i + 5 := by decide
  have r3 : ∀ i : Fin 6, i + 3 + 1 = i + 4 := by decide
  have r2 : ∀ i : Fin 6, i + 2 + 1 = i + 3 := by decide
  have r1 : ∀ i : Fin 6, i + 1 + 1 = i + 2 := by decide
  have up : ∀ i, ¬ Full P (nb P w (s i)) → f (i + 1) ≤ q := fun i hN => fq _ _ (sF i).symm hN
  have dn : ∀ i, ¬ Full P (nb P w (s (i + 1))) → f i ≤ q := fun i hN => fq _ _ (sF i) hN
  constructor
  · obtain ⟨x, hx, y, hy, b, b', hne, hxP, hyP, k1, k2⟩ := bad_slots h h3' hF
    obtain ⟨i, ei⟩ := hsur (x, b) (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    obtain ⟨j, ej⟩ := hsur (y, b') (Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩)
    have Ni : ¬ Full P (nb P w (s i)) := by rw [ei]; exact k1 _ (nb_spec h hl (q := (x, b)) hx)
    have Nj : ¬ Full P (nb P w (s j)) := by rw [ej]; exact k2 _ (nb_spec h hl (q := (y, b')) hy)
    have hij : i ≠ j := by rintro rfl; rw [ei] at ej; exact hne (Prod.ext_iff.mp ej).1
    have a0 := f0 i Ni
    have a1 := up i Ni
    have a5 := dn (i + 5) (by rw [r5]; exact Ni)
    have p1 := fp (i + 1); have p2 := fp (i + 2); have p3 := fp (i + 3); have p4 := fp (i + 4); have p5 := fp (i + 5)
    rw [fin6 f i]
    rcases fin6_ne hij with rfl | rfl | rfl | rfl | rfl
    · have b0 := f0 _ Nj
      have b1 := up _ Nj
      rw [r1] at b1
      omega
    · have b0 := f0 _ Nj
      have b1 := up _ Nj
      rw [r2] at b1
      omega
    · have b0 := f0 _ Nj
      have b1 := up _ Nj
      rw [r3] at b1
      omega
    · have b0 := f0 _ Nj
      have b1 := dn (i + 3) (by rw [r3]; exact Nj)
      omega
    · have b0 := f0 _ Nj
      have b1 := dn (i + 4) (by rw [r4]; exact Nj)
      omega
  · intro ha
    obtain ⟨-, a, ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨i, rfl⟩ := hsur a ha1
    have N0 : ¬ Full P (nb P w (s i)) := fun G => ha2 G.1
    have N1 : ¬ Full P (nb P w (s (i + 1))) := fun G => ha2 (nb_next h h3 hl (sF i).symm G).2.1
    have N5 : ¬ Full P (nb P w (s (i + 5))) := by
      intro G
      have F5 := sF (i + 5)
      rw [r5] at F5
      exact ha2 (nb_next h h3 hl F5 G).2.1
    have a0 := f0 _ N0
    have a1 := f0 _ N1
    have a5 := f0 _ N5
    have a2 := up _ N1
    have a4 := dn (i + 4) (by rw [r4]; exact N5)
    have a3 := fp (i + 3)
    rw [r1] at a2
    rw [fin6 f i]; omega

/-- **What is handed over is what is got.** -/
lemma hand (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) {p q : ℕ} (hpq : q ≤ p) :
    ∑ u ∈ Us P, nf P u * wt P p q u ≤ (2 * q + p) * (Wa P).card + (2 * q + 2 * p) * (Ws P \ Wa P).card := by
  set G : Finset V → Finset V → ℕ := fun u w => if u ∈ Us P ∧ ¬ Full P w then wt P p q u else 0 with hG
  have US : Us P ⊆ Ls P := Finset.filter_subset _ _
  have WS : Ws P ⊆ Ls P := Finset.filter_subset _ _
  have WA : Wa P ⊆ Ws P := Finset.filter_subset _ _
  have e1 : ∑ u ∈ Us P, nf P u * wt P p q u = ∑ u ∈ Ls P, ∑ a ∈ u ×ˢ (Finset.univ : Finset Bool), G u (nb P u a) := by
    rw [← Finset.sum_subset US]
    · refine Finset.sum_congr rfl (fun u hu => ?_)
      simp only [hG, hu, true_and]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
    · intro u _ hu
      refine Finset.sum_eq_zero (fun a _ => ?_)
      simp only [hG]; rw [if_neg]; exact fun h => hu h.1
  have e2 : ∑ u ∈ Ls P, ∑ a ∈ u ×ˢ (Finset.univ : Finset Bool), G u (nb P u a) =
      ∑ u ∈ Ls P, ∑ a ∈ u ×ˢ (Finset.univ : Finset Bool), G (nb P u a) u := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    have mem : ∀ a ∈ (Ls P).sigma (fun u => u ×ˢ (Finset.univ : Finset Bool)),
        (⟨nb P a.1 a.2, (a.2.1, !a.2.2)⟩ : Σ _ : Finset V, V × Bool) ∈ (Ls P).sigma (fun u => u ×ˢ (Finset.univ : Finset Bool)) := by
      rintro ⟨u, a⟩ ha
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp ha
      obtain ⟨m1, m2⟩ := nb_mem h h1 (Finset.mem_product.mp h2).1
      exact Finset.mem_sigma.mpr ⟨m1, Finset.mem_product.mpr ⟨m2, Finset.mem_univ _⟩⟩
    have inv : ∀ a ∈ (Ls P).sigma (fun u => u ×ˢ (Finset.univ : Finset Bool)),
        nb P (nb P a.1 a.2) (a.2.1, !a.2.2) = a.1 := by
      rintro ⟨u, a⟩ ha
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp ha
      exact nb_inv h h1 (Finset.mem_product.mp h2).1
    refine Finset.sum_bij' (fun a _ => ⟨nb P a.1 a.2, (a.2.1, !a.2.2)⟩) (fun a _ => ⟨nb P a.1 a.2, (a.2.1, !a.2.2)⟩) mem mem ?_ ?_ ?_
    · rintro ⟨u, x, b⟩ ha
      have := inv _ ha
      dsimp only at this ⊢
      rw [this, Bool.not_not]
    · rintro ⟨u, x, b⟩ ha
      have := inv _ ha
      dsimp only at this ⊢
      rw [this, Bool.not_not]
    · rintro ⟨u, x, b⟩ ha
      have := inv _ ha
      dsimp only at this ⊢
      rw [this]
  rw [e1, e2]
  have e3 : ∀ w ∈ Ls P, ∑ a ∈ w ×ˢ (Finset.univ : Finset Bool), G (nb P w a) w ≤
      (if w ∈ Wa P then 2 * q + p else 0) + (if w ∈ Ws P \ Wa P then 2 * q + 2 * p else 0) := by
    intro w hw
    by_cases hW : w ∈ Ws P
    · have e4 : ∑ a ∈ w ×ˢ (Finset.univ : Finset Bool), G (nb P w a) w = got P p q w := by
        unfold got
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [hG]
        have := (Finset.mem_filter.mp hW).2.2
        simp [this]
      rw [e4]
      obtain ⟨g1, g2⟩ := got_le h h3 hpq hW
      by_cases ha : w ∈ Wa P
      · have := g2 ha
        rw [if_pos ha]; omega
      · rw [if_neg ha, if_pos (Finset.mem_sdiff.mpr ⟨hW, ha⟩)]; omega
    · refine le_trans (le_of_eq (Finset.sum_eq_zero (fun a ha => ?_))) (Nat.zero_le _)
      simp only [hG]; rw [if_neg]
      rintro ⟨h1, h2⟩
      have hx := (Finset.mem_product.mp ha).1
      have F := (Finset.mem_filter.mp h1).2.1
      obtain ⟨A, y, z, T, k1, k2⟩ := F.next h (Ls_sub hw hx) (nb_spec h hw hx).symm
      have := (F.2 A a.1 y (T.cor h) k1).2 z (by rw [T.hull]; simp) T.xz.symm T.yz.symm
      rw [k2] at this
      exact hW (Finset.mem_filter.mpr ⟨hw, this.1, h2⟩)
  refine (Finset.sum_le_sum e3).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (WA.trans WS),
    Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans WS)]
  simp only [smul_eq_mul]; ring

/-- the lines that are full but not twice -/
lemma Us_fine (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) :
    2 * (Us P).card ≤ 4 * (Wa P).card + 6 * (Ws P \ Wa P).card := by
  have a := hand h h3 (p := 2) (q := 1) (by norm_num)
  have b : ∑ u ∈ Us P, 2 ≤ ∑ u ∈ Us P, nf P u * wt P 2 1 u := by
    refine Finset.sum_le_sum (fun u hu => ?_)
    obtain ⟨h1, -, -⟩ := us_side h h3 hu
    unfold wt; split_ifs with e
    · omega
    · omega
  rw [Finset.sum_const, smul_eq_mul] at b
  omega

lemma nd2_fine (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) :
    ∑ u ∈ Us P, nd2 P u ≤ 5 * (Wa P).card + 8 * (Ws P \ Wa P).card := by
  have a := hand h h3 (p := 3) (q := 1) (by norm_num)
  have b : ∑ u ∈ Us P, nd2 P u ≤ ∑ u ∈ Us P, nf P u * wt P 3 1 u := by
    refine Finset.sum_le_sum (fun u hu => ?_)
    obtain ⟨h1, h2, h4⟩ := us_side h h3 hu
    unfold wt; split_ifs with e
    · omega
    · have := h4 (by omega); omega
  omega

lemma sum_lab2 (h : Cfg P) (hP : 16 ≤ P.card) : 2 * ∑ x ∈ P, (Lab h x).card ≤ 2 * P.card + ∑ u ∈ Us P, nd2 P u := by
  have US : Us P ⊆ Ls P := Finset.filter_subset _ _
  have k1 : ∀ x ∈ P, 2 * (Lab h x).card ≤ 2 + ∑ u ∈ At P x, if u ∈ Us P then
      ∑ b : Bool, (if Full2 P (nb P u (x, b)) then 1 else 0) else 0 := by
    intro x hx
    by_cases h1 : (Lab h x).card ≤ 1
    · omega
    push Not at h1
    have h2 : ∀ b, (Lab h x).card ≤ ∑ u ∈ At P x, if u ∈ Us P then (if Full2 P (nb P u (x, b)) then 1 else 0) else 0 := by
      intro b
      refine (lab_dir h hP hx h1 b).trans ?_
      rw [Finset.card_filter]
      refine Finset.sum_le_sum (fun u hu => ?_)
      by_cases h4 : u ∈ Us P ∧ ∃ v, Nd P b x u v ∧ Full2 P v
      · obtain ⟨h5, v, n, G⟩ := h4
        obtain ⟨m1, m2⟩ := mem_At.mp hu
        have : nb P u (x, b) = v := nb_eq h m1 (q := (x, b)) m2 n
        rw [if_pos ⟨h5, v, n, G⟩, if_pos h5, this, if_pos G]
      · rw [if_neg h4]; exact Nat.zero_le _
    have a := h2 true
    have b := h2 false
    have : ∑ u ∈ At P x, (if u ∈ Us P then ∑ b : Bool, (if Full2 P (nb P u (x, b)) then 1 else 0) else 0) =
        (∑ u ∈ At P x, if u ∈ Us P then (if Full2 P (nb P u (x, true)) then 1 else 0) else 0) +
        ∑ u ∈ At P x, if u ∈ Us P then (if Full2 P (nb P u (x, false)) then 1 else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Fintype.sum_bool]; split_ifs <;> rfl
    rw [this]; omega
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum k1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  unfold At
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_subset US]
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    have hl := US hu
    unfold nd2
    rw [Finset.card_filter, Finset.sum_product, ← Finset.sum_filter]
    have : P.filter (fun x => x ∈ u) = u := by
      ext x; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun hx => ⟨Ls_sub hl hx, hx⟩⟩
    rw [this]
    simp only [hu, if_true]
  · intro u _ hu
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp [hu]

end DME
