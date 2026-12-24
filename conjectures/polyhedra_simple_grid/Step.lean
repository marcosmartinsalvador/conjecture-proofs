import conjectures.polyhedra_simple_grid.Grow

/-! Sections 5 and 6 of `PROOF.md`: one more face (`Inv.step`), and all faces (`exists_all`). -/

namespace PolyhedraGrid

open Finset Classical Sphere

variable {V : Type} [Fintype V] {S : Sphere V}

theorem primorial_big {Y p : ℕ} (hY : 5 ≤ Y) (hp : p.Prime) (h : Y < p) : ¬(p : ℤ) ∣ ((216000 * primorial Y : ℕ) : ℤ) := by
  intro hd
  have h1 : p ∣ 216000 * primorial Y := by exact_mod_cast hd
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
  · rw [show 216000 = 2 ^ 6 * 3 ^ 3 * 5 ^ 3 by norm_num] at h1
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega
  · unfold primorial at h1
    obtain ⟨q, hq, hq'⟩ := (Nat.prime_iff.1 hp).exists_mem_finset_dvd h1
    rw [mem_filter, mem_range] at hq
    have := Nat.le_of_dvd hq.2.pos hq'; omega

theorem whole_cyc {L : ℤ} {x y z : Fin 3 → ℤ} {a b c : ℤ} (h : ∀ k, d3 x y z ∣ L * nu x y z a b c k) (k : Fin 3) :
    d3 y z x ∣ L * nu y z x b c a k := by rw [d3_cyc, nu_cyc]; exact h k

/-- the assumptions on the sizes -/
structure Sizes (Y H B k N : ℕ) : Prop where
  hY : 5 ≤ Y
  hk : 36 * (2 * H ^ 2) ^ 4 < Y ^ (k + 1)
  hB : 3 * (43 + (N * N + N)) + 3 * (43 * k) * (B / Y + 1) < B

theorem Inv.step {base : V → Fin 3 → ℤ} {Y H B k : ℕ} {S0 : ℤ} (Z : Sizes Y H B k (Fintype.card V))
    (hbase : ∀ f k, |base f k| + (36 + 2 * (216000 * primorial Y : ℕ) * (B : ℤ) ^ 4) ≤ H)
    (hbP : ∀ f k, ((216000 * primorial Y : ℕ) : ℤ) ∣ base f k)
    {A : Finset V} {n : V → Fin 3 → ℤ} {c d : V → ℤ} (I : Inv S base Y H B S0 A n c d) {f : V} (hf : f ∉ A) (h6 : #(nb S A f) ≤ 6) :
    ∃ n' c' d', Inv S base Y H B S0 (insert f A) n' c' d' := by
  have hB1 : 1 ≤ B := by have := Z.hB; omega
  have hB1' : (1 : ℤ) ≤ B := by exact_mod_cast hB1
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 216000 * primorial Y := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; have := primorial_pos Y; omega
  have hP1' : (1 : ℤ) ≤ P := by exact_mod_cast hP1
  rw [← hP] at hbase
  have hPB : (0 : ℤ) ≤ 2 * P * (B : ℤ) ^ 4 := by positivity
  have hH36 : (36 : ℤ) ≤ H := by have := hbase f 0; have := abs_nonneg (base f 0); linarith
  have hbig : ∀ p : ℕ, p.Prime → Y < p → ¬(p : ℤ) ∣ (P : ℤ) := fun p hp h => by rw [hP]; exact primorial_big Z.hY hp h
  have hnH : ∀ g ∈ A, ∀ k, |n g k| ≤ H := fun g hg k => by
    have h1 := I.near g hg k; rw [← hP] at h1
    have h2 := abs_add_le (n g k - base g k) (base g k); rw [sub_add_cancel] at h2
    linarith [hbase g k]
  have hH2 : (H : ℤ) ≤ 2 * H ^ 2 := by nlinarith
  have hcrH : ∀ g ∈ A, ∀ h ∈ A, ∀ k, |cr (n g) (n h) k| ≤ 2 * (H : ℤ) ^ 2 := fun g hg h hh k => by
    have := cr_le (hnH g hg) (hnH h hh) k; rw [← pow_two] at this; exact this
  have hn0 : ∀ g ∈ A, n g ≠ 0 := fun g hg h0 => by
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (Y + 1)
    obtain ⟨k, hk⟩ := I.prim g hg p hp' (by omega)
    exact hk (by rw [h0]; exact dvd_zero _)
  -- the triangles at `f`
  have hsucc : ∀ g, ∃ h, S.Adj f g → S.T f g h := fun g => by
    by_cases hg : S.Adj f g
    · obtain ⟨h, hh⟩ := hg; exact ⟨h, fun _ => hh⟩
    · exact ⟨f, fun h => absurd h hg⟩
  choose q hq using hsucc
  let t : Finset V := {g ∈ nb S A f | q g ∈ A}
  have ht : ∀ {g}, g ∈ t → g ∈ A ∧ S.T f g (q g) ∧ q g ∈ A := fun {g} hg => by
    simp only [t, nb, mem_filter] at hg; exact ⟨hg.1.1, hq g hg.1.2, hg.2⟩
  have ht6 : #t ≤ 6 := (card_filter_le _ _).trans h6
  -- the matrices
  let 𝒜 : Finset (Fin 3 → Fin 3 → ℤ) := insert oneM ((nb S A f).image (fun g => crM (n g)) ∪
    ((t ×ˢ t).filter fun r => r.1 ≠ r.2).image fun r => twoM (cr (n r.1) (n (q r.1))) (cr (n r.2) (n (q r.2))))
  have hcases : ∀ {Q : (Fin 3 → Fin 3 → ℤ) → Prop}, Q oneM → (∀ g ∈ A, S.Adj f g → Q (crM (n g))) →
      (∀ g ∈ t, ∀ g' ∈ t, g ≠ g' → Q (twoM (cr (n g) (n (q g))) (cr (n g') (n (q g'))))) → ∀ M ∈ 𝒜, Q M := by
    intro Q h1 h2 h3 M hM
    simp only [𝒜, mem_insert, mem_union, mem_image, mem_filter, mem_product, nb] at hM
    rcases hM with rfl | ⟨g, ⟨hg, hg'⟩, rfl⟩ | ⟨⟨g, g'⟩, ⟨⟨hg, hg'⟩, hne⟩, rfl⟩
    exacts [h1, h2 g hg hg', h3 g hg g' hg' hne]
  have m1 : oneM ∈ 𝒜 := mem_insert_self _ _
  have m2 : ∀ g ∈ A, S.Adj f g → crM (n g) ∈ 𝒜 := fun g hg hg' =>
    mem_insert_of_mem (mem_union_left _ (mem_image.2 ⟨g, by simp only [nb, mem_filter]; exact ⟨hg, hg'⟩, rfl⟩))
  have m3 : ∀ g ∈ t, ∀ g' ∈ t, g ≠ g' → twoM (cr (n g) (n (q g))) (cr (n g') (n (q g'))) ∈ 𝒜 := fun g hg g' hg' hne =>
    mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨(g, g'), mem_filter.2 ⟨mem_product.2 ⟨hg, hg'⟩, hne⟩, rfl⟩))
  have c1 : #𝒜 ≤ 43 := by
    refine (card_insert_le _ _).trans ?_
    have a1 := card_union_le ((nb S A f).image (fun g => crM (n g)))
      (((t ×ˢ t).filter fun r => r.1 ≠ r.2).image fun r => twoM (cr (n r.1) (n (q r.1))) (cr (n r.2) (n (q r.2))))
    have a2 : #((nb S A f).image (fun g => crM (n g))) ≤ 6 := card_image_le.trans h6
    have a3 : #(((t ×ˢ t).filter fun r => r.1 ≠ r.2).image fun r => twoM (cr (n r.1) (n (q r.1))) (cr (n r.2) (n (q r.2)))) ≤ 36 := by
      refine card_image_le.trans ((card_filter_le _ _).trans ?_)
      rw [card_product]; exact Nat.mul_le_mul ht6 ht6
    omega
  -- the linear functions that must not vanish
  have huu : ∀ g, ∃ u, g ∈ A → cr (n g) u ≠ 0 := fun g => by
    by_cases hg : g ∈ A
    · obtain ⟨u, hu⟩ := exists_cr (hn0 g hg); exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose uu huu using huu
  let W : Finset (Fin 3 → ℤ) := ((A ×ˢ A).filter fun r => r.1 ≠ r.2).image (fun r => cr (n r.1) (n r.2)) ∪
    A.image fun g => cr (n g) (uu g)
  have c2 : #W ≤ Fintype.card V * Fintype.card V + Fintype.card V := by
    refine (card_union_le _ _).trans (add_le_add ?_ (card_image_le.trans (card_le_univ _)))
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_product]; exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _)
  -- the colour
  obtain ⟨c0, hc0, hc0'⟩ : ∃ c0 ∈ Icc (0 : ℤ) 6, c0 ∉ (nb S A f).image c := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show Icc (0 : ℤ) 6 ⊆ (nb S A f).image c from hcon)
    have h7 : #(Icc (0 : ℤ) 6) = 7 := by decide
    have := card_image_le (s := nb S A f) (f := c); omega
  rw [mem_Icc] at hc0
  have hc1 : ∀ g ∈ A, S.Adj f g → c0 ≠ c g := fun g hg hg' h =>
    hc0' (mem_image.2 ⟨g, by simp only [nb, mem_filter]; exact ⟨hg, hg'⟩, h.symm⟩)
  have pt : ∀ g ∈ t, ∀ g' ∈ t, g ≠ g' → ∃ s, ip (cr (n g) (n (q g))) s ≠ 0 ∧ ip (cr (n g') (n (q g'))) s = 0 := by
    intro g hg g' hg' hne
    obtain ⟨a1, a2, a3⟩ := ht hg; obtain ⟨b1, b2, b3⟩ := ht hg'
    have z1 : ∀ x y : Fin 3 → ℤ, ip (cr x y) x = 0 := fun x y => by unfold ip; simp; ring
    have z2 : ∀ x y : Fin 3 → ℤ, ip (cr x y) y = 0 := fun x y => by unfold ip; simp; ring
    by_cases h : g' = q g
    · refine ⟨n (q g'), I.ind g a1 (q g) a3 (q g') b3 (irr₂ a2) ?_ ?_, z2 _ _⟩
      · rw [← h]; exact irr₂ b2
      · intro h'; rw [← h'] at b2; rw [← h] at a2; exact not_flip a2 b2
    · exact ⟨n g', I.ind g a1 (q g) a3 g' b1 (irr₂ a2) (Ne.symm h) hne, z1 _ _⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_normal (Y := Y) (B := B) (k := k) (H := 2 * H ^ 2) (N := Fintype.card V * Fintype.card V + Fintype.card V)
    (by have := Z.hY; omega) Z.hk (P := P) (by linarith)
    (by
      have a1 : (B : ℤ) ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1' (by norm_num)
      have a2 := mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℤ) ≤ P)
      have a3 := hbase f 0; have a4 := abs_nonneg (base f 0)
      have a5 : (0 : ℤ) ≤ P * B ^ 4 := by positivity
      push_cast; linarith)
    hbig 𝒜 c1 W c2 Z.hB (β := fun k => base f k + col c0 k)
    (by
      intro k
      refine (abs_add_le _ _).trans ?_
      push_cast; linarith [hbase f k, col_le hc0.1 hc0.2 k])
    (by
      push_cast
      refine hcases ?_ (fun g hg _ => ?_) (fun g hg g' hg' _ => ?_)
      · have : ∀ i j, |oneM i j| ≤ 1 := by decide
        exact fun i j => (this i j).trans (by linarith)
      · have h := hnH g hg
        have h0 : (0 : ℤ) ≤ H := by linarith
        rw [forall3]; refine ⟨?_, ?_, ?_⟩ <;> rw [forall3] <;> simp only [crM, Matrix.cons_val, abs_neg, abs_zero] <;>
          refine ⟨?_, ?_, ?_⟩ <;> first | (exact (h _).trans hH2) | (exact h0.trans hH2)
      · obtain ⟨a1, a2, a3⟩ := ht hg; obtain ⟨b1, b2, b3⟩ := ht hg'
        rw [forall3]
        exact ⟨hcrH _ a1 _ a3, hcrH _ b1 _ b3, fun j => by show |(0 : ℤ)| ≤ _; rw [abs_zero]; positivity⟩)
    (by
      refine hcases (fun p hp _ => ⟨0, 0, fun h => hp.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))⟩) (fun g hg _ p hp hp' => ?_)
        (fun g hg g' hg' _ p hp hp' => ?_)
      · obtain ⟨k, hk⟩ := I.prim g hg p hp hp'
        revert hk; revert k; rw [forall3]
        exact ⟨fun h => ⟨2, 1, h⟩, fun h => ⟨0, 2, h⟩, fun h => ⟨1, 0, h⟩⟩
      · obtain ⟨a1, a2, a3⟩ := ht hg
        obtain ⟨k, hk⟩ := I.adjp g a1 (q g) a3 (T.adj₂ a2) p hp hp'
        exact ⟨0, k, hk⟩)
    (by
      refine hcases (fun v hv => rank_oneM hv) (fun g hg _ v hv => rank_crM hv) (fun g hg g' hg' hne v hv => ?_)
      obtain ⟨s, h1, h2⟩ := pt g hg g' hg' hne
      obtain ⟨s', h3, h4⟩ := pt g' hg' g hg hne.symm
      exact rank_twoM h1 h2 h3 h4 hv)
    (by
      intro w hw
      simp only [W, mem_union, mem_image, mem_filter, mem_product] at hw
      rcases hw with ⟨⟨g, h⟩, ⟨⟨hg, hh⟩, hne⟩, rfl⟩ | ⟨g, hg, rfl⟩
      exacts [I.par g hg h hh hne, huu g hg])
  obtain ⟨nf, hnf⟩ : ∃ nf : Fin 3 → ℤ, nf = fun i => base f i + col c0 i + P * m i := ⟨_, rfl⟩
  rw [← hnf] at hm2 hm3
  have f1 : ∀ k, |nf k - base f k| ≤ 36 + 2 * P * (B : ℤ) ^ 4 := fun k => by
    rw [hnf, show base f k + col c0 k + P * m k - base f k = col c0 k + P * m k by ring]
    refine (abs_add_le _ _).trans (add_le_add (col_le hc0.1 hc0.2 k) ?_)
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ P)]
    have := mul_le_mul_of_nonneg_left (hm1 k) (by linarith : (0 : ℤ) ≤ P); linarith
  have f2 : ∀ k, ((216000 * primorial Y : ℕ) : ℤ) ∣ nf k - col c0 k := fun k => by
    have := (hbP f k).add (Dvd.intro (m k) rfl : ((216000 * primorial Y : ℕ) : ℤ) ∣ (216000 * primorial Y : ℕ) * m k)
    rw [hnf, hP]; convert this using 1; ring
  have f3 : ∀ g ∈ A, ∀ h ∈ A, g ≠ h → d3 (n g) (n h) nf ≠ 0 := fun g hg h hh hne =>
    hm3 _ (mem_union_left _ (mem_image.2 ⟨(g, h), mem_filter.2 ⟨mem_product.2 ⟨hg, hh⟩, hne⟩, rfl⟩))
  have f4 : ∀ g ∈ A, cr (n g) nf ≠ 0 := fun g hg h0 => by
    refine hm3 _ (mem_union_right _ (mem_image.2 ⟨g, hg, rfl⟩)) ?_
    have : ip (cr (n g) (uu g)) nf = -ip (uu g) (cr (n g) nf) := by unfold ip; simp; ring
    rw [this, h0]; unfold ip; simp
  have f5 : ∀ p : ℕ, p.Prime → Y < p → ∃ k, ¬(p : ℤ) ∣ nf k := fun p hp hp' => by
    have := hm2 _ m1 p hp hp'; rwa [ap_oneM] at this
  have f6 : ∀ g ∈ A, S.Adj f g → ∀ p : ℕ, p.Prime → Y < p → ∃ k, ¬(p : ℤ) ∣ cr (n g) nf k := fun g hg hg' p hp hp' => by
    have := hm2 _ (m2 g hg hg') p hp hp'; rwa [ap_crM] at this
  have f7 : ∀ k, |nf k| ≤ H := fun k => by
    have h2 := abs_add_le (nf k - base f k) (base f k); rw [sub_add_cancel] at h2
    linarith [hbase f k, f1 k]
  -- the right-hand side
  have he : ∀ g, ∃ e : ℕ, g ∈ t → e ≠ 0 ∧ (e : ℤ) ∣ d3 nf (n g) (n (q g)) ∧ d3 nf (n g) (n (q g)) ∣ 216000 * e ∧
      ∀ p : ℕ, p.Prime → p ∣ e → Y < p := fun g => by
    by_cases hg : g ∈ t
    · obtain ⟨a1, a2, a3⟩ := ht hg
      obtain ⟨e, h⟩ := exists_big (Y := Y) hc0 (I.rng g a1) (I.rng _ a3) (hc1 g a1 (T.adj a2)) (I.adjc g a1 _ a3 (T.adj₂ a2))
        (hc1 _ a3 (T.adj₃ a2)) f2 (I.res g a1) (I.res _ a3) (by rw [← d3_cyc]; exact f3 g a1 _ a3 (irr₂ a2))
      exact ⟨e, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose e he using he
  obtain ⟨df, hd1, hd2, hd3⟩ := exists_height t nf n (fun g => n (q g)) d (fun g => d (q g)) e (fun g hg => (he g hg).1)
    (fun g hg => (he g hg).2.1)
    (fun g hg p hp hpe => by
      obtain ⟨a1, a2, a3⟩ := ht hg
      exact I.adjp g a1 _ a3 (T.adj₂ a2) p hp ((he g hg).2.2.2 p hp hpe))
    (fun g hg g' hg' hne => by
      by_contra hcon
      obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcon
      obtain ⟨j, hj⟩ := hm2 _ (m3 g hg g' hg' hne) p hp ((he g hg).2.2.2 p hp h1)
      apply hj
      have b1 : (p : ℤ) ∣ d3 nf (n g) (n (q g)) := (Int.natCast_dvd_natCast.2 h1).trans (he g hg).2.1
      have b2 : (p : ℤ) ∣ d3 nf (n g') (n (q g')) := (Int.natCast_dvd_natCast.2 h2).trans (he g' hg').2.1
      rw [← d3_cyc] at b1 b2
      rw [ap_twoM]; revert j; rw [forall3]
      exact ⟨fun _ => b1, fun _ => b2, fun _ => dvd_zero _⟩) S0
  have hprod : ∏ g ∈ t, (e g : ℤ) ≤ (6 * (H : ℤ) ^ 3) ^ 6 := by
    have b0 : (1 : ℤ) ≤ 6 * (H : ℤ) ^ 3 := by have : (1 : ℤ) ≤ (H : ℤ) ^ 3 := one_le_pow₀ (by linarith); linarith
    calc ∏ g ∈ t, (e g : ℤ) ≤ ∏ _g ∈ t, (6 * (H : ℤ) ^ 3) := by
          refine prod_le_prod₀ (fun g _ => by positivity) fun g hg => ?_
          obtain ⟨a1, a2, a3⟩ := ht hg
          have b1 := Int.le_of_dvd (abs_pos.2 (by rw [← d3_cyc]; exact f3 g a1 _ a3 (irr₂ a2))) ((dvd_abs _ _).2 (he g hg).2.1)
          refine b1.trans ?_
          rw [← d3_cyc]
          have := ip_le (hcrH g a1 _ a3) f7
          calc _ ≤ _ := this
            _ = _ := by ring
      _ = (6 * (H : ℤ) ^ 3) ^ #t := by rw [prod_const]
      _ ≤ _ := pow_le_pow_right₀ b0 ht6
  have f8 : ∀ g ∈ A, ∀ h ∈ A, S.T f g h → ∀ k, d3 nf (n g) (n h) ∣ 216000 * nu nf (n g) (n h) df (d g) (d h) k := by
    intro g hg h hh hT k
    have h1 : h = q g := S.uniq hT (hq g (T.adj hT))
    have h2 : g ∈ t := by
      simp only [t, nb, mem_filter]; exact ⟨⟨hg, T.adj hT⟩, h1 ▸ hh⟩
    subst h1
    exact (he g h2).2.2.1.trans (mul_dvd_mul_left _ (hd3 g h2 k))
  -- the new functions
  obtain ⟨n', hn1, hn2⟩ : ∃ n' : V → Fin 3 → ℤ, n' f = nf ∧ ∀ g ∈ A, n' g = n g :=
    ⟨Function.update n f nf, Function.update_self _ _ _, fun g hg => Function.update_of_ne (by rintro rfl; exact hf hg) _ _⟩
  obtain ⟨c', hc2, hc3⟩ : ∃ c' : V → ℤ, c' f = c0 ∧ ∀ g ∈ A, c' g = c g :=
    ⟨Function.update c f c0, Function.update_self _ _ _, fun g hg => Function.update_of_ne (by rintro rfl; exact hf hg) _ _⟩
  obtain ⟨d', hd4, hd5⟩ : ∃ d' : V → ℤ, d' f = df ∧ ∀ g ∈ A, d' g = d g :=
    ⟨Function.update d f df, Function.update_self _ _ _, fun g hg => Function.update_of_ne (by rintro rfl; exact hf hg) _ _⟩
  refine ⟨n', c', d', ?_⟩
  constructor
  · rw [forall_mem_insert, hn1, ← hP]
    exact ⟨f1, fun g hg => by rw [hn2 g hg, hP]; exact I.near g hg⟩
  · rw [forall_mem_insert, hn1, hc2]
    exact ⟨f2, fun g hg => by rw [hn2 g hg, hc3 g hg]; exact I.res g hg⟩
  · rw [forall_mem_insert, hc2]
    exact ⟨hc0, fun g hg => by rw [hc3 g hg]; exact I.rng g hg⟩
  · intro x hx y hy z hz h1 h2 h3
    rw [mem_insert] at hx hy hz
    rcases hx with rfl | hx
    · have hy := hy.resolve_left h1.symm; have hz := hz.resolve_left h3.symm
      rw [hn1, hn2 y hy, hn2 z hz, ← d3_cyc]; exact f3 y hy z hz h2
    rcases hy with rfl | hy
    · have hz := hz.resolve_left h2.symm
      rw [hn1, hn2 x hx, hn2 z hz, d3_cyc (n z)]; exact f3 z hz x hx h3.symm
    rcases hz with rfl | hz
    · rw [hn1, hn2 x hx, hn2 y hy]; exact f3 x hx y hy h1
    · rw [hn2 x hx, hn2 y hy, hn2 z hz]; exact I.ind x hx y hy z hz h1 h2 h3
  · intro x hx y hy h1
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx
    · have hy := hy.resolve_left h1.symm
      rw [hn1, hn2 y hy]
      intro h0; apply f4 y hy; funext k; rw [cr_neg, h0]; simp
    rcases hy with rfl | hy
    · rw [hn1, hn2 x hx]; exact f4 x hx
    · rw [hn2 x hx, hn2 y hy]; exact I.par x hx y hy h1
  · rw [forall_mem_insert, hn1]
    exact ⟨f5, fun g hg => by rw [hn2 g hg]; exact I.prim g hg⟩
  · intro x hx y hy h1
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx
    · have hy := hy.resolve_left h1.ne.symm
      rw [hc2, hc3 y hy]; exact hc1 y hy h1
    rcases hy with rfl | hy
    · rw [hc2, hc3 x hx]; exact (hc1 x hx h1.symm).symm
    · rw [hc3 x hx, hc3 y hy]; exact I.adjc x hx y hy h1
  · intro x hx y hy h1 p hp hp'
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx
    · have hy := hy.resolve_left h1.ne.symm
      rw [hn1, hn2 y hy]
      obtain ⟨k, hk⟩ := f6 y hy h1 p hp hp'
      exact ⟨k, by rw [cr_neg, dvd_neg]; exact hk⟩
    rcases hy with rfl | hy
    · rw [hn1, hn2 x hx]; exact f6 x hx h1.symm p hp hp'
    · rw [hn2 x hx, hn2 y hy]; exact I.adjp x hx y hy h1 p hp hp'
  · rw [forall_mem_insert, hd4]
    exact ⟨⟨hd1, by linarith⟩, fun g hg => by rw [hd5 g hg]; exact I.ht g hg⟩
  · intro x hx y hy z hz hT
    rw [mem_insert] at hx hy hz
    rcases hx with rfl | hx
    · have hy := hy.resolve_left (S.irr hT).symm; have hz := hz.resolve_left (irr₃ hT)
      rw [hn1, hn2 y hy, hn2 z hz, hd4, hd5 y hy, hd5 z hz]; exact f8 y hy z hz hT
    rcases hy with rfl | hy
    · have hz := hz.resolve_left (irr₂ hT).symm
      rw [hn1, hn2 x hx, hn2 z hz, hd4, hd5 x hx, hd5 z hz]
      exact whole_cyc (whole_cyc (f8 z hz x hx (S.cyc hT)))
    rcases hz with rfl | hz
    · rw [hn1, hn2 x hx, hn2 y hy, hd4, hd5 x hx, hd5 y hy]; exact whole_cyc (f8 x hx y hy (cyc' hT))
    · rw [hn2 x hx, hn2 y hy, hn2 z hz, hd5 x hx, hd5 y hy, hd5 z hz]; exact I.whole x hx y hy z hz hT

theorem exists_all {base : V → Fin 3 → ℤ} {Y H B k : ℕ} {S0 : ℤ} (Z : Sizes Y H B k (Fintype.card V))
    (hbase : ∀ f k, |base f k| + (36 + 2 * (216000 * primorial Y : ℕ) * (B : ℤ) ^ 4) ≤ H)
    (hbP : ∀ f k, ((216000 * primorial Y : ℕ) : ℤ) ∣ base f k) {a b c : V} (hT : S.T a b c) :
    ∃ n c d, Inv S base Y H B S0 univ n c d := by
  have key : ∀ m (A : Finset V), #A = m → ∃ n c d, Inv S base Y H B S0 A n c d := by
    intro m
    induction m with
    | zero =>
      intro A hA
      rw [card_eq_zero] at hA; subst hA
      exact ⟨0, 0, 0, by constructor <;> simp⟩
    | succ m ih =>
      intro A hA
      obtain ⟨f, hf, h6⟩ := exists_low hT (card_pos.1 (by omega : 0 < #A))
      obtain ⟨n, c, d, I⟩ := ih (A.erase f) (by rw [card_erase_of_mem hf]; omega)
      have := I.step Z hbase hbP (notMem_erase f A) ((card_le_card (filter_subset_filter _ (erase_subset _ _))).trans h6)
      rwa [insert_erase hf] at this
  exact key _ univ rfl

end PolyhedraGrid
