import conjectures.white_genus.Lower

/-!
# When a rotation system reaches White's value

`IsMin R` says that the genus of `R` is `W`. Two tests, both local:

* tight: every face is a triangle with one vertex in each part or a quadrangle with two
  opposite vertices in part 0. Then `2 F = l (m + n) + 2 m n`; this is the value when
  `(l - 2)(m + n - 2)` is divisible by 4.
* tight but one: the same except for one face of weight 4. Then `F` is one less; this is the
  value when `(l - 2)(m + n - 2)` is 2 modulo 4.
-/

open Finset

namespace WhiteGenus

variable {l m n : ℕ}

private lemma tight_fin3 : ∀ a b c : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → c ≠ a → c ≠ b → c = 0 := by
  decide

private lemma tight_wt_zero_fst (d : Dart l m n) (h : part d.1.1 = 0) : wt d = 1 := by
  have h2 : part d.1.2 ≠ 0 := fun h' => d.2 (h.trans h'.symm)
  simp [wt, h]

private lemma tight_wt_ne_zero (d : Dart l m n) (h1 : part d.1.1 ≠ 0) (h2 : part d.1.2 = 0) :
    wt d = 0 := by
  simp [wt, h1, h2]

private lemma tight_wt_both (d : Dart l m n) (h1 : part d.1.1 ≠ 0) (h2 : part d.1.2 ≠ 0) :
    wt d = 1 := by
  simp [wt, h1, h2]

/-- Kind 1: both ends outside part 0, the face closes after three steps. -/
private lemma tight_orb_A (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n) (d : Dart l m n)
    (h1 : part d.1.1 ≠ 0) (h2 : part d.1.2 ≠ 0) (h3 : R.next^[3] d = d) :
    ∑ e ∈ orb R.next d, wt e = 2 := by
  rw [sum_orb_eq (by norm_num) h3 (fun j hj0 hj3 => by
    interval_cases j
    · exact next_ne R d
    · exact next2_ne hn hm hl R d)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  show wt d + wt (R.next d) + wt (R.next (R.next d)) = 2
  have hx : (R.next (R.next (R.next d))).1.1 = d.1.1 := by rw [show R.next (R.next (R.next d)) = R.next^[3] d from rfl, h3]
  have hzx : part (R.next (R.next d)).1.1 ≠ part d.1.1 := by
    rw [← hx]; exact (R.next (R.next d)).2
  have hzy : part (R.next (R.next d)).1.1 ≠ part d.1.2 := fun h => (R.next d).2 h.symm
  have hxy : part d.1.1 ≠ part d.1.2 := d.2
  have hz : part (R.next (R.next d)).1.1 = 0 := tight_fin3 _ _ _ h1 h2 hxy hzx hzy
  rw [tight_wt_both d h1 h2, tight_wt_ne_zero (R.next d) h2 hz,
    tight_wt_zero_fst (R.next (R.next d)) hz]

/-- The local conditions, for every dart of a set. -/
private def tight_loc (R : Rot l m n) (S : Finset (Dart l m n)) : Prop :=
  ∀ e ∈ S, (part e.1.1 = 0 → R.next^[3] e = e ∨ R.next^[4] e = e) ∧
    (part e.1.1 ≠ 0 → part e.1.2 ≠ 0 → R.next^[3] e = e)

private lemma tight_orb_next (R : Rot l m n) (d : Dart l m n) :
    orb R.next (R.next d) = orb R.next d :=
  orb_eq_of_mem (next_inj R) (iterate_mem_orb R.next d 1)

/-- Kind 2: tail in part 0. -/
private lemma tight_orb_B (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n) (d : Dart l m n)
    (hL : tight_loc R (orb R.next d)) (h1 : part d.1.1 = 0) :
    ∑ e ∈ orb R.next d, wt e = 2 := by
  have hx : part d.1.2 ≠ 0 := fun h' => d.2 (h1.trans h'.symm)
  by_cases hy : part (R.next d).1.2 = 0
  · -- a quadrangle
    have hz : part (R.next (R.next d)).1.2 ≠ 0 := fun h' => (R.next (R.next d)).2
      (hy.trans h'.symm)
    have h3 : R.next^[3] d ≠ d := by
      intro h
      have : (R.next (R.next (R.next d))).1.1 = d.1.1 := by
        rw [show R.next (R.next (R.next d)) = R.next^[3] d from rfl, h]
      exact hz (by rw [show (R.next (R.next d)).1.2 = (R.next (R.next (R.next d))).1.1 from rfl,
        this, h1])
    have h4 : R.next^[4] d = d := ((hL d (mem_orb_self _ _)).1 h1).resolve_left h3
    rw [sum_orb_eq (by norm_num) h4 (fun j hj0 hj4 => by
      interval_cases j
      · exact next_ne R d
      · exact next2_ne hn hm hl R d
      · exact h3)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    show wt d + wt (R.next d) + wt (R.next (R.next d)) + wt (R.next (R.next (R.next d))) = 2
    have ht : (R.next (R.next (R.next (R.next d)))).1.1 = d.1.1 := by
      rw [show R.next (R.next (R.next (R.next d))) = R.next^[4] d from rfl, h4]
    have ht' : part (R.next (R.next (R.next d))).1.2 = 0 := by
      rw [show (R.next (R.next (R.next d))).1.2 = (R.next (R.next (R.next (R.next d)))).1.1
        from rfl, ht, h1]
    rw [tight_wt_zero_fst d h1, tight_wt_ne_zero (R.next d) hx hy,
      tight_wt_zero_fst (R.next (R.next d)) hy,
      tight_wt_ne_zero (R.next (R.next (R.next d))) hz ht']
  · -- `next d` has both ends outside part 0
    have hm' : R.next d ∈ orb R.next d := iterate_mem_orb R.next d 1
    rw [← tight_orb_next R d]
    exact tight_orb_A hn hm hl R (R.next d) hx hy ((hL _ hm').2 hx hy)

/-- Every face satisfying the local conditions has weight exactly 2. -/
private lemma tight_orb_wt (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n)
    (d : Dart l m n) (hL : tight_loc R (orb R.next d)) :
    ∑ e ∈ orb R.next d, wt e = 2 := by
  by_cases h1 : part d.1.1 = 0
  · exact tight_orb_B hn hm hl R d hL h1
  by_cases h2 : part d.1.2 = 0
  · rw [← tight_orb_next R d]
    exact tight_orb_B hn hm hl R (R.next d) (by rw [tight_orb_next R d]; exact hL) h2
  · exact tight_orb_A hn hm hl R d h1 h2 ((hL d (mem_orb_self _ _)).2 h1 h2)

/-- The rotation system `R` has genus `W`. -/
def IsMin (R : Rot l m n) : Prop :=
  (l + m + n) + R.faces + 2 * W l m n = (l * m + l * n + m * n) + 2

theorem faces_tight (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n)
    (hA : ∀ d : Dart l m n, part d.1.1 = 0 → R.next^[3] d = d ∨ R.next^[4] d = d)
    (hBC : ∀ d : Dart l m n, part d.1.1 ≠ 0 → part d.1.2 ≠ 0 → R.next^[3] d = d) :
    2 * R.faces = l * (m + n) + 2 * (m * n) := by
  rw [faces_eq, norb_weight (next_inj R) wt 2
    (fun x => tight_orb_wt hn hm hl R x (fun e _ => ⟨hA e, hBC e⟩)), sum_wt]

private lemma tight_arith (l m n F : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (k : ℕ)
    (hk : k = 0 ∨ k = 2)
    (h4 : ((l - 2) * (m + n - 2)) % 4 = k)
    (hF : 2 * F + k = l * (m + n) + 2 * (m * n)) :
    (l + m + n) + F + 2 * W l m n = (l * m + l * n + m * n) + 2 := by
  unfold W
  have hlmn : l * m + l * n = l * (m + n) := by ring
  rw [hlmn]
  rcases Nat.lt_or_ge l 2 with hl | hl
  · have hl1 : l = 1 := by omega
    have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    subst hl1 hm1 hn1
    norm_num at h4 hF ⊢
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, l = a + 2 := ⟨l - 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, m + n = b + 2 := ⟨m + n - 2, by omega⟩
    rw [hb] at hF h4 ⊢
    simp only [Nat.add_sub_cancel] at h4 ⊢
    have e1 : (a + 2) * (b + 2) = a * b + 2 * a + 2 * b + 4 := by ring
    rw [e1] at hF ⊢
    generalize a * b = P at *
    generalize m * n = Q at *
    omega

theorem isMin_of_tight (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (R : Rot l m n)
    (h4 : ((l - 2) * (m + n - 2)) % 4 = 0)
    (hF : 2 * R.faces = l * (m + n) + 2 * (m * n)) : IsMin R :=
  tight_arith l m n R.faces hn hnm hml 0 (Or.inl rfl) h4 (by rw [add_zero]; exact hF)

theorem faces_tight1 (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n)
    (d₀ : Dart l m n) (h0 : ∑ e ∈ orb R.next d₀, wt e = 4)
    (hA : ∀ d : Dart l m n, d ∉ orb R.next d₀ → part d.1.1 = 0 →
      R.next^[3] d = d ∨ R.next^[4] d = d)
    (hBC : ∀ d : Dart l m n, d ∉ orb R.next d₀ → part d.1.1 ≠ 0 → part d.1.2 ≠ 0 →
      R.next^[3] d = d) :
    2 * R.faces + 2 = l * (m + n) + 2 * (m * n) := by
  rw [faces_eq, norb_weight_exc (next_inj R) wt 2 2 d₀ h0 (fun x hx => by
    refine tight_orb_wt hn hm hl R x (fun e he => ?_)
    have he0 : e ∉ orb R.next d₀ := by
      intro h
      apply hx
      rw [← orb_eq_of_mem (next_inj R) h, orb_eq_of_mem (next_inj R) he]
      exact mem_orb_self _ _
    exact ⟨hA e he0, hBC e he0⟩), sum_wt]

/-- As `faces_tight1`, with any weight `2 + k` for the exceptional face. -/
theorem faces_tight_exc (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n)
    (d₀ : Dart l m n) (k : ℕ) (h0 : ∑ e ∈ orb R.next d₀, wt e = 2 + k)
    (hA : ∀ d : Dart l m n, d ∉ orb R.next d₀ → part d.1.1 = 0 →
      R.next^[3] d = d ∨ R.next^[4] d = d)
    (hBC : ∀ d : Dart l m n, d ∉ orb R.next d₀ → part d.1.1 ≠ 0 → part d.1.2 ≠ 0 →
      R.next^[3] d = d) :
    2 * R.faces + k = l * (m + n) + 2 * (m * n) := by
  rw [faces_eq, norb_weight_exc (next_inj R) wt 2 k d₀ h0 (fun x hx => by
    refine tight_orb_wt hn hm hl R x (fun e he => ?_)
    have he0 : e ∉ orb R.next d₀ := by
      intro h
      apply hx
      rw [← orb_eq_of_mem (next_inj R) h, orb_eq_of_mem (next_inj R) he]
      exact mem_orb_self _ _
    exact ⟨hA e he0, hBC e he0⟩), sum_wt]

theorem isMin_of_tight1 (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (R : Rot l m n)
    (h4 : ((l - 2) * (m + n - 2)) % 4 = 2)
    (hF : 2 * R.faces + 2 = l * (m + n) + 2 * (m * n)) : IsMin R :=
  tight_arith l m n R.faces hn hnm hml 2 (Or.inr rfl) h4 hF

end WhiteGenus
