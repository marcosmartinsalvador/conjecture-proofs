import conjectures.stanley_lmn_scd.Ins

/-!
# Most tuples have large gaps
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

theorem two_free {v : ℕ} {k : ℤ} {S : Finset (Fin (f + 3) → ℕ)} (hS : S ⊆ srt v (f + 3) k)
    {a b : Fin (f + 3)} (hab : a ≠ b)
    (h : ∀ z ∈ S, ∀ z' ∈ S, (∀ c, c ≠ a → c ≠ b → z c = z' c) → z a = z' a) :
    #S ≤ (v + 1) ^ (f + 1) := by
  classical
  have hcard : Fintype.card {c : Fin (f + 3) // c ≠ a ∧ c ≠ b} = f + 1 := by
    have h1 : (univ.filter fun c : Fin (f + 3) => c ≠ a ∧ c ≠ b) = (univ.erase a).erase b := by
      ext c; simp [and_comm]
    rw [Fintype.card_subtype, h1, card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have key : #S ≤ #(Fintype.piFinset fun _ : {c : Fin (f + 3) // c ≠ a ∧ c ≠ b} => range (v + 1)) := by
    refine card_le_card_of_injOn (fun z c => z c.1) ?_ ?_
    · intro z hz
      refine Fintype.mem_piFinset.2 fun c => ?_
      have := (mem_srt.1 (hS hz)).1 c.1
      exact mem_range.2 (Nat.lt_succ_of_le this)
    · intro z hz z' hz' he
      have h1 : ∀ c, c ≠ a → c ≠ b → z c = z' c := fun c h1 h2 => congrFun he ⟨c, h1, h2⟩
      have h2 := h z hz z' hz' h1
      have s1 := (mem_srt.1 (hS hz)).2.1
      have s2 := (mem_srt.1 (hS hz')).2.1
      have s3 : ∑ c, z c = ∑ c, z' c := by exact_mod_cast s1.trans s2.symm
      have e1 : z b + ∑ c ∈ univ.erase b, z c = ∑ c, z c := add_sum_erase _ _ (mem_univ b)
      have e2 : z' b + ∑ c ∈ univ.erase b, z' c = ∑ c, z' c := add_sum_erase _ _ (mem_univ b)
      have h3 : ∀ c, c ≠ b → z c = z' c := by
        intro c hc
        by_cases hca : c = a
        · rw [hca]; exact h2
        · exact h1 c hca hc
      have e3 : ∑ c ∈ univ.erase b, z c = ∑ c ∈ univ.erase b, z' c :=
        sum_congr rfl fun c hc => h3 c (ne_of_mem_erase hc)
      funext c
      by_cases hcb : c = b
      · rw [hcb]; omega
      · exact h3 c hcb
  refine key.trans ?_
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ, hcard]

/-- all gaps at least `R` -/
def Dp (R : ℕ) (z : Fin (f + 3) → ℕ) : Prop := R ≤ z 0 ∧ ∀ a : Fin (f + 2), z a.castSucc + R ≤ z a.succ

theorem not_dp {R v : ℕ} {k : ℤ} [DecidablePred (Dp (f := f) R)] :
    #((srt v (f + 3) k).filter fun z => ¬ Dp R z) ≤ (f + 3) * R * (v + 1) ^ (f + 1) := by
  classical
  let prev : (Fin (f + 3) → ℕ) → Fin (f + 3) → ℕ := fun z => Fin.cases 0 fun a => z a.castSucc
  have p0 : ∀ z, prev z 0 = 0 := fun z => rfl
  have ps : ∀ z a, prev z (Fin.succ a) = z a.castSucc := fun z a => rfl
  have hsub : ((srt v (f + 3) k).filter fun z => ¬ Dp R z) ⊆
      (univ ×ˢ range R).biUnion fun x : Fin (f + 3) × ℕ =>
        (srt v (f + 3) k).filter fun z => z x.1 = prev z x.1 + x.2 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    have hmon := (mem_srt.1 hz1).2.2
    rw [mem_biUnion]
    by_cases h0 : R ≤ z 0
    · have : ∃ a : Fin (f + 2), z a.succ < z a.castSucc + R := by
        by_contra hcon
        push Not at hcon
        exact hz2 ⟨h0, hcon⟩
      obtain ⟨a, ha⟩ := this
      have h1 : z a.castSucc ≤ z a.succ := hmon (Fin.castSucc_lt_succ).le
      refine ⟨(a.succ, z a.succ - z a.castSucc), mem_product.2 ⟨mem_univ _, mem_range.2 (by omega)⟩,
        mem_filter.2 ⟨hz1, ?_⟩⟩
      simp only [ps]; omega
    · refine ⟨(0, z 0), mem_product.2 ⟨mem_univ _, mem_range.2 (by omega)⟩, mem_filter.2 ⟨hz1, ?_⟩⟩
      simp only [p0]; omega
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hone : ∀ x ∈ (univ ×ˢ range R : Finset (Fin (f + 3) × ℕ)),
      #((srt v (f + 3) k).filter fun z => z x.1 = prev z x.1 + x.2) ≤ (v + 1) ^ (f + 1) := by
    rintro ⟨a, r⟩ -
    refine Fin.cases ?_ (fun a => ?_) a
    · refine two_free (filter_subset _ _) (a := 0) (b := Fin.last _) (by simp [Fin.ext_iff]) ?_
      intro z hz z' hz' _
      have h1 := (mem_filter.1 hz).2
      have h2 := (mem_filter.1 hz').2
      simp only [p0] at h1 h2; omega
    · obtain ⟨b, hb1, hb2⟩ : ∃ b : Fin (f + 3), a.succ ≠ b ∧ a.castSucc ≠ b := by
        have : #({a.succ, a.castSucc} : Finset (Fin (f + 3))) < #(univ : Finset (Fin (f + 3))) := by
          refine lt_of_le_of_lt (card_le_two) ?_
          rw [card_univ, Fintype.card_fin]; omega
        obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card this
        simp only [mem_insert, mem_singleton, not_or] at hb
        exact ⟨b, Ne.symm hb.1, Ne.symm hb.2⟩
      refine two_free (filter_subset _ _) hb1 ?_
      intro z hz z' hz' h
      have h1 := (mem_filter.1 hz).2
      have h2 := (mem_filter.1 hz').2
      simp only [ps] at h1 h2
      rw [h1, h2, h _ (Fin.castSucc_lt_succ).ne hb2]
  refine (sum_le_card_nsmul _ _ _ hone).trans ?_
  rw [card_product, card_univ, Fintype.card_fin, card_range, smul_eq_mul]

theorem dp_mono {R : ℕ} {z : Fin (f + 3) → ℕ} (h : Dp R z) {j k : Fin (f + 3)} (hjk : j < k) :
    z j + R ≤ z k := by
  have key : ∀ d (j k : Fin (f + 3)), k.val = j.val + (d + 1) → z j + R ≤ z k := by
    intro d
    induction d with
    | zero =>
      intro j k hk
      have := h.2 ⟨j.val, by omega⟩
      have e1 : (⟨j.val, by omega⟩ : Fin (f + 2)).castSucc = j := rfl
      have e2 : (⟨j.val, by omega⟩ : Fin (f + 2)).succ = k := Fin.ext (by simp; omega)
      rwa [e1, e2] at this
    | succ d ih =>
      intro j k hk
      have h1 := ih j ⟨k.val - 1, by omega⟩ (by simp; omega)
      have := h.2 ⟨k.val - 1, by omega⟩
      have e1 : (⟨k.val - 1, by omega⟩ : Fin (f + 2)).castSucc = (⟨k.val - 1, by omega⟩ : Fin (f + 3)) := rfl
      have e2 : (⟨k.val - 1, by omega⟩ : Fin (f + 2)).succ = k := Fin.ext (by simp; omega)
      rw [e1, e2] at this; omega
  have hjk' : j.val < k.val := hjk
  exact key (k.val - j.val - 1) j k (by omega)

theorem dp_low {R : ℕ} {z : Fin (f + 3) → ℕ} (h : Dp R z) (j : Fin (f + 3)) : R ≤ z j := by
  rcases (Fin.zero_le j).eq_or_lt with h0 | h0
  · rw [← h0]; exact h.1
  · have := dp_mono h h0; omega

/-- `z` and its image are both deep, for some `z` -/
theorem dp_ex (f R : ℕ) : ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ n ≥ i, ∀ P : Equiv.Perm (Sl n (f + 3) i),
    ∃ z, Dp R z.1 ∧ Dp R (P z).1 := by
  classical
  obtain ⟨c, hc, n0, H⟩ := p_size f 1 one_pos
  refine ⟨n0 + ⌈2 * ((f + 3) * R * 2 ^ (f + 1)) / c⌉₊ + 1, fun i hi n hn P => ?_⟩
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have h1 := (H i (by omega) i (by push_cast; linarith) (by
    push_cast; have : (0 : ℝ) ≤ f * i := by positivity
    nlinarith)).1
  by_contra hcon
  push Not at hcon
  set B : Finset (Sl n (f + 3) i) := univ.filter fun z => ¬ Dp R z.1 with hB
  have hBc : #B ≤ (f + 3) * R * (i + 1) ^ (f + 1) := by
    refine le_trans ?_ (not_dp (f := f) (R := R) (v := i) (k := i))
    refine card_le_card_of_injOn (fun z => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro z hz
    have hz' := (mem_filter.1 hz).2
    refine mem_filter.2 ⟨?_, hz'⟩
    rw [srt_eq (v := i) (v' := n) le_rfl hn]; exact z.2
  have hcov : (univ : Finset (Sl n (f + 3) i)) ⊆ B ∪ B.map P.symm.toEmbedding := by
    intro z _
    by_cases h : Dp R z.1
    · refine mem_union_right _ (mem_map.2 ⟨P z, mem_filter.2 ⟨mem_univ _, hcon z h⟩, ?_⟩)
      simp
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have h2 := (card_le_card hcov).trans (card_union_le _ _)
  rw [card_map] at h2
  have h3 : (#(univ : Finset (Sl n (f + 3) i)) : ℝ) = p i (f + 3) i := by
    rw [card_univ, Fintype.card_coe, p, srt_eq (v := i) (v' := n) le_rfl hn]
  have h4 : p i (f + 3) (i : ℤ) ≤ 2 * ((f + 3) * R * (i + 1) ^ (f + 1)) := by
    rw [← h3]
    have : (#(univ : Finset (Sl n (f + 3) i)) : ℝ) ≤ #B + #B := by exact_mod_cast h2
    have h5 : (#B : ℝ) ≤ (f + 3) * R * (i + 1) ^ (f + 1) := by exact_mod_cast hBc
    linarith
  have h5 : ((i : ℝ) + 1) ^ (f + 1) ≤ 2 ^ (f + 1) * (i : ℝ) ^ (f + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h6 : 2 * ((f + 3) * R * 2 ^ (f + 1)) / c < i := by
    refine lt_of_le_of_lt (Nat.le_ceil _) ?_
    exact_mod_cast (by omega : ⌈2 * (((f : ℝ) + 3) * R * 2 ^ (f + 1)) / c⌉₊ < i)
  rw [div_lt_iff₀ hc] at h6
  have h7 : (0 : ℝ) < (i : ℝ) ^ (f + 1) := by positivity
  have h8 : c * (i : ℝ) ^ (f + 2) ≤ 2 * ((f + 3) * R * (2 ^ (f + 1) * (i : ℝ) ^ (f + 1))) := by
    refine h1.trans (h4.trans ?_)
    have : (0 : ℝ) ≤ (f + 3) * R := by positivity
    have := mul_le_mul_of_nonneg_left h5 this
    linarith
  have h9 := mul_lt_mul_of_pos_right h6 h7
  have e : c * (i : ℝ) ^ (f + 2) = i * c * (i : ℝ) ^ (f + 1) := by ring
  rw [e] at h8
  nlinarith

end StanleyLmn
