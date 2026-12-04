import Mathlib
import conjectures.tree_product_linear_growth.Partition

/-!
`PROOF.md`, section 4, Step 1 (count): on a stretch of the base path where `pseq` has range at
most `R`, at most `g * h * (R + 2 * lam)` vertices have `dseq ≤ lam`.
-/

namespace TPLG

variable {L : ℕ} {𝒜 : Finset (ℕ × ℕ)} {g h : ℕ}

/-- The arithmetic of one block. -/
theorem tp_count_arith (p m0 lam D B md o : ℕ) (hlo : m0 ≤ p) (hpD : p ≤ D)
    (hdm : B + md = p - m0) (hmd : md < 2 * lam + 1) (ho : o ≤ lam) :
    o + (max p (min (m0 + B + lam) D) - min p (min (m0 + B + lam) D)) ≤ 2 * lam := by
  omega

theorem tp_count (tp : TreePartition (ladder L 𝒜) g h) (y z : tp.W) (u v lam R : ℕ)
    (huv : u ≤ v) (hv : v ≤ L) (hlam : 1 ≤ lam)
    (hR : ∀ x x', u ≤ x → x ≤ v → u ≤ x' → x' ≤ v → pseq tp y z x' ≤ pseq tp y z x + R) :
    ((Finset.Icc u v).filter (fun x => dseq tp y z x ≤ lam)).card ≤ g * h * (R + 2 * lam) := by
  set k := 2 * lam + 1 with hk
  set D := tp.T.dist y z with hD
  have hne : (Finset.Icc u v).Nonempty := ⟨u, Finset.mem_Icc.2 ⟨le_rfl, huv⟩⟩
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (Finset.Icc u v) (pseq tp y z) hne
  set m0 := pseq tp y z x0 with hm0
  have hx0' := Finset.mem_Icc.1 hx0
  have hw : ∀ i : ℕ, ∃ w, proj tp.T y z w = min (m0 + i * k + lam) D ∧ off tp.T y z w = 0 :=
    fun i => exists_node tp.isTree y z _ (min_le_right _ _)
  choose w hw1 hw2 using hw
  -- every element of the filtered set lies near the node of its block
  have hsub : (Finset.Icc u v).filter (fun x => dseq tp y z x ≤ lam) ⊆
      (Finset.range (R / k + 1)).biUnion
        (fun i => (Finset.Icc 0 L).filter (fun x => tp.T.dist (w i) (beta tp x) ≤ 2 * lam)) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hux, hxv⟩, hdx⟩ := hx
    have hlo : m0 ≤ pseq tp y z x := hmin x (Finset.mem_Icc.2 ⟨hux, hxv⟩)
    have hhi : pseq tp y z x ≤ m0 + R := hR x0 x hx0'.1 hx0'.2 hux hxv
    have hpD : pseq tp y z x ≤ D := proj_le tp.isTree y z _
    set i := (pseq tp y z x - m0) / k with hi
    have hdm := Nat.div_add_mod (pseq tp y z x - m0) k
    have hmod : (pseq tp y z x - m0) % k < k := Nat.mod_lt _ (by omega)
    have hiR : i ≤ R / k := Nat.div_le_div_right (by omega)
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le _, hxv.trans hv⟩, ?_⟩
    rw [SimpleGraph.dist_comm, dist_node tp.isTree y z (w i) (beta tp x) (hw2 i), hw1 i]
    have hd' : off tp.T y z (beta tp x) ≤ lam := hdx
    have hdm' : i * k + (pseq tp y z x - m0) % k = pseq tp y z x - m0 := by
      rw [Nat.mul_comm]; exact hdm
    exact tp_count_arith _ _ _ _ _ _ _ hlo hpD hdm' hmod hd'
  have hball : ∀ i, ((Finset.Icc 0 L).filter
      (fun x => tp.T.dist (w i) (beta tp x) ≤ 2 * lam)).card ≤ g * h * (2 * lam) :=
    fun i => tp_ball tp (w i) (2 * lam) (by omega)
  have hRk : R / k * (2 * lam) ≤ R := by
    calc R / k * (2 * lam) ≤ R / k * k := Nat.mul_le_mul_left _ (by omega)
      _ ≤ R := Nat.div_mul_le_self R k
  calc ((Finset.Icc u v).filter (fun x => dseq tp y z x ≤ lam)).card
      ≤ ((Finset.range (R / k + 1)).biUnion
        (fun i => (Finset.Icc 0 L).filter
          (fun x => tp.T.dist (w i) (beta tp x) ≤ 2 * lam))).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (R / k + 1), ((Finset.Icc 0 L).filter
          (fun x => tp.T.dist (w i) (beta tp x) ≤ 2 * lam)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (R / k + 1), g * h * (2 * lam) := Finset.sum_le_sum fun i _ => hball i
    _ = (R / k + 1) * (g * h * (2 * lam)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = g * h * ((R / k + 1) * (2 * lam)) := by ring
    _ ≤ g * h * (R + 2 * lam) := Nat.mul_le_mul_left _ (by nlinarith [hRk])

end TPLG
