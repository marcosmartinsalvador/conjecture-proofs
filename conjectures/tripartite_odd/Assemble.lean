import conjectures.tripartite_odd.Lap
import conjectures.tripartite_odd.Lift
import conjectures.tripartite_odd.Split

/-!
# From tables of walks to a decomposition (PROOF.md, section 8, last paragraph)

`n` tables of sixteen walks of length `L` on one sign array, with at most `m` visits to a
type, whose counts add up to `(bc, ac, ab)`: lift every walk to `m` clones, translate in all
`m²` ways, and split with weights `a`, `b`, `c` on the labels of the three parts.
-/

namespace TripartiteOdd

open Finset

private theorem asm_sum12 (f : Fin 3 → ℕ) : ∑ x : Ty, f (tp x) = 4 * (f 0 + f 1 + f 2) := by
  simp [Fin.sum_univ_succ, tp]
  ring

private theorem asm_prod (a b c : ℕ) (p p' : Fin 3) (h : p ≠ p') :
    ![b * c, a * c, a * b] ⟨(6 - p.val - p'.val) % 3, Nat.mod_lt _ (by norm_num)⟩
      = ![a, b, c] p * ![a, b, c] p' := by
  fin_cases p <;> fin_cases p' <;> simp at h ⊢ <;> ring

private theorem asm_part {m : ℕ} [NeZero m] (a b c : ℕ) (q : Fin 3) :
    ∑ g : Lab m, (if tp g.1 = q then ![a, b, c] (tp g.1) else 0) = 4 * m * ![a, b, c] q := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have := asm_sum12 (fun p => m * (if p = q then ![a, b, c] p else 0))
  rw [this]
  fin_cases q <;> simp <;> ring

theorem assemble {σ : Ty → Ty → Bool} {S : Fin 3 → Fin 4 → ℕ → Ty} {L V m n : ℕ}
    [NeZero L] [NeZero m] (hL : 3 ≤ L) (hV : V ≤ m) (a b c : ℕ)
    (P : Fin n → Fin 3 → ℕ) (W : Fin n → Fin 16 → ℕ → Ty)
    (mk : Fin n → Fin 16 → Fin 3 → Fin 4)
    (hF : ∀ i, Fam σ S L V (P i) (W i) (mk i))
    (hP : ∀ e, ∑ i, P i e = ![b * c, a * c, a * b] e) :
    HasCycleDecomposition L (4 * m * a) (4 * m * b) (4 * m * c) := by
  refine splitting_seq (G := Lab m) (ι := (Fin n × Fin 16) × (ZMod m × ZMod m)) hL
    (fun g => tp g.1) (fun g => ![a, b, c] (tp g.1)) (fun g h => σ g.1 h.1)
    (fun x i => sh x.2.1 x.2.2 (lift m L (W x.1.1 x.1.2) i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x i
    show sh _ _ (lift m L (W x.1.1 x.1.2) (i + L)) = sh _ _ (lift m L (W x.1.1 x.1.2) i)
    rw [lift_per m ((hF x.1.1).per x.1.2) i]
  · intro x i j hi hj h
    exact lift_inj ((hF x.1.1).per x.1.2) (fun y => ((hF x.1.1).visits x.1.2 y).trans hV)
      i j hi hj (sh_injective _ _ h)
  · intro x i
    exact (hF x.1.1).turn x.1.2 i
  · intro g h hgh
    change tp g.1 ≠ tp h.1 at hgh
    rw [Fintype.sum_prod_type]
    simp only
    simp_rw [translate_count L _ g h hgh]
    simp only [lift_fst]
    rw [Fintype.sum_prod_type]
    simp only
    simp_rw [(hF _).count g.1 h.1 hgh, hP]
    exact asm_prod a b c _ _ hgh
  · exact asm_part a b c 0
  · exact asm_part a b c 1
  · exact asm_part a b c 2

end TripartiteOdd
