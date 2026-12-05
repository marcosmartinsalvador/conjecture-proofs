import conjectures.tilted_r_polynomial_comparison.Flatten

/-!
# The induction behind GGG's recursion (PROOF.md §4, "(1) to (4) determine the family")

Induction on `(|Jump_a|, ℓ_a(v))` in lexicographic order, over the triples with `u ≲_a v`:
if `u ≠ v` and `k ∈ Des_a(v)`, the triples `(u', v s_k, a)` have the same `a` and
`ℓ_a(v s_k) = ℓ_a(v) - 1` (`lenA_of_des`); if `Des_a(v) = ∅`, then `a` has a jump
(`eq_of_numJumps_zero`), `u ≲_{flatten a} v` (`lessA_flatten`), and `flatten a` has one jump
fewer (`numJumps_flatten`). The lexicographic order is encoded as the natural number
`|Jump_a| · (n² + 1) + ℓ_a(v)`, using `ℓ_a(v) ≤ n²` (`lenA_le`).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- Induction principle for the triples `(u, v, a)` with `u ≲_a v`, following GGG's rules (3)
and (4). -/
theorem lessA_induction {motive : Perm n → Perm n → (Fin n → Fin n) → Prop}
    (h_self : ∀ u a, motive u u a)
    (h_des : ∀ (u v : Perm n) (a : Fin n → Fin n) (k : Fin n) (h : k.val + 1 < n),
      lessA a u v → u ≠ v → IsDesA a v k h →
      (∀ u', lessA a u' (mulRefl v (simple k h)) → motive u' (mulRefl v (simple k h)) a) →
      motive u v a)
    (h_flat : ∀ (u v : Perm n) (a : Fin n → Fin n), lessA a u v → u ≠ v →
      (∀ (k : Fin n) (h : k.val + 1 < n), ¬ IsDesA a v k h) →
      lessA (flatten a) u v → motive u v (flatten a) → motive u v a) :
    ∀ u v a, lessA a u v → motive u v a := by
  have H : ∀ N : ℕ, ∀ (u v : Perm n) (a : Fin n → Fin n),
      numJumps a * (n * n + 1) + lenA a v = N → lessA a u v → motive u v a := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro u v a hN huv
      by_cases heq : u = v
      · subst heq
        exact h_self u a
      by_cases hd : ∃ (k : Fin n) (h : k.val + 1 < n), IsDesA a v k h
      · obtain ⟨k, h, hv⟩ := hd
        refine h_des u v a k h huv heq hv ?_
        intro u' hu'
        have hlen := lenA_of_des hv
        exact ih _ (by omega) u' _ a rfl hu'
      · have hd' : ∀ (k : Fin n) (h : k.val + 1 < n), ¬ IsDesA a v k h := by
          intro k h hk
          exact hd ⟨k, h, hk⟩
        have hJ : numJumps a ≠ 0 := fun h0 => heq (eq_of_numJumps_zero huv hd' h0)
        have hfl := numJumps_flatten hJ
        have hle := lenA_le (flatten a) v
        have hflat := lessA_flatten huv hd'
        refine h_flat u v a huv heq hd' hflat ?_
        refine ih _ ?_ u v (flatten a) rfl hflat
        have h1 : numJumps a * (n * n + 1) =
            numJumps (flatten a) * (n * n + 1) + (n * n + 1) := by
          rw [← hfl]
          ring
        rw [← hN, h1]
        omega
  intro u v a huv
  exact H _ u v a rfl huv

end TiltedCore
