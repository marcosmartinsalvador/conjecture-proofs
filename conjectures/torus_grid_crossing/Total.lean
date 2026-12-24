import conjectures.torus_grid_crossing.CopyIneq
import conjectures.torus_grid_crossing.Weights

/-!
# The lower bound for abstract systems
-/

namespace TorusGridCrossing

open Finset

variable {m n : ℕ} [NeZero m] [NeZero n] (S : Sys m n)

/-- Red-blue pairs in relative position `(d, h)`. -/
def CC (d : ZMod m) (h : ZMod n) : ℤ := ∑ v, S.rb v (v + (d, -h))
/-- Blue-blue pairs in relative position `(d, h)`. -/
def CB (d : ZMod m) (h : ZMod n) : ℤ := ∑ v, S.bb v (v + (d, h))
/-- Red-red pairs in relative position `(d, h)`. -/
def CR (d : ZMod m) (h : ZMod n) : ℤ := ∑ v, S.rr v (v + (d, h))

lemma shift (f : ZMod m × ZMod n → ZMod m × ZMod n → ℤ) (a b c d : ℤ) (p : ZMod m × ZMod n)
    (h1 : p.1 = c - a) (h2 : p.2 = d - b) :
    ∑ v, f (v + pt a b) (v + pt c d) = ∑ v, f v (v + p) := by
  rw [← Equiv.sum_comp (Equiv.addRight (pt a b)) (fun v => f v (v + p))]
  refine sum_congr rfl fun v _ => ?_
  have : v + pt c d = v + pt a b + p := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, pt, h1, h2] <;> ring
  rw [this]; rfl

lemma shC (a b c d : ℤ) (p : ZMod m) (q : ZMod n) (h1 : p = c - a) (h2 : q = b - d) :
    ∑ v, S.rb (v + pt a b) (v + pt c d) = CC S p q :=
  shift S.rb a b c d (p, -q) h1 (by simp only [h2]; ring)

lemma shB (a b c d : ℤ) (p : ZMod m) (q : ZMod n) (h1 : p = c - a) (h2 : q = d - b) :
    ∑ v, S.bb (v + pt a b) (v + pt c d) = CB S p q := shift S.bb a b c d (p, q) h1 h2

lemma shR (a b c d : ℤ) (p : ZMod m) (q : ZMod n) (h1 : p = c - a) (h2 : q = d - b) :
    ∑ v, S.rr (v + pt a b) (v + pt c d) = CR S p q := shift S.rr a b c d (p, q) h1 h2

lemma sum_copyRB (x y : ℕ) : ∑ v, copyRB S v x y = TC (CC S) x y := by
  have e0 : ∑ v, ∑ i ∈ Icc (x + 1) (m - 1), S.rb (v + pt (-i) 1) (v + pt 0 0) =
      ∑ i ∈ Icc (x + 1) (m - 1), CC S i 1 := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e1 : ∑ v, S.rb (v + pt 0 (1 + y)) (v + pt 0 0) =
      CC S 0 (1 + y) := shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e2 : ∑ v, ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 0 0) =
      ∑ i ∈ Icc 1 x, CC S i (1 + y) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e3 : ∑ v, ∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt 0 k) =
      ∑ k ∈ Icc 1 y, CC S 0 (-k) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e4 : ∑ v, ∑ k ∈ Icc 1 y, S.rb (v + pt 0 0) (v + pt (-x) k) =
      ∑ k ∈ Icc 1 y, CC S (-x) (-k) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e5 : ∑ v, S.rb (v + pt 0 1) (v + pt (-x) 0) =
      CC S (-x) 1 := shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e6 : ∑ v, ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) 0) (v + pt 1 0) =
      ∑ i ∈ Icc 1 x, CC S (1 + i) 0 := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e7 : ∑ v, ∑ i ∈ Icc 1 x, ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 0) (v + pt 0 k) =
      ∑ i ∈ Icc 1 x, ∑ k ∈ Icc 1 y, CC S i (-k) := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e8 : ∑ v, ∑ i ∈ Icc 1 x, ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 0) (v + pt 1 k) =
      ∑ i ∈ Icc 1 x, ∑ k ∈ Icc (y + 1) (n - 1), CC S (1 + i) (-k) := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e9 : ∑ v, S.rb (v + pt 0 (1 + y)) (v + pt (-x) 0) =
      CC S (-x) (1 + y) := shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e10 : ∑ v, ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt 0 1) (v + pt 1 k) =
      ∑ k ∈ Icc (y + 1) (n - 1), CC S 1 (1 - k) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e11 : ∑ v, ∑ k ∈ Icc 1 y, S.rb (v + pt 0 1) (v + pt (-x) k) =
      ∑ k ∈ Icc 1 y, CC S (-x) (1 - k) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e12 : ∑ v, ∑ i ∈ Icc 1 x, S.rb (v + pt (-i) (1 + y)) (v + pt 1 0) =
      ∑ i ∈ Icc 1 x, CC S (1 + i) (1 + y) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e13 : ∑ v, ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc 1 y, S.rb (v + pt (-i) 1) (v + pt 0 k) =
      ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc 1 y, CC S i (1 - k) := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e14 : ∑ v, ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc (y + 1) (n - 1), S.rb (v + pt (-i) 1) (v + pt 1 k) =
      ∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc (y + 1) (n - 1), CC S (1 + i) (1 - k) := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shC S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  simp only [copyRB, TC, sum_add_distrib]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

lemma sum_copyBB (x y : ℕ) : ∑ v, copyBB S v x y = TB (CB S) x y := by
  have e0 : ∑ v, S.bb (v + pt 0 0) (v + pt 1 0) =
      CB S 1 0 := shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e1 : ∑ v, ∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt 0 0) (v + pt 1 k) =
      ∑ k ∈ Icc (y + 1) (n - 1), CB S 1 k := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e2 : ∑ v, ∑ k ∈ Icc 1 y, S.bb (v + pt 0 0) (v + pt (-x) k) =
      ∑ k ∈ Icc 1 y, CB S (-x) k := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e3 : ∑ v, S.bb (v + pt (-x) 0) (v + pt 1 0) =
      CB S (1 + x) 0 := shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e4 : ∑ v, ∑ k ∈ Icc 1 y, S.bb (v + pt (-x) 0) (v + pt 0 k) =
      ∑ k ∈ Icc 1 y, CB S x k := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e5 : ∑ v, ∑ k ∈ Icc (y + 1) (n - 1), S.bb (v + pt (-x) 0) (v + pt 1 k) =
      ∑ k ∈ Icc (y + 1) (n - 1), CB S (1 + x) k := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e6 : ∑ v, ∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt 0 k) =
      ∑ k ∈ Icc 1 y, CB S (-1) k := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e7 : ∑ v, ∑ k ∈ Icc 1 y, S.bb (v + pt 1 0) (v + pt (-x) k) =
      ∑ k ∈ Icc 1 y, CB S (-1 - x) k := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shB S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  simp only [copyBB, TB, sum_add_distrib]
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

lemma sum_copyRR (x y : ℕ) : ∑ v, copyRR S v x y = TR (CR S) x y := by
  have e0 : ∑ v, S.rr (v + pt 0 0) (v + pt 0 1) =
      CR S 0 1 := shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e1 : ∑ v, ∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt 0 0) (v + pt (-i) 1) =
      ∑ i ∈ Icc (x + 1) (m - 1), CR S (-i) 1 := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e2 : ∑ v, ∑ i ∈ Icc 1 x, S.rr (v + pt 0 0) (v + pt (-i) (1 + y)) =
      ∑ i ∈ Icc 1 x, CR S (-i) (1 + y) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e3 : ∑ v, ∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 1) =
      ∑ i ∈ Icc 1 x, CR S i 1 := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e4 : ∑ v, ∑ i ∈ Icc 1 x, S.rr (v + pt (-i) 0) (v + pt 0 (1 + y)) =
      ∑ i ∈ Icc 1 x, CR S i (1 + y) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e5 : ∑ v, S.rr (v + pt 0 1) (v + pt 0 (1 + y)) =
      CR S 0 y := shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e6 : ∑ v, ∑ i ∈ Icc 1 x, S.rr (v + pt 0 1) (v + pt (-i) (1 + y)) =
      ∑ i ∈ Icc 1 x, CR S (-i) y := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  have e7 : ∑ v, ∑ i ∈ Icc (x + 1) (m - 1), S.rr (v + pt (-i) 1) (v + pt 0 (1 + y)) =
      ∑ i ∈ Icc (x + 1) (m - 1), CR S i y := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => shR S _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
  simp only [copyRR, TR, sum_add_distrib]
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-- The inequality for one system, summed over all copies. -/
theorem total (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ((m : ℤ) * n) * ((m - 2) * (n - 2)) ≤
      ∑ d, ∑ h, KC d h * CC S d h + ∑ d, ∑ h, KB d h * CB S d h + ∑ d, ∑ h, KR d h * CR S d h := by
  rw [← sum_TC hm hn, ← sum_TB hm hn, ← sum_TR hm hn]
  simp only [← sum_add_distrib]
  have key : ∀ x ∈ Icc 1 (m - 2), ∀ y ∈ Icc 1 (n - 2),
      (m : ℤ) * n ≤ TC (CC S) x y + TB (CB S) x y + TR (CR S) x y := by
    intro x hx y hy
    rw [mem_Icc] at hx hy
    rw [← sum_copyRB, ← sum_copyBB, ← sum_copyRR]
    simp only [← sum_add_distrib]
    have := card_nsmul_le_sum univ (fun v => copyRB S v x y + copyBB S v x y + copyRR S v x y) 1
      (fun v _ => copy_ineq S v x y hx.1 (by omega) hy.1 (by omega))
    simpa [Fintype.card_prod, ZMod.card] using this
  have h1 : ∀ x ∈ Icc 1 (m - 2), (m : ℤ) * n * (n - 2) ≤
      ∑ y ∈ Icc 1 (n - 2), (TC (CC S) x y + TB (CB S) x y + TR (CR S) x y) := by
    intro x hx
    have := card_nsmul_le_sum (Icc 1 (n - 2)) _ _ (key x hx)
    rw [Nat.card_Icc, nsmul_eq_mul] at this
    have e : ((n - 2 + 1 - 1 : ℕ) : ℤ) = n - 2 := by omega
    rw [e] at this; linarith
  have h2 := card_nsmul_le_sum (Icc 1 (m - 2)) _ _ h1
  rw [Nat.card_Icc, nsmul_eq_mul] at h2
  have e : ((m - 2 + 1 - 1 : ℕ) : ℤ) = m - 2 := by omega
  rw [e] at h2; linarith

end TorusGridCrossing
