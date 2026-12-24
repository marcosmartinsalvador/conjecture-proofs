import conjectures.berge_fulkerson_surfaces.Corner
import conjectures.berge_fulkerson_surfaces.Flags

/-!
# The count over all corners, and the induction

In a smallest graph the three faces at a vertex have lengths whose inverses add up to at most 59/120. The sum over
all corners counts the faces, so there are at most 59/120 times as many faces as vertices, and that is too few.
-/

namespace BFS

open Finset Classical

section
variable {V : Type} [Fintype V] {F : Type} {G : Cubic V} {face : V × Fin 3 → F} {c : ℕ}

/-- The flag at the corner `(x, k)`. -/
def fl (x : V) (k : Fin 3) : Flag V := ((x, k + 1), true)

theorem corner_fl (x : V) (k : Fin 3) : corner (fl x k) = (x, k) := by
  simp [corner, fl, three_b]

theorem turn_fl (x : V) (k : Fin 3) : turn (fl x k) = ((x, k + 2), false) := by
  simp [turn, fl, three_d]

theorem two_fl (M : Min G c) (x : V) (k : Fin 3) :
    Two2 (Adj G) (len G face (fl x (k + 1))) (len G face (fl x k)) (wk G face (fl x (k + 1)))
      (fun t => wk G face (fl x k) (-t)) := by
  have h := wk_two2 (face := face) M (x, k + 2) true
  have e1 : ((x, k + 2), true) = fl x (k + 1) := by simp [fl, three_d]
  have e2 : (((x, k + 2), !true) : Flag V) = turn (fl x k) := by rw [turn_fl]; rfl
  rw [e1, e2, len_turn] at h
  have e3 : wk G face (turn (fl x k)) = fun t => wk G face (fl x k) (-t) := funext fun t => wk_turn _ t
  rwa [e3] at h

theorem tri_fl (M : Min G c) (x : V) :
    Tri3 G (len G face (fl x 0)) (len G face (fl x 1)) (len G face (fl x 2))
      (wk G face (fl x 0)) (wk G face (fl x 1)) (wk G face (fl x 2)) :=
  ⟨two_fl M x 0, two_fl M x 1, two_fl M x 2⟩

theorem sum_at (M : Min G c) (K : Checks) (x : V) :
    ∑ k : Fin 3, (1 : ℚ) / (len G face (fl x k)) ≤ 59 / 120 := by
  have h := corner_sum M K (tri_fl (face := face) M x) (by exact_mod_cast len_pos _) (by exact_mod_cast len_pos _)
    (by exact_mod_cast len_pos _)
  rw [Fin.sum_univ_three]
  simpa using h

/-- The number of labels is the sum over all corners of one over the number of corners with the same label. -/
theorem count_faces [Fintype F] (hs : Function.Surjective face) :
    (Fintype.card F : ℚ) = ∑ k : V × Fin 3, (1 : ℚ) / (univ.filter fun j : V × Fin 3 => face j = face k).card := by
  rw [← Finset.sum_fiberwise (s := (univ : Finset (V × Fin 3))) (g := face)]
  have : ∀ f : F, ∑ k ∈ univ.filter (fun k => face k = f),
      (1 : ℚ) / (univ.filter fun j : V × Fin 3 => face j = face k).card = 1 := by
    intro f
    have h1 : ∀ k ∈ univ.filter (fun k => face k = f),
        (1 : ℚ) / (univ.filter fun j : V × Fin 3 => face j = face k).card =
        1 / (univ.filter fun j : V × Fin 3 => face j = f).card := by
      intro k hk
      rw [(mem_filter.mp hk).2]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    obtain ⟨k, hk⟩ := hs f
    have : ((univ.filter fun j : V × Fin 3 => face j = f).card : ℚ) ≠ 0 := by
      have : 0 < (univ.filter fun j : V × Fin 3 => face j = f).card := card_pos.mpr ⟨k, by simp [hk]⟩
      exact_mod_cast this.ne'
    field_simp
  rw [sum_congr rfl fun f _ => this f]
  simp

/-- A smallest graph without the six matchings has at most `120 c` vertices. -/
theorem Min.card_le (M : Min G c) (K : Checks) : Fintype.card V ≤ 120 * c := by
  obtain ⟨F, _, face, hs, hf, hc⟩ := M.faces
  have h1 : (Fintype.card F : ℚ) ≤ 59 / 120 * Fintype.card V := by
    rw [count_faces hs]
    calc ∑ k : V × Fin 3, (1 : ℚ) / (univ.filter fun j : V × Fin 3 => face j = face k).card
        ≤ ∑ k : V × Fin 3, (1 : ℚ) / (len G face (fl k.1 k.2)) := by
          refine sum_le_sum fun k _ => ?_
          apply one_div_le_one_div_of_le
          · exact_mod_cast len_pos _
          · have := len_le (G := G) (face := face) hf (fl k.1 k.2)
            rw [corner_fl] at this
            exact_mod_cast this
      _ = ∑ x : V, ∑ k : Fin 3, (1 : ℚ) / (len G face (fl x k)) := Fintype.sum_prod_type _
      _ ≤ ∑ _x : V, (59 / 120 : ℚ) := sum_le_sum fun x _ => sum_at M K x
      _ = 59 / 120 * Fintype.card V := by simp [mul_comm]
  have h2 : (Fintype.card V : ℚ) ≤ 2 * Fintype.card F + 2 * c := by exact_mod_cast hc
  have h3 : (Fintype.card V : ℚ) ≤ 120 * c := by linarith
  exact_mod_cast h3

end

/-- If the graphs with at most `120 c` vertices have the six matchings, then so do all with at least
`|V|/2 - c` faces. -/
theorem main_c (K : Checks) (c : ℕ)
    (small : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : Cubic W), Fintype.card W ≤ 120 * c → G.TwoConn →
      G.FacesC c → G.BF) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Cubic V), G.TwoConn → G.FacesC c → G.BF := by
  have key : ∀ n : ℕ, Smaller c n := by
    intro n
    induction n with
    | zero => intro W _ _ G h; omega
    | succ n ih =>
      intro W _ _ G hn h2 hF
      by_contra hb
      have hle : Smaller c (Fintype.card W) := by
        intro W' _ _ G' h'
        exact ih W' G' (by omega)
      have M : Min G c := ⟨fun X a b => by convert h2 X a b, hF, hle, hb⟩
      exact hb (small W G (M.card_le K) h2 hF)
  intro V _ _ G h2 hF
  exact key (Fintype.card V + 1) V G (Nat.lt_succ_self _) h2 hF

/-- The plane, the projective plane, the torus and the Klein bottle: no exceptions. -/
theorem main_zero (K : Checks) (V : Type) [Fintype V] [DecidableEq V] (G : Cubic V) (h2 : G.TwoConn)
    (hF : G.Faces) : G.BF := by
  refine main_c K 0 ?_ V G h2 (by simpa [Cubic.FacesC, Cubic.Faces] using hF)
  intro W _ _ G hW _ _
  have : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
  exact ⟨fun d => isEmptyElim d.1, fun d => isEmptyElim d.1, fun d => isEmptyElim d.1, fun v => isEmptyElim v⟩

end BFS
