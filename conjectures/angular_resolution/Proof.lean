import conjectures.angular_resolution.Statement
import conjectures.angular_resolution.Finish
import conjectures.angular_resolution.Angle

/-!
From graphs to triples, and the end of the proof.
-/

open Finset
open scoped EuclideanGeometry

namespace AngRes

universe u

variable {V : Type u}

/-- Three different vertices that form a path of two edges, in some order. -/
def Path3 (G : SimpleGraph V) (a b c : V) : Prop :=
  (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
    ((G.Adj a b ∧ G.Adj a c) ∨ (G.Adj b a ∧ G.Adj b c) ∨ (G.Adj c a ∧ G.Adj c b))

theorem path3_triples [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hG : ∀ v, (G.neighborSet v).ncard ≤ k) : Triples (Path3 G) (3 * k ^ 2) (2 * k) := by
  classical
  have hN : ∀ v, #(G.neighborFinset v) ≤ k := by
    intro v
    have := hG v
    rwa [Set.ncard_eq_toFinset_card'] at this
  refine ⟨?_, ?_, fun h => h.1.1, ?_, ?_⟩
  · rintro a b c ⟨⟨h1, h2, h3⟩, h⟩
    exact ⟨⟨h1.symm, h3, h2⟩, by tauto⟩
  · rintro a b c ⟨⟨h1, h2, h3⟩, h⟩
    exact ⟨⟨h3, h2.symm, h1⟩, by tauto⟩
  · intro a S hS
    have hsub : S ⊆ (G.neighborFinset a ×ˢ G.neighborFinset a) ∪
        (((G.neighborFinset a).biUnion fun b => (G.neighborFinset b).image fun c => (b, c)) ∪
        ((G.neighborFinset a).biUnion fun c => (G.neighborFinset c).image fun b => (b, c))) := by
      rintro ⟨b, c⟩ hp
      obtain ⟨-, h | h | h⟩ := hS _ hp
      · exact mem_union_left _ (by simpa using h)
      · refine mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨b, ?_, ?_⟩))
        · simpa using h.1.symm
        · exact mem_image.2 ⟨c, by simpa using h.2, rfl⟩
      · refine mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨c, ?_, ?_⟩))
        · simpa using h.1.symm
        · exact mem_image.2 ⟨b, by simpa using h.2, rfl⟩
    have hb : ∀ g : V → V → V × V, #((G.neighborFinset a).biUnion fun b =>
        (G.neighborFinset b).image (g b)) ≤ k * k := fun g =>
      (card_biUnion_le_card_mul _ _ k fun b _ => card_image_le.trans (hN b)).trans
        (Nat.mul_le_mul_right _ (hN a))
    have h1 := card_le_card hsub
    have h2 := card_union_le (G.neighborFinset a ×ˢ G.neighborFinset a)
        (((G.neighborFinset a).biUnion fun b => (G.neighborFinset b).image fun c => (b, c)) ∪
        ((G.neighborFinset a).biUnion fun c => (G.neighborFinset c).image fun b => (b, c)))
    have h3 := card_union_le
        ((G.neighborFinset a).biUnion fun b => (G.neighborFinset b).image fun c => (b, c))
        ((G.neighborFinset a).biUnion fun c => (G.neighborFinset c).image fun b => (b, c))
    have h4 := hb fun b c => (b, c)
    have h5 := hb fun c b => (b, c)
    have h6 : #(G.neighborFinset a ×ˢ G.neighborFinset a) ≤ k * k := by
      rw [card_product]; exact Nat.mul_le_mul (hN a) (hN a)
    have h7 : 3 * k ^ 2 = k * k + (k * k + k * k) := by ring
    omega
  · intro a b S hS
    have hsub : S ⊆ G.neighborFinset a ∪ G.neighborFinset b := by
      intro c hc
      obtain ⟨-, h | h | h⟩ := hS _ hc
      · exact mem_union_left _ (by simpa using h.2)
      · exact mem_union_right _ (by simpa using h.2)
      · exact mem_union_left _ (by simpa using h.1.symm)
    have h1 := card_le_card hsub
    have h2 := card_union_le (G.neighborFinset a) (G.neighborFinset b)
    have := hN a
    have := hN b
    omega

theorem Triples.mono {T : V → V → V → Prop} {D E D' E' : ℕ} (h : Triples T D E) (hD : D ≤ D')
    (hE : E ≤ E') : Triples T D' E' :=
  ⟨h.swap, h.rot, h.ne, fun a S hS => (h.deg a S hS).trans hD,
    fun a b S hS => (h.codeg a b S hS).trans hE⟩

/-- A number `n` with `d ≤ n ^ 30`, not much too large. -/
theorem exists_root {d : ℕ} (hd : 2 ≤ d) : ∃ n : ℕ, 2 ≤ n ∧ d ≤ n ^ 30 ∧ n ^ 30 ≤ 2 ^ 30 * d := by
  classical
  have hex : ∃ n : ℕ, d ≤ n ^ 30 := ⟨d, Nat.le_self_pow (by norm_num) d⟩
  have h1 := Nat.find_spec hex
  set n := Nat.find hex with hn
  have h2 : 2 ≤ n := by
    by_contra hlt
    have : n ≤ 1 := by omega
    have := Nat.pow_le_pow_left this 30
    omega
  refine ⟨n, h2, h1, ?_⟩
  have h3 : ¬ d ≤ (n - 1) ^ 30 := Nat.find_min hex (by omega)
  calc n ^ 30 ≤ (2 * (n - 1)) ^ 30 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 30 * (n - 1) ^ 30 := mul_pow _ _ _
    _ ≤ 2 ^ 30 * d := Nat.mul_le_mul_left _ (by omega)

theorem th_pos {m : ℕ} (hm : 1000 ≤ m) : 0 < th m := by
  have h1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 0 < Real.log m := Real.log_pos (by linarith)
  have h3 : (0 : ℝ) < m := by linarith
  unfold th
  positivity

/-- The constant. -/
@[irreducible] noncomputable def c0 : ℝ := 1 / (60 * 835584 * 2000 ^ 60)

theorem th_ge {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (h1 : d ≤ n ^ 30) (h2 : n ^ 30 ≤ 2 ^ 30 * d) :
    c0 * Real.log d / d ^ 2 ≤ th (1000 * n) / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have h1' : (d : ℝ) ≤ (n : ℝ) ^ 30 := by exact_mod_cast h1
  have h2' : (n : ℝ) ^ 30 ≤ 2 ^ 30 * d := by exact_mod_cast h2
  have hl : Real.log d ≤ 30 * Real.log n := by
    have := Real.log_le_log hd0 h1'
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hl2 : Real.log n ≤ Real.log ((1000 * n : ℕ) : ℝ) :=
    Real.log_le_log hn0 (by push_cast; linarith)
  have hl0 : 0 < Real.log n := Real.log_pos hn1
  have hp : ((1000 * n : ℕ) : ℝ) ^ 60 ≤ (2000 : ℝ) ^ 60 * (d : ℝ) ^ 2 := by
    have e1 : ((1000 * n : ℕ) : ℝ) ^ 60 = (1000 : ℝ) ^ 60 * ((n : ℝ) ^ 30) ^ 2 := by
      rw [Nat.cast_mul, mul_pow, ← pow_mul, Nat.cast_ofNat]
    have e2 : (2000 : ℝ) ^ 60 * (d : ℝ) ^ 2 = (1000 : ℝ) ^ 60 * ((2 : ℝ) ^ 30 * (d : ℝ)) ^ 2 := by
      rw [mul_pow ((2 : ℝ) ^ 30), ← mul_assoc, ← pow_mul, ← mul_pow]; norm_num
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2' 2) (by positivity)
  have hp0 : (0 : ℝ) < ((1000 * n : ℕ) : ℝ) ^ 60 := by positivity
  calc c0 * Real.log d / d ^ 2 ≤ c0 * (30 * Real.log ((1000 * n : ℕ) : ℝ)) / d ^ 2 := by
        have : 0 ≤ c0 := by unfold c0; positivity
        gcongr; linarith
    _ = Real.log ((1000 * n : ℕ) : ℝ) / (835584 * (2000 ^ 60 * d ^ 2)) / 2 := by
        unfold c0; generalize (2000 : ℝ) ^ 60 = K; ring
    _ ≤ Real.log ((1000 * n : ℕ) : ℝ) / (835584 * ((1000 * n : ℕ) : ℝ) ^ 60) / 2 := by
        have h3 : 0 ≤ Real.log ((1000 * n : ℕ) : ℝ) := hl0.le.trans hl2
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left h3 (by positivity)
          (mul_le_mul_of_nonneg_left hp (by norm_num))) (by norm_num)
    _ = th (1000 * n) / 2 := by unfold th; rfl

end AngRes

open AngRes in
theorem result : Claim := by
  refine ⟨c0, by unfold c0; positivity, ?_⟩
  intro d V _ G hG
  classical
  by_cases hd : 2 ≤ d
  · obtain ⟨n, hn, h1, h2⟩ := exists_root hd
    have hm : 1000 ≤ 1000 * n := by omega
    have hT := path3_triples G hG
    have hle : d ≤ (1000 * n) ^ 30 := h1.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n
      (by norm_num)) _)
    have hT' : Triples (Path3 G) (3 * (1000 * n) ^ 60) (2 * (1000 * n) ^ 30) := by
      refine hT.mono ?_ (Nat.mul_le_mul_left _ hle)
      calc 3 * d ^ 2 ≤ 3 * ((1000 * n) ^ 30) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
        _ = 3 * (1000 * n) ^ 60 := by rw [← pow_mul]
    obtain ⟨x, y, hxy⟩ := places hm hT'
    have hpos : 0 < th (1000 * n) := th_pos hm
    obtain ⟨q, q1, q2, q3⟩ := push (fun v => pt (x v) (y v)) (Path3 G)
      (θ := th (1000 * n)) (θ' := th (1000 * n) / 2) (by linarith)
      (fun u v w h => (hxy v u w h).angle)
    refine ⟨q, q1, q2, ?_⟩
    intro v u w hu hw huw
    exact (th_ge hd hn h1 h2).trans (q3 u v w ⟨⟨hu.ne, huw, hw.ne⟩, Or.inl ⟨hu, hw⟩⟩)
  · obtain ⟨q, q1, q2, -⟩ := push (V := V) (fun _ => (0 : E2)) (fun _ _ _ => False)
      (θ := 1) (θ' := 0) one_pos (fun _ _ _ h => h.elim)
    refine ⟨q, q1, q2, ?_⟩
    intro v u w _ _ _
    have : d = 0 ∨ d = 1 := by omega
    have h0 : c0 * Real.log d / d ^ 2 = 0 := by rcases this with rfl | rfl <;> simp
    rw [h0]
    exact EuclideanGeometry.angle_nonneg _ _ _
