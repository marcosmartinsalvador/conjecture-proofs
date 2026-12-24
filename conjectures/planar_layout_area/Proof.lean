import conjectures.planar_layout_area.Statement
import conjectures.planar_layout_area.Mesh3
import conjectures.planar_layout_area.Const
import conjectures.planar_layout_area.PicOf

/-! The whole claim: a picture of the planar graph (`planar_pic`), the counting argument on it (`all_fit`), and the drawing of the wires on the grid (`layout_of_load`). -/

noncomputable section

namespace PlanarLayout

open SimpleGraph

/-- the square `(0, w] × (0, w]` -/
def sqr (w : ℕ) : Reg := ⟨fun _ => 0, fun _ => w, fun _ => 0, fun _ => w⟩

theorem sqr_box {lam : ℝ} (h : 0 ≤ lam) (w : ℕ) : (sqr w).Box lam 0 w 0 w 0 := by
  have f : ∀ x : ℝ, Reg.Flat lam fun _ => x := fun x u v => by simp only [sub_self, abs_zero]; positivity
  exact ⟨f _, f _, f _, f _, fun _ => by simp [sqr], fun _ => by simp [sqr], fun _ => by simp [sqr], fun _ => by simp [sqr]⟩

/-- a graph that fits in a square of area `A` has a layout -/
theorem layout_of_fits {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hd : ∀ v, G.degree v ≤ 4) {c A : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100)
    (h : Fits (.plain G) c 11 11 ∅ Finset.univ A) (w : ℕ) (hw : 1 ≤ w) (hA : A ≤ w * w) (hn : n ≤ w * w) : Nonempty (Layout G (241 * (w + 1)) (241 * (w + 1))) := by
  have w0 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hB := sqr_box (lamOf_nonneg hc) w
  have nr : NR c 11 11 (sqr w) := ⟨0, w, 0, w, 0, hB, by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have ar : A ≤ (sqr w).area := by
    have := hB.le_area (by linarith) (by linarith)
    refine hA.trans (le_trans (le_of_eq (by ring)) this)
  have hcut : cut (.plain G) (Finset.univ : Finset (Fin n)) = ∅ := by
    ext e
    simp [cut]
  obtain ⟨pos, U, h1, h2, h3, -⟩ := h (sqr w) nr (fun s hs => absurd hs (Set.notMem_empty s)) ar (fun _ => (.L, 0)) (by rw [hcut]; exact ⟨by simp, fun _ => 0, by simp, by simp⟩)
  refine Mesh.layout_of_load G hd 40 w w (by norm_num) U pos (fun e _ p hp => ?_) (fun p => ?_) (fun u v huv => h3 u (Finset.mem_univ _) v (Finset.mem_univ _) huv) hn
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h1 e hp
    simp only [sqr] at a1 a2 a3 a4
    have b1 : (0 : ℤ) < p.1 := by exact_mod_cast a1
    have b2 : p.1 ≤ (w : ℤ) := by exact_mod_cast a2
    have b3 : (0 : ℤ) < p.2 := by exact_mod_cast a3
    have b4 : p.2 ≤ (w : ℤ) := by exact_mod_cast a4
    exact ⟨by omega, b2, by omega, b4⟩
  · have hs : {e | e ∈ G.edgeSet ∧ p ∈ U e} ⊆ {l | p ∈ U l} := fun e he => he.2
    exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans (h2 p)

theorem deg_inc {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hd : ∀ v, G.degree v ≤ 4) (v : Fin n) : {e | e ∈ G.edgeSet ∧ v ∈ e}.ncard ≤ 4 := by
  have h : {e | e ∈ G.edgeSet ∧ v ∈ e} = (G.incidenceFinset v : Set (Sym2 (Fin n))) := by
    ext e; simp [incidenceSet]
  rw [h, Set.ncard_coe_finset, card_incidenceFinset_eq_degree]
  exact hd v

/-- the numbers `U` and `L` -/
theorem log_num {n : ℕ} (hn : 2 ≤ n) : 8 * (Real.logb 2 (1 + 98 * (n : ℝ)) + 1) ≤ 2 * 40 * (Nat.log 2 n : ℝ) := by
  have h1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3 : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast h2.le
  have h4 : Real.logb 2 (1 + 98 * (n : ℝ)) ≤ (Nat.log 2 n + 8 : ℕ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    have : (2 : ℝ) ^ (Nat.log 2 n + 8) = 128 * 2 ^ (Nat.log 2 n + 1) := by ring
    rw [this]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h5 : (1 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h1
  push_cast at h4
  linarith

end PlanarLayout

open PlanarLayout in
theorem result : Claim := by
  obtain ⟨c, Γ, M, c5, K0, ζ, hc, hc', hΓ, hM, hK0, H⟩ := all_fit (C0 := 8) (CL := 40) (by norm_num) (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D, D = 98 * K0 ^ 2 + 2 * Γ ^ 2 + 49 * K0 * M * 82 + 1 := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [hD]; have : 0 ≤ 98 * K0 ^ 2 + 2 * Γ ^ 2 + 49 * K0 * M * 82 := by positivity
                        linarith
  refine ⟨⌈241 ^ 2 * (2 * D + 8)⌉₊, fun n G _ hn hG hd => ?_⟩
  obtain ⟨P, R, hR, hloc, hX, hP⟩ := planar_pic hG hd
  have hL : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  obtain ⟨L, hL'⟩ : ∃ L : ℝ, L = Nat.log 2 n := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL']; exact_mod_cast hL
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hU := log_num hn
  rw [← hL'] at hU
  have B : Bag P L ζ (98 * n) (rs {R}) := by
    refine ⟨fun I hI => ?_, fun I hI I' hI' hne => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := mem_rs.1 hI
      rw [Finset.mem_singleton.1 hS]
      exact ⟨hR, (hP _).trans (by linarith)⟩
    · obtain ⟨S, hS, rfl⟩ := mem_rs.1 hI
      obtain ⟨S', hS', rfl⟩ := mem_rs.1 hI'
      rw [Finset.mem_singleton.1 hS, Finset.mem_singleton.1 hS'] at hne
      exact absurd rfl hne
  have F := H L L1 P (deg_inc hd) (98 * n) hU (fun Z => by linarith [hP Z]) (by
    have : (Nat.log 2 n : ℝ) ≤ n := by exact_mod_cast Nat.log_le_self 2 n
    rw [hL']; linarith) _ B
  have hb : bnd P (rs {R}) = Finset.univ := by
    ext v; unfold bnd; rw [mem_nd, rs_cells]; simp [hloc v]
  rw [hb] at F
  have need_le : need P Γ (K0 * √L) M c5 L (rs {R}) ≤ D * (n * L) := by
    have sL : √L ^ 2 = L := Real.sq_sqrt (by linarith)
    have e1 : bN P (rs {R}) ≤ 49 * n := by rw [bN_rs]; simpa using hP R.cells
    have e0 : 0 ≤ bN P (rs {R}) := bN_nonneg _
    have e2 : bG P (rs {R}) = 1 := by rw [bG_rs]; simp [hX]
    have e3 := bP_small (P := P) (c5 := c5) L1 hU (by norm_num) B
    have sN : √(bN P (rs {R})) ^ 2 = bN P (rs {R}) := Real.sq_sqrt e0
    have nL : 1 ≤ n * L := by nlinarith
    unfold need
    rw [e2]
    have p1 : (K0 * √L * √(bN P (rs {R})) + Γ * 1) ^ 2 ≤ 98 * K0 ^ 2 * (n * L) + 2 * Γ ^ 2 * (n * L) := by
      have q1 : (K0 * √L * √(bN P (rs {R}))) ^ 2 ≤ 49 * K0 ^ 2 * (n * L) := by
        calc (K0 * √L * √(bN P (rs {R}))) ^ 2 = K0 ^ 2 * √L ^ 2 * √(bN P (rs {R})) ^ 2 := by ring
          _ = K0 ^ 2 * L * bN P (rs {R}) := by rw [sL, sN]
          _ ≤ K0 ^ 2 * L * (49 * n) := by gcongr
          _ = _ := by ring
      have q2 : Γ ^ 2 ≤ Γ ^ 2 * (n * L) := le_mul_of_one_le_right (sq_nonneg _) nL
      have q3 := sq_nonneg (K0 * √L * √(bN P (rs {R})) - Γ)
      linarith
    have p2 : K0 * √L * M * bP P c5 L (rs {R}) ≤ 49 * K0 * M * 82 * (n * L) := by
      calc K0 * √L * M * bP P c5 L (rs {R}) ≤ K0 * √L * M * ((2 + 2 * 40) * √L * bN P (rs {R})) := by gcongr
        _ = K0 * M * 82 * √L ^ 2 * bN P (rs {R}) := by ring
        _ ≤ K0 * M * 82 * √L ^ 2 * (49 * n) := by gcongr
        _ = _ := by rw [sL]; ring
    rw [hD]; linarith
  -- the square
  have nL : 1 ≤ n * L := by nlinarith
  have x0 : 1 ≤ D * (n * L) := one_le_mul_of_one_le_of_one_le D1 nL
  have s1 : √(D * (n * L)) ^ 2 = D * (n * L) := Real.sq_sqrt (by linarith)
  obtain ⟨w, hw⟩ : ∃ w, w = ⌈√(D * (n * L))⌉₊ := ⟨_, rfl⟩
  have w1 : √(D * (n * L)) ≤ w := by rw [hw]; exact Nat.le_ceil _
  have w2 : (w : ℝ) < √(D * (n * L)) + 1 := by rw [hw]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have w3 : D * (n * L) ≤ w * w := by rw [← s1, sq]; exact mul_self_le_mul_self (Real.sqrt_nonneg _) w1
  have w4 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at w3; norm_num at w3; linarith
    · exact h
  have w5 : n ≤ w * w := by
    have : (n : ℝ) ≤ D * (n * L) := by nlinarith [mul_le_mul_of_nonneg_left L1 (by linarith : (0 : ℝ) ≤ n)]
    exact_mod_cast this.trans w3
  refine ⟨241 * (w + 1), 241 * (w + 1), ?_, layout_of_fits hd hc hc' F w w4 (need_le.trans w3) w5⟩
  have w6 : ((w : ℝ) + 1) ^ 2 ≤ (2 * D + 8) * (n * L) := by
    have : ((w : ℝ) + 1) ^ 2 ≤ (√(D * (n * L)) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have q := sq_nonneg (√(D * (n * L)) - 2)
    linarith
  have : ((241 * (w + 1) * (241 * (w + 1)) : ℕ) : ℝ) ≤ ((⌈241 ^ 2 * (2 * D + 8)⌉₊ * (n * Nat.log 2 n) : ℕ) : ℝ) := by
    push_cast
    rw [← hL']
    calc (241 * ((w : ℝ) + 1) * (241 * (w + 1))) = 241 ^ 2 * ((w : ℝ) + 1) ^ 2 := by ring
      _ ≤ 241 ^ 2 * ((2 * D + 8) * (n * L)) := by gcongr
      _ = 241 ^ 2 * (2 * D + 8) * (n * L) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  exact_mod_cast this
