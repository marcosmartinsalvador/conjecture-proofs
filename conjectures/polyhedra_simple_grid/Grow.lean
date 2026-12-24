import conjectures.polyhedra_simple_grid.Heights
import conjectures.polyhedra_simple_grid.Degree

/-! Sections 4 to 6 of `PROOF.md` put together: normals and right-hand sides are chosen one face at a time (`exists_all`). -/

namespace PolyhedraGrid

open Finset Classical Sphere

/-! ### Colours -/

/-- the normal of a face of colour `c`, modulo all small primes -/
def col (c : ℤ) : Fin 3 → ℤ := ![1, c, c ^ 2]

theorem col_le {c : ℤ} (h0 : 0 ≤ c) (h6 : c ≤ 6) (i : Fin 3) : |col c i| ≤ 36 := by
  revert i; rw [forall3]; unfold col; simp only [Matrix.cons_val]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_of_nonneg h0]; linarith
  · rw [abs_of_nonneg (by positivity)]; nlinarith

theorem vand (a b c : ℤ) : d3 (col a) (col b) (col c) = (b - a) * (c - a) * (c - b) := by
  unfold d3 ip col; simp; ring

theorem vand_dvd : ∀ a b c : Fin 7, a ≠ b → b ≠ c → a ≠ c →
    (((b : ℕ) : ℤ) - (a : ℕ)) * (((c : ℕ) : ℤ) - (a : ℕ)) * (((c : ℕ) : ℤ) - (b : ℕ)) ∣ 216000 := by
  decide +kernel

theorem vand_dvd' {a b c : ℤ} (ha : 0 ≤ a ∧ a ≤ 6) (hb : 0 ≤ b ∧ b ≤ 6) (hc : 0 ≤ c ∧ c ≤ 6) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    (b - a) * (c - a) * (c - b) ∣ 216000 := by
  have := vand_dvd ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ ⟨c.toNat, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
  simp only [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg hc.1] at this
  exact this

/-- Section 4: the determinant of three normals of different colours is a divisor of `216000` times a number without small
prime factors. -/
theorem exists_big {Y : ℕ} {x y z : Fin 3 → ℤ} {a b c : ℤ} (ha : 0 ≤ a ∧ a ≤ 6) (hb : 0 ≤ b ∧ b ≤ 6) (hc : 0 ≤ c ∧ c ≤ 6)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) (hx : ∀ k, ((216000 * primorial Y : ℕ) : ℤ) ∣ x k - col a k)
    (hy : ∀ k, ((216000 * primorial Y : ℕ) : ℤ) ∣ y k - col b k) (hz : ∀ k, ((216000 * primorial Y : ℕ) : ℤ) ∣ z k - col c k)
    (h0 : d3 x y z ≠ 0) :
    ∃ e : ℕ, e ≠ 0 ∧ (e : ℤ) ∣ d3 x y z ∧ d3 x y z ∣ 216000 * e ∧ ∀ p : ℕ, p.Prime → p ∣ e → Y < p := by
  have h4 : ((216000 * primorial Y : ℕ) : ℤ) ∣ d3 x y z - d3 (col a) (col b) (col c) := by
    generalize 216000 * primorial Y = P at *
    have e : ∀ {x : Fin 3 → ℤ} {a : ℤ}, (∀ k, (P : ℤ) ∣ x k - col a k) → (fun k => ((x k : ℤ) : ZMod P)) = fun k => ((col a k : ℤ) : ZMod P) :=
      fun h => funext fun k => by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 (h k); push_cast at this; exact sub_eq_zero.1 this
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have a1 := map_d3 (Int.castRingHom (ZMod P)) x y z
    have a2 := map_d3 (Int.castRingHom (ZMod P)) (col a) (col b) (col c)
    simp only [eq_intCast] at a1 a2
    push_cast; rw [a1, a2, e hx, e hy, e hz, sub_self]
  rw [vand] at h4
  obtain ⟨j, hj⟩ := h4
  obtain ⟨v', hv'⟩ := vand_dvd' ha hb hc h1 h2 h3
  generalize (b - a) * (c - a) * (c - b) = v at *
  have h5 : d3 x y z = v * (1 + v' * primorial Y * j) := by
    have : d3 x y z = v + (216000 * primorial Y : ℕ) * j := by linarith
    rw [this]; push_cast; rw [hv']; ring
  refine ⟨(1 + v' * primorial Y * j).natAbs, fun h => h0 ?_, ?_, ?_, fun p hp hpe => ?_⟩
  · rw [h5, Int.natAbs_eq_zero.1 h, mul_zero]
  · rw [h5]; exact Int.natAbs_dvd.2 (dvd_mul_left _ _)
  · rw [h5, hv']
    have : (1 + v' * primorial Y * j) ∣ ((1 + v' * primorial Y * j).natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    obtain ⟨s, hs⟩ := this
    exact ⟨v' * s, by rw [hs]; ring⟩
  · by_contra hcon
    have h6 : p ∣ primorial Y := by
      unfold primorial
      exact dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
    have h7 : (p : ℤ) ∣ v' * primorial Y * j := ((Int.natCast_dvd_natCast.2 h6).mul_left v').mul_right j
    have h8 : (p : ℤ) ∣ 1 + v' * primorial Y * j := Int.natCast_dvd.2 hpe
    have h9 : (p : ℤ) ∣ 1 := (dvd_add_left h7).1 h8
    exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h9))

/-! ### The matrices -/

theorem cr_neg {R : Type*} [CommRing R] (u v : Fin 3 → R) (k : Fin 3) : cr u v k = -cr v u k := by
  revert k; rw [forall3]; simp only [cr_0, cr_1, cr_2]; refine ⟨?_, ?_, ?_⟩ <;> ring

def crM (v : Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ := ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]]
def oneM : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
def twoM (w w' : Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ := ![w, w', fun _ => 0]

theorem ap_crM (v u : Fin 3 → ℤ) : ap (crM v) u = cr v u := by
  funext k; revert k; rw [forall3]; unfold ap ip crM; simp; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem ap_oneM (u : Fin 3 → ℤ) : ap oneM u = u := by
  funext k; revert k; rw [forall3]; unfold ap ip oneM; simp

theorem ap_twoM (w w' u : Fin 3 → ℤ) : ap (twoM w w') u = ![ip w u, ip w' u, 0] := by
  funext k; revert k; rw [forall3]; unfold ap ip twoM; simp

theorem exists_cr {v : Fin 3 → ℤ} (h : v ≠ 0) : ∃ u, cr v u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := congrFun (hcon ![1, 0, 0]); have h2 := congrFun (hcon ![0, 1, 0])
  have a1 := h1 1; have a2 := h1 2; have a3 := h2 0; have a4 := h2 2
  simp at a1 a2 a3 a4
  exact h (funext (forall3.2 ⟨a4, a2, a1⟩))

theorem rank_oneM {v : Fin 3 → ℤ} (h : ap oneM v ≠ 0) : ∃ u, cr (ap oneM v) (ap oneM u) ≠ 0 := by
  rw [ap_oneM] at h ⊢
  obtain ⟨u, hu⟩ := exists_cr h; exact ⟨u, by rw [ap_oneM]; exact hu⟩

theorem ip_self_ne {v : Fin 3 → ℤ} (h : v ≠ 0) : ip v v ≠ 0 := by
  intro h0
  unfold ip at h0
  refine h (funext (forall3.2 ⟨?_, ?_, ?_⟩)) <;> show _ = (0 : ℤ) <;>
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

theorem rank_crM {w v : Fin 3 → ℤ} (h : ap (crM w) v ≠ 0) : ∃ u, cr (ap (crM w) v) (ap (crM w) u) ≠ 0 := by
  rw [ap_crM] at h ⊢
  have hw : w ≠ 0 := by
    rintro rfl; apply h; funext k; revert k; rw [forall3]; simp
  obtain ⟨k, hk⟩ := fun3_ne hw
  refine ⟨cr w v, fun h0 => ?_⟩
  rw [ap_crM] at h0
  have e : ∀ k, cr (cr w v) (cr w (cr w v)) k = w k * ip (cr w v) (cr w v) := by
    rw [forall3]; unfold ip; simp only [cr_0, cr_1, cr_2]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have := congrFun h0 k
  rw [e] at this
  exact (mul_ne_zero hk (ip_self_ne h)) this

theorem rank_twoM {w w' s s' v : Fin 3 → ℤ} (h1 : ip w s ≠ 0) (h2 : ip w' s = 0) (h3 : ip w' s' ≠ 0) (h4 : ip w s' = 0)
    (h : ap (twoM w w') v ≠ 0) : ∃ u, cr (ap (twoM w w') v) (ap (twoM w w') u) ≠ 0 := by
  simp only [ap_twoM] at h ⊢
  by_cases h0 : ip w' v = 0
  · refine ⟨s', fun hc => ?_⟩
    have := congrFun hc 2
    simp [h0, h4, h3] at this
    apply h; rw [this, h0]; funext k; revert k; rw [forall3]; simp
  · refine ⟨s, fun hc => ?_⟩
    have := congrFun hc 2
    simp [h2, h0, h1] at this

variable {V : Type} [Fintype V] {S : Sphere V}

theorem not_flip {x y z : V} (h : S.T x y z) (h' : S.T x z y) : False := by
  obtain ⟨w, hw, h1⟩ := S.back h
  exact hw (S.uniq h1 (cyc' h'))

/-- What is known after the faces in `A` have been treated. -/
structure Inv (S : Sphere V) (base : V → Fin 3 → ℤ) (Y H B : ℕ) (S0 : ℤ) (A : Finset V) (n : V → Fin 3 → ℤ) (c d : V → ℤ) : Prop where
  near : ∀ f ∈ A, ∀ k, |n f k - base f k| ≤ 36 + 2 * (216000 * primorial Y : ℕ) * (B : ℤ) ^ 4
  res : ∀ f ∈ A, ∀ k, ((216000 * primorial Y : ℕ) : ℤ) ∣ n f k - col (c f) k
  rng : ∀ f ∈ A, 0 ≤ c f ∧ c f ≤ 6
  ind : ∀ f ∈ A, ∀ g ∈ A, ∀ h ∈ A, f ≠ g → g ≠ h → f ≠ h → d3 (n f) (n g) (n h) ≠ 0
  par : ∀ f ∈ A, ∀ g ∈ A, f ≠ g → cr (n f) (n g) ≠ 0
  prim : ∀ f ∈ A, ∀ p : ℕ, p.Prime → Y < p → ∃ k, ¬(p : ℤ) ∣ n f k
  adjc : ∀ f ∈ A, ∀ g ∈ A, S.Adj f g → c f ≠ c g
  adjp : ∀ f ∈ A, ∀ g ∈ A, S.Adj f g → ∀ p : ℕ, p.Prime → Y < p → ∃ k, ¬(p : ℤ) ∣ cr (n f) (n g) k
  ht : ∀ f ∈ A, S0 ≤ d f ∧ d f ≤ S0 + (6 * (H : ℤ) ^ 3) ^ 6
  whole : ∀ f ∈ A, ∀ g ∈ A, ∀ h ∈ A, S.T f g h → ∀ k, d3 (n f) (n g) (n h) ∣ 216000 * nu (n f) (n g) (n h) (d f) (d g) (d h) k

end PolyhedraGrid
