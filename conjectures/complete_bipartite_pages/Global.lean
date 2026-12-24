import Mathlib
import conjectures.complete_bipartite_pages.Statement

/-! From a page number for each pair of blocks to a book embedding of the whole graph. -/

namespace CompleteBipartitePages

open Classical in
/-- The page number of an edge between two different blocks, up to rounding. -/
noncomputable def Phi (s h : ℕ) (L : ℕ → ℕ → ℕ → ℕ → ℝ) (θ E : ℝ) (p r : ℕ) : ℝ :=
  L (p / h) (r / h) (p % h) (r % h) +
    (θ * h + (1 + 2 * E)) * ((p / h : ℕ) + (r / h : ℕ) + if p + r < s * h then (s : ℝ) else 0)

section

variable {s h : ℕ} {cb : ℕ → ℕ → Bool} {L : ℕ → ℕ → ℕ → ℕ → ℝ} {θ E : ℝ}

theorem cast_split (p h : ℕ) : (p : ℝ) = (p / h : ℕ) * h + (p % h : ℕ) := by
  exact_mod_cast (Nat.div_add_mod' p h).symm

theorem phi_approx (hh : 0 < h)
    (P2 : ∀ α β x y, α < β → β < s → x < h → y < h → |L α β x y - θ * (x + y)| ≤ E)
    {p r : ℕ} (hpr : p < r) (hr : r < s * h) (hb : p / h ≠ r / h) :
    |Phi s h L θ E p r - (θ * (p + r + if p + r < s * h then (s : ℝ) * h else 0) +
      (1 + 2 * E) * ((p / h : ℕ) + (r / h : ℕ) + if p + r < s * h then (s : ℝ) else 0))| ≤ E := by
  have h1 : p / h < r / h := lt_of_le_of_ne (Nat.div_le_div_right hpr.le) hb
  have h2 : r / h < s := by rwa [Nat.div_lt_iff_lt_mul hh]
  have h3 := P2 _ _ (p % h) (r % h) h1 h2 (Nat.mod_lt _ hh) (Nat.mod_lt _ hh)
  unfold Phi
  rw [cast_split p h, cast_split r h]
  convert h3 using 2
  split_ifs <;> ring

theorem phi_step (hh : 0 < h) (hθ : 0 ≤ θ) (hE : 0 ≤ E)
    (P1 : ∀ α β x x' y y', α < β → β < s → x < x' → y < y' → x' < h → y' < h →
      cb α x ≠ cb β y → cb α x' ≠ cb β y' → L α β x y + 1 ≤ L α β x' y')
    (P2 : ∀ α β x y, α < β → β < s → x < h → y < h → |L α β x y - θ * (x + y)| ≤ E)
    {p r c d : ℕ} (h1 : p < c) (h2 : c < r) (h3 : r < d) (h4 : d < s * h)
    (hb : p / h ≠ r / h) (hb' : c / h ≠ d / h)
    (hc : cb (p / h) (p % h) ≠ cb (r / h) (r % h)) (hc' : cb (c / h) (c % h) ≠ cb (d / h) (d % h)) :
    1 ≤ |Phi s h L θ E p r - Phi s h L θ E c d| := by
  have a1 := abs_le.1 (phi_approx hh P2 (h1.trans h2) (h3.trans h4) hb)
  have a2 := abs_le.1 (phi_approx hh P2 (h2.trans h3) h4 hb')
  have m1 : p / h ≤ c / h := Nat.div_le_div_right h1.le
  have m2 : r / h ≤ d / h := Nat.div_le_div_right h3.le
  have m3 : c / h ≤ r / h := Nat.div_le_div_right h2.le
  have m4 : d / h < s := by rwa [Nat.div_lt_iff_lt_mul hh]
  have c1 : (p : ℝ) ≤ c := by exact_mod_cast h1.le
  have c2 : (r : ℝ) ≤ d := by exact_mod_cast h3.le
  have c3 : (c : ℝ) ≤ r := by exact_mod_cast h2.le
  have c4 : (d : ℝ) ≤ s * h := by exact_mod_cast h4.le
  have c5 : (0 : ℝ) ≤ p := by positivity
  by_cases w : p + r < s * h
  · by_cases w' : c + d < s * h
    · by_cases hsame : p / h = c / h ∧ r / h = d / h
      · -- the same two blocks
        obtain ⟨e1, e2⟩ := hsame
        have q1 : p % h < c % h := by
          have := Nat.div_add_mod p h; have := Nat.div_add_mod c h; rw [e1] at *; omega
        have q2 : r % h < d % h := by
          have := Nat.div_add_mod r h; have := Nat.div_add_mod d h; rw [e2] at *; omega
        have := P1 (c / h) (d / h) _ _ _ _ (lt_of_le_of_ne (m3.trans m2) hb') m4 q1 q2
          (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) (by rw [← e1, ← e2]; exact hc) hc'
        unfold Phi
        rw [ite_eq_left w, ite_eq_left w', e1, e2, le_abs]
        right; linarith
      · have : p / h + r / h + 1 ≤ c / h + d / h := by omega
        have : ((p / h : ℕ) : ℝ) + (r / h : ℕ) + 1 ≤ (c / h : ℕ) + (d / h : ℕ) := by
          exact_mod_cast this
        rw [ite_eq_left w, ite_eq_left w] at a1
        rw [ite_eq_left w', ite_eq_left w'] at a2
        rw [le_abs]; right
        nlinarith [a1.2, a2.1, mul_le_mul_of_nonneg_left (add_le_add c1 c2) hθ,
          mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + 2 * E)]
    · -- the second edge has passed the seam
      have : c / h + d / h + 1 ≤ p / h + r / h + s :=
        calc c / h + d / h + 1 = c / h + (d / h + 1) := by ring
          _ ≤ r / h + s := add_le_add m3 m4
          _ ≤ p / h + (r / h + s) := Nat.le_add_left _ _
          _ = p / h + r / h + s := by ring
      have : ((c / h : ℕ) : ℝ) + (d / h : ℕ) + 1 ≤ (p / h : ℕ) + (r / h : ℕ) + s := by
        exact_mod_cast this
      rw [ite_eq_left w, ite_eq_left w] at a1
      rw [ite_eq_right w', ite_eq_right w'] at a2
      rw [le_abs]; left
      have e : (c : ℝ) + d ≤ p + r + s * h := by linarith
      nlinarith [a1.1, a2.2, mul_le_mul_of_nonneg_left e hθ,
          mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + 2 * E)]
  · have w' : ¬ c + d < s * h := by omega
    by_cases hsame : p / h = c / h ∧ r / h = d / h
    · obtain ⟨e1, e2⟩ := hsame
      have q1 : p % h < c % h := by
        have := Nat.div_add_mod p h; have := Nat.div_add_mod c h; rw [e1] at *; omega
      have q2 : r % h < d % h := by
        have := Nat.div_add_mod r h; have := Nat.div_add_mod d h; rw [e2] at *; omega
      have := P1 (c / h) (d / h) _ _ _ _ (lt_of_le_of_ne (m3.trans m2) hb') m4 q1 q2
        (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) (by rw [← e1, ← e2]; exact hc) hc'
      unfold Phi
      rw [ite_eq_right w, ite_eq_right w', e1, e2, le_abs]
      right; linarith
    · have : p / h + r / h + 1 ≤ c / h + d / h := by omega
      have : ((p / h : ℕ) : ℝ) + (r / h : ℕ) + 1 ≤ (c / h : ℕ) + (d / h : ℕ) := by
        exact_mod_cast this
      rw [ite_eq_right w, ite_eq_right w] at a1
      rw [ite_eq_right w', ite_eq_right w'] at a2
      rw [le_abs]; right
      nlinarith [a1.2, a2.1, mul_le_mul_of_nonneg_left (add_le_add c1 c2) hθ,
        mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + 2 * E)]

theorem phi_range (hh : 0 < h) (hθ : 0 ≤ θ) (hE : 0 ≤ E)
    (P2 : ∀ α β x y, α < β → β < s → x < h → y < h → |L α β x y - θ * (x + y)| ≤ E)
    {p r : ℕ} (hpr : p < r) (hr : r < s * h) (hb : p / h ≠ r / h) :
    0 ≤ Phi s h L θ E p r - (θ * (s * h) + (1 + 2 * E) * (s - 1) - E) ∧
    Phi s h L θ E p r - (θ * (s * h) + (1 + 2 * E) * (s - 1) - E) ≤
      θ * (s * h) + (s + 1) * (1 + 2 * E) + 2 * E := by
  have a1 := abs_le.1 (phi_approx hh P2 hpr hr hb)
  have c1 : (p : ℝ) ≤ r := by exact_mod_cast hpr.le
  have c2 : (r : ℝ) ≤ s * h := by exact_mod_cast hr.le
  have c0 : (0 : ℝ) ≤ p := by positivity
  have hpd := Nat.div_add_mod p h
  have hrd := Nat.div_add_mod r h
  have hpm := Nat.mod_lt p hh
  have hrm := Nat.mod_lt r hh
  have H : (0 : ℝ) ≤ 1 + 2 * E := by linarith
  have m4 : r / h < s := by rwa [Nat.div_lt_iff_lt_mul hh]
  have m5 : p / h ≤ r / h := Nat.div_le_div_right hpr.le
  by_cases w : p + r < s * h
  · have k1 : p / h + r / h ≤ s := by
      by_contra hcon
      have : h * (s + 1) ≤ h * (p / h + r / h) := Nat.mul_le_mul_left h (by omega)
      have k2 := Nat.mul_div_le p h
      have k3 := Nat.mul_div_le r h
      nlinarith
    have k1' : ((p / h : ℕ) : ℝ) + (r / h : ℕ) ≤ s := by exact_mod_cast k1
    have k0 : (0 : ℝ) ≤ ((p / h : ℕ) : ℝ) + (r / h : ℕ) := by positivity
    have w1 : (p : ℝ) + r ≤ s * h := by exact_mod_cast w.le
    rw [ite_eq_left w, ite_eq_left w] at a1
    have t1 := mul_le_mul_of_nonneg_left w1 hθ
    have t2 := mul_nonneg hθ (add_nonneg c0 (c0.trans c1))
    have t3 := mul_le_mul_of_nonneg_left k1' H
    have t4 := mul_nonneg H k0
    constructor <;> nlinarith [a1.1, a1.2]
  · have k1 : s ≤ p / h + r / h + 1 := by
      by_contra hcon
      have : h * (p / h + r / h + 2) ≤ h * s := Nat.mul_le_mul_left h (by omega)
      nlinarith
    have k1' : (s : ℝ) - 1 ≤ ((p / h : ℕ) : ℝ) + (r / h : ℕ) := by
      have : (s : ℝ) ≤ (p / h : ℕ) + (r / h : ℕ) + 1 := by exact_mod_cast k1
      linarith
    have k2 : ((p / h : ℕ) : ℝ) + (r / h : ℕ) ≤ 2 * s := by
      have : p / h + r / h ≤ 2 * s := by omega
      exact_mod_cast this
    have w1 : (s : ℝ) * h ≤ p + r := by exact_mod_cast not_lt.1 w
    rw [ite_eq_right w, ite_eq_right w] at a1
    have t1 := mul_le_mul_of_nonneg_left w1 hθ
    have t2 := mul_le_mul_of_nonneg_left (add_le_add (c1.trans c2) c2) hθ
    have t3 := mul_le_mul_of_nonneg_left k1' H
    have t4 := mul_le_mul_of_nonneg_left k2 H
    constructor <;> nlinarith [a1.1, a1.2]

/-- The page of the edge between the positions `p < r`. -/
noncomputable def pg (s h : ℕ) (L : ℕ → ℕ → ℕ → ℕ → ℝ) (θ E : ℝ) (p r : ℕ) : ℕ :=
  if p / h = r / h then p % h
  else h + ⌊Phi s h L θ E p r - (θ * (s * h) + (1 + 2 * E) * (s - 1) - E)⌋₊

theorem global (hh : 0 < h) (hθ : 0 ≤ θ) (hE : 0 ≤ E)
    (P1 : ∀ α β x x' y y', α < β → β < s → x < x' → y < y' → x' < h → y' < h →
      cb α x ≠ cb β y → cb α x' ≠ cb β y' → L α β x y + 1 ≤ L α β x' y')
    (P2 : ∀ α β x y, α < β → β < s → x < h → y < h → |L α β x y - θ * (x + y)| ≤ E)
    {n : ℕ} (f g : Fin n → ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfN : ∀ i, f i < s * h) (hgN : ∀ i, g i < s * h)
    (hfc : ∀ i, cb (f i / h) (f i % h) = false) (hgc : ∀ i, cb (g i / h) (g i % h) = true) :
    HasBookEmbedding (completeBipartiteGraph (Fin n) (Fin n))
      (h + (⌊θ * (s * h) + (s + 1) * (1 + 2 * E) + 2 * E⌋₊ + 1)) := by
  set pos : Fin n ⊕ Fin n → ℕ := Sum.elim f g with hpos
  have hcol : ∀ a b, (completeBipartiteGraph (Fin n) (Fin n)).Adj a b →
      cb (pos a / h) (pos a % h) ≠ cb (pos b / h) (pos b % h) := by
    rintro (a | a) (b | b) hab <;> simp [completeBipartiteGraph] at hab <;>
      simp [hpos, hfc, hgc]
  have hN : ∀ a, pos a < s * h := by rintro (a | a) <;> simp [hpos, hfN, hgN]
  have hinj : Function.Injective pos := by
    rintro (a | a) (b | b) hab
    · simp only [hpos, Sum.elim_inl] at hab; rw [hf hab]
    · simp only [hpos, Sum.elim_inl, Sum.elim_inr] at hab
      have h1 := hfc a; rw [hab, hgc b] at h1; exact absurd h1 (by simp)
    · simp only [hpos, Sum.elim_inl, Sum.elim_inr] at hab
      have h1 := hfc b; rw [← hab, hgc a] at h1; exact absurd h1 (by simp)
    · simp only [hpos, Sum.elim_inr] at hab; rw [hg hab]
  refine ⟨pos, Sym2.lift ⟨fun a b => pg s h L θ E (min (pos a) (pos b)) (max (pos a) (pos b)),
    fun a b => by simp only [min_comm, max_comm]⟩, hinj, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro hab
      rw [SimpleGraph.mem_edgeSet] at hab
      have hne : pos a ≠ pos b := fun h' => hab.ne (hinj h')
      have hlt : min (pos a) (pos b) < max (pos a) (pos b) := min_lt_max.2 hne
      have hmax : max (pos a) (pos b) < s * h := max_lt (hN a) (hN b)
      simp only [Sym2.lift_mk]
      unfold pg
      split_ifs with hb
      · exact (Nat.mod_lt _ hh).trans_le (Nat.le_add_right _ _)
      · have := (phi_range (L := L) hh hθ hE P2 hlt hmax hb).2
        have := Nat.floor_le_floor this
        omega
  · rintro a b c d hab hcd hp ⟨h1, h2, h3⟩
    simp only [Sym2.lift_mk] at hp
    rw [min_eq_left (h1.trans h2).le, max_eq_right (h1.trans h2).le,
      min_eq_left (h2.trans h3).le, max_eq_right (h2.trans h3).le] at hp
    unfold pg at hp
    split_ifs at hp with hb hb' hb'
    · -- both edges stay inside a block
      have m1 : pos a / h ≤ pos c / h := Nat.div_le_div_right h1.le
      have m3 : pos c / h ≤ pos b / h := Nat.div_le_div_right h2.le
      have e : pos a / h = pos c / h := by omega
      have := Nat.div_add_mod (pos a) h
      have := Nat.div_add_mod (pos c) h
      rw [e, hp] at *
      omega
    · have := Nat.mod_lt (pos a) hh; omega
    · have := Nat.mod_lt (pos c) hh; omega
    · have hs := phi_step (cb := cb) hh hθ hE P1 P2 h1 h2 h3 (hN d) hb hb' (hcol a b hab) (hcol c d hcd)
      have r1 := (phi_range (L := L) hh hθ hE P2 (h1.trans h2) (hN b) hb).1
      have r2 := (phi_range (L := L) hh hθ hE P2 (h2.trans h3) (hN d) hb').1
      have hfl := Nat.add_left_cancel hp
      set u := Phi s h L θ E (pos a) (pos b) - (θ * (s * h) + (1 + 2 * E) * (s - 1) - E)
      set v := Phi s h L θ E (pos c) (pos d) - (θ * (s * h) + (1 + 2 * E) * (s - 1) - E)
      have e : Phi s h L θ E (pos a) (pos b) - Phi s h L θ E (pos c) (pos d) = u - v := by
        simp only [u, v]; ring
      rw [e] at hs
      have f1 := Nat.floor_le r1
      have f2 := Nat.lt_floor_add_one u
      have f3 := Nat.floor_le r2
      have f4 := Nat.lt_floor_add_one v
      rw [hfl] at f1 f2
      have : |u - v| < 1 := by rw [abs_lt]; constructor <;> linarith
      linarith

end

end CompleteBipartitePages
