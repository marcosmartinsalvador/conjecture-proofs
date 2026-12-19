import conjectures.tripartite_odd.Assemble
import conjectures.tripartite_odd.Blocks
import conjectures.tripartite_odd.Profiles

/-!
# The second partial theorem: a common divisor (PROOF.md, section 8)
-/

namespace TripartiteOdd

open Finset

private theorem com_fam_congr {σ : Ty → Ty → Bool} {S : Fin 3 → Fin 4 → ℕ → Ty} {ℓ ℓ' V V' : ℕ}
    {P P' : Fin 3 → ℕ} {W : Fin 16 → ℕ → Ty} {mk : Fin 16 → Fin 3 → Fin 4}
    (h : Fam σ S ℓ V P W mk) (h1 : ℓ = ℓ') (h2 : V = V') (h3 : P = P') :
    Fam σ S ℓ' V' P' W mk := by
  subst h1 h2 h3; exact h

private theorem com_lift {σ : Ty → Ty → Bool} {S : Fin 3 → Fin 4 → ℕ → Ty}
    {W : Fin 16 → ℕ → Ty} {mk : Fin 16 → Fin 3 → Fin 4}
    (k p q u p0 q0 u0 x0 x1 x2 : ℕ) (hk : 4 ≤ k) (hs : p + q + u = 2 * k + 1)
    (h9 : p0 + q0 + u0 = 9 ∨ p0 + q0 + u0 = 11)
    (e0 : p = p0 + 4 * x0) (e1 : q = q0 + 4 * x1) (e2 : u = u0 + 4 * x2)
    (hS : SqOK σ S)
    (hF : Fam σ S (p0 + q0 + u0) (if p0 + q0 + u0 = 9 then 1 else 2) ![p0, q0, u0] W mk) :
    ∃ W' : Fin 16 → ℕ → Ty, Fam σ S (2 * k + 1) ((k - 1) / 2) ![p, q, u] W' mk := by
  obtain ⟨W', hW'⟩ := fam_iter hS (by omega) hF ![x0, x1, x2]
  have v0 : ![x0, x1, x2] 0 = x0 := rfl
  have v1 : ![x0, x1, x2] 1 = x1 := rfl
  have v2 : ![x0, x1, x2] 2 = x2 := rfl
  rw [v0, v1, v2] at hW'
  refine ⟨W', com_fam_congr hW' ?_ ?_ ?_⟩
  · omega
  · rcases h9 with h | h
    · simp only [h, ite_true]; omega
    · simp only [h, show (11 = 9) = False by decide, ite_false]; omega
  · funext e; fin_cases e <;> simp [e0, e1, e2]

/-- A table of sixteen walks of length `2k + 1` for every profile of that sum, with at most
`⌊(k - 1)/2⌋` visits to a type: a checked table of length 9 or 11 with laps inserted. -/
theorem block_exists (k p q u : ℕ) (hk : 4 ≤ k) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hs : p + q + u = 2 * k + 1) :
    ∃ (σ : Ty → Ty → Bool) (S : Fin 3 → Fin 4 → ℕ → Ty) (W : Fin 16 → ℕ → Ty)
      (mk : Fin 16 → Fin 3 → Fin 4),
      SqOK σ S ∧ Fam σ S (2 * k + 1) ((k - 1) / 2) ![p, q, u] W mk := by
  obtain ⟨p0, q0, u0, x0, x1, x2, h0, h1, h2, h9, e0, e1, e2⟩ :=
    reduce_profile p q u hp hq hu (by omega) (by omega)
  obtain ⟨σ, S, W, mk, hS, hF⟩ := blocks_any p0 q0 u0 h0 h1 h2 h9
  obtain ⟨W', hW'⟩ := com_lift k p q u p0 q0 u0 x0 x1 x2 hk hs h9 e0 e1 e2 hS hF
  exact ⟨σ, S, W', mk, hS, hW'⟩

/-- The same on the shared sign array, when `q = 1` or `u = 1`. -/
theorem block_exists_shared (k p q u : ℕ) (hk : 4 ≤ k) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hs : p + q + u = 2 * k + 1) (h1 : q = 1 ∨ u = 1) :
    ∃ (W : Fin 16 → ℕ → Ty) (mk : Fin 16 → Fin 3 → Fin 4),
      Fam sig0 Sq0 (2 * k + 1) ((k - 1) / 2) ![p, q, u] W mk := by
  obtain ⟨p0, q0, u0, x0, x1, x2, h0, hq0, hu0, h9, e0, e1, e2⟩ :=
    reduce_profile p q u hp hq hu (by omega) (by omega)
  obtain ⟨W, mk, hF⟩ := blocks_shared p0 q0 u0 h0 hq0 hu0 h9 (by omega)
  obtain ⟨W', hW'⟩ := com_lift k p q u p0 q0 u0 x0 x1 x2 hk hs h9 e0 e1 e2 sq0_ok hF
  exact ⟨W', mk, hW'⟩

/-- The second partial theorem of PROOF.md (section 8). -/
theorem common_divisor (k m r s t : ℕ) (hk : 4 ≤ k) (hm : (k - 1) / 2 ≤ m) (hr : 0 < r)
    (hrs : r ≤ s) (hst : s ≤ t) (dr : 4 * m ∣ r) (ds : 4 * m ∣ s) (dt : 4 * m ∣ t)
    (hdiv : (2 * k + 1) * (4 * m) ^ 2 ∣ r * s + r * t + s * t)
    (hb : t * (r + s) ≤ 2 * k * r * s) :
    HasCycleDecomposition (2 * k + 1) r s t := by
  obtain ⟨a, rfl⟩ := dr
  obtain ⟨b, rfl⟩ := ds
  obtain ⟨c, rfl⟩ := dt
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hr
    · exact h
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hr
    · exact h
  have : NeZero m := ⟨by omega⟩
  have h4m : 0 < 4 * m := by omega
  have hab : a ≤ b := Nat.le_of_mul_le_mul_left hrs h4m
  have hbc : b ≤ c := Nat.le_of_mul_le_mul_left hst h4m
  have hsq : 0 < (4 * m) ^ 2 := by positivity
  have hE : 4 * m * a * (4 * m * b) + 4 * m * a * (4 * m * c) + 4 * m * b * (4 * m * c)
      = (4 * m) ^ 2 * (a * b + a * c + b * c) := by ring
  rw [hE, mul_comm (2 * k + 1)] at hdiv
  have hL : (2 * k + 1) ∣ a * b + a * c + b * c := (Nat.mul_dvd_mul_iff_left hsq).1 hdiv
  obtain ⟨n, hn⟩ := hL
  have hn' : n * (2 * k + 1) = a * b + a * c + b * c := by rw [hn]; ring
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hab0 : 0 < a * b := Nat.mul_pos ha hb0
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn; omega
    · exact h
  have hb' : (4 * m) ^ 2 * (c * (a + b)) ≤ (4 * m) ^ 2 * (2 * k * a * b) := by
    calc (4 * m) ^ 2 * (c * (a + b)) = 4 * m * c * (4 * m * a + 4 * m * b) := by ring
      _ ≤ 2 * k * (4 * m * a) * (4 * m * b) := hb
      _ = (4 * m) ^ 2 * (2 * k * a * b) := by ring
  have hb'' : c * (a + b) ≤ 2 * k * a * b := Nat.le_of_mul_le_mul_left hb' hsq
  have hnab : n ≤ a * b := by
    have : n * (2 * k + 1) ≤ a * b * (2 * k + 1) := by
      rw [hn']
      calc a * b + a * c + b * c = a * b + c * (a + b) := by ring
        _ ≤ a * b + 2 * k * a * b := by omega
        _ = a * b * (2 * k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right this (by omega)
  rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h2
  · subst h1
    have hac0 : 0 < a * c := Nat.mul_pos ha hc0
    have hbc0 : 0 < b * c := Nat.mul_pos hb0 hc0
    obtain ⟨σ, S, W, mk, -, hF⟩ :=
      block_exists k (b * c) (a * c) (a * b) hk hbc0 hac0 hab0 (by linarith)
    exact assemble (σ := σ) (S := S) (L := 2 * k + 1) (V := (k - 1) / 2) (m := m) (n := 1)
      (by omega) hm a b c (fun _ => ![b * c, a * c, a * b]) (fun _ => W) (fun _ => mk)
      (fun _ => hF) (by intro e; simp)
  · obtain ⟨P, hPpos, hProw, hP1, hPcol⟩ :=
      profiles_exist (2 * k + 1) a b c n (by omega) ha hab hbc hn' h2 hnab
    have : ∀ i, ∃ (W : Fin 16 → ℕ → Ty) (mk : Fin 16 → Fin 3 → Fin 4),
        Fam sig0 Sq0 (2 * k + 1) ((k - 1) / 2) (P i) W mk := by
      intro i
      obtain ⟨W, mk, hF⟩ := block_exists_shared k (P i 0) (P i 1) (P i 2) hk (hPpos i 0)
        (hPpos i 1) (hPpos i 2) (hProw i) (hP1 i)
      refine ⟨W, mk, com_fam_congr hF rfl rfl ?_⟩
      funext e; fin_cases e <;> rfl
    choose W mk hF using this
    exact assemble (σ := sig0) (S := Sq0) (by omega) hm a b c P W mk hF hPcol

end TripartiteOdd
