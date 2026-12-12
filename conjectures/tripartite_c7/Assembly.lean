import conjectures.tripartite_c7.Data
import conjectures.tripartite_c7.Arithmetic

/-! Assemble the table for §6. Each uniform table consumes four tokens. -/

namespace TripartiteC7

lemma four (p : Fin 16) (x y z : ℤ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z = 4) :
    ∃ L, TableFact (sig p) (pat p) L 0 0 ![8*x,8*y,8*z] := by
  have he : (0 : Fin 3 → ℤ) = ![0,0,0] := by funext i; fin_cases i <;> rfl
  rw [he]
  have hy4 : y ≤ 4 := by omega
  have hz4 : z ≤ 4 := by omega
  have h : x = 4-y-z := by omega
  subst x
  interval_cases y <;> interval_cases z <;> try omega
  · exact ⟨_, fact_U00 p⟩
  · exact ⟨_, fact_U01 p⟩
  · exact ⟨_, fact_U02 p⟩
  · exact ⟨_, fact_U03 p⟩
  · exact ⟨_, fact_U04 p⟩
  · exact ⟨_, fact_U10 p⟩
  · exact ⟨_, fact_U11 p⟩
  · exact ⟨_, fact_U12 p⟩
  · exact ⟨_, fact_U13 p⟩
  · exact ⟨_, fact_U20 p⟩
  · exact ⟨_, fact_U21 p⟩
  · exact ⟨_, fact_U22 p⟩
  · exact ⟨_, fact_U30 p⟩
  · exact ⟨_, fact_U31 p⟩
  · exact ⟨_, fact_U40 p⟩

lemma pack (p : Fin 16) (n : ℕ) (x y z : ℤ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z = 4*n) :
    ∃ L, TableFact (sig p) (pat p) L 0 0 ![8*x,8*y,8*z] := by
  induction n generalizing x y z with
  | zero =>
    have : x = 0 := by omega
    have : y = 0 := by omega
    have : z = 0 := by omega
    subst x y z
    have he : (![8*(0:ℤ),8*0,8*0] : Fin 3 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
    rw [he]
    exact ⟨[], by simp [TableFact, count, num]⟩
  | succ n ih =>
    let a := min x 4
    let b := min y (4-a)
    let c := 4-a-b
    obtain ⟨L, hL⟩ := four p a b c (by omega) (by omega) (by omega) (by omega)
    obtain ⟨T, hT⟩ := ih (x-a) (y-b) (z-c) (by omega) (by omega) (by omega) (by omega)
    have h := tf_append hL hT
    have add : (![8*a,8*b,8*c] + ![8*(x-a),8*(y-b),8*(z-c)] : Fin 3 → ℤ) =
        ![8*x,8*y,8*z] := by funext i; fin_cases i <;> simp <;> ring
    rw [zero_add, zero_add, add] at h
    exact ⟨_, h⟩

theorem table_of_cond7 {r s t : ℕ} (hst : s ≤ t)
    (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2) (h7 : 7 ∣ r * s + r * t + s * t)
    (hb : t * (r + s) ≤ 6 * r * s) (hc : Cond7 r s t) :
    ∃ (p : Fin 16) (L : Table), (∀ x ∈ L, Valid (sig p) x.1) ∧
      ∀ g h, gpart g ≠ gpart h → (count L g h : ℤ) = wtZ r s t g * wtZ r s t h := by
  obtain ⟨he,hx,hy,hz,hq⟩ := xyz hp1 hp2 h7
  obtain ⟨hX,hY,hZ⟩ := leftover hst hp1 hp2 h7
  obtain ⟨hc1,hc2⟩ := hc
  obtain ⟨p,hp⟩ := pat_surj _ (eT_pattern hp1 hp2)
  have hz0 : 0 ≤ zZ r s t := by
    have hd : (t : ℤ) * (r + (s : ℤ)) ≤ 6 * (r : ℤ) * s := by exact_mod_cast hb
    nlinarith
  have hg : 0 ≤ green r s t := by unfold green; omega
  obtain ⟨U,hu⟩ := pack p (packets r s t).toNat
    (4*packets r s t-blue r s t-green r s t) (blue r s t) (green r s t)
    (by omega) (by omega) hg (by omega)
  have h := tf_append (tf_append (tf_append (tf_append
    (fact_R p (iN r) (iN s) (kN s t) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))) (tf_scale (mN r) (fact_M p))) (tf_scale (mN s) (fact_F p)))
    (tf_scale (lN s t) (fact_L p))) hu
  rw [hp] at h
  refine ⟨p, _, h.1, fun g v hgv => ?_⟩
  have cnt := h.2 g v hgv
  have hab := aN_mono hst
  rw [num_congr _ g v (l' := 1) (d' := fun I => ((aN (![r,s,t] I) : ℕ) : ℤ))
    (q' := ![xZ r s t, yZ r s t, zZ r s t]) (by ring) ?_ ?_] at cnt
  · have hA : xZ r s t + yZ r s t + 5 * zZ r s t = 2 * (r : ℤ) * s := by linarith
    have hB : xZ r s t + 5 * yZ r s t + zZ r s t = 2 * (r : ℤ) * t := by linarith
    have hC : 5 * xZ r s t + yZ r s t + zZ r s t = 2 * (s : ℤ) * t := by linarith
    rw [num_key (eT r s t) _ _ (fun I => ((![r,s,t] I : ℕ) : ℤ))
      (fun I => by rw [eT_eq]; exact size_eq _) hA hB hC g v hgv] at cnt
    simp only [eT_eq] at cnt
    unfold wtZ
    linarith
  · intro I
    fin_cases I <;> simp [d0, mN, iN, lN, kN] <;> omega
  · unfold XZ at hX
    unfold YZ at hY
    unfold ZZ at hZ
    intro I
    fin_cases I <;> simp [qR] <;> omega

end TripartiteC7
