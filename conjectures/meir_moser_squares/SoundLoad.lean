import conjectures.meir_moser_squares.SoundWords

/-!
**The checker is right, part 3**: what the load words say about the rows.
-/

namespace MeirMoser.Check

open Finset

theorem P44_pos : (0 : ℝ) < P44 := by norm_num [P44]

/-- Density of the families in bin `j`. -/
noncomputable def Ld.dens (L : Ld) (j : ℕ) : ℝ := 16 * (((∑ i ∈ range (j + 1), L.a i : ℕ) : ℝ) - (∑ i ∈ range (j + 1), L.z i : ℕ))
/-- Width of the single rows in bin `j`. -/
noncomputable def Ld.pnt (L : Ld) (j : ℕ) : ℝ := (L.p j : ℝ) / P44
/-- The charges that count in the window from `l`. -/
noncomputable def Ld.chg (L : Ld) (l : ℕ) : ℝ := (((∑ i ∈ range (l + 16), L.s i : ℕ) : ℝ) - (∑ i ∈ range (l + 1), L.x i : ℕ)) / P44

/-- `L` bounds the load of the rows `R`, and its totals are at most `V` and `D`. -/
structure LOk (R : Multiset (ℝ × ℝ)) (L : Ld) (V D : ℕ) : Prop where
  acc : Acc R L.dens L.pnt L.chg
  dn : ∀ N, ∑ i ∈ range N, L.z i ≤ ∑ i ∈ range N, L.a i
  hp : ∀ N, ∑ i ∈ range N, L.p i ≤ 2 * V
  hs : ∀ N, ∑ i ∈ range N, L.s i ≤ V
  hx : ∀ N, ∑ i ∈ range N, L.x i ≤ V
  ha : ∀ N, ∑ i ∈ range N, L.a i ≤ D

theorem LOk.zero : LOk 0 0 0 0 := by
  have h0 : ∀ N : ℕ, ∑ i ∈ range N, (0 : ℕ → ℕ) i = 0 := fun N => by simp
  refine ⟨?_, fun N => le_rfl, fun N => (h0 N).le, fun N => (h0 N).le, fun N => (h0 N).le, fun N => (h0 N).le⟩
  refine Acc.zero.mono (fun j _ => ?_) (fun j _ => ?_) (fun j _ => ?_)
  · show (0 : ℝ) ≤ 16 * (((∑ i ∈ range (j + 1), (0 : ℕ → ℕ) i : ℕ) : ℝ) - (∑ i ∈ range (j + 1), (0 : ℕ → ℕ) i : ℕ)); simp
  · show (0 : ℝ) ≤ (((0 : ℕ → ℕ) j : ℕ) : ℝ) / P44; simp
  · show (0 : ℝ) ≤ (((∑ i ∈ range (j + 16), (0 : ℕ → ℕ) i : ℕ) : ℝ) - (∑ i ∈ range (j + 1), (0 : ℕ → ℕ) i : ℕ)) / P44; simp

theorem sum_add_fun (f g : ℕ → ℕ) (N : ℕ) : ∑ i ∈ range N, (f + g) i = ∑ i ∈ range N, f i + ∑ i ∈ range N, g i := by
  simp [sum_add_distrib]

theorem LOk.add {R R' : Multiset (ℝ × ℝ)} {L L' : Ld} {V D V' D' : ℕ} (h : LOk R L V D) (h' : LOk R' L' V' D') :
    LOk (R + R') (L + L') (V + V') (D + D') := by
  refine ⟨(h.acc.add h'.acc).mono (fun j _ => ?_) (fun j _ => ?_) (fun j _ => ?_), fun N => ?_, fun N => ?_, fun N => ?_, fun N => ?_, fun N => ?_⟩
  · show _ ≤ 16 * (((∑ i ∈ range (j + 1), (L.a + L'.a) i : ℕ) : ℝ) - (∑ i ∈ range (j + 1), (L.z + L'.z) i : ℕ))
    rw [sum_add_fun, sum_add_fun]; unfold Ld.dens; push_cast; linarith
  · show _ ≤ (((L.p + L'.p) j : ℕ) : ℝ) / P44
    unfold Ld.pnt; rw [Pi.add_apply]; push_cast; rw [add_div]
  · show _ ≤ (((∑ i ∈ range (j + 16), (L.s + L'.s) i : ℕ) : ℝ) - (∑ i ∈ range (j + 1), (L.x + L'.x) i : ℕ)) / P44
    rw [sum_add_fun, sum_add_fun]; unfold Ld.chg; push_cast; rw [← add_div]; apply le_of_eq; congr 1; ring
  · show ∑ i ∈ range N, (L.z + L'.z) i ≤ ∑ i ∈ range N, (L.a + L'.a) i
    rw [sum_add_fun, sum_add_fun]; exact add_le_add (h.dn N) (h'.dn N)
  · show ∑ i ∈ range N, (L.p + L'.p) i ≤ _
    rw [sum_add_fun, mul_add]; exact add_le_add (h.hp N) (h'.hp N)
  · show ∑ i ∈ range N, (L.s + L'.s) i ≤ _
    rw [sum_add_fun]; exact add_le_add (h.hs N) (h'.hs N)
  · show ∑ i ∈ range N, (L.x + L'.x) i ≤ _
    rw [sum_add_fun]; exact add_le_add (h.hx N) (h'.hx N)
  · show ∑ i ∈ range N, (L.a + L'.a) i ≤ _
    rw [sum_add_fun]; exact add_le_add (h.ha N) (h'.ha N)

/-- Fewer rows, larger totals. -/
theorem LOk.mono {R R' : Multiset (ℝ × ℝ)} {L : Ld} {V D V' D' : ℕ} (h : LOk R L V D) (hR : ∀ l, widthIn R' l ≤ widthIn R l) (hV : V ≤ V') (hD : D ≤ D') :
    LOk R' L V' D' :=
  ⟨fun l hl => (hR l).trans (h.acc l hl), h.dn, fun N => (h.hp N).trans (by omega), fun N => (h.hs N).trans hV, fun N => (h.hx N).trans hV,
    fun N => (h.ha N).trans hD⟩

theorem sum_one (J v N : ℕ) : ∑ i ∈ range N, one J v i = if J < N then v else 0 := by
  unfold one; rw [sum_ite_eq']; simp
theorem sum_one_le (J v N : ℕ) : ∑ i ∈ range N, one J v i ≤ v := by rw [sum_one]; split_ifs <;> omega

/-- A family in the bins `J₁` to `J₂`. -/
def famL (J₁ J₂ v D : ℕ) : Ld := ⟨0, one J₁ v, one (J₂ + 1) v, one J₁ D, one (J₂ + 1) D⟩

theorem LOk.fam {R : Multiset (ℝ × ℝ)} {J₁ J₂ v D : ℕ} {w d : ℝ} (hJ : J₁ ≤ J₂ + 1)
    (h : Acc R (fun j => if J₁ ≤ j ∧ j ≤ J₂ then d else 0) (fun _ => 0) (fun l => if l ≤ J₂ ∧ J₁ < l + 16 then w else 0))
    (hw : w ≤ v / P44) (hd : d ≤ 16 * D) : LOk R (famL J₁ J₂ v D) v D := by
  refine ⟨h.mono (fun j _ => ?_) (fun j _ => ?_) (fun l _ => ?_), fun N => ?_, fun N => ?_, fun N => sum_one_le _ _ _, fun N => sum_one_le _ _ _,
    fun N => sum_one_le _ _ _⟩
  · show _ ≤ 16 * (((∑ i ∈ range (j + 1), one J₁ D i : ℕ) : ℝ) - (∑ i ∈ range (j + 1), one (J₂ + 1) D i : ℕ))
    rw [sum_one, sum_one]
    by_cases h1 : J₁ ≤ j <;> by_cases h2 : j ≤ J₂
    · rw [ite_eq_left (⟨h1, h2⟩ : J₁ ≤ j ∧ j ≤ J₂), ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; linarith
    · rw [ite_eq_right (by tauto : ¬ (J₁ ≤ j ∧ j ≤ J₂)), ite_eq_left (by omega), ite_eq_left (by omega)]; simp
    · rw [ite_eq_right (by tauto : ¬ (J₁ ≤ j ∧ j ≤ J₂)), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · omega
  · show (0 : ℝ) ≤ (((0 : ℕ → ℕ) j : ℕ) : ℝ) / P44; simp
  · show _ ≤ (((∑ i ∈ range (l + 16), one J₁ v i : ℕ) : ℝ) - (∑ i ∈ range (l + 1), one (J₂ + 1) v i : ℕ)) / P44
    rw [sum_one, sum_one]
    by_cases h1 : J₁ < l + 16 <;> by_cases h2 : l ≤ J₂
    · rw [ite_eq_left (⟨h2, h1⟩ : l ≤ J₂ ∧ J₁ < l + 16), ite_eq_left h1, ite_eq_right (by omega)]; simpa using hw
    · rw [ite_eq_right (by tauto : ¬ (l ≤ J₂ ∧ J₁ < l + 16)), ite_eq_left h1, ite_eq_left (by omega)]; simp
    · rw [ite_eq_right (by tauto : ¬ (l ≤ J₂ ∧ J₁ < l + 16)), ite_eq_right h1, ite_eq_right (by omega)]; simp
    · omega
  · show ∑ i ∈ range N, one (J₂ + 1) D i ≤ ∑ i ∈ range N, one J₁ D i
    rw [sum_one, sum_one]; split_ifs <;> omega
  · show ∑ i ∈ range N, (0 : ℕ → ℕ) i ≤ _; simp

/-- Points. -/
def ptL (q : ℕ → ℕ) : Ld := ⟨q, 0, 0, 0, 0⟩

theorem LOk.pnt {w h : ℝ} {j v V : ℕ} {q : ℕ → ℕ} (hw : 0 ≤ w) (hv : w ≤ v / P44) (h1 : b (j + 1) < h) (h2 : h ≤ b j) (hj : 1 ≤ j)
    (hq : v ≤ q j) (hV : ∀ N, ∑ i ∈ range N, q i ≤ 2 * V) : LOk {(w, h)} (ptL q) V 0 := by
  have h0 : ∀ N : ℕ, ∑ i ∈ range N, (0 : ℕ → ℕ) i = 0 := fun N => by simp
  refine ⟨(Acc.single hw h1 h2 hj).mono (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_), fun N => le_rfl, hV, fun N => ?_, fun N => ?_, fun N => (h0 N).le⟩
  · show (0 : ℝ) ≤ 16 * (((∑ i ∈ range (i + 1), (0 : ℕ → ℕ) i : ℕ) : ℝ) - (∑ i ∈ range (i + 1), (0 : ℕ → ℕ) i : ℕ)); simp
  · show _ ≤ ((q i : ℕ) : ℝ) / P44
    split_ifs with h
    · subst h
      exact hv.trans (div_le_div_of_nonneg_right (by exact_mod_cast hq) P44_pos.le)
    · have := P44_pos; positivity
  · show (0 : ℝ) ≤ (((∑ i ∈ range (i + 16), (0 : ℕ → ℕ) i : ℕ) : ℝ) - (∑ i ∈ range (i + 1), (0 : ℕ → ℕ) i : ℕ)) / P44; simp
  · show ∑ i ∈ range N, (0 : ℕ → ℕ) i ≤ _; simp
  · show ∑ i ∈ range N, (0 : ℕ → ℕ) i ≤ _; simp

/-! ### The words of a family and of a point -/

theorem word_eq (L : Ld) (i : ℕ) : L.word i = ∑ m ∈ range 32, L.p (32 * i + m) + ∑ m ∈ range 32, L.s (32 * i + m) + ∑ m ∈ range 32, L.x (32 * i + m) +
    Y * (blk32 L.p i + Y ^ 32 * blk32 L.s i + Y ^ 64 * blk32 L.x i + Y ^ 96 * blk32 L.a i + Y ^ 128 * blk32 L.z i) := by
  unfold Ld.word; rw [sum_add_distrib, sum_add_distrib]

theorem sum32_one (J v i : ℕ) : ∑ m ∈ range 32, one J v (32 * i + m) = if i = J / 32 then v else 0 := by
  unfold one
  split_ifs with h
  · rw [sum_eq_single (J % 32)]
    · rw [ite_eq_left (by omega)]
    · intro m hm hne
      have := mem_range.1 hm
      rw [ite_eq_right (by omega)]
    · intro hn; exact absurd (mem_range.2 (Nat.mod_lt _ (by norm_num))) hn
  · refine sum_eq_zero fun m hm => ?_
    have := mem_range.1 hm
    rw [ite_eq_right (by omega)]

theorem famL_word (J₁ J₂ v D i : ℕ) : (famL J₁ J₂ v D).word i =
    (if i = J₁ / 32 then v + (v + D * Y ^ 64) * Y ^ (33 + J₁ % 32) else 0) +
      (if i = (J₂ + 1) / 32 then v + (v + D * Y ^ 64) * Y ^ (65 + (J₂ + 1) % 32) else 0) := by
  rw [word_eq]
  show ∑ m ∈ range 32, (0 : ℕ → ℕ) (32 * i + m) + ∑ m ∈ range 32, one J₁ v (32 * i + m) + ∑ m ∈ range 32, one (J₂ + 1) v (32 * i + m) +
    Y * (blk32 0 i + Y ^ 32 * blk32 (one J₁ v) i + Y ^ 64 * blk32 (one (J₂ + 1) v) i + Y ^ 96 * blk32 (one J₁ D) i + Y ^ 128 * blk32 (one (J₂ + 1) D) i) = _
  simp only [blk32_zero, blk32_one, sum32_one, Pi.zero_apply, sum_const_zero, zero_add, pow_add]
  generalize Y = y
  split_ifs <;> ring

/-- What a point adds to the words. -/
def ptW (q : ℕ → ℕ) (i : ℕ) : ℕ := ∑ m ∈ range 32, q (32 * i + m) + Y * blk32 q i

theorem ptL_word (q : ℕ → ℕ) (i : ℕ) : (ptL q).word i = ptW q i := by
  rw [word_eq]
  show ∑ m ∈ range 32, q (32 * i + m) + ∑ m ∈ range 32, (0 : ℕ → ℕ) (32 * i + m) + ∑ m ∈ range 32, (0 : ℕ → ℕ) (32 * i + m) +
    Y * (blk32 q i + Y ^ 32 * blk32 0 i + Y ^ 64 * blk32 0 i + Y ^ 96 * blk32 0 i + Y ^ 128 * blk32 0 i) = _
  simp only [blk32_zero, mul_zero, add_zero, Pi.zero_apply, sum_const_zero, ptW]

end MeirMoser.Check
