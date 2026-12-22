import conjectures.tree_drawing_area.BoxTri

/-! Section 3 of PROOF.md: the children of one vertex are stacked along a wall of a triangle. -/

namespace TreeDrawingArea

variable {V : Type*}

theorem Tr.eta (t : Tr V) : Tr.node t.root t.kids = t := by cases t; rfl

/-- a box drawing of a tree, moved to `(1, Y)` and added below a star -/
theorem add_box {a : V} {F : List (Tr V)} {t : Tr V} (hn : (a :: vsF (F ++ [t])).Nodup)
    {f : V → ℤ × ℤ} {Y : ℤ} (hY : 1 ≤ Y) (ha : f a = (0, 0)) (hf : Pl f (star a F))
    (hb : ∀ u ∈ vsF F, 1 ≤ (f u).1 ∧ 1 ≤ (f u).2 ∧ (f u).2 < Y) {l r : ℕ}
    (ht : BoxOK t.root t.kids l r) :
    ∃ g : V → ℤ × ℤ, g a = (0, 0) ∧ (∀ u ∈ vsF F, g u = f u) ∧
      (∀ u ∈ vsT t, 1 ≤ (g u).1 ∧ (g u).1 ≤ l + 1 ∧ Y ≤ (g u).2 ∧ (g u).2 ≤ Y + r) ∧
      Pl g (star a (F ++ [t])) := by
  obtain ⟨n1, n2, n3⟩ := nodup_star_append hn
  obtain ⟨f', q1, q2, q3⟩ := ht
  have hat : a ∉ vsT t := by simpa using (List.nodup_cons.1 n2).1
  have hvt : vsT t = t.root :: vsF t.kids := by conv_lhs => rw [← t.eta]; simp
  have hit : itT t = star t.root t.kids := by conv_lhs => rw [← t.eta]; simp
  obtain ⟨g, e1, e2⟩ := glue_fun (fun u => u ∈ a :: vsF F) (fun u => u ∈ vsT t) f
    (fun u => aff 1 0 0 1 1 Y (f' u)) (by
      intro u hu hu'
      rcases List.mem_cons.1 hu with rfl | hu
      · exact absurd hu' hat
      · exact absurd (by simpa using hu') (n3 u hu))
  have hga : g a = (0, 0) := by rw [e1 a (by simp), ha]
  have hgF : ∀ u ∈ vsF F, g u = f u := fun u hu => e1 u (List.mem_cons_of_mem _ hu)
  have hgt : ∀ u ∈ vsT t, 1 ≤ (g u).1 ∧ (g u).1 ≤ l + 1 ∧ Y ≤ (g u).2 ∧ (g u).2 ≤ Y + r := by
    intro u hu
    rw [e2 u hu]
    rw [hvt] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · simp only [aff, q1]; refine ⟨by omega, by omega, by omega, by omega⟩
    · have := q2 u hu
      simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨g, hga, hgF, hgt, ?_⟩
  refine Pl.addKid (Y - 1) (star_congr hf (by rw [hga, ha]) fun u hu => (hgF u hu).symm) ?_
    (by rw [hga]; show (0 : ℤ) ≤ _; omega) ?_ ?_ ?_
  · refine (hit ▸ q3.map 1 0 0 1 1 Y (by norm_num)).congr fun e he => ?_
    have := itT_mem he
    exact ⟨(e2 _ this.1).symm, (e2 _ this.2).symm⟩
  · intro u hu
    rw [hga, hgF u hu]
    have := hb u hu
    refine ⟨by show (0 : ℤ) + 1 ≤ _; omega, by omega⟩
  · intro u hu
    rw [hga]
    have := hgt u hu
    refine ⟨by show (0 : ℤ) + 1 ≤ _; omega, by omega⟩
  · rw [e2 _ (root_mem_vsT t), hga]
    simp only [aff, q1]
    ext <;> simp

/-- the area above the row `y` of a triangle with legs `p`, `q` -/
noncomputable def Ar (p q y : ℝ) : ℝ := p * y - p * y ^ 2 / (2 * q)

set_option maxHeartbeats 1000000 in
theorem stack {a : V} {p q ε η : ℝ} (need : Tr V → ℝ) (hp : 0 < p) (hq : 1 ≤ q) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ F : List (Tr V), (a :: vsF F).Nodup →
      (∀ t ∈ F, 0 < need t ∧ 2 * p ≤ ε / 2 * need t ∧
        2 * need t / (p * q * η ^ 2) + 2 / (p * η) ≤ ε / 4 ∧
        ∀ l r : ℕ, need t ≤ l * r → need t / p ≤ r → r ≤ 2 * need t / (p * η) → η * p / 2 ≤ l →
          (l : ℝ) ≤ p → BoxOK t.root t.kids l r) →
      p + (F.map fun t => (1 + ε) * need t).sum ≤ (1 - η ^ 2) * (p * q / 2) →
      ∃ (f : V → ℤ × ℤ) (Y : ℤ), f a = (0, 0) ∧ 1 ≤ Y ∧ (Y : ℝ) ≤ q ∧
        Ar p q Y ≤ p + (F.map fun t => (1 + ε) * need t).sum ∧
        (∀ u ∈ vsF F, 1 ≤ (f u).1 ∧ 1 ≤ (f u).2 ∧ (f u).2 < Y ∧ 1 / p * (f u).1 + 1 / q * (f u).2 ≤ 1) ∧
        Pl f (star a F) := by
  intro F
  induction F using List.reverseRecOn with
  | nil =>
    intro _ _ _
    refine ⟨fun _ => (0, 0), 1, rfl, le_rfl, by simpa using hq, ?_, by simp, Pl.single⟩
    have hq0 : 0 < q := by linarith
    simp only [Ar, List.map_nil, List.sum_nil, Int.cast_one]
    have : 0 ≤ p * 1 ^ 2 / (2 * q) := by positivity
    linarith
  | append_singleton F t ih =>
    intro hn hF hA
    have hq0 : 0 < q := by linarith
    obtain ⟨n1, n2, n3⟩ := nodup_star_append hn
    rw [List.map_append, List.sum_append] at hA ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hA ⊢
    obtain ⟨hw, h2, h3, hbox⟩ := hF t (by simp)
    have hA' : 0 ≤ (1 + ε) * need t := by positivity
    obtain ⟨f, Y, a1, a2, a3, a4, a5, a6⟩ := ih n1 (fun s hs => hF s (by simp [hs])) (by linarith)
    set w := need t with hwdef
    set S := (F.map fun t => (1 + ε) * need t).sum with hS
    obtain ⟨s, hs⟩ : ∃ s, s = 1 - (Y : ℝ) / q := ⟨_, rfl⟩
    have hYs : (Y : ℝ) = q * (1 - s) := by rw [hs]; field_simp; ring
    have hs1 : s ≤ 1 := by
      have : (1 : ℝ) ≤ Y := by exact_mod_cast a2
      have : 0 ≤ (Y : ℝ) / q := by positivity
      linarith
    have hs0 : 0 ≤ s := by
      have : (Y : ℝ) / q ≤ 1 := (div_le_one hq0).2 a3
      linarith
    have hsη : η ≤ s := by
      have e : Ar p q Y = (1 - s ^ 2) * (p * q / 2) := by
        rw [Ar, hYs]; field_simp; ring
      have h : (1 - s ^ 2) * (p * q / 2) ≤ (1 - η ^ 2) * (p * q / 2) := by rw [← e]; linarith
      have := le_of_mul_le_mul_right h (by positivity)
      exact le_of_sq_le_sq (by linarith) hs0
    have hspos : 0 < s := by linarith
    have hps : 0 < p * s := by positivity
    have hpη : 0 < p * η := by positivity
    have hpηs : p * η ≤ p * s := mul_le_mul_of_nonneg_left hsη hp.le
    -- rows
    obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈(1 + ε / 2) * w / (p * s)⌉₊ := ⟨_, rfl⟩
    have r1 : (1 + ε / 2) * w / (p * s) ≤ r := by rw [hr]; exact Nat.le_ceil _
    have r2 : (r : ℝ) < (1 + ε / 2) * w / (p * s) + 1 := by
      rw [hr]; exact Nat.ceil_lt_add_one (by positivity)
    have hw4 : 4 ≤ w / (p * η) := by
      rw [le_div_iff₀ hpη]
      have : p * η ≤ p := by nlinarith
      nlinarith
    have r3 : (r : ℝ) ≤ 2 * w / (p * η) := by
      have : (1 + ε / 2) * w / (p * s) ≤ (3 / 2) * w / (p * η) :=
        div_le_div₀ (by positivity) (by nlinarith) hpη hpηs
      have e1 : (3 / 2) * w / (p * η) = 3 / 2 * (w / (p * η)) := by ring
      have e2 : 2 * w / (p * η) = 2 * (w / (p * η)) := by ring
      linarith
    have r4 : (r : ℝ) / (q * s) ≤ 2 * w / (p * q * η ^ 2) := by
      have : (r : ℝ) / (q * s) ≤ (2 * w / (p * η)) / (q * η) :=
        div_le_div₀ (by positivity) r3 (by positivity) (mul_le_mul_of_nonneg_left hsη hq0.le)
      refine this.trans (le_of_eq ?_)
      field_simp
    have r5 : 2 / (p * s) ≤ 2 / (p * η) := div_le_div_of_nonneg_left (by norm_num) hpη hpηs
    have hδ : (r : ℝ) / (q * s) + 2 / (p * s) ≤ ε / 4 := by linarith
    have hδ1 : (r : ℝ) / (q * s) ≤ ε / 4 := by
      have : 0 < 2 / (p * s) := by positivity
      linarith
    have r6 : (r : ℝ) ≤ ε / 4 * (q * s) := by rwa [div_le_iff₀ (by positivity)] at hδ1
    have hrpos : (1 : ℝ) ≤ r := by
      have : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) r1
      exact_mod_cast (by exact_mod_cast this : 0 < r)
    -- columns
    have hX : 0 ≤ p * (s - r / q) - 2 := by
      have e : p * (s - r / q) - 2 = p * s * (1 - (r / (q * s) + 2 / (p * s))) := by
        field_simp
        ring
      rw [e]; exact mul_nonneg hps.le (by linarith)
    obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌊p * (s - r / q)⌋₊ - 1 := ⟨_, rfl⟩
    have hfl : 1 ≤ ⌊p * (s - r / q)⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
    have l1 : (l : ℝ) + 1 ≤ p * (s - r / q) := by
      have : ((⌊p * (s - r / q)⌋₊ : ℕ) : ℝ) ≤ p * (s - r / q) := Nat.floor_le (by linarith)
      have h' : (l : ℝ) + 1 = (⌊p * (s - r / q)⌋₊ : ℕ) := by rw [hl]; push_cast [hfl]; ring
      rwa [h']
    have l2 : p * (s - r / q) - 2 ≤ l := by
      have : p * (s - r / q) < (⌊p * (s - r / q)⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
      have h' : (l : ℝ) + 1 = (⌊p * (s - r / q)⌋₊ : ℕ) := by rw [hl]; push_cast [hfl]; ring
      linarith
    have l3 : p * s * (1 - ε / 4) ≤ l := by
      refine le_trans ?_ l2
      have e : p * (s - r / q) - 2 = p * s * (1 - (r / (q * s) + 2 / (p * s))) := by
        field_simp
        ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hps.le
    have hbx : BoxOK t.root t.kids l r := by
      refine hbox l r ?_ ?_ r3 ?_ ?_
      · have k1 : (1 + ε / 2) * w ≤ r * (p * s) := by rwa [div_le_iff₀ hps] at r1
        have k2 : p * s * (1 - ε / 4) * r ≤ l * r := mul_le_mul_of_nonneg_right l3 (by positivity)
        have k3 : (1 + ε / 2) * w * (1 - ε / 4) ≤ r * (p * s) * (1 - ε / 4) :=
          mul_le_mul_of_nonneg_right k1 (by linarith)
        have k4 : w ≤ (1 + ε / 2) * w * (1 - ε / 4) := by
          have : 0 ≤ w * (ε / 4 * (1 - ε / 2)) :=
            mul_nonneg hw.le (mul_nonneg (by linarith) (by linarith))
          have e : (1 + ε / 2) * w * (1 - ε / 4) = w + w * (ε / 4 * (1 - ε / 2)) := by ring
          linarith
        have e : (r : ℝ) * (p * s) * (1 - ε / 4) = p * s * (1 - ε / 4) * r := by ring
        linarith
      · refine le_trans ?_ r1
        exact div_le_div₀ (by positivity) (by nlinarith) hps (by nlinarith)
      · refine le_trans ?_ l3
        nlinarith
      · have : 0 ≤ p * (r / q) := by positivity
        nlinarith
    obtain ⟨g, b1, b2, b3, b4⟩ := add_box hn a2 a1 a6 (fun u hu => by
      have := a5 u hu; exact ⟨this.1, this.2.1, this.2.2.1⟩) hbx
    refine ⟨g, Y + r + 1, b1, by omega, ?_, ?_, ?_, b4⟩
    · push_cast
      have : (r : ℝ) + 1 ≤ q * s := by nlinarith
      have e : (Y : ℝ) + q * s = q := by rw [hYs]; ring
      linarith
    · have e : Ar p q ((Y + r + 1 : ℤ) : ℝ) = Ar p q Y + p * s * (r + 1) - p * (r + 1) ^ 2 / (2 * q) := by
        push_cast
        rw [Ar, Ar, hs]; field_simp; ring
      rw [e]
      have k0 : 0 ≤ p * ((r : ℝ) + 1) ^ 2 / (2 * q) := by positivity
      have k1 : p * s * (r + 1) ≤ (1 + ε / 2) * w + 2 * (p * s) := by
        have := mul_le_mul_of_nonneg_left r2.le hps.le
        have e : p * s * ((1 + ε / 2) * w / (p * s) + 1) = (1 + ε / 2) * w + p * s := by field_simp
        rw [e] at this
        linarith
      have k2 : p * s ≤ p := by nlinarith
      nlinarith
    · intro u hu
      rw [vsF_append, List.mem_append] at hu
      rcases hu with hu | hu
      · obtain ⟨c1, c2, c3, c4⟩ := a5 u hu
        rw [b2 u hu]; exact ⟨c1, c2, by omega, c4⟩
      · obtain ⟨c1, c2, c3, c4⟩ := b3 u (by simpa using hu)
        refine ⟨c1, by omega, by omega, ?_⟩
        have d1 : ((g u).1 : ℝ) ≤ l + 1 := by exact_mod_cast c2
        have d2 : ((g u).2 : ℝ) ≤ Y + r := by exact_mod_cast c4
        have d3 : 1 / p * ((g u).1 : ℝ) ≤ 1 / p * (p * (s - r / q)) :=
          mul_le_mul_of_nonneg_left (d1.trans l1) (by positivity)
        have d4 : 1 / q * ((g u).2 : ℝ) ≤ 1 / q * (Y + r) :=
          mul_le_mul_of_nonneg_left d2 (by positivity)
        have e1 : 1 / p * (p * (s - r / q)) = s - r / q := by field_simp
        have e2 : 1 / q * ((Y : ℝ) + r) = 1 - s + r / q := by rw [hYs]; field_simp
        linarith

/-- 3.1 -/
theorem TriOK.of_stack {a : V} {p q ε η : ℝ} (need : Tr V → ℝ) (hp : 0 < p) (hq : 1 ≤ q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) {F : List (Tr V)}
    (hn : (a :: vsF F).Nodup)
    (hF : ∀ t ∈ F, 0 < need t ∧ 2 * p ≤ ε / 2 * need t ∧
        2 * need t / (p * q * η ^ 2) + 2 / (p * η) ≤ ε / 4 ∧
        ∀ l r : ℕ, need t ≤ l * r → need t / p ≤ r → r ≤ 2 * need t / (p * η) → η * p / 2 ≤ l →
          (l : ℝ) ≤ p → BoxOK t.root t.kids l r)
    (hA : p + (F.map fun t => (1 + ε) * need t).sum ≤ (1 - η ^ 2) * (p * q / 2)) :
    TriOK a F (1 / p) (1 / q) := by
  obtain ⟨f, Y, h1, _, _, _, h2, h3⟩ := stack need hp hq hε hε1 hη hη1 F hn hF hA
  exact ⟨f, h1, fun u hu => ⟨(h2 u hu).1, (h2 u hu).2.1, (h2 u hu).2.2.2⟩, h3⟩

end TreeDrawingArea
