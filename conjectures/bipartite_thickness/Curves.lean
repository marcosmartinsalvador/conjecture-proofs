import conjectures.bipartite_thickness.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BT
noncomputable section

def between (a b x : ℝ) := a < x ∧ x < b ∨ b < x ∧ x < a

def bend (a b x : ℝ) := (x-a)*(b-x)

def height (a b x : ℝ) (p : Bool) := if p then bend a b x else -bend a b x

def along (a b t : ℝ) := a + t*(b-a)

/-- Opposite pages are drawn by parabolic arcs above and below the axis. -/
def curve (a b : ℝ) (p : Bool) (t : ℝ) : Point :=
  (along a b t, height a b (along a b t) p)

variable {a b c d t u x : ℝ} {p q : Bool}

theorem continuous_curve : Continuous (curve a b p) := by
  have h : Continuous (along a b) := continuous_const.add (continuous_id.mul continuous_const)
  have f : Continuous (fun t => bend a b (along a b t)) :=
    (h.sub continuous_const).mul (continuous_const.sub h)
  cases p
  · exact h.prodMk f.neg
  · exact h.prodMk f

theorem curve_inj (hne : a ≠ b) : Function.Injective (curve a b p) := by
  intro t u he
  have h : a + t*(b-a) = a + u*(b-a) := congrArg Prod.fst he
  exact mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) (add_left_cancel h)

theorem along_between (hne : a ≠ b) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    between a b (along a b t) := by
  obtain ⟨hl,hu⟩ := ht
  unfold along
  rcases lt_or_gt_of_ne hne with e|e
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

theorem bend_pos (h : between a b x) : 0 < bend a b x := by
  unfold bend
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem curve_off (hne : a ≠ b) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    curve a b p t ≠ (x,0) := by
  intro e
  have h : height a b (along a b t) p = 0 := congrArg Prod.snd e
  have := bend_pos (along_between hne ht)
  unfold height at h
  split at h <;> linarith

theorem bend_order (ha : a ≤ c) (hb : d ≤ b) (hc : c < x) (hd : x < d)
    (e : bend a b x = bend c d x) : a = c ∧ b = d := by
  have eq : (c-a)*(b-x) + (x-c)*(b-d) = 0 := by unfold bend at e; linarith
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hd.le.trans hb))
  have h2 := mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hb)
  constructor
  · by_contra! h
    have := mul_pos (sub_pos.mpr (lt_of_le_of_ne ha h)) (sub_pos.mpr (hd.trans_le hb))
    linarith
  · by_contra! h
    have := mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_of_le_of_ne hb (Ne.symm h)))
    linarith

theorem bend_sort (a b x : ℝ) : bend (min a b) (max a b) x = bend a b x := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]; unfold bend; ring

theorem nested (h1 : between a b x) (h2 : between c d x)
    (nc : a = c ∨ b = d ∨ (between a b c ↔ between a b d)) :
    (min a b ≤ min c d ∧ max c d ≤ max a b) ∨
    (min c d ≤ min a b ∧ max a b ≤ max c d) := by
  unfold between at *
  simp only [le_min_iff, max_le_iff, min_le_iff, le_max_iff]
  grind

theorem bend_unique (h1 : between a b x) (h2 : between c d x)
    (nc : a = c ∨ b = d ∨ (between a b c ↔ between a b d))
    (ne : a ≠ d) (eq : bend a b x = bend c d x) : a = c ∧ b = d := by
  have eq' : bend (min a b) (max a b) x = bend (min c d) (max c d) x := by
    rwa [bend_sort,bend_sort]
  have sort : min a b = min c d ∧ max a b = max c d := by
    rcases nested h1 h2 nc with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact bend_order hl hr (by rw [min_lt_iff]; unfold between at h2; grind)
        (by rw [lt_max_iff]; unfold between at h2; grind) eq'
    · obtain ⟨e,f⟩ := bend_order hl hr (by rw [min_lt_iff]; unfold between at h1; grind)
        (by rw [lt_max_iff]; unfold between at h1; grind) eq'.symm
      exact ⟨e.symm,f.symm⟩
  rcases le_total a b with h|h <;> rcases le_total c d with g|g <;>
    simp [h,g] at sort <;> grind

theorem curve_meet (hab : a ≠ b) (hcd : c ≠ d) (had : a ≠ d)
    (nc : p = q → a = c ∨ b = d ∨ (between a b c ↔ between a b d))
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (he : curve a b p t = curve c d q u) : a = c ∧ b = d := by
  have ex : along a b t = along c d u := congrArg Prod.fst he
  have ey : height a b (along a b t) p = height c d (along c d u) q := congrArg Prod.snd he
  have h1 := along_between hab ht
  have h2 := along_between hcd hu
  rw [← ex] at ey h2
  have ha := bend_pos h1
  have hc := bend_pos h2
  cases p <;> cases q <;> simp [height] at ey
  · exact bend_unique h1 h2 (nc rfl) had ey
  · linarith
  · linarith
  · exact bend_unique h1 h2 (nc rfl) had ey

end
end BT
