import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! The conics Q(x, y) + b₁ x + b₂ y + b₃ = 0 in a finite plane, with Q without a zero. -/
namespace Kirk
variable {F : Type*} [Field F]

/-- the form Q(x, y) = x² - xy - c y² plus a linear part -/
def cq (c : F) (b : F × F × F) (x y : F) : F := x * x - x * y - c * (y * y) + b.1 * x + b.2.1 * y + b.2.2

def NoRoot (c : F) : Prop := ∀ a : F, a * a - a - c ≠ 0

theorem exists_noRoot [Finite F] : ∃ c : F, NoRoot c := by
  by_contra h
  unfold NoRoot at h; push Not at h
  have hs : Function.Surjective (fun a : F => a * a - a) := fun c => by obtain ⟨a, ha⟩ := h c; exact ⟨a, sub_eq_zero.mp ha⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  exact zero_ne_one (hi (show (0 : F) * 0 - 0 = 1 * 1 - 1 by ring))

theorem det_ne {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h12 : (x₁, y₁) ≠ (x₂, y₂)) (hy : ¬ (y₁ = y₂ ∧ y₁ = y₃))
    (hl : ∀ c d, ¬ (x₁ = c * y₁ + d ∧ x₂ = c * y₂ + d ∧ x₃ = c * y₃ + d)) :
    (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) ≠ 0 := by
  intro h
  by_cases h1 : y₁ = y₂
  · subst h1
    have h3 : y₃ - y₁ ≠ 0 := fun e => hy ⟨rfl, (sub_eq_zero.mp e).symm⟩
    have : (x₂ - x₁) * (y₃ - y₁) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact h12 (by rw [sub_eq_zero.mp h])
    · exact h3 h
  · have h2 : y₂ - y₁ ≠ 0 := fun e => h1 (sub_eq_zero.mp e).symm
    refine hl ((x₂ - x₁) / (y₂ - y₁)) (x₁ - (x₂ - x₁) / (y₂ - y₁) * y₁) ⟨by ring, by field_simp; ring, ?_⟩
    field_simp
    linear_combination -h

theorem conic_ex (c : F) {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h : (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) ≠ 0) :
    ∃ b, cq c b x₁ y₁ = 0 ∧ cq c b x₂ y₂ = 0 ∧ cq c b x₃ y₃ = 0 := by
  set d := (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) with hd
  set q : F → F → F := fun x y => x * x - x * y - c * (y * y) with hq
  set e₂ := q x₂ y₂ - q x₁ y₁ with he2
  set e₃ := q x₃ y₃ - q x₁ y₁ with he3
  set b₁ := -(e₂ * (y₃ - y₁) - e₃ * (y₂ - y₁)) / d with hb1
  set b₂ := -((x₂ - x₁) * e₃ - (x₃ - x₁) * e₂) / d with hb2
  have k1 : b₁ * d = -(e₂ * (y₃ - y₁) - e₃ * (y₂ - y₁)) := by rw [hb1]; field_simp
  have k2 : b₂ * d = -((x₂ - x₁) * e₃ - (x₃ - x₁) * e₂) := by rw [hb2]; field_simp
  refine ⟨(b₁, b₂, -(q x₁ y₁ + b₁ * x₁ + b₂ * y₁)), ?_, ?_, ?_⟩
  · simp only [cq, hq]; ring
  · apply mul_right_cancel₀ h
    have : cq c (b₁, b₂, -(q x₁ y₁ + b₁ * x₁ + b₂ * y₁)) x₂ y₂ = e₂ + b₁ * (x₂ - x₁) + b₂ * (y₂ - y₁) := by simp only [cq, he2, hq]; ring
    rw [this]; linear_combination (x₂ - x₁) * k1 + (y₂ - y₁) * k2 + e₂ * hd
  · apply mul_right_cancel₀ h
    have : cq c (b₁, b₂, -(q x₁ y₁ + b₁ * x₁ + b₂ * y₁)) x₃ y₃ = e₃ + b₁ * (x₃ - x₁) + b₂ * (y₃ - y₁) := by simp only [cq, he3, hq]; ring
    rw [this]; linear_combination (x₃ - x₁) * k1 + (y₃ - y₁) * k2 + e₃ * hd

theorem conic_un {c : F} {b b' : F × F × F} {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h : (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) ≠ 0)
    (h1 : cq c b x₁ y₁ = 0) (h2 : cq c b x₂ y₂ = 0) (h3 : cq c b x₃ y₃ = 0)
    (h1' : cq c b' x₁ y₁ = 0) (h2' : cq c b' x₂ y₂ = 0) (h3' : cq c b' x₃ y₃ = 0) : b = b' := by
  obtain ⟨p, q, r⟩ := b
  obtain ⟨p', q', r'⟩ := b'
  simp only [cq] at *
  have a1 : p - p' = 0 := by
    refine (mul_eq_zero.mp (?_ : (p - p') * _ = 0)).resolve_right h
    linear_combination (y₃ - y₁) * (h2 - h2' - h1 + h1') - (y₂ - y₁) * (h3 - h3' - h1 + h1')
  have a2 : q - q' = 0 := by
    refine (mul_eq_zero.mp (?_ : (q - q') * _ = 0)).resolve_right h
    linear_combination (x₂ - x₁) * (h3 - h3' - h1 + h1') - (x₃ - x₁) * (h2 - h2' - h1 + h1')
  have e1 := sub_eq_zero.mp a1
  have e2 := sub_eq_zero.mp a2
  subst e1; subst e2
  have : r = r' := by linear_combination h1 - h1'
  rw [this]

/-- three roots of a quadratic -/
theorem quad3 {a b c t₁ t₂ t₃ : F} (ha : a ≠ 0) (h1 : a * (t₁ * t₁) + b * t₁ + c = 0) (h2 : a * (t₂ * t₂) + b * t₂ + c = 0)
    (h3 : a * (t₃ * t₃) + b * t₃ + c = 0) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) : False := by
  have e1 : a * (t₁ + t₂) + b = 0 := by
    refine (mul_eq_zero.mp (?_ : (t₁ - t₂) * _ = 0)).resolve_left (sub_ne_zero.mpr h12)
    linear_combination h1 - h2
  have e2 : a * (t₁ + t₃) + b = 0 := by
    refine (mul_eq_zero.mp (?_ : (t₁ - t₃) * _ = 0)).resolve_left (sub_ne_zero.mpr h13)
    linear_combination h1 - h3
  have : a * (t₂ - t₃) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp this with h | h
  · exact ha h
  · exact h23 (sub_eq_zero.mp h)

theorem conic_layer {c : F} {b : F × F × F} {x₁ x₂ x₃ y : F} (h1 : cq c b x₁ y = 0) (h2 : cq c b x₂ y = 0) (h3 : cq c b x₃ y = 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : False := by
  simp only [cq] at *
  refine quad3 (a := 1) (b := b.1 - y) (c := -c * (y * y) + b.2.1 * y + b.2.2) one_ne_zero ?_ ?_ ?_ h12 h13 h23
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

theorem conic_line {c : F} (hc : NoRoot c) {b : F × F × F} {e d y₁ y₂ y₃ : F} (h1 : cq c b (e * y₁ + d) y₁ = 0) (h2 : cq c b (e * y₂ + d) y₂ = 0)
    (h3 : cq c b (e * y₃ + d) y₃ = 0) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  simp only [cq] at *
  refine quad3 (a := e * e - e - c) (b := 2 * e * d - d + b.1 * e + b.2.1) (c := d * d + b.1 * d + b.2.2) (hc e) ?_ ?_ ?_ h12 h13 h23
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

def conic (c : F) (b : F × F × F) : Set (F × F) := {q | cq c b q.1 q.2 = 0}

/-- a conic with two points has exactly one point more than the field -/
theorem conic_card [Finite F] {c : F} (hc : NoRoot c) {b : F × F × F} (h : ∃ q ∈ conic c b, ∃ q' ∈ conic c b, q ≠ q') :
    (conic c b).ncard = Nat.card F + 1 := by
  obtain ⟨⟨x₀, y₀⟩, hq, ⟨x₁, y₁⟩, hq', hne⟩ := h
  simp only [conic, Set.mem_ofPred_eq] at hq hq'
  set α := 2 * x₀ - y₀ + b.1 with hα
  set β := -x₀ - 2 * c * y₀ + b.2.1 with hβ
  have key : ∀ s t : F, cq c b (x₀ + s) (y₀ + t) = s * s - s * t - c * (t * t) + α * s + β * t := by
    intro s t
    have : cq c b (x₀ + s) (y₀ + t) = s * s - s * t - c * (t * t) + α * s + β * t + cq c b x₀ y₀ := by simp only [cq, hα, hβ]; ring
    rw [this, hq, add_zero]
  have hc0 : c ≠ 0 := fun e => hc 0 (by rw [e]; ring)
  have qz : ∀ s t : F, s * s - s * t - c * (t * t) = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    by_cases ht : t = 0
    · subst ht; exact ⟨by simpa using h, rfl⟩
    · exact absurd (by field_simp; linear_combination h) (hc (s / t))
  have hl : ¬ (α = 0 ∧ β = 0) := by
    rintro ⟨h1, h2⟩
    have := key (x₁ - x₀) (y₁ - y₀)
    rw [h1, h2, add_sub_cancel, add_sub_cancel, hq'] at this
    obtain ⟨a1, a2⟩ := qz (x₁ - x₀) (y₁ - y₀) (by linear_combination -this)
    exact hne (by rw [sub_eq_zero.mp a1, sub_eq_zero.mp a2])
  let φ : Option F → F × F := fun o => match o with
    | none => (x₀ - α, y₀)
    | some a => (x₀ - (α * a + β) / (a * a - a - c) * a, y₀ - (α * a + β) / (a * a - a - c))
  have inj : Function.Injective φ := by
    intro o o' h
    rcases o with _ | a <;> rcases o' with _ | a'
    · rfl
    · simp only [φ, Prod.mk.injEq] at h
      have h2 : (α * a' + β) / (a' * a' - a' - c) = 0 := by linear_combination h.2
      have h1 : α = 0 := by have := h.1; rw [h2] at this; linear_combination -this
      have h3 : α * a' + β = 0 := by rcases div_eq_zero_iff.mp h2 with h | h; exacts [h, absurd h (hc a')]
      exact absurd ⟨h1, by rw [h1] at h3; linear_combination h3⟩ hl
    · simp only [φ, Prod.mk.injEq] at h
      have h2 : (α * a + β) / (a * a - a - c) = 0 := by linear_combination -h.2
      have h1 : α = 0 := by have := h.1; rw [h2] at this; linear_combination this
      have h3 : α * a + β = 0 := by rcases div_eq_zero_iff.mp h2 with h | h; exacts [h, absurd h (hc a)]
      exact absurd ⟨h1, by rw [h1] at h3; linear_combination h3⟩ hl
    · simp only [φ, Prod.mk.injEq] at h
      have h2 : (α * a + β) / (a * a - a - c) = (α * a' + β) / (a' * a' - a' - c) := by linear_combination -h.2
      by_cases h0 : (α * a + β) / (a * a - a - c) = 0
      · have h0' := h2 ▸ h0
        have h3 : α * a + β = 0 := by rcases div_eq_zero_iff.mp h0 with h | h; exacts [h, absurd h (hc a)]
        have h3' : α * a' + β = 0 := by rcases div_eq_zero_iff.mp h0' with h | h; exacts [h, absurd h (hc a')]
        have h4 : α * (a - a') = 0 := by linear_combination h3 - h3'
        rcases mul_eq_zero.mp h4 with h | h
        · exact absurd ⟨h, by rw [h] at h3; linear_combination h3⟩ hl
        · rw [sub_eq_zero.mp h]
      · have h1 := h.1
        rw [← h2] at h1
        have : (α * a + β) / (a * a - a - c) * (a - a') = 0 := by linear_combination -h1
        rw [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0)]
  have rng : Set.range φ = conic c b := by
    ext ⟨x, y⟩
    simp only [Set.mem_range, conic, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨o, ho⟩
      rcases o with _ | a
      · simp only [φ, Prod.mk.injEq] at ho
        rw [← ho.1, ← ho.2]
        have := key (-α) 0
        rw [add_zero, ← sub_eq_add_neg] at this
        rw [this]; ring
      · simp only [φ, Prod.mk.injEq] at ho
        rw [← ho.1, ← ho.2]
        have := key (-((α * a + β) / (a * a - a - c) * a)) (-((α * a + β) / (a * a - a - c)))
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at this
        rw [this]
        have := hc a
        field_simp
        ring
    · intro h
      have h' := key (x - x₀) (y - y₀)
      rw [add_sub_cancel, add_sub_cancel, h] at h'
      by_cases hy : y = y₀
      · subst hy
        have h2 : (x - x₀) * (x - x₀ + α) = 0 := by linear_combination -h'
        rcases mul_eq_zero.mp h2 with h3 | h3
        · by_cases hα0 : α = 0
          · refine ⟨none, ?_⟩
            simp only [φ, Prod.mk.injEq, and_true]; rw [hα0]; linear_combination -h3
          · refine ⟨some (-β / α), ?_⟩
            have : α * (-β / α) + β = 0 := by field_simp; ring
            simp only [φ, this, Prod.mk.injEq, zero_div, zero_mul, sub_zero, and_true]; linear_combination -h3
        · refine ⟨none, ?_⟩
          simp only [φ, Prod.mk.injEq, and_true]; linear_combination -h3
      · have hy' : y - y₀ ≠ 0 := sub_ne_zero.mpr hy
        set a := (x - x₀) / (y - y₀) with ha
        have hx : x - x₀ = a * (y - y₀) := by rw [ha]; field_simp
        rw [hx] at h'
        have h2 : (y - y₀) * (a * a - a - c) + (α * a + β) = 0 := by
          refine (mul_eq_zero.mp (?_ : (y - y₀) * _ = 0)).resolve_left hy'
          linear_combination -h'
        have h3 : (α * a + β) / (a * a - a - c) = -(y - y₀) := by
          rw [div_eq_iff (hc a)]; linear_combination h2
        refine ⟨some a, ?_⟩
        simp only [φ, h3, Prod.mk.injEq]
        exact ⟨by linear_combination -hx, by ring⟩
  rw [← rng, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Finite.card_option]

end Kirk
