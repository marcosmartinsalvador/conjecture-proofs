import Mathlib

/-!
# Rearranging finitely many points of the plane by single raises
-/

namespace StanleyLmn

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- valid configuration of points `(a o, b o)` -/
structure Vl (B : ℕ) (a b : ι → ℕ) : Prop where
  le : ∀ o, a o ≤ b o
  bd : ∀ o, b o ≤ B
  inj : ∀ o o', a o = a o' → b o = b o' → o = o'

/-- `G` is inherited from a configuration in which one point is raised by one -/
def Rls (B : ℕ) (G : (ι → ℕ) → (ι → ℕ) → Prop) : Prop :=
  (∀ a b o, Vl B a b → Vl B (Function.update a o (a o + 1)) b → G (Function.update a o (a o + 1)) b → G a b) ∧
  ∀ a b o, Vl B a b → Vl B a (Function.update b o (b o + 1)) → G a (Function.update b o (b o + 1)) → G a b

theorem vl_updb {B : ℕ} {a b : ι → ℕ} (h : Vl B a b) (o : ι) (t : ℕ) (h1 : a o ≤ t) (h2 : t ≤ B)
    (h3 : ∀ o', o' ≠ o → a o' = a o → b o' ≠ t) : Vl B a (Function.update b o t) := by
  have e : ∀ o', o' ≠ o → Function.update b o t o' = b o' := fun o' h => Function.update_of_ne h _ _
  have e0 : Function.update b o t o = t := Function.update_self _ _ _
  refine ⟨fun x => ?_, fun x => ?_, fun x y hx hy => ?_⟩
  · by_cases hx : x = o
    · rw [hx, e0]; exact h1
    · rw [e x hx]; exact h.le x
  · by_cases hx : x = o
    · rw [hx, e0]; exact h2
    · rw [e x hx]; exact h.bd x
  · by_cases h4 : x = o <;> by_cases h5 : y = o
    · rw [h4, h5]
    · rw [h4, e0, e y h5] at hy; rw [h4] at hx; exact absurd hy.symm (h3 y h5 hx.symm)
    · rw [h5, e0, e x h4] at hy; rw [h5] at hx; exact absurd hy (h3 x h4 hx)
    · rw [e x h4, e y h5] at hy; exact h.inj x y hx hy

theorem vl_upda {B : ℕ} {a b : ι → ℕ} (h : Vl B a b) (o : ι) (t : ℕ) (h1 : t ≤ b o)
    (h3 : ∀ o', o' ≠ o → b o' = b o → a o' ≠ t) : Vl B (Function.update a o t) b := by
  have e : ∀ o', o' ≠ o → Function.update a o t o' = a o' := fun o' h => Function.update_of_ne h _ _
  have e0 : Function.update a o t o = t := Function.update_self _ _ _
  refine ⟨fun x => ?_, h.bd, fun x y hx hy => ?_⟩
  · by_cases hx : x = o
    · rw [hx, e0]; exact h1
    · rw [e x hx]; exact h.le x
  · by_cases h4 : x = o <;> by_cases h5 : y = o
    · rw [h4, h5]
    · rw [h4, e0, e y h5] at hx; rw [h4] at hy; exact absurd hx.symm (h3 y h5 hy.symm)
    · rw [h5, e0, e x h4] at hx; rw [h5] at hy; exact absurd hx (h3 x h4 hy)
    · rw [e x h4, e y h5] at hx; exact h.inj x y hx hy

variable {B : ℕ} {G : (ι → ℕ) → (ι → ℕ) → Prop}

theorem raise_b (hG : Rls B G) (T : ℕ) : ∀ (a b : ι → ℕ) (o : ι), Vl B a b → b o + T ≤ B →
    (∀ o', o' ≠ o → a o' = a o → ∀ t, 1 ≤ t → t ≤ T → b o' ≠ b o + t) →
    G a (Function.update b o (b o + T)) → G a b := by
  induction T with
  | zero =>
    intro a b o _ _ _ h
    rwa [Nat.add_zero, Function.update_eq_self] at h
  | succ T ih =>
    intro a b o hV hB hfr h
    have hV' : Vl B a (Function.update b o (b o + 1)) :=
      vl_updb hV o _ ((hV.le o).trans (Nat.le_succ _)) (by omega) fun o' h1 h2 => hfr o' h1 h2 1 le_rfl (by omega)
    refine hG.2 a b o hV hV' (ih a _ o hV' ?_ ?_ ?_)
    · rw [Function.update_self]; omega
    · intro o' h1 h2 t h3 h4
      rw [Function.update_self, Function.update_of_ne h1]
      have := hfr o' h1 h2 (t + 1) (by omega) (by omega)
      omega
    · rw [Function.update_self, Function.update_idem]
      rwa [show b o + 1 + T = b o + (T + 1) by ring]

theorem raise_a (hG : Rls B G) (T : ℕ) : ∀ (a b : ι → ℕ) (o : ι), Vl B a b → a o + T ≤ b o →
    (∀ o', o' ≠ o → b o' = b o → ∀ t, 1 ≤ t → t ≤ T → a o' ≠ a o + t) →
    G (Function.update a o (a o + T)) b → G a b := by
  induction T with
  | zero =>
    intro a b o _ _ _ h
    rwa [Nat.add_zero, Function.update_eq_self] at h
  | succ T ih =>
    intro a b o hV hB hfr h
    have hV' : Vl B (Function.update a o (a o + 1)) b :=
      vl_upda hV o _ (by omega) fun o' h1 h2 => hfr o' h1 h2 1 le_rfl (by omega)
    refine hG.1 a b o hV hV' (ih _ b o hV' ?_ ?_ ?_)
    · rw [Function.update_self]; omega
    · intro o' h1 h2 t h3 h4
      rw [Function.update_self, Function.update_of_ne h1]
      have := hfr o' h1 h2 (t + 1) (by omega) (by omega)
      omega
    · rw [Function.update_self, Function.update_idem]
      rwa [show a o + 1 + T = a o + (T + 1) by ring]

variable [Fintype ι]

/-- all second coordinates raised, the order inside each column kept -/
theorem phase_b (hG : Rls B G) {a b β : ι → ℕ} (hV : Vl B a b) (h1 : ∀ o, b o ≤ β o) (h2 : ∀ o, β o ≤ B)
    (h3 : ∀ o o', a o = a o' → b o < b o' → β o < β o') (h : G a β) : G a b := by
  have hne : ∀ o o', o ≠ o' → a o = a o' → β o ≠ β o' := by
    intro o o' ho ha hh
    rcases lt_trichotomy (b o) (b o') with h4 | h4 | h4
    · exact absurd hh (h3 _ _ ha h4).ne
    · exact ho (hV.inj _ _ ha h4)
    · exact absurd hh (h3 _ _ ha.symm h4).ne'
  have key : ∀ s : Finset ι, (∀ x ∈ s, ∀ y, y ∉ s → β x ≤ β y) → G a fun o => if o ∈ s then b o else β o := by
    intro s
    refine Finset.induction_on_max_value β s ?_ ?_
    · intro _; simpa using h
    · intro o s hos hmax ih hcl
      have ih' := ih (by
        intro x hx y hy
        by_cases hyo : y = o
        · rw [hyo]; exact hmax x hx
        · exact hcl x (mem_insert_of_mem hx) y (by simp [hyo, hy]))
      set b' : ι → ℕ := fun x => if x ∈ insert o s then b x else β x with hb'
      have e0 : b' o = b o := by simp [hb']
      have hV' : Vl B a b' := by
        refine ⟨fun x => ?_, fun x => ?_, fun x y hx hy => ?_⟩
        · simp only [hb']; split_ifs
          · exact hV.le x
          · exact (hV.le x).trans (h1 x)
        · simp only [hb']; split_ifs
          · exact hV.bd x
          · exact h2 x
        · by_contra hxy
          simp only [hb'] at hy
          split_ifs at hy with h4 h5 h5
          · exact hxy (hV.inj x y hx hy)
          · have := hcl x h4 y h5
            have h6 := hne x y hxy hx
            have h7 := h1 x
            omega
          · have := hcl y h5 x h4
            have h6 := hne x y hxy hx
            have h7 := h1 y
            omega
          · exact hne x y hxy hx hy
      refine raise_b hG (β o - b o) a b' o hV' ?_ ?_ ?_
      · rw [e0]; have := h1 o; have := h2 o; omega
      · intro x hx hax t ht1 ht2
        rw [e0]
        simp only [hb']
        split_ifs with h4
        · have h5 : x ∈ s := (mem_insert.1 h4).resolve_left hx
          have h6 := hmax x h5
          intro hh
          have := h3 o x hax.symm (by omega)
          omega
        · have h5 := hcl o (mem_insert_self _ _) x h4
          have h6 := hne x o hx hax
          omega
      · have e1 : Function.update b' o (b' o + (β o - b o)) = fun x => if x ∈ s then b x else β x := by
          funext x
          by_cases hx : x = o
          · rw [hx, Function.update_self, e0]
            have := h1 o
            simp only [hos, ite_false]; omega
          · rw [Function.update_of_ne hx]
            simp [hb', hx]
        rw [e1]; exact ih'
  have := key univ (fun _ _ y hy => absurd (mem_univ y) hy)
  simpa using this

/-- all first coordinates raised, when the second ones are different -/
theorem phase_a (hG : Rls B G) {a b α : ι → ℕ} (hV : Vl B a b) (h1 : ∀ o, a o ≤ α o) (h2 : ∀ o, α o ≤ b o)
    (h3 : Function.Injective b) (h : G α b) : G a b := by
  have key : ∀ s : Finset ι, G (fun o => if o ∈ s then a o else α o) b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert o s hos ih =>
      set a' : ι → ℕ := fun x => if x ∈ insert o s then a x else α x with ha'
      have e0 : a' o = a o := by simp [ha']
      have hV' : Vl B a' b := by
        refine ⟨fun x => ?_, hV.bd, fun x y _ hy => h3 hy⟩
        simp only [ha']; split_ifs
        · exact hV.le x
        · exact h2 x
      refine raise_a hG (α o - a o) a' b o hV' ?_ (fun x hx hb => absurd (h3 hb) hx) ?_
      · rw [e0]; have := h1 o; have := h2 o; omega
      · have e1 : Function.update a' o (a' o + (α o - a o)) = fun x => if x ∈ s then a x else α x := by
          funext x
          by_cases hx : x = o
          · rw [hx, Function.update_self, e0]
            have := h1 o
            simp only [hos, ite_false]; omega
          · rw [Function.update_of_ne hx]
            simp [ha', hx]
        rw [e1]; exact ih
  simpa using key univ

/-- **The program.** From any configuration in the box `L` one reaches by raises a configuration with
three given points at `z`, `z + e₁`, `z + e₀`, the others lower. -/
theorem program (L : ℕ) {o1 o2 o3 : ι} (h12 : o1 ≠ o2) (h13 : o1 ≠ o3) (h23 : o2 ≠ o3) :
    ∃ E, ∀ B ≥ E, ∀ a b : ι → ℕ, Vl L a b → ∃ (a' b' : ι → ℕ) (z r : ℕ), z + 1 ≤ r ∧ r + 1 ≤ E ∧
      Vl E a' b' ∧ a' o1 = z ∧ b' o1 = r ∧ a' o2 = z ∧ b' o2 = r + 1 ∧ a' o3 = z + 1 ∧ b' o3 = r ∧
      (∀ o, o ≠ o1 → o ≠ o2 → o ≠ o3 → b' o < r) ∧
      ∀ G : (ι → ℕ) → (ι → ℕ) → Prop, Rls B G → G a' b' → G a b := by
  classical
  set q := Fintype.card ι with hq
  let idx : ι → ℕ := fun o => (Fintype.equivFin ι o).val
  have idx_lt : ∀ o, idx o < q := fun o => (Fintype.equivFin ι o).isLt
  have idx_inj : Function.Injective idx := fun x y h => (Fintype.equivFin ι).injective (Fin.ext h)
  set K := L + 3 + q with hK
  set r := K + q * L + q + 1 with hr
  refine ⟨r + 1, fun B hB a b hV => ?_⟩
  let α : ι → ℕ := fun o => if o = o2 then L else if o = o1 then L + 1 else if o = o3 then L + 2 else L + 3 + idx o
  let β : ι → ℕ := fun o => K + q * b o + idx o
  let γ : ι → ℕ := fun o => if o = o2 then r + 1 else if o = o1 then r else if o = o3 then r else β o
  have α1 : α o1 = L + 1 := by simp [α, h12]
  have α2 : α o2 = L := by simp [α]
  have α3 : α o3 = L + 2 := by simp [α, h23.symm, h13.symm]
  have αo : ∀ o, o ≠ o1 → o ≠ o2 → o ≠ o3 → α o = L + 3 + idx o := fun o h1 h2 h3 => by simp [α, h1, h2, h3]
  have γ1 : γ o1 = r := by simp [γ, h12]
  have γ2 : γ o2 = r + 1 := by simp [γ]
  have γ3 : γ o3 = r := by simp [γ, h23.symm, h13.symm]
  have γo : ∀ o, o ≠ o1 → o ≠ o2 → o ≠ o3 → γ o = β o := fun o h1 h2 h3 => by simp [γ, h1, h2, h3]
  have hα : ∀ o, L ≤ α o ∧ α o ≤ K := by
    intro o
    have := idx_lt o
    simp only [α]; split_ifs <;> omega
  have hβ : ∀ o, K ≤ β o ∧ β o < r := by
    intro o
    have h1 := idx_lt o
    have h2 : q * b o ≤ q * L := Nat.mul_le_mul_left _ (hV.bd o)
    have h3 : β o = K + q * b o + idx o := rfl
    omega
  have hβi : Function.Injective β := by
    intro x y hxy
    have h1 : q * b x + idx x = q * b y + idx y := by
      have h3 : β x = K + q * b x + idx x := rfl
      have h4 : β y = K + q * b y + idx y := rfl
      omega
    apply idx_inj
    have h2 := congrArg (· % q) h1
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (idx_lt _)] using h2
  have hαi : Function.Injective α := by
    intro x y hxy
    by_contra hne
    simp only [α] at hxy
    split_ifs at hxy <;> first | omega | (subst_vars; exact hne rfl) | exact hne (idx_inj (by omega))
  have hγ : ∀ o, β o ≤ γ o ∧ γ o ≤ r + 1 := by
    intro o
    have := hβ o
    simp only [γ]; split_ifs <;> omega
  have hle : L ≤ K := by omega
  have V1 : Vl B a β := ⟨fun o => ((hV.le o).trans (hV.bd o)).trans (hle.trans (hβ o).1),
    fun o => by have := hβ o; omega, fun x y _ h => hβi h⟩
  have V2 : Vl B α β := ⟨fun o => (hα o).2.trans (hβ o).1, fun o => by have := hβ o; omega,
    fun x y _ h => hβi h⟩
  have V3 : Vl B α γ := ⟨fun o => ((hα o).2.trans (hβ o).1).trans (hγ o).1,
    fun o => by have := hγ o; omega, fun x y h _ => hαi h⟩
  have V3' : Vl (r + 1) α γ := ⟨V3.le, fun o => (hγ o).2, V3.inj⟩
  have hbr : ∀ o, o ≠ o1 → o ≠ o2 → o ≠ o3 → γ o < r := fun o h1 h2 h3 => by
    rw [γo o h1 h2 h3]; exact (hβ o).2
  have hfree : ∀ o', o' ≠ o2 → γ o' = γ o2 → α o' ≠ L + 1 := by
    intro o' h1 h2
    rw [γ2] at h2
    by_cases h3 : o' = o1
    · rw [h3, γ1] at h2; omega
    · by_cases h4 : o' = o3
      · rw [h4, γ3] at h2; omega
      · have := hbr o' h3 h1 h4; omega
  refine ⟨Function.update α o2 (L + 1), γ, L + 1, r, by omega, le_rfl,
    vl_upda V3' o2 (L + 1) (by rw [γ2]; omega) hfree, ?_, γ1, Function.update_self _ _ _, γ2, ?_, γ3, hbr, ?_⟩
  · rw [Function.update_of_ne h12, α1]
  · rw [Function.update_of_ne h23.symm, α3]
  intro G hG hgate
  have hVB : Vl B a b := ⟨hV.le, fun o => (hV.bd o).trans (by omega), hV.inj⟩
  refine phase_b hG hVB (β := β) (fun o => (hV.bd o).trans (hle.trans (hβ o).1)) V1.bd ?_ ?_
  · intro x y _ hxy
    have h1 := idx_lt x
    have h2 : q * (b x + 1) ≤ q * b y := Nat.mul_le_mul_left _ hxy
    have h3 : β x = K + q * b x + idx x := rfl
    have h4 : β y = K + q * b y + idx y := rfl
    rw [Nat.mul_add] at h2; omega
  refine phase_a hG V1 (α := α) (fun o => ((hV.le o).trans (hV.bd o)).trans (hα o).1) V2.le hβi ?_
  refine phase_b hG V2 (β := γ) (fun o => (hγ o).1) V3.bd (fun x y h1 h2 => ?_) ?_
  · rw [hαi h1] at h2; exact absurd h2 (lt_irrefl _)
  refine raise_a hG 1 α γ o2 V3 (by rw [α2, γ2]; omega) (fun o' h1 h2 t h3 h4 => ?_) ?_
  · have : t = 1 := by omega
    rw [this, α2]; exact hfree o' h1 h2
  · rw [α2]; exact hgate

end StanleyLmn
