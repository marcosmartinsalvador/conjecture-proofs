import conjectures.queue_by_stack.TreeStack
import conjectures.queue_by_stack.Forced

/-!
# Assembly: `Core` implies that queue-number is not bounded by stack-number
-/

namespace QueueByStack.Assembly

open QueueByStack

/-- More queues are allowed. -/
theorem queue_mono {V : Type} (G : SimpleGraph V) (q : ℕ) (hQ : HasQueueLayout G q) :
    HasQueueLayout G (q + 1) := by
  obtain ⟨pos, col, hinj, hcol, hno⟩ := hQ
  exact ⟨pos, col, hinj, fun e he => Nat.lt_succ_of_lt (hcol e he), hno⟩

/-- More colours are allowed. -/
theorem constraints_mono {m K K' : ℕ} (hK : K ≤ K') {S : Fin (64 * m) → ZMod (2 ^ m)}
    {Y : ZMod (2 ^ m) → ℕ} {C : Fin (64 * m) → ZMod (2 ^ m) → Fin K}
    (h : Constraints m K S Y C) :
    Constraints m K' S Y (fun i x => Fin.castLE hK (C i x)) := by
  have hi := Fin.castLE_injective hK
  refine ⟨h.rank_injective, h.rank_lt, ?_, ?_, ?_⟩
  · intro i x x' hc hy
    exact h.increasing i x x' (hi hc) hy
  · intro i x x' hc
    rw [h.colour_of_image i x x' (hi hc)]
  · intro j hj
    refine (h.support j hj).trans ?_
    have := Nat.mul_le_mul_left 2 hK
    exact Nat.mul_le_mul_right _ this

/-- The arithmetic: the number of colours is polynomial in `m`. -/
theorem colours_poly (q' : ℕ) : ∃ c m₁ : ℕ, ∀ m, m₁ ≤ m →
    (2 * q') ^ (2 * Nat.clog 2 (65 * m) + 1) + 1 ≤ m ^ c := by
  obtain ⟨e, he⟩ : ∃ e, 2 * q' ≤ 2 ^ e := ⟨2 * q', (Nat.lt_two_pow_self).le⟩
  refine ⟨2 * e + 2, 2 ^ e * 130 ^ (2 * e) + 2, fun m hm => ?_⟩
  set h := Nat.clog 2 (65 * m) with hh
  have hm2 : 2 ≤ m := by omega
  have h2h : 2 ^ h ≤ 130 * m := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · rw [h0]; omega
    · have := Nat.pow_pred_clog_lt_self 2 (x := 65 * m) (by omega)
      rw [← hh] at this
      have : 2 ^ h = 2 * 2 ^ h.pred := by
        rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hpos).symm
      omega
  have hA : 2 ^ e * 130 ^ (2 * e) ≤ m := by omega
  have step1 : (2 * q') ^ (2 * h + 1) ≤ (2 ^ e) ^ (2 * h + 1) :=
    Nat.pow_le_pow_left he _
  have step2 : (2 ^ e) ^ (2 * h + 1) = 2 ^ e * (2 ^ h) ^ (2 * e) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have step3 : (2 ^ h) ^ (2 * e) ≤ (130 * m) ^ (2 * e) := Nat.pow_le_pow_left h2h _
  have step4 : 2 ^ e * (130 * m) ^ (2 * e) = (2 ^ e * 130 ^ (2 * e)) * m ^ (2 * e) := by
    rw [mul_pow]; ring
  have step5 : (2 ^ e * 130 ^ (2 * e)) * m ^ (2 * e) ≤ m * m ^ (2 * e) :=
    Nat.mul_le_mul_right _ hA
  have hpos : 1 ≤ m ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have step6 : m ^ (2 * e + 2) = m * m ^ (2 * e + 1) := by ring
  have step7 : m * m ^ (2 * e) = m ^ (2 * e + 1) := by ring
  have : 2 * m ^ (2 * e + 1) ≤ m * m ^ (2 * e + 1) := Nat.mul_le_mul_right _ hm2
  calc (2 * q') ^ (2 * h + 1) + 1 ≤ m ^ (2 * e + 1) + 1 := by
        have := Nat.mul_le_mul_left (2 ^ e) step3
        omega
    _ ≤ m ^ (2 * e + 2) := by omega

/-- The leaves. -/
theorem exists_leaf (m : ℕ) : ∃ leaf : Page m → List Bool,
    (∀ p, (leaf p).length = Nat.clog 2 (65 * m)) ∧ Function.Injective leaf := by
  have hcard : Fintype.card (Page m) ≤ Fintype.card (Fin (Nat.clog 2 (65 * m)) → Bool) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    have := Nat.le_pow_clog (b := 2) (by norm_num) (65 * m)
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun p => List.ofFn (f p), fun p => List.length_ofFn,
    fun p p' hp => f.injective (List.ofFn_injective hp)⟩

noncomputable instance tvertFintype (h m : ℕ) : Fintype (TVert h (Base m)) := by
  haveI : Finite {ν : List Bool // ν.length ≤ h} :=
    (List.finite_length_le Bool h).to_subtype
  haveI : Fintype {ν : List Bool // ν.length ≤ h} := Fintype.ofFinite _
  infer_instance


theorem basePos_inl (m : ℕ) (x : ZMod (2 ^ m)) : basePos m (Sum.inl x) = x.val := rfl

theorem basePos_inr (m : ℕ) (j : Fin m) (w : Fin (2 ^ (j.val + 1))) :
    basePos m (Sum.inr ⟨j, w⟩) = 2 ^ m + (2 ^ (j.val + 1) - 2) + (2 ^ (j.val + 1) - 1 - w.val) :=
  rfl

theorem val_lt (m : ℕ) (x : ZMod (2 ^ m)) : x.val < 2 ^ m := ZMod.val_lt x

theorem level_bounds (m : ℕ) (j : Fin m) :
    2 ≤ 2 ^ (j.val + 1) ∧ 2 * 2 ^ (j.val + 1) ≤ 2 ^ m * 2 := by
  constructor
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j.val + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [mul_comm, ← pow_succ, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem basePos_lt (m : ℕ) (b : Base m) : basePos m b < 3 * 2 ^ m := by
  rcases b with x | ⟨j, w⟩
  · rw [basePos_inl]; have := val_lt m x; omega
  · rw [basePos_inr]
    have := level_bounds m j
    have := w.isLt
    omega

theorem basePos_injective (m : ℕ) : Function.Injective (basePos m) := by
  intro a b hab
  rcases a with x | ⟨j, w⟩ <;> rcases b with y | ⟨j', w'⟩
  · exact congrArg _ (ZMod.val_injective _ hab)
  · rw [basePos_inl, basePos_inr] at hab; have := val_lt m x; omega
  · rw [basePos_inl, basePos_inr] at hab; have := val_lt m y; omega
  · rw [basePos_inr, basePos_inr] at hab
    have hw := w.isLt
    have hw' := w'.isLt
    have hjj : j = j' := by
      rcases lt_trichotomy j.val j'.val with hl | hl | hl
      · exfalso
        have : 2 * 2 ^ (j.val + 1) ≤ 2 ^ (j'.val + 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · exact Fin.ext hl
      · exfalso
        have : 2 * 2 ^ (j'.val + 1) ≤ 2 ^ (j.val + 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    subst hjj
    have : w = w' := Fin.ext (by omega)
    subst this
    rfl

/-- Reflection edges in terms of values. -/
theorem refl_val {m : ℕ} (s x y : ZMod (2 ^ m)) (h : y = s - x) :
    x.val + y.val = s.val ∨ x.val + y.val = s.val + 2 ^ m := by
  have h1 : x + y = s := by rw [h]; ring
  have h2 : (x + y).val = s.val := by rw [h1]
  rw [ZMod.val_add] at h2
  have := val_lt m x
  have := val_lt m y
  have := val_lt m s
  rcases lt_or_ge (x.val + y.val) (2 ^ m) with hl | hl
  · left; rw [Nat.mod_eq_of_lt hl] at h2; exact h2
  · right
    rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at h2
    omega

theorem refl_edge {m : ℕ} (S : Fin (64 * m) → ZMod (2 ^ m)) (i : Fin (64 * m)) (u v : Base m)
    (h : pageRel m S (Sum.inl i) u v ∨ pageRel m S (Sum.inl i) v u) :
    ∃ x y : ZMod (2 ^ m), u = Sum.inl x ∧ v = Sum.inl y ∧
      (x.val + y.val = (S i).val ∨ x.val + y.val = (S i).val + 2 ^ m) := by
  rcases u with x | _ <;> rcases v with y | _ <;> simp [pageRel] at h
  refine ⟨x, y, rfl, rfl, ?_⟩
  rcases h with h | h
  · exact refl_val _ _ _ h
  · have := refl_val _ _ _ h; omega

theorem level_edge {m : ℕ} (S : Fin (64 * m) → ZMod (2 ^ m)) (j : Fin m) (u v : Base m)
    (h : pageRel m S (Sum.inr j) u v) :
    ∃ (x : ZMod (2 ^ m)) (w : Fin (2 ^ (j.val + 1))), u = Sum.inl x ∧ v = Sum.inr ⟨j, w⟩ ∧
      w.val = x.val / 2 ^ (m - (j.val + 1)) := by
  rcases u with x | _ <;> rcases v with _ | ⟨j', w⟩ <;> simp [pageRel] at h
  obtain ⟨rfl, hw⟩ := h
  exact ⟨x, w, rfl, rfl, hw⟩

theorem pages_noncrossing (m : ℕ) (S : Fin (64 * m) → ZMod (2 ^ m)) :
    ∀ p a b c d, (pageRel m S p a b ∨ pageRel m S p b a) →
      (pageRel m S p c d ∨ pageRel m S p d c) →
      ¬ (basePos m a < basePos m c ∧ basePos m c < basePos m b ∧
        basePos m b < basePos m d) := by
  intro p a b c d hab hcd
  rcases p with i | j
  · obtain ⟨x, y, rfl, rfl, hxy⟩ := refl_edge S i a b hab
    obtain ⟨z, t, rfl, rfl, hzt⟩ := refl_edge S i c d hcd
    simp only [basePos_inl]
    have := val_lt m x
    have := val_lt m y
    have := val_lt m z
    have := val_lt m t
    have := val_lt m (S i)
    omega
  · have hpt : ∀ (x : ZMod (2 ^ m)) (w : Fin (2 ^ (j.val + 1))),
        basePos m (Sum.inl x) < basePos m (Sum.inr ⟨j, w⟩) := by
      intro x w; rw [basePos_inl, basePos_inr]; have := val_lt m x; omega
    rintro ⟨h1, h2, h3⟩
    rcases hab with hab | hab <;> rcases hcd with hcd | hcd
    · obtain ⟨x, w, rfl, rfl, hw⟩ := level_edge S j a b hab
      obtain ⟨y, w', rfl, rfl, hw'⟩ := level_edge S j c d hcd
      rw [basePos_inl, basePos_inl] at h1
      rw [basePos_inr, basePos_inr] at h3
      have : x.val / 2 ^ (m - (j.val + 1)) ≤ y.val / 2 ^ (m - (j.val + 1)) :=
        Nat.div_le_div_right h1.le
      omega
    · obtain ⟨y, w', rfl, rfl, _⟩ := level_edge S j d c hcd
      obtain ⟨x, w, rfl, rfl, _⟩ := level_edge S j a b hab
      have := hpt y w'
      have := hpt y w
      omega
    · obtain ⟨x, w, rfl, rfl, _⟩ := level_edge S j b a hab
      have := hpt x w
      omega
    · obtain ⟨x, w, rfl, rfl, _⟩ := level_edge S j b a hab
      have := hpt x w
      omega

end QueueByStack.Assembly

/-- The graph half: the statement `Core` about orderings implies that queue-number is not
bounded by stack-number. -/
theorem QueueByStack.noBound_of_core : QueueByStack.Core → QueueByStack.NoBound := by
  intro hcore q
  obtain ⟨c, m₁, hc⟩ := QueueByStack.Assembly.colours_poly (q + 1)
  obtain ⟨m₀, hm₀⟩ := hcore c
  set m := max m₀ m₁ with hmdef
  obtain ⟨S, hS⟩ := hm₀ m (le_max_left _ _)
  set h := Nat.clog 2 (65 * m) with hh
  obtain ⟨leaf, hlen, hinj⟩ := QueueByStack.Assembly.exists_leaf m
  refine ⟨QueueByStack.TVert h (QueueByStack.Base m),
    QueueByStack.Assembly.tvertFintype h m,
    QueueByStack.treeGraph h (QueueByStack.pageRel m S) leaf, ?_, ?_⟩
  · exact QueueByStack.treeGraph_hasStackLayout h (QueueByStack.pageRel m S) leaf hlen hinj
      (QueueByStack.basePos m) (QueueByStack.Assembly.basePos_injective m) (3 * 2 ^ m)
      (QueueByStack.Assembly.basePos_lt m) (QueueByStack.Assembly.pages_noncrossing m S)
  · intro hQ
    have hQ' := QueueByStack.Assembly.queue_mono _ q hQ
    obtain ⟨Y, C, hYC⟩ :=
      QueueByStack.constraints_of_queueLayout m (q + 1) h (Nat.succ_pos q) S leaf hlen hQ'
    have hK := hc m (le_max_right _ _)
    exact hS Y _ (QueueByStack.Assembly.constraints_mono hK hYC)
