import conjectures.tree_drawing_area.Stack

/-! Section 4 of PROOF.md, combinatorial part: putting children into triangles one after the other,
and refining a list of triangles. -/

namespace TreeDrawingArea

variable {V : Type*}

/-- the sum of `f` over a forest -/
noncomputable def sm (f : Tr V → ℝ) (F : List (Tr V)) : ℝ := (F.map f).sum

@[simp] theorem sm_nil (f : Tr V → ℝ) : sm f [] = 0 := by simp [sm]
@[simp] theorem sm_cons (f : Tr V → ℝ) (t F) : sm f (t :: F) = f t + sm f F := by simp [sm]
@[simp] theorem sm_append (f : Tr V → ℝ) (F F') : sm f (F ++ F') = sm f F + sm f F' := by simp [sm]
theorem sm_perm (f : Tr V → ℝ) {F F' : List (Tr V)} (h : F.Perm F') : sm f F = sm f F' :=
  (h.map f).sum_eq
theorem sm_le {f g : Tr V → ℝ} {F : List (Tr V)} (h : ∀ t ∈ F, f t ≤ g t) : sm f F ≤ sm g F := by
  induction F with
  | nil => simp
  | cons t F ih =>
    simp only [sm_cons]
    have := h t (by simp)
    have := ih fun s hs => h s (by simp [hs])
    linarith
theorem sm_mul (c : ℝ) (f : Tr V → ℝ) (F) : sm (fun t => c * f t) F = c * sm f F := by
  induction F with
  | nil => simp
  | cons t F ih => simp only [sm_cons, ih]; ring
theorem sm_nonneg {f : Tr V → ℝ} {F : List (Tr V)} (h : ∀ t ∈ F, 0 ≤ f t) : 0 ≤ sm f F := by
  have := sm_le (f := fun _ => 0) h
  have e : sm (fun _ : Tr V => (0 : ℝ)) F = 0 := by simp [sm]
  linarith

theorem nodup_kid {a : V} {F : List (Tr V)} (h : (a :: vsF F).Nodup) {t : Tr V} (ht : t ∈ F) :
    (t.root :: vsF t.kids).Nodup := by
  have h1 := (List.nodup_cons.1 h).2
  rw [vsF_eq] at h1
  have := (List.nodup_flatMap.1 h1).1 t ht
  rwa [← t.eta, vsT_node] at this

theorem nodup_perm {a : V} {F F' : List (Tr V)} (hp : F.Perm F') (h : (a :: vsF F).Nodup) :
    (a :: vsF F').Nodup := ((vsF_perm hp).cons a).nodup_iff.1 h

/-- the longest prefix that fits -/
theorem prefix_fit (c : Tr V → ℝ) : ∀ (B : List (Tr V)) (cap : ℝ), 0 ≤ cap →
    sm c B ≤ cap ∨ ∃ S t R, B = S ++ t :: R ∧ sm c S ≤ cap ∧ cap < sm c S + c t := by
  intro B
  induction B with
  | nil => intro cap h; left; simpa using h
  | cons t B ih =>
    intro cap h
    by_cases ht : c t ≤ cap
    · rcases ih (cap - c t) (by linarith) with h1 | ⟨S, s, R, rfl, h1, h2⟩
      · left; simp only [sm_cons]; linarith
      · right; refine ⟨t :: S, s, R, rfl, ?_, ?_⟩ <;> simp only [sm_cons] <;> linarith
    · right; exact ⟨[], t, B, rfl, by simpa using h, by simpa using not_le.1 ht⟩

theorem Fits.nil (a : V) : Fits a [] [] := ⟨rfl, by simp⟩

theorem Fits.cons {a : V} {F : List (List (Tr V) × (ℝ × ℝ))} {L : List (ℝ × ℝ)} {S : List (Tr V)}
    {p : ℝ × ℝ} (h : TriOK a S p.1 p.2) (hF : Fits a F L) : Fits a ((S, p) :: F) (p :: L) := by
  refine ⟨by simp [hF.1], ?_⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact hF.2 x hx

theorem Fits.glue {a : V} {F F' : List (List (Tr V) × (ℝ × ℝ))} {L L' : List (ℝ × ℝ)}
    (h : Fits a F L) (h' : Fits a F' L') : Fits a (F ++ F') (L ++ L') := by
  refine ⟨by simp [h.1, h'.1], ?_⟩
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h.2 x hx
  · exact h'.2 x hx

theorem Fits.nils (a : V) (L : List (ℝ × ℝ)) :
    ∃ F, Fits a F L ∧ F.flatMap Prod.fst = [] := by
  induction L with
  | nil => exact ⟨[], Fits.nil a, rfl⟩
  | cons p L ih =>
    obtain ⟨F, h1, h2⟩ := ih
    exact ⟨([], p) :: F, h1.cons (TriOK.nil a _ _), by simpa using h2⟩

/-- children go into triangles, one triangle after the other -/
theorem greedy {a : V} (Good : Tr V → Prop) (PP : ℝ × ℝ → Prop) (c G : Tr V → ℝ)
    (cap : ℝ × ℝ → ℝ) (M : ℝ) (_hM : 0 ≤ M) (hG : ∀ t, Good t → 0 ≤ G t)
    (h0 : ∀ p, PP p → 0 ≤ cap p ∧ ar p ≤ M)
    (h1 : ∀ p, PP p → ∀ S, (a :: vsF S).Nodup → (∀ t ∈ S, Good t) → sm c S ≤ cap p →
      TriOK a S p.1 p.2)
    (h2 : ∀ p, PP p → ∀ S t, (∀ s ∈ S, Good s) → Good t → cap p < sm c S + c t → ar p ≤ sm G S) :
    ∀ (L : List (ℝ × ℝ)) (B : List (Tr V)), (∀ p ∈ L, PP p) → (∀ t ∈ B, Good t) →
      (a :: vsF B).Nodup → sm G B < arL L →
      ∃ L1 L2 F1, L = L1 ++ L2 ∧ Fits a F1 L1 ∧ F1.flatMap Prod.fst = B ∧ arL L1 ≤ sm G B + M := by
  intro L
  induction L with
  | nil =>
    intro B _ hB _ h
    have := sm_nonneg fun t ht => hG t (hB t ht)
    simp only [arL_nil] at h
    linarith
  | cons p L ih =>
    intro B hL hB hn h
    have hp := hL p (by simp)
    obtain ⟨k1, k2⟩ := h0 p hp
    rcases prefix_fit c B (cap p) k1 with h3 | ⟨S, t, R, rfl, h3, h4⟩
    · refine ⟨[p], L, [(B, p)], rfl, (Fits.nil a).cons (h1 p hp B hn hB h3), by simp, ?_⟩
      have := sm_nonneg fun t ht => hG t (hB t ht)
      simp only [arL_cons, arL_nil]; linarith
    · have hS : ∀ s ∈ S, Good s := fun s hs => hB s (by simp [hs])
      obtain ⟨n1, n2, _⟩ := nodup_star_append hn
      have h5 := h2 p hp S t hS (hB t (by simp)) h4
      rw [sm_append, arL_cons] at h
      obtain ⟨L1, L2, F1, rfl, i1, i2, i3⟩ := ih (t :: R) (fun q hq => hL q (by simp [hq]))
        (fun s hs => hB s (by simp only [List.mem_append]; exact Or.inr hs)) n2 (by linarith)
      refine ⟨p :: L1, L2, (S, p) :: F1, rfl, i1.cons (h1 p hp S n1 hS h3), by simp [i2], ?_⟩
      rw [arL_cons, sm_append]; linarith

theorem nodup_of_flat {a : V} {F F' : List (List (Tr V) × (ℝ × ℝ))}
    (h : (a :: vsF ((F ++ F').flatMap Prod.fst)).Nodup) :
    (a :: vsF (F.flatMap Prod.fst)).Nodup ∧ (a :: vsF (F'.flatMap Prod.fst)).Nodup := by
  rw [List.flatMap_append] at h
  exact ⟨(nodup_star_append h).1, (nodup_star_append h).2.1⟩

/-- all triangles of a list are subdivided -/
theorem refine_list (V : Type*) {D K : ℝ} (hD : 0 < D) (hK : 4 ≤ K) : ∀ L : List (ℝ × ℝ),
    (∀ p ∈ L, 0 < p.1 ∧ p.1 ≤ 1 / (D * K) ∧ 0 < p.2 ∧ p.2 ≤ 1 / (D * K)) →
    ∃ L' : List (ℝ × ℝ),
      (∀ p ∈ L', 1 / (D * K) ≤ p.1 ∧ p.1 ≤ 1 / D ∧ 1 / (D * K) ≤ p.2 ∧ p.2 ≤ 1 / D) ∧
      (1 - 4 / K) * arL L ≤ arL L' ∧
      ∀ (a : V) F', Fits a F' L' → (a :: vsF (F'.flatMap Prod.fst)).Nodup →
        ∃ F, Fits a F L ∧ F.flatMap Prod.fst = F'.flatMap Prod.fst := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨[], by simp, by simp, fun a F' h _ => ⟨F', h, rfl⟩⟩
  | cons p L ih =>
    intro h
    obtain ⟨q1, q2, q3, q4⟩ := h p (by simp)
    obtain ⟨L1, a1, a2, a3⟩ := subdivide V hD hK q1 q3 q2 q4
    obtain ⟨L2, b1, b2, b3⟩ := ih fun q hq => h q (by simp [hq])
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact a1 q hq
      · exact b1 q hq
    · rw [arL_cons, arL_append, mul_add]; linarith
    · intro a F' hF' hn
      obtain ⟨F1, F2, rfl, k1, k2⟩ := hF'.append
      obtain ⟨n1, n2⟩ := nodup_of_flat hn
      obtain ⟨F3, c1, c2⟩ := b3 a F2 k2 n2
      exact ⟨(F1.flatMap Prod.fst, p) :: F3, c1.cons (a3 a F1 k1 n1), by simp [c2]⟩

end TreeDrawingArea
