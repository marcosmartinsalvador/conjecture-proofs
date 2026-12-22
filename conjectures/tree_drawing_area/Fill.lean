import conjectures.tree_drawing_area.Path
import conjectures.tree_drawing_area.Star

/-! Section 6 of PROOF.md: filling a strip, with the counting of pieces. -/

namespace TreeDrawingArea

variable {V : Type*}

theorem TreeOK.of_path {t : Tr V} {K : Cat V} {p : V × List (Tr V)} {H c : ℕ}
    (h1 : p.1 = t.root) (h2 : itT t = itP (p :: K)) (h3 : (vsT t).Perm (vsP (p :: K)))
    (h : PathOK (p :: K) H c) : TreeOK t H c := by
  obtain ⟨f, _, _, _, s, b, _, pl⟩ := h
  exact ⟨f, by rw [← h1]; exact s p (by simp), fun u hu => b u (h3.mem_iff.1 hu), h2 ▸ pl⟩

theorem BoxOK.nil (v : V) (L d : ℕ) : BoxOK v [] L d := ⟨fun _ => (0, 0), rfl, by simp, Pl.single⟩

/-- several trees, one after the other -/
theorem add_trees {v : V} {H : ℕ} (cost : Tr V → ℝ) : ∀ (F F0 : List (Tr V)) (c0 : ℕ),
    (v :: vsF (F0 ++ F)).Nodup → BoxOK v F0 c0 (H + 1) →
    (∀ s ∈ F, ∃ c' : ℕ, TreeOK s H c' ∧ (c' : ℝ) + 1 ≤ cost s) →
    ∃ c : ℕ, BoxOK v (F0 ++ F) c (H + 1) ∧ (c : ℝ) ≤ c0 + sm cost F := by
  intro F
  induction F with
  | nil => intro F0 c0 _ h _; exact ⟨c0, by simpa using h, by simp⟩
  | cons s F ih =>
    intro F0 c0 hn h hF
    obtain ⟨c', h1, h2⟩ := hF s (by simp)
    have e : F0 ++ s :: F = (F0 ++ [s]) ++ F := by simp
    rw [e] at hn ⊢
    obtain ⟨c, h3, h4⟩ := ih (F0 ++ [s]) (c0 + 1 + c') hn
      (BoxOK.add_tree (nodup_star_append hn).1 h h1) (fun r hr => hF r (by simp [hr]))
    refine ⟨c, h3, ?_⟩
    push_cast at h4
    rw [sm_cons]; linarith

theorem nodup_hang {K : Cat V} (hn : (vsP K).Nodup) {q : V × List (Tr V)} (hq : q ∈ K) :
    (q.1 :: vsF q.2).Nodup := by
  induction K with
  | nil => simp at hq
  | cons p K ih =>
    have e : p :: K = [p] ++ K := rfl
    rw [e] at hn
    obtain ⟨n1, n2, _⟩ := nodup_vsP_append hn
    rcases List.mem_cons.1 hq with rfl | hq
    · simpa using n1
    · exact ih n2 hq

/-- heavy paths of the trees in a forest, one level lower -/
theorem heavy_level {t : ℕ} {v : V} {F : List (Tr V)} (hn : (v :: vsF F).Nodup)
    (hF : ∀ s ∈ F, wT s < 2 ^ (t + 1)) {s : Tr V} (hs : s ∈ F) :
    ∃ (p : V × List (Tr V)) (K : Cat V), p.1 = s.root ∧ itT s = itP (p :: K) ∧
      (vsT s).Perm (vsP (p :: K)) ∧ (vsP (p :: K)).Nodup ∧ wT s = wP (p :: K) ∧
      ∀ q ∈ p :: K, ∀ r ∈ q.2, wT r < 2 ^ t := by
  obtain ⟨p, K, h1, h2, h3, h4⟩ := heavy _ s le_rfl
  refine ⟨p, K, h1, h2, h3, ?_, h3.length_eq, ?_⟩
  · have := nodup_kid hn hs
    rw [← vsT_node, s.eta] at this
    exact h3.nodup_iff.1 this
  · intro q hq r hr
    have k1 := h4 q hq r hr
    have k2 := hF s hs
    rw [pow_succ] at k2
    omega

/-- the standard drawing -/
theorem base_fill : ∀ t : ℕ,
    (∀ (v : V) (F : List (Tr V)), (v :: vsF F).Nodup → (∀ s ∈ F, wT s < 2 ^ t) → ∀ H, t ≤ H →
      ∃ c, BoxOK v F c H ∧ c ≤ wF F) ∧
    (∀ K : Cat V, K ≠ [] → (vsP K).Nodup → (∀ q ∈ K, ∀ s ∈ q.2, wT s < 2 ^ t) → ∀ H, t ≤ H →
      ∃ c, PathOK K H c ∧ c + 1 ≤ wP K) := by
  intro t
  induction t with
  | zero =>
    have hv : ∀ (v : V) (F : List (Tr V)), (v :: vsF F).Nodup → (∀ s ∈ F, wT s < 2 ^ 0) →
        ∀ H, 0 ≤ H → ∃ c, BoxOK v F c H ∧ c ≤ wF F := by
      intro v F _ hF H _
      rcases F with _ | ⟨s, F⟩
      · exact ⟨0, BoxOK.nil v 0 H, by simp⟩
      · have := hF s (by simp)
        have := wT_pos s
        omega
    refine ⟨hv, ?_⟩
    intro K
    induction K with
    | nil => intro h; exact absurd rfl h
    | cons q K ih =>
      intro _ hn hK H hH
      obtain ⟨c, h1, h2⟩ := hv q.1 q.2 (nodup_hang hn (by simp)) (hK q (by simp)) H hH
      by_cases hK0 : K = []
      · subst hK0
        exact ⟨c, PathOK.of_box h1, by simp; omega⟩
      · obtain ⟨c', h3, h4⟩ := ih hK0 (nodup_vsP_append (K := [q]) hn).2.1
          (fun p hp => hK p (by simp [hp])) H hH
        exact ⟨c + c' + 1, PathOK.append (K1 := [q]) hn (PathOK.of_box h1) h3, by simp; omega⟩
  | succ t iht =>
    have hv : ∀ (v : V) (F : List (Tr V)), (v :: vsF F).Nodup → (∀ s ∈ F, wT s < 2 ^ (t + 1)) →
        ∀ H, t + 1 ≤ H → ∃ c, BoxOK v F c H ∧ c ≤ wF F := by
      intro v F hn hF H hH
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      obtain ⟨c, h1, h2⟩ := add_trees (H := H') (fun s => (wT s : ℝ)) F [] 0 hn (BoxOK.nil v 0 _) (by
        intro s hs
        obtain ⟨p, K, k1, k2, k3, k4, k5, k6⟩ := heavy_level hn hF hs
        obtain ⟨c, h1, h2⟩ := iht.2 (p :: K) (by simp) k4 k6 H' (by omega)
        exact ⟨c, TreeOK.of_path k1 k2 k3 h1, by rw [k5]; exact_mod_cast h2⟩)
      refine ⟨c, h1, ?_⟩
      have e : sm (fun s => (wT s : ℝ)) F = wF F := by
        have h := sm_mass 1 F
        have e' : mass (V := V) 1 = fun s => (wT s : ℝ) := by funext s; simp [mass]
        rw [e'] at h; simpa using h
      rw [e] at h2
      simpa using h2
    refine ⟨hv, ?_⟩
    intro K
    induction K with
    | nil => intro h; exact absurd rfl h
    | cons q K ih =>
      intro _ hn hK H hH
      obtain ⟨c, h1, h2⟩ := hv q.1 q.2 (nodup_hang hn (by simp)) (hK q (by simp)) H hH
      by_cases hK0 : K = []
      · subst hK0
        exact ⟨c, PathOK.of_box h1, by simp; omega⟩
      · obtain ⟨c', h3, h4⟩ := ih hK0 (nodup_vsP_append (K := [q]) hn).2.1
          (fun p hp => hK p (by simp [hp])) H hH
        exact ⟨c + c' + 1, PathOK.append (K1 := [q]) hn (PathOK.of_box h1) h3, by simp; omega⟩

/-- the longest block of vertices that are not big -/
theorem block {C0 X0 X1 : ℝ} (hX : 2 * X0 + C0 ≤ X1) : ∀ (R S : Cat V), S ≠ [] →
    (∀ q ∈ S, C0 * wF q.2 < X0) → C0 * wP S ≤ X1 →
    ∃ S' R', S ++ R = S' ++ R' ∧ S' ≠ [] ∧ (∀ q ∈ S', C0 * wF q.2 < X0) ∧ C0 * wP S' ≤ X1 ∧
      (R' = [] ∨ (∃ r R'', R' = r :: R'' ∧ X0 ≤ C0 * wF r.2) ∨ X0 ≤ C0 * wP S') := by
  intro R
  induction R with
  | nil => intro S h1 h2 h3; exact ⟨S, [], rfl, h1, h2, h3, Or.inl rfl⟩
  | cons r R ih =>
    intro S h1 h2 h3
    by_cases k1 : X0 ≤ C0 * wF r.2
    · exact ⟨S, r :: R, rfl, h1, h2, h3, Or.inr (Or.inl ⟨r, R, rfl, k1⟩)⟩
    by_cases k2 : X0 ≤ C0 * wP S
    · exact ⟨S, r :: R, rfl, h1, h2, h3, Or.inr (Or.inr k2)⟩
    push Not at k1 k2
    obtain ⟨S', R', e, h⟩ := ih (S ++ [r]) (by simp) (by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact h2 q hq
      · rw [List.mem_singleton.1 hq]; exact k1) (by
      rw [wP_append, wP_cons, wP_nil]; push_cast; nlinarith)
    exact ⟨S', R', by rw [← e]; simp, h⟩

/-- what the previous sections give for the pieces; `lam` is the width per mass -/
structure Pieces (V : Type*) (C0 lam B X0 X1 Xt : ℝ) (d hh : ℕ) : Prop where
  star : ∀ (v : V) (F : List (Tr V)), (v :: vsF F).Nodup → (∀ s ∈ F, mass C0 s < X0) →
    C0 * wF F ≤ Xt → ∃ c : ℕ, BoxOK v F c d ∧ (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B
  chain : ∀ (p : V × List (Tr V)) (K : Cat V) (z : V) (l : List (Tr V)) (H : ℕ),
    (vsP (p :: K ++ [(z, l)])).Nodup → d ≤ H → H ≤ hh → C0 * wP (p :: K ++ [(z, l)]) ≤ X1 →
    C0 * wP (p :: K ++ [(z, l)]) ≤ Xt →
    ∃ c : ℕ, PathOK (p :: K ++ [(z, l)]) H c ∧
      (c : ℝ) + 1 ≤ lam * (C0 * wP (p :: K ++ [(z, l)])) + B
  hC : 0 ≤ C0
  hlam : 0 ≤ lam
  hB : 0 ≤ B
  hX0 : 0 < X0
  hX1 : 2 * X0 + C0 ≤ X1

theorem fill {C0 lam B X0 X1 Xt : ℝ} {d hh : ℕ} (P : Pieces V C0 lam B X0 X1 Xt d hh) : ∀ t : ℕ,
    (∀ (v : V) (F : List (Tr V)), (v :: vsF F).Nodup → (∀ s ∈ F, wT s < 2 ^ t) →
      ∀ H, d + t ≤ H → H ≤ hh → C0 * wF F ≤ Xt →
      ∃ c : ℕ, BoxOK v F c H ∧
        (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B * (1 + (5 * t + 1) * (C0 * wF F / X0)) ∧
        (C0 * wF F < X0 → (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B)) ∧
    (∀ (n : ℕ) (K : Cat V), K.length ≤ n → K ≠ [] → (vsP K).Nodup →
      (∀ q ∈ K, ∀ s ∈ q.2, wT s < 2 ^ t) →
      ∀ H, d + t ≤ H → H ≤ hh → C0 * wP K ≤ Xt →
      ∃ c : ℕ, PathOK K H c ∧
        (c : ℝ) + 1 ≤ lam * (C0 * wP K) + B * (5 * (t + 1) * (C0 * wP K / X0) + 1) ∧
        (∀ p ∈ K.head?, X0 ≤ C0 * wF p.2 →
          (c : ℝ) + 1 ≤ lam * (C0 * wP K) + B * (5 * (t + 1) * (C0 * wP K / X0) - 2))) := by
  have hC := P.hC
  have hB := P.hB
  have hX0 := P.hX0
  have hlam := P.hlam
  -- the path statement follows from the vertex statement of the same level
  have path : ∀ t : ℕ, (∀ (v : V) (F : List (Tr V)), (v :: vsF F).Nodup → (∀ s ∈ F, wT s < 2 ^ t) →
      ∀ H, d + t ≤ H → H ≤ hh → C0 * wF F ≤ Xt →
      ∃ c : ℕ, BoxOK v F c H ∧
        (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B * (1 + (5 * t + 1) * (C0 * wF F / X0)) ∧
        (C0 * wF F < X0 → (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B)) →
      (∀ (n : ℕ) (K : Cat V), K.length ≤ n → K ≠ [] → (vsP K).Nodup →
      (∀ q ∈ K, ∀ s ∈ q.2, wT s < 2 ^ t) →
      ∀ H, d + t ≤ H → H ≤ hh → C0 * wP K ≤ Xt →
      ∃ c : ℕ, PathOK K H c ∧
        (c : ℝ) + 1 ≤ lam * (C0 * wP K) + B * (5 * (t + 1) * (C0 * wP K / X0) + 1) ∧
        (∀ p ∈ K.head?, X0 ≤ C0 * wF p.2 →
          (c : ℝ) + 1 ≤ lam * (C0 * wP K) + B * (5 * (t + 1) * (C0 * wP K / X0) - 2))) := by
    intro t hv n
    have ht0 : (0 : ℝ) ≤ t := by positivity
    induction n with
    | zero =>
      intro K h h'
      exact absurd (List.length_eq_zero_iff.1 (by omega)) h'
    | succ n ih =>
      intro K hlen hK hn hh1 H hH hH' hXt
      obtain ⟨p, K', rfl⟩ : ∃ p K', K = p :: K' := by
        rcases K with _ | ⟨p, K'⟩
        · exact absurd rfl hK
        · exact ⟨p, K', rfl⟩
      by_cases hp : X0 ≤ C0 * wF p.2
      · -- a big vertex
        have eX : C0 * (wP (p :: K') : ℝ) = C0 + C0 * wF p.2 + C0 * wP K' := by
          rw [wP_cons]; push_cast; ring
        have hK0 : 0 ≤ C0 * (wP K' : ℝ) := by positivity
        obtain ⟨c, h1, h2, _⟩ := hv p.1 p.2 (nodup_hang hn (by simp)) (hh1 p (by simp)) H hH hH'
          (by linarith)
        have hw1 : 1 ≤ C0 * wF p.2 / X0 := (one_le_div hX0).2 hp
        have key : ∃ c : ℕ, PathOK (p :: K') H c ∧
            (c : ℝ) + 1 ≤ lam * (C0 * wP (p :: K')) +
              B * (5 * (t + 1) * (C0 * wP (p :: K') / X0) - 2) := by
          have e1 : lam * (C0 * wF p.2) + lam * (C0 * wP K') ≤ lam * (C0 * wP (p :: K')) := by
            rw [eX, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hlam
          have e2 : C0 * (wF p.2 : ℝ) / X0 + C0 * wP K' / X0 ≤ C0 * wP (p :: K') / X0 := by
            rw [eX, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hX0.le
          have e3 : 5 * ((t : ℝ) + 1) * (C0 * (wF p.2 : ℝ) / X0 + C0 * wP K' / X0) ≤
              5 * (t + 1) * (C0 * wP (p :: K') / X0) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
          by_cases hK0' : K' = []
          · refine ⟨c, by rw [hK0']; exact PathOK.of_box h1, ?_⟩
            have e4 : 0 ≤ C0 * (wP K' : ℝ) / X0 := by positivity
            have e6 : 0 ≤ 5 * ((t : ℝ) + 1) * (C0 * (wP K' : ℝ) / X0) := by positivity
            have e7 : 0 ≤ lam * (C0 * (wP K' : ℝ)) := by positivity
            have e5 : B * (1 + (5 * t + 1) * (C0 * wF p.2 / X0)) ≤
                B * (5 * (t + 1) * (C0 * wP (p :: K') / X0) - 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hB
            linarith
          · obtain ⟨c', h3, h4, _⟩ := ih K' (by simpa using hlen) hK0'
              (nodup_vsP_append (K := [p]) hn).2.1 (fun q hq => hh1 q (by simp [hq])) H hH hH'
              (by have : 0 ≤ C0 * (wF p.2 : ℝ) := by positivity
                  linarith)
            refine ⟨c + c' + 1, PathOK.append (K1 := [p]) hn (PathOK.of_box h1) h3, ?_⟩
            push_cast
            have e5 : B * (1 + (5 * t + 1) * (C0 * wF p.2 / X0)) +
                B * (5 * (t + 1) * (C0 * wP K' / X0) + 1) ≤
                B * (5 * (t + 1) * (C0 * wP (p :: K') / X0) - 2) := by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hB
            linarith
        obtain ⟨c, h1, h2⟩ := key
        refine ⟨c, h1, h2.trans ?_, fun _ _ _ => h2⟩
        have := mul_le_mul_of_nonneg_left
          (by linarith : 5 * ((t : ℝ) + 1) * (C0 * wP (p :: K') / X0) - 2 ≤
            5 * ((t : ℝ) + 1) * (C0 * wP (p :: K') / X0) + 1) hB
        linarith
      · -- a block
        push Not at hp
        have nobig : ∀ c : ℕ, ∀ q ∈ (p :: K').head?, X0 ≤ C0 * wF q.2 →
            (c : ℝ) + 1 ≤ lam * (C0 * wP (p :: K')) +
              B * (5 * (t + 1) * (C0 * wP (p :: K') / X0) - 2) := by
          intro c q hq h
          have : q = p := by simpa using hq.symm
          rw [this] at h
          linarith
        obtain ⟨S, R, e, hS0, hS1, hS2, hS3⟩ := block P.hX1 K' [p] (by simp)
          (by simpa using hp) (by
            rw [wP_cons, wP_nil]; push_cast; have := P.hX1; nlinarith)
        rw [List.singleton_append] at e
        rw [e] at hn hh1 hXt hlen nobig ⊢
        obtain ⟨n1, n2, _⟩ := nodup_vsP_append hn
        have eX : C0 * (wP (S ++ R) : ℝ) = C0 * wP S + C0 * wP R := by
          rw [wP_append]; push_cast; ring
        have hSX : 0 ≤ C0 * (wP S : ℝ) := by positivity
        have hRX : 0 ≤ C0 * (wP R : ℝ) := by positivity
        -- the block itself
        have hblock : ∃ c : ℕ, PathOK S H c ∧ (c : ℝ) + 1 ≤ lam * (C0 * wP S) + B := by
          rcases List.eq_nil_or_concat S with h | ⟨S0, q, h⟩
          · exact absurd h hS0
          · rw [List.concat_eq_append] at h
            rcases S0 with _ | ⟨r, S0⟩
            · rw [List.nil_append] at h
              subst h
              have hq := hS1 q (by simp)
              obtain ⟨c, h1, _, h3⟩ := hv q.1 q.2 (nodup_hang n1 (by simp)) (hh1 q (by simp)) H hH hH'
                (by
                  have : C0 * (wP [q] : ℝ) = C0 + C0 * wF q.2 := by
                    rw [wP_cons, wP_nil]; push_cast; ring
                  linarith)
              refine ⟨c, PathOK.of_box h1, (h3 hq).trans ?_⟩
              have : lam * (C0 * wF q.2) ≤ lam * (C0 * wP [q]) := by
                apply mul_le_mul_of_nonneg_left _ hlam
                rw [wP_cons, wP_nil]; push_cast; nlinarith
              linarith
            · subst h
              exact P.chain r S0 q.1 q.2 H n1 (by omega) hH' hS2 (by linarith)
        obtain ⟨c, h1, h2⟩ := hblock
        have e1 : lam * (C0 * wP S) + lam * (C0 * wP R) = lam * (C0 * wP (S ++ R)) := by
          rw [eX, mul_add]
        have e2 : C0 * (wP S : ℝ) / X0 + C0 * wP R / X0 = C0 * wP (S ++ R) / X0 := by
          rw [eX, add_div]
        have e3 : 5 * ((t : ℝ) + 1) * (C0 * wP S / X0) + 5 * ((t : ℝ) + 1) * (C0 * wP R / X0) =
            5 * (t + 1) * (C0 * wP (S ++ R) / X0) := by rw [← e2]; ring
        have e4 : 0 ≤ C0 * (wP S : ℝ) / X0 := by positivity
        have e5 : 0 ≤ 5 * ((t : ℝ) + 1) * (C0 * (wP S : ℝ) / X0) := by positivity
        by_cases hR : R = []
        · refine ⟨c, by rw [hR, List.append_nil]; exact h1, ?_, nobig c⟩
          have e6 : 0 ≤ 5 * ((t : ℝ) + 1) * (C0 * (wP R : ℝ) / X0) := by positivity
          have e7 : 0 ≤ lam * (C0 * (wP R : ℝ)) := by positivity
          have e8 : B * 1 ≤ B * (5 * (t + 1) * (C0 * wP (S ++ R) / X0) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hB
          linarith
        · have hSl : 0 < S.length := List.length_pos_iff.2 hS0
          rw [List.length_append] at hlen
          obtain ⟨c', h3, h4, h5⟩ := ih R (by omega) hR n2 (fun q hq => hh1 q (by simp [hq])) H hH hH'
            (by linarith)
          refine ⟨c + c' + 1, PathOK.append hn h1 h3, ?_, nobig _⟩
          push_cast
          rcases hS3 with h6 | ⟨r, R'', h6, h7⟩ | h6
          · exact absurd h6 hR
          · have h8 := h5 r (by rw [h6]; simp) h7
            have e8 : B * 1 + B * (5 * (t + 1) * (C0 * wP R / X0) - 2) ≤
                B * (5 * (t + 1) * (C0 * wP (S ++ R) / X0) + 1) := by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hB
            linarith
          · have hw1 : 1 ≤ C0 * wP S / X0 := (one_le_div hX0).2 h6
            have e8 : B * 1 + B * (5 * (t + 1) * (C0 * wP R / X0) + 1) ≤
                B * (5 * (t + 1) * (C0 * wP (S ++ R) / X0) + 1) := by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by nlinarith) hB
            linarith
  -- a vertex without large trees
  have small : ∀ (t : ℕ) (v : V) (F : List (Tr V)), (v :: vsF F).Nodup →
      (∀ s ∈ F, mass C0 s < X0) → ∀ H, d ≤ H → C0 * wF F ≤ Xt →
      ∃ c : ℕ, BoxOK v F c H ∧
        (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B * (1 + (5 * t + 1) * (C0 * wF F / X0)) ∧
        (C0 * wF F < X0 → (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B) := by
    intro t v F hn hF H hH hXt
    obtain ⟨c, h1, h2⟩ := P.star v F hn hF hXt
    refine ⟨c, h1.mono le_rfl hH, h2.trans ?_, fun _ => h2⟩
    have e8 : B * 1 ≤ B * (1 + (5 * t + 1) * (C0 * wF F / X0)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      have : 0 ≤ (5 * (t : ℝ) + 1) * (C0 * wF F / X0) := by positivity
      linarith
    linarith
  intro t
  induction t with
  | zero =>
    have hv : ∀ (v : V) (F : List (Tr V)), (v :: vsF F).Nodup → (∀ s ∈ F, wT s < 2 ^ 0) →
        ∀ H, d + 0 ≤ H → H ≤ hh → C0 * wF F ≤ Xt →
        ∃ c : ℕ, BoxOK v F c H ∧
          (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B * (1 + (5 * (0 : ℕ) + 1) * (C0 * wF F / X0)) ∧
          (C0 * wF F < X0 → (c : ℝ) + 1 ≤ lam * (C0 * wF F) + B) := by
      intro v F hn hF H hH _ hXt
      refine small 0 v F hn (fun s hs => ?_) H (by omega) hXt
      have := hF s hs
      have := wT_pos s
      omega
    exact ⟨hv, path 0 hv⟩
  | succ t iht =>
    refine ⟨?_, path (t + 1) ?_⟩ <;>
    · intro v F hn hF H hH hH' hXt
      by_cases hall : ∀ s ∈ F, mass C0 s < X0
      · exact small (t + 1) v F hn hall H (by omega) hXt
      push Not at hall
      obtain ⟨s0, hs0, hs0'⟩ := hall
      have hbig : X0 ≤ C0 * wF F := by
        have : (wT s0 : ℝ) ≤ wF F := by exact_mod_cast wT_le_wF hs0
        have := mul_le_mul_of_nonneg_left this hC
        unfold mass at hs0'
        linarith
      classical
      set Fs := F.filter fun s => decide (mass C0 s < X0) with hFs
      set Fl := F.filter fun s => !decide (mass C0 s < X0) with hFl
      have hperm : (Fs ++ Fl).Perm F := List.filter_append_perm _ _
      have hn' := nodup_perm hperm.symm hn
      obtain ⟨n1, n2, _⟩ := nodup_star_append hn'
      have eX : C0 * (wF F : ℝ) = C0 * wF Fs + C0 * wF Fl := by
        rw [← wF_perm hperm, wF_append]; push_cast; ring
      have hs1 : 0 ≤ C0 * (wF Fs : ℝ) := by positivity
      have hl1 : 0 ≤ C0 * (wF Fl : ℝ) := by positivity
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      obtain ⟨c0, h1, h2⟩ := P.star v Fs n1 (fun s hs => by
        simpa using (List.mem_filter.1 hs).2) (by linarith)
      have hmass : ∀ s ∈ Fl, X0 ≤ mass C0 s := fun s hs => by
        simpa using (List.mem_filter.1 hs).2
      obtain ⟨c, h3, h4⟩ := add_trees (H := H')
        (fun s => (lam + B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) / X0)) * mass C0 s) Fl Fs c0 hn'
        (h1.mono le_rfl (by omega)) (by
          intro s hs
          have hsF : s ∈ F := (List.mem_filter.1 hs).1
          obtain ⟨p, K, k1, k2, k3, k4, k5, k6⟩ := heavy_level hn hF hsF
          have hsm : mass C0 s ≤ C0 * wF F := by
            have : (wT s : ℝ) ≤ wF F := by exact_mod_cast wT_le_wF hsF
            exact mul_le_mul_of_nonneg_left this hC
          have em : mass C0 s = C0 * wP (p :: K) := by unfold mass; rw [k5]
          obtain ⟨c, j1, j2, _⟩ := iht.2 _ (p :: K) le_rfl (by simp) k4 k6 H' (by omega) (by omega)
            (by rw [← em]; linarith)
          refine ⟨c, TreeOK.of_path k1 k2 k3 j1, j2.trans ?_⟩
          rw [← em]
          have hw1 : 1 ≤ mass C0 s / X0 := (one_le_div hX0).2 (hmass s hs)
          have e8 : B * (5 * ((t : ℝ) + 1) * (mass C0 s / X0) + 1) ≤
              B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) * (mass C0 s / X0)) := by
            apply mul_le_mul_of_nonneg_left _ hB
            push_cast; linarith
          have e9 : (lam + B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) / X0)) * mass C0 s =
              lam * mass C0 s + B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) * (mass C0 s / X0)) := by ring
          rw [e9]; linarith)
      rw [sm_mul, sm_mass] at h4
      refine ⟨c, h3.perm hperm, ?_, fun h => absurd hbig (not_le.2 h)⟩
      have e9 : (lam + B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) / X0)) * (C0 * (wF Fl : ℝ)) =
          lam * (C0 * wF Fl) + B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) * (C0 * wF Fl / X0)) := by ring
      have e10 : B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) * (C0 * wF Fl / X0)) ≤
          B * ((5 * ((t + 1 : ℕ) : ℝ) + 1) * (C0 * wF F / X0)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right (by linarith) hX0.le
      rw [e9] at h4
      have e11 : lam * (C0 * (wF F : ℝ)) = lam * (C0 * wF Fs) + lam * (C0 * wF Fl) := by
        rw [eX, mul_add]
      rw [mul_add, mul_one]
      linarith

end TreeDrawingArea
