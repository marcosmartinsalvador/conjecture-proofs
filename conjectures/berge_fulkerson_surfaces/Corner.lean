import conjectures.berge_fulkerson_surfaces.Five
import conjectures.berge_fulkerson_surfaces.Patches

/-!
# No small corners: the patches are not in a smallest graph

`Checks` collects the finite checks. Everything else is putting names to the vertices of the faces.
-/

namespace BFS

open Finset Classical

/-- The finite checks of the nine patches. -/
structure Checks : Prop where
  c3 : patC3.Red delC3
  c4 : patC4.Red delC4
  w : patW.Red delW
  z66 : patZ66.Red delZ66
  z67 : patZ67.Red delZ67
  p55 : patP55.Red delP55
  p566 : patP566.Red delP566
  p666 : patP666.Red delP666
  p567 : patP567.Red delP567

theorem Patch.Ok.fine {n : ℕ} {P : Patch n} {S : Fin n → Option (Fin 3)} (h : P.Ok S) : P.Fine S :=
  ⟨h.symm, fun p i i' q j j' => h.simple p i i' q j j', h.del⟩

variable {V : Type} [Fintype V] {G : Cubic V} {c : ℕ}

/-- A patch given by the list of its edges. -/
theorem no_patch (M : Min G c) {n : ℕ} {P : Patch n} {SP : Fin n → Option (Fin 3)} (hP : P.Ok SP) (hR : P.Red SP)
    (h1 : ∃ p, SP p ≠ none) (h2 : (univ.filter fun p => SP p ≠ none).card ≤ 4) (E : List (Fin n × Fin n))
    (hE : ∀ p i q j, P.pm p i = some (q, j) → (p, q) ∈ E ∨ (q, p) ∈ E) (f : Fin n → V)
    (hf : (List.ofFn f).Nodup) (ha : ∀ e ∈ E, Adj G (f e.1) (f e.2)) : False := by
  refine not_patch M hP.fine hR h1 h2 f (List.nodup_ofFn.mp hf) ?_
  intro p i q j h
  rcases hE p i q j h with h' | h'
  · exact ha _ h'
  · exact (ha _ h').symm

theorem no_tri (M : Min G c) (K : Checks) {x y z : V} (h1 : Adj G x y) (h2 : Adj G y z) (h3 : Adj G z x) : False := by
  refine no_patch M okC3 K.c3 ⟨0, by decide⟩ (by decide) [(0, 1), (1, 2), (2, 0)] (by decide) ![x, y, z] ?_ ?_
  · simp [List.ofFn_succ, h1.ne M, h2.ne M, (h3.ne M).symm]
  · simp [h1, h2, h3]

theorem no_sq (M : Min G c) (K : Checks) {x y z w : V} (h1 : Adj G x y) (h2 : Adj G y z) (h3 : Adj G z w)
    (h4 : Adj G w x) (h5 : x ≠ z) (h6 : y ≠ w) : False := by
  refine no_patch M okC4 K.c4 ⟨0, by decide⟩ (by decide) [(0, 1), (1, 2), (2, 3), (3, 0)] (by decide) ![x, y, z, w] ?_ ?_
  · simp [List.ofFn_succ, h1.ne M, h2.ne M, h3.ne M, (h4.ne M).symm, h5, h6]
  · simp [h1, h2, h3, h4]

/-- A smallest graph is a simple cubic graph without cycles of length 3 or 4. -/
theorem gir (M : Min G c) (K : Checks) : Gir (Adj G) where
  symm := fun h => h.symm
  ne := fun h => h.ne M
  tri := no_tri M K
  sq := no_sq M K
  deg := by
    intro z a a' b b' ha ha' hb hb' h1 h2
    obtain ⟨d, d1, d2, d3, d4⟩ := thirdA M ha ha' h1
    obtain ⟨e, e1, e2⟩ := hb
    obtain ⟨e', e1', e2'⟩ := hb'
    rcases d4 e e1 with h | h | h
    · exact Or.inl (h.symm.trans e2)
    · exact Or.inr (Or.inr (Or.inl (h.symm.trans e2)))
    · rcases d4 e' e1' with h' | h' | h'
      · exact Or.inr (Or.inl (h'.symm.trans e2'))
      · exact Or.inr (Or.inr (Or.inr (h'.symm.trans e2')))
      · exact absurd (by rw [← e2, ← e2', h, h']) h2

/-- Splits `Nodup` of an explicit list into inequalities. -/
macro "nodup_split" : tactic => `(tactic| (
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' apply And.intro))

/-- Splits the statement about all edges of an explicit list. -/
macro "edges_split" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro))

theorem Cyc.inj2 {A : V → V → Prop} (hA : Gir A) {n : ℤ} {w : ℤ → V} (h : Cyc A n w) (hn : n ≤ 8) {s t : ℤ}
    (hst : s < t ∧ t < s + n ∨ t < s ∧ s < t + n) : w s ≠ w t := by
  rcases hst with ⟨a, b⟩ | ⟨a, b⟩
  · exact (h.inj hA hn a b).symm
  · exact h.inj hA hn a b

section
variable {w v : ℤ → V}

/-- Two neighbouring 5-faces do not occur. -/
theorem no55 (M : Min G c) (K : Checks) (h : Two2 (Adj G) 5 5 w v) : False := by
  have hA := gir M K
  have I1 : ∀ {s t : ℤ}, (s < t ∧ t < s + 5 ∨ t < s ∧ s < t + 5) → w s ≠ w t := fun a => h.hw.inj2 hA (by norm_num) a
  have I2 : ∀ {s t : ℤ}, (s < t ∧ t < s + 5 ∨ t < s ∧ s < t + 5) → v s ≠ v t := fun a => h.hv.inj2 hA (by norm_num) a
  have X : ∀ {i j : ℤ}, 2 ≤ i → i < 5 → 2 ≤ j → j < 5 → w i ≠ v j :=
    fun a b c d => h.apart hA (by norm_num) a b c d
  have X0 : ∀ {j : ℤ}, 0 < j → j < 5 → w 0 ≠ v j := fun a b => by rw [h.e0]; exact I2 (by omega)
  have X1 : ∀ {j : ℤ}, 1 < j → j < 5 → w 1 ≠ v j := fun a b => by rw [h.e1]; exact I2 (by omega)
  have J1 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w s) (w t) := fun e => h.hw.toWlk.adj' e
  have J2 : ∀ {s t : ℤ}, t = s + 1 → Adj G (v s) (v t) := fun e => h.hv.toWlk.adj' e
  have p1 : w 5 = w 0 := h.hw.per' (by norm_num)
  have p2 : v 5 = v 0 := h.hv.per' (by norm_num)
  have c1 : Adj G (w 4) (w 0) := p1 ▸ J1 (by norm_num)
  have c2 : Adj G (w 0) (v 4) := by rw [h.e0, ← p2]; exact (J2 (by norm_num)).symm
  have c3 : Adj G (v 2) (w 1) := by rw [h.e1]; exact (J2 (by norm_num)).symm
  let f : Fin 8 → V := ![w 0, w 1, w 2, w 3, w 4, v 4, v 3, v 2]
  have hn : (List.ofFn f).Nodup := by
    unfold f
    nodup_split
    all_goals first
      | exact I1 (by omega) | exact I2 (by omega) | exact X (by omega) (by omega) (by omega) (by omega)
      | exact X0 (by omega) (by omega) | exact X1 (by omega) (by omega)
  have hf : Function.Injective f := List.nodup_ofFn.mp hn
  have he : ∀ e ∈ [((0 : Fin 8), (1 : Fin 8)), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 7), (7, 1)],
      Adj G (f e.1) (f e.2) := by
    edges_split
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact c1
    · exact c2
    · exact (J2 (by norm_num)).symm
    · exact (J2 (by norm_num)).symm
    · exact c3
  have hpe : ∀ i j, pe i j = true → Adj G (f i) (f j) := by
    intro i j hij
    have : (i, j) ∈ [((0 : Fin 8), (1 : Fin 8)), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 7), (7, 1)] ∨
        (j, i) ∈ [((0 : Fin 8), (1 : Fin 8)), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 7), (7, 1)] := by
      revert i j; decide
    rcases this with h | h
    · exact he _ h
    · exact (he _ h).symm
  have noW : ∀ x, x ∉ Set.range f → Adj G (f 4) x → Adj G (f 7) x → False := by
    intro x hx h4 h7
    have hx' : ∀ i, x ≠ f i := fun i hi => hx ⟨i, hi.symm⟩
    refine no_patch M okW K.w ⟨0, by decide⟩ (by decide)
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 7), (7, 1), (4, 8), (7, 8)] (by decide)
      ![w 0, w 1, w 2, w 3, w 4, v 4, v 3, v 2, x] ?_ ?_
    · nodup_split
      all_goals first
        | exact I1 (by omega) | exact I2 (by omega) | exact X (by omega) (by omega) (by omega) (by omega)
        | exact X0 (by omega) (by omega) | exact X1 (by omega) (by omega)
        | exact (hx' 0).symm | exact (hx' 1).symm | exact (hx' 2).symm | exact (hx' 3).symm
        | exact (hx' 4).symm | exact (hx' 5).symm | exact (hx' 6).symm | exact (hx' 7).symm
    · edges_split
      · exact J1 (by norm_num)
      · exact J1 (by norm_num)
      · exact J1 (by norm_num)
      · exact J1 (by norm_num)
      · exact c1
      · exact c2
      · exact (J2 (by norm_num)).symm
      · exact (J2 (by norm_num)).symm
      · exact c3
      · exact h4
      · exact h7
  have ha : ∀ p i q j, patP55.pm p i = some (q, j) → Adj G (f p) (f q) := by
    intro p i q j hp
    apply hpe
    revert p i q j
    decide
  obtain ⟨E, hE⟩ := emb_of_adj M patP55 okP55.fine f hf ha
  refine M.nbf (K.p55 V G E (patchS E delP55) (patchS_in E delP55) (patchS_out E delP55) ?_)
  refine delBF M.faces M.small _ (patchS_mate okP55.fine E) ⟨E.f 0, by rw [patchS_in, Ne, Option.map_eq_none_iff]; decide⟩ ?_
  refine cut55 M hA f hf hpe noW _ ?_
  intro d hd
  rw [patchS_iff] at hd
  obtain ⟨p, i, h1, rfl⟩ := hd
  obtain ⟨q, j, h2, h3⟩ := okP55.del p i h1
  rw [E.edge p i q j h2, hE]
  have key : ∀ p i q j, delP55 p = some i → patP55.pm p i = some (q, j) →
      (p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 4 ∨ p = 4 ∧ q = 3) ∨ (p = 0 ∧ q = 5 ∨ p = 5 ∧ q = 0) ∨
      (p = 6 ∧ q = 7 ∨ p = 7 ∧ q = 6) := by decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases key p i q j h1 h2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inl Sym2.eq_swap
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl Sym2.eq_swap)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))

/-- Two neighbouring 6-faces do not meet again. -/
theorem no66 (M : Min G c) (K : Checks) (h : Two2 (Adj G) 6 6 w v) : ¬ (w 3 = v 4 ∧ w 4 = v 3) := by
  rintro ⟨h1, h2⟩
  have hA := gir M K
  have I1 : ∀ {s t : ℤ}, (s < t ∧ t < s + 6 ∨ t < s ∧ s < t + 6) → w s ≠ w t := fun a => h.hw.inj2 hA (by norm_num) a
  have I2 : ∀ {s t : ℤ}, (s < t ∧ t < s + 6 ∨ t < s ∧ s < t + 6) → v s ≠ v t := fun a => h.hv.inj2 hA (by norm_num) a
  have X2 : ∀ {i : ℤ}, 2 ≤ i → i < 6 → w i ≠ v 2 := fun a b e => by
    have := h.bounds hA a b (by norm_num) (by norm_num) e; omega
  have X5 : ∀ {i : ℤ}, 2 ≤ i → i < 6 → w i ≠ v 5 := fun a b e => by
    have := h.bounds hA a b (by norm_num) (by norm_num) e; omega
  have X0 : ∀ {j : ℤ}, 0 < j → j < 6 → w 0 ≠ v j := fun a b => by rw [h.e0]; exact I2 (by omega)
  have X1 : ∀ {j : ℤ}, 1 < j → j < 6 → w 1 ≠ v j := fun a b => by rw [h.e1]; exact I2 (by omega)
  have J1 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w s) (w t) := fun e => h.hw.toWlk.adj' e
  have J2 : ∀ {s t : ℤ}, t = s + 1 → Adj G (v s) (v t) := fun e => h.hv.toWlk.adj' e
  have p1 : w 6 = w 0 := h.hw.per' (by norm_num)
  have p2 : v 6 = v 0 := h.hv.per' (by norm_num)
  refine no_patch M okZ66 K.z66 ⟨0, by decide⟩ (by decide)
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (1, 6), (6, 4), (3, 7), (7, 0)] (by decide)
    ![w 0, w 1, w 2, w 3, w 4, w 5, v 2, v 5] ?_ ?_
  · nodup_split
    all_goals first
      | exact I1 (by omega) | exact I2 (by omega) | exact X2 (by omega) (by omega)
      | exact X5 (by omega) (by omega)
      | exact X0 (by omega) (by omega) | exact X1 (by omega) (by omega)
  · edges_split
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact p1 ▸ J1 (s := 5) (t := 6) (by norm_num)
    · change Adj G (w 1) (v 2)
      rw [h.e1]; exact J2 (by norm_num)
    · change Adj G (v 2) (w 4)
      rw [h2]; exact J2 (by norm_num)
    · change Adj G (w 3) (v 5)
      rw [h1]; exact J2 (by norm_num)
    · change Adj G (v 5) (w 0)
      rw [h.e0, ← p2]; exact J2 (by norm_num)

/-- A 6-face and a neighbouring 7-face do not meet again, first form. -/
theorem no67 (M : Min G c) (K : Checks) (h : Two2 (Adj G) 6 7 w v) : ¬ (w 3 = v 4 ∧ w 4 = v 3) := by
  rintro ⟨h1, h2⟩
  have hA := gir M K
  have I1 : ∀ {s t : ℤ}, (s < t ∧ t < s + 6 ∨ t < s ∧ s < t + 6) → w s ≠ w t := fun a => h.hw.inj2 hA (by norm_num) a
  have I2 : ∀ {s t : ℤ}, (s < t ∧ t < s + 7 ∨ t < s ∧ s < t + 7) → v s ≠ v t := fun a => h.hv.inj2 hA (by norm_num) a
  have X2 : ∀ {i : ℤ}, 2 ≤ i → i < 6 → w i ≠ v 2 := fun a b e => by
    have := h.bounds hA a b (by norm_num) (by norm_num) e; omega
  have X6 : ∀ {i : ℤ}, 2 ≤ i → i < 6 → w i ≠ v 6 := fun a b e => by
    have := h.bounds hA a b (by norm_num) (by norm_num) e; omega
  have X5 : ∀ {i : ℤ}, 2 ≤ i → i < 6 → w i ≠ v 5 := fun {i} a b e => by
    have := h.bounds hA a b (by norm_num) (by norm_num) e
    have hi : i = 3 := by omega
    subst hi
    exact I2 (s := 4) (t := 5) (by norm_num) (h1.symm.trans e)
  have X0 : ∀ {j : ℤ}, 0 < j → j < 7 → w 0 ≠ v j := fun a b => by rw [h.e0]; exact I2 (by omega)
  have X1 : ∀ {j : ℤ}, 1 < j → j < 7 → w 1 ≠ v j := fun a b => by rw [h.e1]; exact I2 (by omega)
  have J1 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w s) (w t) := fun e => h.hw.toWlk.adj' e
  have J2 : ∀ {s t : ℤ}, t = s + 1 → Adj G (v s) (v t) := fun e => h.hv.toWlk.adj' e
  have p1 : w 6 = w 0 := h.hw.per' (by norm_num)
  have p2 : v 7 = v 0 := h.hv.per' (by norm_num)
  refine no_patch M okZ67 K.z67 ⟨0, by decide⟩ (by decide)
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (1, 6), (6, 4), (3, 7), (7, 8), (8, 0)] (by decide)
    ![w 0, w 1, w 2, w 3, w 4, w 5, v 2, v 5, v 6] ?_ ?_
  · nodup_split
    all_goals first
      | exact I1 (by omega) | exact I2 (by omega) | exact X2 (by omega) (by omega)
      | exact X5 (by omega) (by omega) | exact X6 (by omega) (by omega)
      | exact X0 (by omega) (by omega) | exact X1 (by omega) (by omega)
  · edges_split
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact J1 (by norm_num)
    · exact p1 ▸ J1 (s := 5) (t := 6) (by norm_num)
    · change Adj G (w 1) (v 2)
      rw [h.e1]; exact J2 (by norm_num)
    · change Adj G (v 2) (w 4)
      rw [h2]; exact J2 (by norm_num)
    · change Adj G (w 3) (v 5)
      rw [h1]; exact J2 (by norm_num)
    · exact J2 (by norm_num)
    · change Adj G (v 6) (w 0)
      rw [h.e0, ← p2]; exact J2 (by norm_num)

/-- Second form. -/
theorem no67' (M : Min G c) (K : Checks) (h : Two2 (Adj G) 6 7 w v) : ¬ (w 3 = v 5 ∧ w 4 = v 4) := by
  rintro ⟨h1, h2⟩
  refine no67 M K (h.flip (gir M K)) ⟨?_, ?_⟩
  · have a : w (1 - 3) = w 4 := (h.hw.per' (by norm_num)).symm
    have b : v (1 - 4) = v 4 := (h.hv.per' (by norm_num)).symm
    simp only [a, b, h2]
  · have a : w (1 - 4) = w 3 := (h.hw.per' (by norm_num)).symm
    have b : v (1 - 3) = v 5 := (h.hv.per' (by norm_num)).symm
    simp only [a, b, h1]

end

theorem Two2.symm {A : V → V → Prop} {n m : ℤ} {w v : ℤ → V} (h : Two2 A n m w v) : Two2 A m n v w :=
  ⟨h.hv, h.hw, h.e0.symm, h.e1.symm, h.e2.symm, h.e3.symm⟩

/-- Three faces around a vertex. Each of them starts where the one before ends. -/
structure Tri3 (G : Cubic V) (n0 n1 n2 : ℤ) (w0 w1 w2 : ℤ → V) : Prop where
  a : Two2 (Adj G) n1 n0 w1 (fun t => w0 (-t))
  b : Two2 (Adj G) n2 n1 w2 (fun t => w1 (-t))
  c : Two2 (Adj G) n0 n2 w0 (fun t => w2 (-t))

section
variable {n0 n1 n2 : ℤ} {w0 w1 w2 : ℤ → V}

theorem Tri3.rot (T : Tri3 G n0 n1 n2 w0 w1 w2) : Tri3 G n1 n2 n0 w1 w2 w0 := ⟨T.b, T.c, T.a⟩

theorem Tri3.refl (T : Tri3 G n0 n1 n2 w0 w1 w2) :
    Tri3 G n2 n1 n0 (fun t => w2 (-t)) (fun t => w1 (-t)) (fun t => w0 (-t)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using T.b.symm
  · simpa using T.a.symm
  · simpa using T.c.symm

/-- All vertices of the three faces are different when no two faces meet again. -/
theorem Tri3.apart (M : Min G c) (K : Checks) (T : Tri3 G n0 n1 n2 w0 w1 w2) (h0 : n0 ≤ 8) (h1 : n1 ≤ 8) (h2 : n2 ≤ 8)
    (k0 : 5 ≤ n0) (k1 : 5 ≤ n1) (k2 : 5 ≤ n2)
    (X0 : ∀ i j, 2 ≤ i → i < n1 → 2 ≤ j → j < n0 → w1 i ≠ w0 (-j))
    (X1 : ∀ i j, 2 ≤ i → i < n2 → 2 ≤ j → j < n1 → w2 i ≠ w1 (-j))
    (X2 : ∀ i j, 2 ≤ i → i < n0 → 2 ≤ j → j < n2 → w0 i ≠ w2 (-j)) :
    (∀ {s t : ℤ}, (s < t ∧ t < s + n0 ∨ t < s ∧ s < t + n0) → w0 s ≠ w0 t) ∧
    (∀ {s t : ℤ}, (s < t ∧ t < s + n1 ∨ t < s ∧ s < t + n1) → w1 s ≠ w1 t) ∧
    (∀ {s t : ℤ}, (s < t ∧ t < s + n2 ∨ t < s ∧ s < t + n2) → w2 s ≠ w2 t) ∧
    (∀ {s t : ℤ}, 0 ≤ s → s < n0 → 2 ≤ t → t ≤ n1 - 2 → w0 s ≠ w1 t) ∧
    (∀ {s t : ℤ}, 0 ≤ s → s < n0 → 1 ≤ t → t ≤ n2 - 2 → w0 s ≠ w2 t) ∧
    (∀ {s t : ℤ}, 1 ≤ s → s ≤ n2 - 2 → 2 ≤ t → t ≤ n1 - 2 → w2 s ≠ w1 t) := by
  have hA := gir M K
  have I0 : ∀ {s t : ℤ}, (s < t ∧ t < s + n0 ∨ t < s ∧ s < t + n0) → w0 s ≠ w0 t := fun a => T.c.hw.inj2 hA h0 a
  have I1 : ∀ {s t : ℤ}, (s < t ∧ t < s + n1 ∨ t < s ∧ s < t + n1) → w1 s ≠ w1 t := fun a => T.a.hw.inj2 hA h1 a
  have I2 : ∀ {s t : ℤ}, (s < t ∧ t < s + n2 ∨ t < s ∧ s < t + n2) → w2 s ≠ w2 t := fun a => T.b.hw.inj2 hA h2 a
  have e01 : w1 0 = w0 0 := by simpa using T.a.e0
  have e02 : w0 0 = w2 0 := by simpa using T.c.e0
  have s1 : w1 1 = w0 (n0 - 1) := by
    have := T.a.e1
    rw [this]
    exact (T.c.hw.per' (by ring)).symm
  have s2 : w2 1 = w1 (n1 - 1) := by
    have := T.b.e1
    rw [this]
    exact (T.a.hw.per' (by ring)).symm
  have s0 : w0 1 = w2 (n2 - 1) := by
    have := T.c.e1
    rw [this]
    exact (T.b.hw.per' (by ring)).symm
  have q0 : ∀ j, w0 (n0 - j) = w0 (-j) := fun j => T.c.hw.per' (by ring)
  have q1 : ∀ j, w1 (n1 - j) = w1 (-j) := fun j => T.a.hw.per' (by ring)
  have q2 : ∀ j, w2 (n2 - j) = w2 (-j) := fun j => T.b.hw.per' (by ring)
  refine ⟨I0, I1, I2, ?_, ?_, ?_⟩
  · intro s t a1 a2 a3 a4
    by_cases c0 : s = 0
    · rw [c0, ← e01]; exact I1 (by omega)
    by_cases c1 : s = n0 - 1
    · rw [c1, ← s1]; exact I1 (by omega)
    have := X0 t (n0 - s) a3 (by omega) (by omega) (by omega)
    rw [← q0, show n0 - (n0 - s) = s by ring] at this
    exact this.symm
  · intro s t a1 a2 a3 a4
    by_cases c0 : s = 0
    · rw [c0, e02]; exact I2 (by omega)
    by_cases c1 : s = 1
    · rw [c1, s0]; exact I2 (by omega)
    have := X2 s (n2 - t) (by omega) a2 (by omega) (by omega)
    rwa [← q2, show n2 - (n2 - t) = t by ring] at this
  · intro s t a1 a2 a3 a4
    by_cases c1 : s = 1
    · rw [c1, s2]; exact I1 (by omega)
    have := X1 s (n1 - t) (by omega) (by omega) (by omega) (by omega)
    rwa [← q1, show n1 - (n1 - t) = t by ring] at this

/-- The edges of the three faces in terms of the chosen names. -/
theorem Tri3.links (T : Tri3 G n0 n1 n2 w0 w1 w2) :
    Adj G (w0 (n0 - 1)) (w0 0) ∧ Adj G (w0 0) (w2 1) ∧ Adj G (w2 (n2 - 2)) (w0 1) ∧
    Adj G (w0 (n0 - 1)) (w1 2) ∧ Adj G (w1 (n1 - 2)) (w2 1) := by
  have e02 : w0 0 = w2 0 := by simpa using T.c.e0
  have s1 : w1 1 = w0 (n0 - 1) := by
    have := T.a.e1
    rw [this]
    exact (T.c.hw.per' (by ring)).symm
  have s2 : w2 1 = w1 (n1 - 1) := by
    have := T.b.e1
    rw [this]
    exact (T.a.hw.per' (by ring)).symm
  have s0 : w0 1 = w2 (n2 - 1) := by
    have := T.c.e1
    rw [this]
    exact (T.b.hw.per' (by ring)).symm
  have p0 : w0 n0 = w0 0 := T.c.hw.per' (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← p0]; exact T.c.hw.toWlk.adj' (by ring)
  · rw [e02]; exact T.b.hw.toWlk.adj' (by ring)
  · rw [s0]; exact T.b.hw.toWlk.adj' (by ring)
  · rw [← s1]; exact T.a.hw.toWlk.adj' (by ring)
  · rw [s2]; exact T.a.hw.toWlk.adj' (by ring)

/-- Faces 5, 6, 6 around a vertex do not occur. -/
theorem no566 (M : Min G c) (K : Checks) (T : Tri3 G 5 6 6 w0 w1 w2) : False := by
  have hA := gir M K
  obtain ⟨I0, I1, I2, Y01, Y02, Y21⟩ := T.apart M K (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun i j a b c d => T.a.apart hA (by norm_num) a b c d)
    (fun i j a b c d => T.b.apart66 hA (no66 M K T.b) a b c d)
    (fun i j a b c d => T.c.apart hA (by norm_num) a b c d)
  obtain ⟨l1, l2, l3, l4, l5⟩ := T.links
  norm_num at l1 l3 l4 l5
  have J0 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w0 s) (w0 t) := fun e => T.c.hw.toWlk.adj' e
  have J1 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w1 s) (w1 t) := fun e => T.a.hw.toWlk.adj' e
  have J2 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w2 s) (w2 t) := fun e => T.b.hw.toWlk.adj' e
  refine no_patch M okP566 K.p566 ⟨1, by decide⟩ (by decide)
    [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (9, 10), (10, 11), (4, 0), (0, 5), (8, 1), (4, 9), (11, 5)]
    (by decide) ![w0 0, w0 1, w0 2, w0 3, w0 4, w2 1, w2 2, w2 3, w2 4, w1 2, w1 3, w1 4] ?_ ?_
  · nodup_split
    all_goals first
      | exact I0 (by omega) | exact I1 (by omega) | exact I2 (by omega)
      | exact Y01 (by omega) (by omega) (by omega) (by omega)
      | exact Y02 (by omega) (by omega) (by omega) (by omega)
      | exact Y21 (by omega) (by omega) (by omega) (by omega)
  · edges_split
    all_goals first
      | exact J0 (by omega) | exact J1 (by omega) | exact J2 (by omega)
      | exact l1 | exact l2 | exact l3 | exact l4 | exact l5

/-- Faces 6, 6, 6 around a vertex do not occur. -/
theorem no666 (M : Min G c) (K : Checks) (T : Tri3 G 6 6 6 w0 w1 w2) : False := by
  have hA := gir M K
  obtain ⟨I0, I1, I2, Y01, Y02, Y21⟩ := T.apart M K (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun i j a b c d => T.a.apart66 hA (no66 M K T.a) a b c d)
    (fun i j a b c d => T.b.apart66 hA (no66 M K T.b) a b c d)
    (fun i j a b c d => T.c.apart66 hA (no66 M K T.c) a b c d)
  obtain ⟨l1, l2, l3, l4, l5⟩ := T.links
  norm_num at l1 l3 l4 l5
  have J0 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w0 s) (w0 t) := fun e => T.c.hw.toWlk.adj' e
  have J1 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w1 s) (w1 t) := fun e => T.a.hw.toWlk.adj' e
  have J2 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w2 s) (w2 t) := fun e => T.b.hw.toWlk.adj' e
  refine no_patch M okP666 K.p666 ⟨1, by decide⟩ (by decide)
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (7, 8), (8, 9), (10, 11), (11, 12), (5, 0), (0, 6), (9, 1),
      (5, 10), (12, 6)]
    (by decide) ![w0 0, w0 1, w0 2, w0 3, w0 4, w0 5, w2 1, w2 2, w2 3, w2 4, w1 2, w1 3, w1 4] ?_ ?_
  · nodup_split
    all_goals first
      | exact I0 (by omega) | exact I1 (by omega) | exact I2 (by omega)
      | exact Y01 (by omega) (by omega) (by omega) (by omega)
      | exact Y02 (by omega) (by omega) (by omega) (by omega)
      | exact Y21 (by omega) (by omega) (by omega) (by omega)
  · edges_split
    all_goals first
      | exact J0 (by omega) | exact J1 (by omega) | exact J2 (by omega)
      | exact l1 | exact l2 | exact l3 | exact l4 | exact l5

/-- Faces 5, 7, 6 around a vertex do not occur. -/
theorem no576 (M : Min G c) (K : Checks) (T : Tri3 G 5 7 6 w0 w1 w2) : False := by
  have hA := gir M K
  obtain ⟨I0, I1, I2, Y01, Y02, Y21⟩ := T.apart M K (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun i j a b c d => (T.a.symm.apart hA (Or.inr ⟨rfl, rfl⟩) c d a b).symm)
    (fun i j a b c d => T.b.apart67 hA (no67 M K T.b) (no67' M K T.b) a b c d)
    (fun i j a b c d => T.c.apart hA (by norm_num) a b c d)
  obtain ⟨l1, l2, l3, l4, l5⟩ := T.links
  norm_num at l1 l3 l4 l5
  have J0 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w0 s) (w0 t) := fun e => T.c.hw.toWlk.adj' e
  have J1 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w1 s) (w1 t) := fun e => T.a.hw.toWlk.adj' e
  have J2 : ∀ {s t : ℤ}, t = s + 1 → Adj G (w2 s) (w2 t) := fun e => T.b.hw.toWlk.adj' e
  refine no_patch M okP567 K.p567 ⟨0, by decide⟩ (by decide)
    [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (9, 10), (10, 11), (11, 12), (4, 0), (0, 5), (8, 1),
      (4, 9), (12, 5)]
    (by decide) ![w0 0, w0 1, w0 2, w0 3, w0 4, w2 1, w2 2, w2 3, w2 4, w1 2, w1 3, w1 4, w1 5] ?_ ?_
  · nodup_split
    all_goals first
      | exact I0 (by omega) | exact I1 (by omega) | exact I2 (by omega)
      | exact Y01 (by omega) (by omega) (by omega) (by omega)
      | exact Y02 (by omega) (by omega) (by omega) (by omega)
      | exact Y21 (by omega) (by omega) (by omega) (by omega)
  · edges_split
    all_goals first
      | exact J0 (by omega) | exact J1 (by omega) | exact J2 (by omega)
      | exact l1 | exact l2 | exact l3 | exact l4 | exact l5

/-- The three faces at a vertex of a smallest graph. -/
theorem corner_sum (M : Min G c) (K : Checks) (T : Tri3 G n0 n1 n2 w0 w1 w2) (h0 : 0 < n0) (h1 : 0 < n1) (h2 : 0 < n2) :
    (1 : ℚ) / n0 + 1 / n1 + 1 / n2 ≤ 59 / 120 := by
  have hA := gir M K
  have k0 := T.c.hw.five hA h0
  have k1 := T.a.hw.five hA h1
  have k2 := T.b.hw.five hA h2
  have a01 : ¬ (n0 = 5 ∧ n1 = 5) := by rintro ⟨rfl, rfl⟩; exact no55 M K T.a
  have a12 : ¬ (n1 = 5 ∧ n2 = 5) := by rintro ⟨rfl, rfl⟩; exact no55 M K T.b
  have a20 : ¬ (n2 = 5 ∧ n0 = 5) := by rintro ⟨rfl, rfl⟩; exact no55 M K T.c
  have inv : ∀ (n k : ℤ), 0 < k → k ≤ n → (1 : ℚ) / n ≤ 1 / k := by
    intro n k hk hkn
    apply one_div_le_one_div_of_le
    · exact_mod_cast hk
    · exact_mod_cast hkn
  by_cases big : 8 ≤ n0 ∨ 8 ≤ n1 ∨ 8 ≤ n2
  · have low : ∀ a b c : ℤ, 8 ≤ a → 5 ≤ b → 5 ≤ c → ¬ (b = 5 ∧ c = 5) → (1 : ℚ) / a + 1 / b + 1 / c ≤ 59 / 120 := by
      intro a b c ha hb hc hbc
      have x1 := inv a 8 (by norm_num) ha
      by_cases hb5 : b = 5
      · have x2 := inv b 5 (by norm_num) hb
        have x3 := inv c 6 (by norm_num) (by omega)
        norm_num at x1 x2 x3 ⊢
        linarith
      · have x2 := inv b 6 (by norm_num) (by omega)
        have x3 := inv c 5 (by norm_num) hc
        norm_num at x1 x2 x3 ⊢
        linarith
    rcases big with h | h | h
    · exact low _ _ _ h k1 k2 a12
    · have := low _ _ _ h k2 k0 a20
      linarith
    · have := low _ _ _ h k0 k1 a01
      linarith
  · push Not at big
    obtain ⟨b0, b1, b2⟩ := big
    interval_cases n0 <;> interval_cases n1 <;> interval_cases n2 <;>
      first
      | (norm_num; done)
      | exact absurd ⟨rfl, rfl⟩ a01
      | exact absurd ⟨rfl, rfl⟩ a12
      | exact absurd ⟨rfl, rfl⟩ a20
      | exact (no566 M K T).elim
      | exact (no566 M K T.rot).elim
      | exact (no566 M K T.rot.rot).elim
      | exact (no666 M K T).elim
      | exact (no576 M K T).elim
      | exact (no576 M K T.rot).elim
      | exact (no576 M K T.rot.rot).elim
      | exact (no576 M K T.refl).elim
      | exact (no576 M K T.refl.rot).elim
      | exact (no576 M K T.refl.rot.rot).elim

end

end BFS
