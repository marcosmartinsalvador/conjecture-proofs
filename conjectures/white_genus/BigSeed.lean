import conjectures.white_genus.Seeds
import conjectures.white_genus.Tight
import conjectures.white_genus.TabGood

/-!
# Finite starting maps with thousands of darts

The same data as in `Seeds.lean` (one cyclic list of neighbour numbers per vertex, the part of
size `m` first, then the part of size `n`, then the part of size `l`), with checks that stay on
numbers and lists, so that maps with some thousands of darts can be checked too:

* `RowCk`: every list has no repetition, has no entry from the part of its own vertex, and has
  every vertex of the two other parts;
* `FaceCk`: face tracing closes after 3 steps from every dart between the two smaller parts, and
  after 3 or 4 steps from every dart that starts in the largest part.

By `faces_tight` such a map has no slack (`good_big`).
-/

namespace WhiteGenus

/-- The part of a vertex number. -/
def ptN (m n k : ℕ) : ℕ := if k < m then 1 else if k < m + n then 2 else 0

def rowN (L : List (List ℕ)) (v : ℕ) : List ℕ := L.getD v []

def nxN (L : List (List ℕ)) (v u : ℕ) : ℕ := seedNextIn ((rowN L v).headD 0) (rowN L v) u

/-- One step of face tracing on pairs of vertex numbers. -/
def stN (L : List (List ℕ)) (p : ℕ × ℕ) : ℕ × ℕ := (p.2, nxN L p.2 p.1)

def RowCk (l m n : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ v, v < m + n + l → (∀ x ∈ rowN L v, x < m + n + l ∧ ptN m n x ≠ ptN m n v) ∧
    (rowN L v).Nodup ∧ ∀ u, u < m + n + l → ptN m n u ≠ ptN m n v → u ∈ rowN L v

instance (l m n : ℕ) (L : List (List ℕ)) : Decidable (RowCk l m n L) := by
  unfold RowCk; infer_instance

def FaceCk (l m n : ℕ) (L : List (List ℕ)) : Prop :=
  (∀ a, a < l → ∀ b, b < m + n →
    (stN L)^[3] (m + n + a, b) = (m + n + a, b) ∨ (stN L)^[4] (m + n + a, b) = (m + n + a, b)) ∧
  ∀ b, b < m → ∀ c, c < n →
    (stN L)^[3] (b, m + c) = (b, m + c) ∧ (stN L)^[3] (m + c, b) = (m + c, b)

instance (l m n : ℕ) (L : List (List ℕ)) : Decidable (FaceCk l m n L) := by
  unfold FaceCk; infer_instance

theorem seedNextIn_getElem (r : List ℕ) (h : r.Nodup) (f : ℕ) (i : ℕ) (hi : i < r.length) :
    seedNextIn f r r[i] = if h' : i + 1 < r.length then r[i + 1] else f := by
  induction r generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    cases t with
    | nil =>
      have : i = 0 := by simp at hi; omega
      subst this; simp [seedNextIn]
    | cons y t =>
      cases i with
      | zero => simp [seedNextIn]
      | succ i =>
        have hne : x ≠ (y :: t)[i]'(by simpa using hi) := by
          intro e
          exact (List.nodup_cons.1 h).1 (e ▸ List.getElem_mem _)
        have := ih (List.nodup_cons.1 h).2 i (by simpa using hi)
        simp only [List.getElem_cons_succ, seedNextIn, ite_eq_right hne, this, List.length_cons,
          Nat.add_lt_add_iff_right]

theorem nx_getElem (r : List ℕ) (h : r.Nodup) (i : ℕ) (hi : i < r.length) :
    seedNextIn (r.headD 0) r r[i] = r[(i + 1) % r.length]'(Nat.mod_lt _ (by omega)) := by
  rw [seedNextIn_getElem r h _ i hi]
  split_ifs with h'
  · simp only [Nat.mod_eq_of_lt h']
  · have e : i + 1 = r.length := by omega
    simp only [e, Nat.mod_self]
    cases r with
    | nil => simp at hi
    | cons x t => simp

section

variable {l m n : ℕ}

theorem code_lt (v : V l m n) : seedCode v < m + n + l := by
  rcases v with a | b | c <;> simp only [seedCode]
  · have := a.2; omega
  · have := b.2; omega
  · have := c.2; omega

theorem ptN_eq (k : ℕ) :
    (k < m ∧ ptN m n k = 1) ∨ (m ≤ k ∧ k < m + n ∧ ptN m n k = 2) ∨ (m + n ≤ k ∧ ptN m n k = 0) := by
  unfold ptN
  by_cases h1 : k < m
  · exact Or.inl ⟨h1, ite_eq_left h1⟩
  · by_cases h2 : k < m + n
    · exact Or.inr (Or.inl ⟨by omega, h2, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by rw [ite_eq_right h1, ite_eq_right h2]⟩)

theorem part_code (v : V l m n) : (part v).val = ptN m n (seedCode v) := by
  have h := ptN_eq (m := m) (n := n) (seedCode v)
  rcases v with a | b | c
  · have e : seedCode (Sum.inl a : V l m n) = m + n + a.val := rfl
    have := a.2; rw [e] at h ⊢
    have e2 : (part (Sum.inl a : V l m n)).val = 0 := rfl
    rw [e2]; omega
  · have e : seedCode (Sum.inr (Sum.inl b) : V l m n) = b.val := rfl
    have := b.2; rw [e] at h ⊢
    have e2 : (part (Sum.inr (Sum.inl b) : V l m n)).val = 1 := rfl
    rw [e2]; omega
  · have e : seedCode (Sum.inr (Sum.inr c) : V l m n) = m + c.val := rfl
    have := c.2; rw [e] at h ⊢
    have e2 : (part (Sum.inr (Sum.inr c) : V l m n)).val = 2 := rfl
    rw [e2]; omega

theorem part_ne (u v : V l m n) :
    part u ≠ part v ↔ ptN m n (seedCode u) ≠ ptN m n (seedCode v) := by
  rw [← part_code, ← part_code, Ne, Ne, Fin.ext_iff]

theorem code_decode (hl : 0 < l) {k : ℕ} (hk : k < m + n + l) :
    seedCode (seedDecode l m n hl k) = k := by
  unfold seedDecode
  split_ifs with h1 h2 <;> simp only [seedCode]
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem code_inj {u v : V l m n} (h : seedCode u = seedCode v) : u = v := by
  rcases u with a | b | c <;> rcases v with a' | b' | c' <;> simp only [seedCode] at h
  · congr 1; ext; omega
  · have := b'.2; omega
  · have := c'.2; omega
  · have := b.2; omega
  · congr 2; ext; omega
  · have := b.2; omega
  · have := c.2; omega
  · have := b'.2; omega
  · congr 2; ext; omega

variable {L : List (List ℕ)}

theorem code_seedRot (hl : 0 < l) (h : RowCk l m n L) (v u : V l m n) (hu : part u ≠ part v) :
    seedCode (seedRot l m n hl L v u) = nxN L (seedCode v) (seedCode u) ∧
      nxN L (seedCode v) (seedCode u) ∈ rowN L (seedCode v) := by
  obtain ⟨h1, h2, h3⟩ := h (seedCode v) (code_lt v)
  have hm : seedCode u ∈ rowN L (seedCode v) :=
    h3 _ (code_lt u) ((part_ne _ _).1 hu)
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  have hx : nxN L (seedCode v) (seedCode u) ∈ rowN L (seedCode v) := by
    unfold nxN; rw [← e, nx_getElem _ h2 i hi]; exact List.getElem_mem _
  exact ⟨code_decode hl (h1 _ hx).1, hx⟩

theorem big_iter (hl : 0 < l) (h : RowCk l m n L) (v u : V l m n) (i : ℕ)
    (hi : i < (rowN L (seedCode v)).length) (e : (rowN L (seedCode v))[i] = seedCode u) (k : ℕ) :
    seedCode ((seedRot l m n hl L v)^[k] u) =
      (rowN L (seedCode v))[(i + k) % (rowN L (seedCode v)).length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨h1, h2, h3⟩ := h (seedCode v) (code_lt v)
  induction k with
  | zero => simp only [Function.iterate_zero, id, Nat.add_zero, Nat.mod_eq_of_lt hi, e]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hp : part ((seedRot l m n hl L v)^[k] u) ≠ part v := by
      rw [part_ne, ih]; exact (h1 _ (List.getElem_mem _)).2
    rw [(code_seedRot hl h v _ hp).1, ih]
    unfold nxN
    rw [nx_getElem _ h2 _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- The rotation system of the lists `L`. -/
def bigMk (l m n : ℕ) (hl : 0 < l) (L : List (List ℕ)) (h : RowCk l m n L) : Rot l m n where
  rot := seedRot l m n hl L
  nbr := by
    intro v u hu
    obtain ⟨e, hx⟩ := code_seedRot hl h v u hu
    rw [part_ne, e]
    exact ((h _ (code_lt v)).1 _ hx).2
  cyc := by
    intro v u w hu hw
    obtain ⟨-, -, h3⟩ := h (seedCode v) (code_lt v)
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem
      (h3 _ (code_lt u) ((part_ne _ _).1 hu))
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem
      (h3 _ (code_lt w) ((part_ne _ _).1 hw))
    refine ⟨j + (rowN L (seedCode v)).length - i, code_inj ?_⟩
    rw [big_iter hl h v u i hi ei]
    have : i + (j + (rowN L (seedCode v)).length - i) = j + (rowN L (seedCode v)).length := by omega
    simp only [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj, ej]

/-- The two vertex numbers of a dart. -/
def codeD (d : Dart l m n) : ℕ × ℕ := (seedCode d.1.1, seedCode d.1.2)

theorem codeD_inj {d e : Dart l m n} (h : codeD d = codeD e) : d = e := by
  unfold codeD at h
  rw [Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (code_inj h.1) (code_inj h.2))

theorem codeD_iter (hl : 0 < l) (h : RowCk l m n L) (k : ℕ) (d : Dart l m n) :
    codeD ((bigMk l m n hl L h).next^[k] d) = (stN L)^[k] (codeD d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    generalize (bigMk l m n hl L h).next^[k] d = e
    show (seedCode e.1.2, seedCode (seedRot l m n hl L e.1.2 e.1.1)) = _
    rw [(code_seedRot hl h _ _ e.2).1]
    rfl

/-- A map that passes the two checks has no slack. -/
theorem good_big (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 0 < l) (L : List (List ℕ)) (h : RowCk l m n L)
    (hF : FaceCk l m n L) : Good l m n 0 := by
  refine ⟨bigMk l m n hl L h, le_of_eq (faces_tight hn hm hl _ ?_ ?_).symm⟩
  · rintro ⟨⟨a | b | c, y⟩, hd⟩ h0
    · have hy : seedCode y < m + n := by
        rcases y with a' | b' | c'
        · exact absurd rfl hd
        · have := b'.2; simp only [seedCode]; omega
        · have := c'.2; simp only [seedCode]; omega
      rcases hF.1 a.1 a.2 _ hy with h3 | h3
      · exact Or.inl (codeD_inj (by rw [codeD_iter]; exact h3))
      · exact Or.inr (codeD_inj (by rw [codeD_iter]; exact h3))
    · exact absurd h0 (by simp [part])
    · exact absurd h0 (by simp [part])
  · rintro ⟨⟨a | b | c, y⟩, hd⟩ h1 h2
    · exact absurd rfl h1
    · rcases y with a' | b' | c'
      · exact absurd rfl h2
      · exact absurd rfl hd
      · exact codeD_inj (by rw [codeD_iter]; exact (hF.2 b.1 b.2 c'.1 c'.2).1)
    · rcases y with a' | b' | c'
      · exact absurd rfl h2
      · exact codeD_inj (by rw [codeD_iter]; exact (hF.2 b'.1 b'.2 c.1 c.2).2)
      · exact absurd rfl hd

end

end WhiteGenus
