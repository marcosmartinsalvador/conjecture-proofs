import conjectures.meir_moser_squares.SoundGrid3

/-!
**The checker is right, part 10**: the cells of a grid as boxes of their own.
-/

namespace MeirMoser.Check

open Finset

variable {r : ℕ}

/-- `a` is a sum of numbers rounded down. -/
def Und (e a : ℕ) (x : ℝ) : Prop := (a : ℝ) ≤ U * x ∧ U * x ≤ a + e

theorem Und.zero : Und 0 0 0 := by simp [Und]
theorem Und.add {e a n : ℕ} {x : ℝ} (h : Und e a x) (hn : 1 ≤ n) : Und (e + 1) (a + inv n) (x + 1 / n) := by
  have h1 := inv_le n; have h2 := lt_inv hn
  obtain ⟨h3, h4⟩ := h
  constructor <;> push_cast <;> rw [mul_add] <;> linarith
theorem Und.sub {e a a' : ℕ} {x x' : ℝ} (h : Und e a x) (h' : Und e a' x') (hx : x' ≤ x) : Near e (a - a') (x - x') := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  have := mul_le_mul_of_nonneg_left hx U_pos.le
  rcases le_total a' a with k | k
  · refine Near.mk ?_ ?_ <;> rw [Nat.cast_sub k, mul_sub] <;> linarith
  · have k' : (a : ℝ) ≤ a' := by exact_mod_cast k
    rw [Nat.sub_eq_zero_of_le k]
    refine Near.mk ?_ ?_ <;> rw [mul_sub] <;> push_cast <;> linarith
theorem Und.mono {e e' a : ℕ} {x : ℝ} (h : Und e a x) (he : e ≤ e') : Und e' a x :=
  ⟨h.1, h.2.trans (by have : (e : ℝ) ≤ e' := by exact_mod_cast he
                      linarith)⟩

/-- A list of `k` numbers for `f i, f (i + 1), ...` -/
def Ls (e : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → List ℕ → Prop
  | 0, _, X => X = []
  | k + 1, i, X => ∃ x X', X = x :: X' ∧ Und e x (f i) ∧ Ls e f k (i + 1) X'

theorem Ls.congr {e : ℕ} {f g : ℕ → ℝ} (h : ∀ i, f i = g i) : ∀ {k i X}, Ls e f k i X → Ls e g k i X
  | 0, _, _, hX => hX
  | _ + 1, i, _, ⟨x, X', a, b, c⟩ => ⟨x, X', a, h i ▸ b, Ls.congr h c⟩

theorem Ls.zeros : ∀ k i, Ls 0 (fun _ => 0) k i (List.replicate k 0)
  | 0, _ => rfl
  | k + 1, i => ⟨0, _, rfl, Und.zero, Ls.zeros k (i + 1)⟩

theorem hsum_succ' (a i : ℕ) : hsum a (i + 1) = hsum a i + 1 / ((a + i : ℕ) : ℝ) := by unfold hsum; rw [sum_range_succ]

/-- The last column has no cells. -/
theorem cel_last {a eX e r : ℕ} {fX : ℕ → ℝ} (ha : 1 ≤ a) : ∀ (k i : ℕ) (X : List ℕ) (g : ℕ) (s : Stk) (c : List ℕ → List ℕ → Stk → Stk), i + k + 1 = r →
    Ls eX fX (k + 1) i X → Und i g (hsum a i) →
    ∃ X' G', cel e X (a + i) [] g s c = c X' G' s ∧ Ls (eX + 1) (fun i => fX i + 1 / ((a + i : ℕ) : ℝ)) (k + 1) i X' ∧ Ls r (fun i => hsum a (i + 1)) k i G' := by
  intro k
  induction k with
  | zero =>
    intro i X g s c _ hX _
    obtain ⟨x, X', rfl, h1, h2⟩ := hX
    obtain rfl : X' = [] := h2
    exact ⟨_, _, rfl, ⟨_, _, rfl, h1.add (by omega), rfl⟩, rfl⟩
  | succ k ih =>
    intro i X g s c hk hX hg
    obtain ⟨x, X', rfl, h1, h2⟩ := hX
    obtain ⟨x₂, X'', rfl, h3, h4⟩ := h2
    have hg' : Und (i + 1) (g + inv (a + i)) (hsum a (i + 1)) := by rw [hsum_succ']; exact hg.add (by omega)
    obtain ⟨X₁, G₁, e1, e2, e3⟩ := ih (i + 1) (x₂ :: X'') (g + inv (a + i)) s (fun X' G' => c ((x + inv (a + i)) :: X') ((g + inv (a + i)) :: G')) (by omega) ⟨x₂, X'', rfl, h3, h4⟩ hg'
    exact ⟨_, _, e1, ⟨_, _, rfl, h1.add (by omega), e2⟩, ⟨_, _, rfl, hg'.mono (by omega), e3⟩⟩

theorem cel_sound {a eX e r : ℕ} {fX fG : ℕ → ℝ} (ha : 1 ≤ a) (he : eX ≤ e) (hr : r ≤ e) (hfX : ∀ i, fX (i + 1) ≤ fX i) (hfG : ∀ i, fG i ≤ hsum a (i + 1)) :
    ∀ (k i : ℕ) (X G : List ℕ) (g : ℕ) (s : Stk) (S : Multiset (ℝ × ℝ)) (c : List ℕ → List ℕ → Stk → Stk), i + k + 1 = r →
    Ls eX fX (k + 1) i X → Ls r fG k i G → Und i g (hsum a i) → StkR s S →
    ∃ X' G' s', cel e X (a + i) G g s c = c X' G' s' ∧ Ls (eX + 1) (fun i => fX i + 1 / ((a + i : ℕ) : ℝ)) (k + 1) i X' ∧ Ls r (fun i => hsum a (i + 1)) k i G' ∧
      StkR s' (fams k (fun t => fX (i + t) - fX (i + t + 1)) (fun t => hsum a (i + t + 1) - fG (i + t)) + S) := by
  intro k
  induction k with
  | zero =>
    intro i X G g s S c _ hX _ _ hs
    obtain ⟨x, X', rfl, h1, h2⟩ := hX
    obtain rfl : X' = [] := h2
    exact ⟨_, _, _, rfl, ⟨_, _, rfl, h1.add (by omega), rfl⟩, rfl, by rw [fams_zero, zero_add]; exact hs⟩
  | succ k ih =>
    intro i X G g s S c hk hX hG hg hs
    obtain ⟨x, X', rfl, h1, h2⟩ := hX
    obtain ⟨x₂, X'', rfl, h3, h4⟩ := h2
    obtain ⟨g₂, G', rfl, h5, h6⟩ := hG
    have hg' : Und (i + 1) (g + inv (a + i)) (hsum a (i + 1)) := by rw [hsum_succ']; exact hg.add (by omega)
    have hbox : StkR (Stk.box (x - x₂) (g + inv (a + i) - g₂) e s) ((fX i - fX (i + 1), hsum a (i + 1) - fG i) ::ₘ S) :=
      ⟨_, _, S, (h1.sub h3 (hfX i)).mono he, ((hg'.mono (by omega)).sub h5 (hfG i)).mono hr, sub_nonneg.2 (hfX i), sub_nonneg.2 (hfG i), hs, rfl⟩
    obtain ⟨X₁, G₁, s₁, e1, e2, e3, e4⟩ := ih (i + 1) (x₂ :: X'') G' (g + inv (a + i)) _ _ (fun X' G' => c ((x + inv (a + i)) :: X') ((g + inv (a + i)) :: G')) (by omega)
      ⟨x₂, X'', rfl, h3, h4⟩ h6 hg' hbox
    refine ⟨_, _, s₁, e1, ⟨_, _, rfl, h1.add (by omega), e2⟩, ⟨_, _, rfl, hg'.mono (by omega), e3⟩, ?_⟩
    convert e4 using 1
    rw [fams_succ]
    have e5 : ∀ t, i + 1 + t = i + (t + 1) := fun t => by ring
    simp only [e5, Nat.add_zero]
    rw [← Multiset.singleton_add]; abel

/-- The cells of one column. -/
noncomputable def cellB (r : ℕ) (l : Bl) (j : ℕ) : Multiset (ℝ × ℝ) := fams (r - 1) (fun i => (cellF r l i j).1) (fun i => (cellF r l i j).2)

theorem cellsF_eq (l : Bl) : cellsF r l = ∑ j ∈ range (ncol l - 1), cellB r l j := by
  unfold cellsF cellB
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (fams_eq_sum _ _ _).symm

theorem rsF_anti {l : Bl} (ok : BlOk r l) (i j : ℕ) : rsF r l (i + 1) j ≤ rsF r l i j :=
  sum_le_sum fun v _ => one_div_le_one_div_of_le (by have := col_pos ok; have := col_mono ok (Nat.zero_le v)
                                                     exact_mod_cast (by omega : 0 < col r l v + i)) (by exact_mod_cast (by omega))

/-- What the lists and the stack mean when the columns from `j` on are done. -/
def CSt (r : ℕ) (l : Bl) (S : Multiset (ℝ × ℝ)) (j : ℕ) (X G : List ℕ) (s : Stk) : Prop :=
  Ls (ncol l - j) (fun i => rsF r l i j) r 0 X ∧ ((j = ncol l ∧ G = []) ∨ (j < ncol l ∧ Ls r (fun i => hsum (col r l j) (i + 1)) (r - 1) 0 G)) ∧
    StkR s ((∑ v ∈ Ico j (ncol l - 1), cellB r l v) + S)

theorem CSt.step {l : Bl} {S : Multiset (ℝ × ℝ)} {j : ℕ} {X G : List ℕ} {s : Stk} {c : List ℕ → List ℕ → Stk → Stk} (hr : 1 ≤ r) (ok : BlOk r l) (hj : j < ncol l)
    (h : CSt r l S (j + 1) X G s) : ∃ X' G' s', cel (ncol l + r) X (col r l j) G 0 s c = c X' G' s' ∧ CSt r l S j X' G' s' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  have ha : 1 ≤ col (R + 1) l j := (show 1 ≤ col (R + 1) l 0 from col_pos ok).trans (col_mono ok (Nat.zero_le j))
  have e0 : ncol l - (j + 1) + 1 = ncol l - j := by omega
  have eX : ∀ i, rsF (R + 1) l i (j + 1) + 1 / ((col (R + 1) l j + i : ℕ) : ℝ) = rsF (R + 1) l i j := fun i => by
    unfold rsF; rw [sum_eq_sum_Ico_succ_bot hj, add_comm]
  have h00 : Und 0 0 (hsum (col (R + 1) l j) 0) := by have : hsum (col (R + 1) l j) 0 = 0 := by simp [hsum]
                                                      rw [this]; exact Und.zero
  rcases h2 with ⟨h4, rfl⟩ | ⟨h4, h5⟩
  · obtain ⟨X', G', e1, e2, e3⟩ := cel_last (e := ncol l + (R + 1)) (c := c) (r := R + 1) (s := s) ha R 0 X 0 (by omega) h1 h00
    refine ⟨X', G', s, e1, e0 ▸ e2.congr eX, Or.inr ⟨hj, e3⟩, ?_⟩
    rw [Ico_eq_empty (by omega)] at h3 ⊢; exact h3
  · obtain ⟨X', G', s', e1, e2, e3, e4⟩ := cel_sound (e := ncol l + (R + 1)) (c := c) ha (by omega) (by omega) (fun i => rsF_anti ok i (j + 1)) (fun i => hsum_anti ha (by
        have := col_grow ok j; omega) (i + 1)) R 0 X G 0 s _ (by omega) h1 h5 h00 h3
    refine ⟨X', G', s', e1, e0 ▸ e2.congr eX, Or.inr ⟨hj, e3⟩, ?_⟩
    rw [sum_eq_sum_Ico_succ_bot (show j < ncol l - 1 by omega), add_assoc]
    have e5 : cellB (R + 1) l j = fams R (fun t => rsF (R + 1) l (0 + t) (j + 1) - rsF (R + 1) l (0 + t + 1) (j + 1))
        (fun t => hsum (col (R + 1) l j) (0 + t + 1) - hsum (col (R + 1) l (j + 1)) (0 + t + 1)) := by
      unfold cellB cellF; simp only [Nat.zero_add, Nat.add_sub_cancel]
    rw [e5]; exact e4

/-- The columns of a block. -/
theorem cbk_sound {l : Bl} {S : Multiset (ℝ × ℝ)} {c : List ℕ → List ℕ → Stk → Stk} {n j₀ : ℕ} (hr : 1 ≤ r) (ok : BlOk r l) : ∀ (q : ℕ) (X G : List ℕ) (s : Stk),
    (∀ t < q, col r l (j₀ + t) = n + t * r) → j₀ + q ≤ ncol l → CSt r l S (j₀ + q) X G s →
    ∃ X' G' s', cbk (ncol l + r) r q c (n + (q - 1) * r) X G s = c X' G' s' ∧ CSt r l S j₀ X' G' s' := by
  intro q
  induction q with
  | zero => intro X G s _ _ h; exact ⟨X, G, s, rfl, h⟩
  | succ q ih =>
    intro X G s hcol hq h
    obtain ⟨X₁, G₁, s₁, e1, e2⟩ := CSt.step (c := cbk (ncol l + r) r q c (n + (q + 1 - 1) * r - r)) hr ok (show j₀ + q < ncol l by omega) h
    rw [hcol q (by omega)] at e1
    have e3 : cbk (ncol l + r) r (q + 1) c (n + (q + 1 - 1) * r) X G s = cbk (ncol l + r) r q c (n + (q + 1 - 1) * r - r) X₁ G₁ s₁ := e1
    rw [e3]
    cases q with
    | zero => exact ⟨X₁, G₁, s₁, rfl, e2⟩
    | succ q =>
      have e4 : n + (q + 1 + 1 - 1) * r - r = n + (q + 1 - 1) * r := by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.succ_mul]; omega
      rw [e4]
      exact ih X₁ G₁ s₁ (fun t ht => hcol t (by omega)) (by omega) e2

theorem cls_sound {L : Bl} {S : Multiset (ℝ × ℝ)} (hr : 1 ≤ r) (ok : BlOk r L) : ∀ (l : Bl) (X G : List ℕ) (s : Stk),
    (∀ v < ncol l, col r L v = col r l v) → ncol l ≤ ncol L → CSt r L S (ncol l) X G s → StkR (cls (ncol L + r) r (up l) X G s) (cellsF r L + S) := by
  intro l
  induction l with
  | nil =>
    intro X G s _ _ h
    rw [cellsF_eq, range_eq_Ico]; exact h.2.2
  | cons x l ih =>
    obtain ⟨n, q, z⟩ := x
    intro X G s hcol hle h
    obtain ⟨X₁, G₁, s₁, e1, e2⟩ := cbk_sound (c := cls (ncol L + r) r (up l)) (n := n) (j₀ := ncol l) hr ok q X G s (fun t ht => by
      rw [hcol _ (show ncol l + t < ncol l + q by omega), col_ge]) hle h
    have e3 : cls (ncol L + r) r (up ((n, q, z) :: l)) X G s = cls (ncol L + r) r (up l) X₁ G₁ s₁ := e1
    rw [e3]
    have hl : ncol l ≤ ncol ((n, q, z) :: l) := Nat.le_add_right _ _
    exact ih X₁ G₁ s₁ (fun v hv => by rw [hcol v (by omega), col_lt hv]) (hl.trans hle) e2

/-- All cells as boxes. -/
theorem cls_all {l : Bl} {s : Stk} {S : Multiset (ℝ × ℝ)} (hr : 1 ≤ r) (ok : BlOk r l) (hs : StkR s S) :
    StkR (cls (ncol l + r) r (up l) (List.replicate r 0) [] s) (cellsF r l + S) := by
  refine cls_sound hr ok l _ _ _ (fun _ _ => rfl) le_rfl ⟨?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
  · rw [Nat.sub_self]
    exact (Ls.zeros r 0).congr fun i => by unfold rsF; rw [Ico_self, sum_empty]
  · rw [Ico_eq_empty (by omega), sum_empty, zero_add]; exact hs

end MeirMoser.Check
