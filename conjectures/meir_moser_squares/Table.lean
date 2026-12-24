import conjectures.meir_moser_squares.SoundState

/-!
**The table of labels is in order**: one walk over the tree, entry by entry.
-/

namespace MeirMoser.Check

open Finset

/-- `k` entries of a leaf, read from `x`: the offsets go up; `c` of the last one. -/
noncomputable def seg (pw fw k : Nat) (c : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => br (Nat.ble pw x) false (c x))
    (fun _ ih x => frc (Nat.shiftRight x fw) fun x' => br (Nat.ble (Nat.mod x' pw) (Nat.mod x pw)) false (ih x')) k

/-- The entries `lo, ..., hi - 1` are in this tree, the first label is `n`; `c` of the label where the next entry starts. -/
noncomputable def Tab.chk (t : Tab) : Nat → Nat → Nat → (Nat → Bool) → Bool :=
  Tab.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Bool) → Bool)
    (fun l bs pw fw d lo hi n c => br (Nat.beq l lo) (br (Nat.beq (Nat.add bs (Nat.mod d pw)) n) (br (Nat.beq (Nat.mul pw P21) (Nat.pow 2 fw))
      (br (Nat.ble pw E0) (seg pw fw (Nat.sub hi lo) (fun x => frc (Nat.add bs x) c) d) false) false) false) false)
    (fun m _ _ al ar lo hi n c => br (Nat.ble (Nat.succ lo) m) (br (Nat.ble (Nat.succ m) hi) (al lo m n fun n' => ar m hi n' c) false) false) t

/-- The entries `lo, ..., hi - 1` cover the labels from `n` to `n' - 1` in order; the entries after them have no place. -/
def Seg (t : Tab) (lo hi n n' : ℕ) : Prop :=
  ∃ s : ℕ → ℕ, s lo = n ∧ s hi = n' ∧ (∀ i, lo ≤ i → i < hi → s i < s (i + 1) ∧ s (i + 1) ≤ s i + 2 ^ 28 ∧ (t.ent i).1 = s i ∧ (t.ent i).2.1 = s (i + 1) - s i) ∧
    ∀ i, hi ≤ i → (t.ent i).2.2 = 0

theorem Seg.nd {m lo hi n n₁ n' : ℕ} {l r : Tab} (h1 : lo < m) (h2 : m < hi) (hl : Seg l lo m n n₁) (hr : Seg r m hi n₁ n') : Seg (Tab.nd m l r) lo hi n n' := by
  obtain ⟨s, a1, a2, a3, _⟩ := hl
  obtain ⟨s', b1, b2, b3, b4⟩ := hr
  have el : ∀ i, i < m → (Tab.nd m l r).ent i = l.ent i := fun i hi => by rw [Tab.ent, ite_eq_right]; rw [ble_iff]; omega
  have er : ∀ i, m ≤ i → (Tab.nd m l r).ent i = r.ent i := fun i hi => by rw [Tab.ent, ite_eq_left (ble_iff.2 hi)]
  have e1 : ∀ i, i ≤ m → (fun i => if i < m then s i else s' i) i = s i := fun i hi => by
    beta_reduce
    split_ifs with h
    · rfl
    · rw [show i = m by omega, b1, a2]
  have e2 : ∀ i, m ≤ i → (fun i => if i < m then s i else s' i) i = s' i := fun i hi => ite_eq_right (by omega)
  refine ⟨fun i => if i < m then s i else s' i, (e1 _ h1.le).trans a1, (e2 _ h2.le).trans b2, fun i i1 i2 => ?_, fun i hi => by rw [er i (by omega)]; exact b4 i hi⟩
  by_cases hi : i < m
  · rw [e1 i hi.le, e1 (i + 1) hi, el i hi]; exact a3 i i1 hi
  · rw [e2 i (by omega), e2 (i + 1) (by omega), er i (by omega)]; exact b3 i (by omega) i2

theorem seg_sound {pw fw : ℕ} {c : ℕ → Bool} : ∀ {k x : ℕ}, seg pw fw k c x = true →
    x >>> (fw * k) < pw ∧ c (x >>> (fw * k)) = true ∧ ∀ i < k, x >>> (fw * i) % pw < x >>> (fw * (i + 1)) % pw := by
  intro k
  induction k with
  | zero =>
    intro x h
    have h' : br (Nat.ble pw x) false (c x) = true := h
    rw [br_eq] at h'
    split_ifs at h' with h1
    rw [ble_iff] at h1
    exact ⟨by simpa using h1, by simpa using h', fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro x h
    have h' : frc (Nat.shiftRight x fw) (fun x' => br (Nat.ble (Nat.mod x' pw) (Nat.mod x pw)) false (seg pw fw k c x')) = true := h
    rw [frc_eq, br_eq] at h'
    split_ifs at h' with h1
    rw [ble_iff] at h1
    obtain ⟨a1, a2, a3⟩ := ih h'
    have e : ∀ j, Nat.shiftRight x fw >>> (fw * j) = x >>> (fw * (j + 1)) := fun j => by
      show (x >>> fw) >>> (fw * j) = _
      rw [← Nat.shiftRight_add]; congr 1; ring
    rw [e] at a1 a2
    refine ⟨a1, a2, fun i hi => ?_⟩
    rcases i with _ | i
    · have : x >>> fw % pw = Nat.mod (Nat.shiftRight x fw) pw := rfl
      have e0 : x % pw = Nat.mod x pw := rfl
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.shiftRight_zero]
      omega
    · have := a3 i (by omega)
      rwa [e, e] at this

theorem Tab.chk_sound {t : Tab} : ∀ {lo hi n : ℕ} {c : ℕ → Bool}, t.chk lo hi n c = true → lo < hi → ∃ n', c n' = true ∧ Seg t lo hi n n' := by
  induction t with
  | lf l bs pw fw d =>
    intro lo hi n c h hlt
    have h' : br (Nat.beq l lo) (br (Nat.beq (Nat.add bs (Nat.mod d pw)) n) (br (Nat.beq (Nat.mul pw P21) (Nat.pow 2 fw))
      (br (Nat.ble pw E0) (seg pw fw (Nat.sub hi lo) (fun x => frc (Nat.add bs x) c) d) false) false) false) false = true := h
    rw [br_and, br_and, br_and, br_and, beq_iff, beq_iff, beq_iff, ble_iff] at h'
    obtain ⟨rfl, h1, h2, h3, h4⟩ := h'
    have h2 : pw * P21 = 2 ^ fw := h2
    have h1 : bs + d % pw = n := h1
    have hP : 0 < P21 := by decide
    have hp : 0 < pw := by
      rcases Nat.eq_zero_or_pos pw with h | h
      · rw [h, Nat.zero_mul] at h2; exact absurd h2.symm (pow_pos (by norm_num) fw).ne'
      · exact h
    have hE : E0 = 2 ^ 28 := by decide +kernel
    obtain ⟨a1, a2, a3⟩ := seg_sound h4
    have eh : ∀ i, d >>> (fw * i) / pw / P21 = d >>> (fw * (i + 1)) := fun i => by
      rw [Nat.div_div_eq_div_mul, h2, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add, Nat.mul_succ]
    have a1 : d >>> (fw * (hi - l)) < pw := a1
    refine ⟨bs + d >>> (fw * (hi - l)), by rw [frc_eq] at a2; exact a2, fun i => bs + d >>> (fw * (i - l)) % pw, by simpa using h1, ?_, fun i i1 i2 => ?_, fun i hi' => ?_⟩
    · beta_reduce; rw [Nat.mod_eq_of_lt a1]
    · beta_reduce
      have b1 := a3 (i - l) (by show i - l < hi - l; omega)
      have b2 := Nat.mod_lt (d >>> (fw * (i - l + 1))) hp
      rw [show i + 1 - l = i - l + 1 by omega]
      have e1 : d >>> (fw * (i - l)) % (pw * pw * P21) % pw = d >>> (fw * (i - l)) % pw := by rw [mul_assoc, Nat.mod_mul_right_mod]
      have e2 : d >>> (fw * (i - l)) % (pw * pw * P21) / pw / P21 = d >>> (fw * (i - l + 1)) % pw := by
        rw [show pw * pw * P21 = pw * (P21 * pw) by ring, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, eh]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · show bs + _ % pw = _; rw [e1]
      · show _ / pw / P21 - _ % pw = _; rw [e1, e2]; omega
    · show d >>> (fw * (i - l)) % (pw * pw * P21) / pw % P21 = 0
      have b1 : d >>> (fw * (i - l)) < pw := by
        refine lt_of_le_of_lt ?_ a1
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left fw (show hi - l ≤ i - l by omega))) (by positivity)
      rw [Nat.div_eq_of_lt ((Nat.mod_le _ _).trans_lt b1), Nat.zero_mod]
  | nd m l r ihl ihr =>
    intro lo hi n c h hlt
    have h' : br (Nat.ble (Nat.succ lo) m) (br (Nat.ble (Nat.succ m) hi) (l.chk lo m n fun n' => r.chk m hi n' c) false) false = true := h
    rw [br_and, br_and, ble_iff, ble_iff] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨n₁, a1, a2⟩ := ihl h3 h1
    obtain ⟨n', b1, b2⟩ := ihr a1 h2
    exact ⟨n', b1, a2.nd h1 h2 b2⟩

/-- One tree, checked by the kernel. -/
theorem Seg.of {t : Tab} {lo hi n n' : ℕ} (h : t.chk lo hi n (fun x => Nat.beq x n') = true) (hlt : lo < hi) : Seg t lo hi n n' := by
  obtain ⟨x, h1, h2⟩ := t.chk_sound h hlt
  rwa [beq_iff.1 h1] at h2

theorem Seg.ok {T : Tab} {N : ℕ} (h : Seg T 0 N 2000 (2 ^ 33)) : TabOk T N := by
  obtain ⟨s, h0, h1, h2, h3⟩ := h
  have mono : ∀ i j, i ≤ j → j ≤ N → s i ≤ s j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih => intro hN; exact (ih (by omega)).trans (h2 j (by omega) (by omega)).1.le
  have en : ∀ i < N, (T.ent i).1 + (T.ent i).2.1 = s (i + 1) := fun i hi => by
    obtain ⟨a1, a2, a3, a4⟩ := h2 i (Nat.zero_le i) hi; omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_, fun m hm1 hm2 => ?_⟩
  · by_contra hc; exact hi (h3 i (by omega))
  · rw [(h2 i (Nat.zero_le i) hi).2.2.1, ← h0]; exact mono 0 i (Nat.zero_le i) hi.le
  · obtain ⟨a1, a2, a3, a4⟩ := h2 i (Nat.zero_le i) hi; omega
  · obtain ⟨a1, a2, a3, a4⟩ := h2 i (Nat.zero_le i) hi; omega
  · rw [en i hi, ← h1]; exact mono _ _ hi le_rfl
  · rw [en i (by omega), (h2 j (Nat.zero_le j) hj).2.2.1]; exact mono _ _ hij hj.le
  · -- the last entry that starts at or before `m`
    have key : ∀ j ≤ N, m < s j → ∃ i < j, s i ≤ m ∧ m < s (i + 1) := by
      intro j
      induction j with
      | zero => intro _ h; omega
      | succ j ih =>
        intro hj h
        by_cases hc : m < s j
        · obtain ⟨i, i1, i2⟩ := ih (by omega) hc
          exact ⟨i, by omega, i2⟩
        · exact ⟨j, by omega, by omega, h⟩
    obtain ⟨i, i1, i2, i3⟩ := key N le_rfl (by omega)
    refine ⟨i, i1, mem_Ico.2 ?_⟩
    rw [en i i1, (h2 i (Nat.zero_le i) i1).2.2.1]; exact ⟨i2, i3⟩

end MeirMoser.Check
