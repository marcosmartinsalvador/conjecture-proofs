import conjectures.hibbard_deletion_coin.Ops

/-! The two walkers of the textbook rule: they never meet from the front. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The search does not pass a known key. -/
lemma Leaf.le_of_occ {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ}
    (hl : Leaf p b A A' z) {r t : ℤ} {y : ℕ} (hr : A (slot n r) = {lev n M r}) (h1 : 1 ≤ y)
    (hy : r = p + sg b * y + n * M * t) : z ≤ y := by
  by_contra hc
  push Not at hc
  have h2 := hl.swept y h1 hc
  rw [hy, slot_add_mul, lev_add_mul] at hr
  rw [sub_singleton (hl.sub _) hr (hl.ne _)] at h2
  simp at h2

/-- `u` and `v` in order on the side `e`, at most once around the circle. -/
structure PC (u v : ι) (e : Bool) (A : Fin n → Finset (Fin M)) (s : ι → Walker) : Prop where
  ok : Ok A s
  wf : Wf s
  pos : 0 < sg e * ((s v).loc - (s u).loc)
  le : sg e * ((s v).loc - (s u).loc) ≤ n * M

lemma sg_eq (e : Bool) : sg e = 1 ∨ sg e = -1 := by cases e <;> simp [sg]

omit [Fintype ι] [DecidableEq ι] in
/-- What the two searches from a key at `u` or `v` can find. -/
lemma PC.len {u v : ι} {e : Bool} {A A3 : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : PC u v e A s) {a : ι} {zp zm zv : ℕ} (hl : L3 (s a).loc (s v).loc e A A3 zp zm zv) :
    1 ≤ zp ∧ 1 ≤ zm ∧ 1 ≤ zv ∧ zp < n * M ∧ zm < n * M ∧ zv < n * M ∧
    (slot n (s u).loc = slot n (s a).loc → slot n (s v).loc = slot n (s a).loc →
      sg e * ((s v).loc - (s u).loc) = n * M) ∧
    (slot n (s u).loc = slot n (s a).loc → slot n (s v).loc ≠ slot n (s a).loc →
      zp ≤ sg e * ((s v).loc - (s u).loc) ∧ zm + sg e * ((s v).loc - (s u).loc) ≤ n * M) ∧
    (slot n (s v).loc = slot n (s a).loc → slot n (s u).loc ≠ slot n (s a).loc →
      zm ≤ sg e * ((s v).loc - (s u).loc) ∧ zp + sg e * ((s v).loc - (s u).loc) ≤ n * M) := by
  obtain ⟨A1, A2, hp, hm, hv⟩ := hl.ex
  have hq0 := h.pos
  have hq1 := h.le
  obtain ⟨q, hq⟩ : ∃ q : ℕ, sg e * ((s v).loc - (s u).loc) = q :=
    ⟨(sg e * ((s v).loc - (s u).loc)).toNat, by omega⟩
  have hse := sg_mul_self e
  have hV : (s v).loc = (s u).loc + sg e * q := by rw [← hq, ← mul_assoc, hse]; ring
  have hlt : slot n (s v).loc ≠ slot n (s u).loc → (q : ℤ) < n * M := by
    intro hne
    refine lt_of_le_of_ne (by rw [← hq]; exact hq1) fun hc => hne ?_
    rw [hV, hc, show (s u).loc + sg e * ((n : ℤ) * M) = (s u).loc + n * M * sg e by ring,
      slot_add_mul]
  refine ⟨hp.one, hm.one, hv.one, hp.lt, hm.lt, hv.lt, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_⟩
  · obtain ⟨t, ht⟩ := loc_eq h.ok (h2.trans h1.symm)
    have h3 : sg e * ((s v).loc - (s u).loc) = n * M * (sg e * t) := by rw [ht]; ring
    rw [h3] at hq0 hq1 ⊢
    have hN := nM_pos (n := n) (M := M)
    have h4 : 0 < sg e * t := pos_of_mul_pos_right hq0 hN.le
    have h5 : sg e * t ≤ 1 := by
      by_contra hc; push Not at hc
      nlinarith
    have h6 : sg e * t = 1 := by omega
    rw [h6, mul_one]
  · obtain ⟨t, ht⟩ := loc_eq h.ok h1
    have hqN := hlt (h1 ▸ h2)
    rw [hq] at hq0 ⊢
    constructor
    · exact_mod_cast hp.le_of_occ (h.ok.occ v) (y := q) (t := t) (by omega)
        (by rw [hV, ht]; ring)
    · have h3 := hm.le_of_occ (hp.occ (h.ok.occ v)) (y := n * M - q) (t := t + sg e)
        (by zify at *; omega) (by
          rw [hV, ht, sg_not, Nat.cast_sub (by exact_mod_cast hqN.le)]; push_cast; ring)
      have h4 : q ≤ n * M := by exact_mod_cast hqN.le
      have : zm + q ≤ n * M := by omega
      exact_mod_cast this
  · obtain ⟨t, ht⟩ := loc_eq h.ok h1
    have hqN := hlt (h1 ▸ Ne.symm h2)
    rw [hq] at hq0 ⊢
    have hU : (s u).loc = (s v).loc - sg e * q := by rw [hV]; ring
    constructor
    · exact_mod_cast hm.le_of_occ (hp.occ (h.ok.occ u)) (y := q) (t := t) (by omega)
        (by rw [hU, ht, sg_not]; ring)
    · have h3 := hp.le_of_occ (h.ok.occ u) (y := n * M - q) (t := t - sg e)
        (by zify at *; omega) (by
          rw [hU, ht, Nat.cast_sub (by exact_mod_cast hqN.le)]; push_cast; ring)
      have h4 : q ≤ n * M := by exact_mod_cast hqN.le
      have : zp + q ≤ n * M := by omega
      exact_mod_cast this

omit [Fintype ι] [DecidableEq ι] in
lemma go_loc (out : ℤ → Bool) (w : Walker) (d : ℤ) : (w.go out d).loc = w.loc + d := rfl

omit [Fintype ι] in
lemma stt_mv {tr : Bool} (out : ℤ → Bool) {u v : ι} {e : Bool} {j : Fin n} {b : Bool}
    {zp zm : ℕ} (zv : ℕ) {s : ι → Walker} (hc : ¬ (tr = true ∧ isC u v e j b zp zm s)) :
    stt tr out u v e j b zp zm zv s = mvf out e j b zp zm s := by
  unfold stt; rw [if_neg hc]

omit [Fintype ι] in
lemma stt_u {tr : Bool} (out : ℤ → Bool) {u v : ι} {e : Bool} {j : Fin n} {b : Bool}
    {zp zm : ℕ} (zv : ℕ) {s : ι → Walker} (hc : tr = true ∧ isC u v e j b zp zm s) :
    stt tr out u v e j b zp zm zv s u =
      if slot n (s u).loc = j then (s u).go out (sg e * zp) else s u := by
  unfold stt; rw [if_pos hc]; simp only [if_true]

omit [Fintype ι] in
lemma stt_v {tr : Bool} (out : ℤ → Bool) {u v : ι} (huv : u ≠ v) {e : Bool} {j : Fin n} {b : Bool}
    {zp zm : ℕ} (zv : ℕ) {s : ι → Walker} (hc : tr = true ∧ isC u v e j b zp zm s) :
    stt tr out u v e j b zp zm zv s v = (s v).go out (sg e *
      (if slot n (s u).loc = j ∧ (s u).loc + sg e * zp = (s v).loc then zv else zp : ℕ)) := by
  unfold stt; rw [if_pos hc]; simp only [huv.symm, if_true, if_false]

omit [Fintype ι] [DecidableEq ι] in
lemma mvf_loc (out : ℤ → Bool) (e : Bool) (j : Fin n) (b : Bool) (zp zm : ℕ) (s : ι → Walker)
    (i : ι) : (mvf out e j b zp zm s i).loc = (s i).loc +
      if slot n (s i).loc = j then sg e * (if b then (zp : ℤ) else -zm) else 0 := by
  unfold mvf mv
  split_ifs <;> simp [go_loc]

/-- The gap after an update. -/
lemma PC.gap {u v : ι} (huv : u ≠ v) {e : Bool} {A A3 : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : PC u v e A s) (tr : Bool) (out : ℤ → Bool) {a : ι} (b : Bool) {zp zm zv : ℕ}
    (hl : L3 (s a).loc (s v).loc e A A3 zp zm zv) :
    let s' := stt tr out u v e (slot n (s a).loc) b zp zm zv s
    0 ≤ sg e * ((s' v).loc - (s' u).loc) ∧ sg e * ((s' v).loc - (s' u).loc) ≤ n * M ∧
    (tr = true ∨ ¬ isC u v e (slot n (s a).loc) b zp zm s →
      0 < sg e * ((s' v).loc - (s' u).loc)) ∧
    (¬ isC u v e (slot n (s a).loc) b zp zm s →
      sg e * ((s' v).loc - (s' u).loc) ≤ sg e * ((s v).loc - (s u).loc) + max zp zm) ∧
    (isC u v e (slot n (s a).loc) b zp zm s →
      sg e * ((s' v).loc - (s' u).loc) ≤ zp + zm + zv) := by
  obtain ⟨p1, m1, v1, p2, m2, v2, h1, h2, h3⟩ := h.len hl
  have hq0 := h.pos
  have hq1 := h.le
  have hse := sg_mul_self e
  have hz1 : zp ≤ max zp zm := le_max_left _ _
  have hz2 : zm ≤ max zp zm := le_max_right _ _
  generalize max zp zm = mx at hz1 hz2 ⊢
  intro s'
  have hN : ((n * M : ℕ) : ℤ) = n * M := by push_cast; rfl
  rw [← hN] at h1 h2 h3 hq1 ⊢
  generalize n * M = N at *
  set j := slot n (s a).loc with hj
  have hC : isC u v e j b zp zm s ↔ (slot n (s u).loc = j ∧ sg e * ((s v).loc - (s u).loc) = zp) ∨
      (slot n (s v).loc = j ∧ b = false ∧ sg e * ((s v).loc - (s u).loc) = zm) := by
    unfold isC
    have e1 : (s u).loc + sg e * zp = (s v).loc ↔ sg e * ((s v).loc - (s u).loc) = zp := by
      rcases sg_eq e with he | he <;> rw [he] <;> constructor <;> intro h <;> linarith
    have e2 : (s v).loc - sg e * zm = (s u).loc ↔ sg e * ((s v).loc - (s u).loc) = zm := by
      rcases sg_eq e with he | he <;> rw [he] <;> constructor <;> intro h <;> linarith
    rw [e1, e2]
  have hmv : ¬ (tr = true ∧ isC u v e j b zp zm s) → sg e * ((s' v).loc - (s' u).loc) =
      sg e * ((s v).loc - (s u).loc) +
        (if slot n (s v).loc = j then (if b then (zp : ℤ) else -zm) else 0) -
        (if slot n (s u).loc = j then (if b then (zp : ℤ) else -zm) else 0) := by
    intro hc
    simp only [s']
    rw [stt_mv out zv hc, mvf_loc, mvf_loc]
    generalize (if b then (zp : ℤ) else -zm) = δ
    split_ifs <;> first
      | linear_combination (0 : ℤ) * hse
      | linear_combination δ * hse
      | linear_combination (-δ) * hse
  have hct : tr = true ∧ isC u v e j b zp zm s → sg e * ((s' v).loc - (s' u).loc) =
      sg e * ((s v).loc - (s u).loc) +
        (if slot n (s u).loc = j ∧ sg e * ((s v).loc - (s u).loc) = zp then (zv : ℤ) else zp) -
        (if slot n (s u).loc = j then (zp : ℤ) else 0) := by
    intro hc
    have e1 : (s u).loc + sg e * zp = (s v).loc ↔ sg e * ((s v).loc - (s u).loc) = zp := by
      rcases sg_eq e with he | he <;> rw [he] <;> constructor <;> intro h <;> linarith
    simp only [s']
    rw [stt_u out zv hc, stt_v out huv zv hc]
    simp only [e1]
    clear hmv hC
    split_ifs with h4 h5 h5 h5
    · rw [go_loc, go_loc]; linear_combination ((zv : ℤ) - zp) * hse
    · exact absurd h4.1 h5
    · rw [go_loc, go_loc]; ring
    · rw [go_loc]; linear_combination (zp : ℤ) * hse
  generalize sg e * ((s' v).loc - (s' u).loc) = q' at *
  generalize sg e * ((s v).loc - (s u).loc) = q at *
  rw [hC] at hmv hct ⊢
  clear hC hl h hj hse s'
  by_cases hu : slot n (s u).loc = j <;> by_cases hv : slot n (s v).loc = j <;>
    simp only [hu, hv, ne_eq, true_and, false_and, or_false, false_or, if_true, if_false, forall_const,
      not_true_eq_false, not_false_eq_true, IsEmpty.forall_iff] at h1 h2 h3 hmv hct ⊢ <;>
    clear hu hv <;> cases tr <;> cases b <;>
    simp only [true_and, false_and, reduceCtorEq, if_true, if_false, or_false, false_or, true_or,
      Bool.false_eq_true, not_false_eq_true, forall_const, IsEmpty.forall_iff] at hmv hct ⊢
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try intro) <;> (try split_ifs at hct) <;> omega

lemma cl_pc (hn : 3 ≤ n) (out : ℤ → Bool) {u v : ι} (huv : u ≠ v) (e : Bool) :
    Cl (n := n) (M := M) true out u v e (PC u v e) where
  ok h := h.ok
  fresh h j hj := ⟨h.ok.fresh fun hh => hj (mem_slots.2 hh), h.wf, h.pos, h.le⟩
  hop h a b _ _ _ _ hl := by
    have h1 := h.gap huv true out b hl
    exact ⟨h.ok.stt hn true out b hl, h.wf.stt true out u v e _ b _ _ _, h1.2.2.1 (Or.inl rfl),
      h1.2.1⟩

end Coin
