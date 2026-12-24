import conjectures.hibbard_deletion_coin.Arcs2
import conjectures.hibbard_deletion_coin.Ages

/-! The average over runs of a sum over the new keys, as averages over a new key. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The average over a new key, `w` updates after it came, of a function of the keys and of the places
of the key and its two neighbours. -/
noncomputable def Fw (o : Way) (w : ℕ) (f : (Fin n → Fin M) → (Fin 3 → ℤ) → ℝ) : ℝ :=
  Bi o fun c s => (itr Q o w fun c s => f c fun i => (s i).loc) c s

lemma Fw_eq (o : Way) (w : ℕ) (f : (Fin n → Fin M) → (Fin 3 → ℤ) → ℝ) :
    Fw o w f = (∑ a : Fin n, cav (fun _ => univ) fun c : Fin n → Fin M =>
      lav n M o w fun l => f (crun c l) fun i => lrun c l (lo3 c a i)) / n := by
  unfold Fw Bi
  congr 1
  refine sum_congr rfl fun a _ => cav_congr fun c _ => ?_
  have h := Q_iter_eq_lav o o.out (fun c (s : Fin 3 → Walker) => f c fun i => (s i).loc) w c (tr3 o c a)
  refine h.trans ?_
  congr 1
  funext l
  congr 1
  funext i
  rw [wrun_loc]
  exact congrArg _ (congrFun (tr3_loc o c a) i)

lemma bs_first (c : Fin n → Fin M) (p : Fin n × Bool × Fin M) (l : List (Fin n × Bool × Fin M)) :
    bs c (p :: l) 0 = fun i => lrun (update c p.1 p.2.2) l (lo3 (update c p.1 p.2.2) p.1 i) := rfl

lemma bs_drop (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (i : ℕ) :
    bs c l i = bs (crun c (l.take i)) (l.drop i) 0 := by
  funext m
  unfold bs sl
  rw [zero_add, List.take_add, crun_append, List.drop_drop]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, add_zero]

lemma av_first (o : Way) (w : ℕ) (f : (Fin n → Fin M) → (Fin 3 → ℤ) → ℝ) :
    av o (w + 1) (fun c l => f (crun c l) (bs c l 0)) = Fw o.sw w f := by
  rw [Fw_eq]
  unfold av
  simp only [lav, bs_first, crun]
  rw [cav_div, cav_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [cav_sum]
  simp only [cav_const_mul]
  have h : cav (fun _ => univ) (fun c : Fin n → Fin M => (∑ v, lav n M o.sw w fun l =>
      f (crun (update c j v) l) fun i => lrun (update c j v) l (lo3 (update c j v) j i)) / M) =
      cav (fun _ => univ) fun c : Fin n → Fin M =>
        lav n M o.sw w fun l => f (crun c l) fun i => lrun c l (lo3 c j i) := by
    rw [cav_fresh (A := fun _ => univ) (i := j) univ_nonempty fun c =>
      lav n M o.sw w fun l => f (crun c l) fun i => lrun c l (lo3 c j i)]
    congr 1
    exact update_eq_self j _
  rw [sum_congr rfl fun b _ => by rw [h], o.sum_const]

/-- The sum over the new keys, averaged over the runs. -/
theorem av_births (o : Way) (W : ℕ) (f : (Fin n → Fin M) → (Fin 3 → ℤ) → ℝ) :
    av o W (fun c l => ∑ i ∈ range W, f (crun c l) (bs c l i)) =
      ∑ i ∈ range W, Fw (o.at (i + 1)) (W - 1 - i) f := by
  rw [av_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have e : W = i + (W - 1 - i + 1) := by omega
  have h := av_drop (n := n) (M := M) o i (W - 1 - i + 1) fun c l => f (crun c l) (bs c l 0)
  rw [← e, av_first, ← Way.at_succ'] at h
  rw [← h]
  congr 1
  funext c l
  rw [← bs_drop, ← crun_append, List.take_append_drop]

/-! ### Both sides -/

lemma pair_at (φ : Way → ℝ) (o : Way) (k : ℕ) : φ (o.at k) + φ (o.sw.at k) = φ o + φ o.sw := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    rw [Way.at_succ, Way.at_succ, ih, Way.sw_sw]; ring

/-- Functions of the places that do not change under the mirror image. -/
def Mir (n M : ℕ) (g g' : (Fin 3 → ℤ) → ℝ) : Prop :=
  ∀ (K : ℤ) (y : Fin 3 → ℤ), g' y = g fun i => 2 * 0 - y (Fin.rev i) + n * M * K

lemma Fw_mir {g g' : (Fin 3 → ℤ) → ℝ} (hg : Mir n M g g') (o : Way) (w : ℕ) :
    Fw (n := n) (M := M) o.sw w (fun _ => g) = Fw (n := n) (M := M) o w fun _ => g' :=
  Bi_refl o o.sw rfl w g g' hg

lemma Fw_at {g : (Fin 3 → ℤ) → ℝ} (hg : Mir n M g g) (o : Way) (w k : ℕ) :
    Fw (n := n) (M := M) (o.at k) w (fun _ => g) = Fw (n := n) (M := M) o w fun _ => g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Way.at_succ', Fw_mir hg, ih]

lemma sum_Fw {g : (Fin 3 → ℤ) → ℝ} (hg : Mir n M g g) (o : Way) (W : ℕ) :
    ∑ i ∈ range W, Fw (n := n) (M := M) (o.at (i + 1)) (W - 1 - i) (fun _ => g) =
      ∑ w ∈ range W, Fw (n := n) (M := M) o w fun _ => g := by
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Fw_at hg, show W - 1 - (W - 1 - i) = i by omega]

open Classical in
/-- One if the three places are in different slots. -/
noncomputable def alL (n : ℕ) [NeZero n] (y : Fin 3 → ℤ) : ℝ :=
  if slot n (y 0) ≠ slot n (y 1) ∧ slot n (y 1) ≠ slot n (y 2) ∧ slot n (y 0) ≠ slot n (y 2) then 1 else 0

lemma al_eq (s : Fin 3 → Walker) : al n s = alL n fun i => (s i).loc := by
  unfold al alL Al
  congr

lemma alL_nonneg (y : Fin 3 → ℤ) : 0 ≤ alL n y := by unfold alL; split_ifs <;> norm_num

omit [NeZero M] in
lemma slot_mir (K a b : ℤ) : slot n (2 * 0 - a + n * M * K) = slot n (2 * 0 - b + n * M * K) ↔
    slot n a = slot n b := by
  rw [slot_eq_iff, slot_eq_iff]
  have e : 2 * 0 - a + n * M * K - (2 * 0 - b + n * M * K) = -(a - b) := by ring
  rw [e, dvd_neg]

omit [NeZero M] in
lemma alL_mir (K : ℤ) (y : Fin 3 → ℤ) :
    alL n (fun i => 2 * 0 - y (Fin.rev i) + n * M * K) = alL n y := by
  unfold alL
  simp only [ne_eq, slot_mir]
  congr 1
  apply propext
  change ¬ slot n (y 2) = slot n (y 1) ∧ ¬ slot n (y 1) = slot n (y 0) ∧ ¬ slot n (y 2) = slot n (y 0) ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h2 h.symm, fun h => h1 h.symm, fun h => h3 h.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h2 h.symm, fun h => h1 h.symm, fun h => h3 h.symm⟩

/-- The two parts of the arc, in units of `M`. -/
noncomputable def xl (M : ℕ) (y : Fin 3 → ℤ) : ℝ := ((y 1 : ℝ) - y 0) / M
noncomputable def yl (M : ℕ) (y : Fin 3 → ℤ) : ℝ := ((y 2 : ℝ) - y 1) / M

omit [NeZero n] [NeZero M] in
lemma xl_mir (K : ℤ) (y : Fin 3 → ℤ) :
    xl M (fun i => 2 * 0 - y (Fin.rev i) + n * M * K) = yl M y := by
  unfold xl yl
  change (((2 * 0 - y 1 + n * M * K : ℤ) : ℝ) - ((2 * 0 - y 2 + n * M * K : ℤ) : ℝ)) / M = _
  push_cast; ring

omit [NeZero n] [NeZero M] in
lemma yl_mir (K : ℤ) (y : Fin 3 → ℤ) :
    yl M (fun i => 2 * 0 - y (Fin.rev i) + n * M * K) = xl M y := by
  unfold xl yl
  change (((2 * 0 - y 0 + n * M * K : ℤ) : ℝ) - ((2 * 0 - y 1 + n * M * K : ℤ) : ℝ)) / M = _
  push_cast; ring

omit [NeZero M] in
/-- What alive triples give by a function of the two parts. -/
lemma mir_fun (h : ℝ → ℝ → ℝ) : Mir n M (fun y => alL n y * h (xl M y) (yl M y))
    fun y => alL n y * h (yl M y) (xl M y) := by
  intro K y
  dsimp only
  rw [alL_mir, xl_mir, yl_mir]

end Coin
