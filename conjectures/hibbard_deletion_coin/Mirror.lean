import conjectures.hibbard_deletion_coin.Birth
import conjectures.hibbard_deletion_coin.Next

/-! The mirror image of the whole average: the sides change, and the two neighbours change places. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*}

/-- One update, for walkers that are never stopped. -/
noncomputable def QL (o : Way) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) (c : Fin n → Fin M) (y : ι → ℤ) : ℝ :=
  (∑ j, ∑ b : Bool, o.wt b * ((∑ v, f (update c j v)
    (fun i => if slot n (y i) = j then y i + sg b * next c j b else y i)) / M)) / n

lemma Q_eq_QL (out : Way) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) :
    Q out (fun c (s : ι → Walker) => f c fun i => (s i).loc) =
      fun c s => QL out f c fun i => (s i).loc := by
  funext c s
  unfold Q QL
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  congr 2
  refine sum_congr rfl fun v _ => ?_
  change f _ _ = f _ _
  congr 1
  funext i
  unfold mv
  dsimp only
  split_ifs <;> rfl

lemma Q_iter_eq_QL (out : Way) (w : ℕ) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) :
    itr Q out w (fun c (s : ι → Walker) => f c fun i => (s i).loc) =
      fun c s => (itr QL out w f) c fun i => (s i).loc := by
  induction w generalizing f with
  | zero => rfl
  | succ w ih => rw [itr_last, Q_eq_QL, ih]; simp only [itr_last]

/-- The places where walkers stop do not matter here. -/
lemma QL_wi (o : Way) (out : ℤ → Bool) (w : ℕ) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) :
    itr QL (o.wi out) w f = itr QL o w f := by
  induction w generalizing o f with
  | zero => rfl
  | succ w ih =>
    change QL (o.wi out) (itr QL (o.sw.wi out) w f) = QL o (itr QL o.sw w f)
    rw [ih]; rfl

lemma QL_refl (o : Way) (x : ℤ) (π : ι → ι) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) :
    QL o (fun c y => f (refl x c) fun i => 2 * x - y (π i)) =
      fun c y => QL o.sw f (refl x c) fun i => 2 * x - y (π i) := by
  funext c y
  unfold QL
  congr 1
  rw [← (rs_bij x).sum_comp]
  refine sum_congr rfl fun j _ => ?_
  have hb : ∀ g : Bool → ℝ, ∑ b, g b = ∑ b, g (!b) := by
    intro g; simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]; ring
  rw [hb]
  refine sum_congr rfl fun b _ => ?_
  rw [← Way.wt_sw]
  congr 2
  refine Eq.trans ?_ ((lev_refl_bij (n := n) (M := M) x (rs x j)).sum_comp _)
  refine sum_congr rfl fun v _ => ?_
  have h1 : next c (rs x j) (!b) = next (refl x c) j b := by
    rw [← next_refl x, rs_rs, Bool.not_not]
  dsimp only
  rw [refl_update, rs_rs, h1]
  congr 1
  funext i
  have h2 : slot n (y (π i)) = rs x j ↔ slot n (2 * x - y (π i)) = j := by
    rw [← rs_slot]
    constructor
    · intro h; rw [h, rs_rs]
    · intro h; rw [← h, rs_rs]
  simp only [h2, sg_not]
  split_ifs <;> ring

lemma QL_iter_refl (o : Way) (x : ℤ) (π : ι → ι) (w : ℕ) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) :
    itr QL o w (fun c y => f (refl x c) fun i => 2 * x - y (π i)) =
      fun c y => (itr QL o.sw w f) (refl x c) fun i => 2 * x - y (π i) := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih => rw [itr_succ, ih, QL_refl]; simp only [itr_succ]

/-- Once round the circle changes nothing. -/
lemma QL_shift (o : Way) (K : ℤ) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) :
    QL o (fun c y => f c fun i => y i + n * M * K) = fun c y => QL o f c fun i => y i + n * M * K := by
  funext c y
  unfold QL
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  congr 2
  refine sum_congr rfl fun v _ => ?_
  change f _ _ = f _ _
  congr 1
  funext i
  have h : slot n (y i + n * M * K) = slot n (y i) := by
    rw [slot_eq_iff]; exact ⟨M * K, by ring⟩
  dsimp only
  rw [h]
  by_cases h1 : slot n (y i) = j
  · rw [ite_eq_left h1, ite_eq_left h1]; ring
  · rw [ite_eq_right h1, ite_eq_right h1]

lemma QL_iter_shift (o : Way) (K : ℤ) (w : ℕ) (f : (Fin n → Fin M) → (ι → ℤ) → ℝ) :
    itr QL o w (fun c y => f c fun i => y i + n * M * K) =
      fun c y => (itr QL o w f) c fun i => y i + n * M * K := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih => rw [itr_succ, ih, QL_shift]; simp only [itr_succ]

/-- The places of a key and of its two neighbours. -/
def lo3 (c : Fin n → Fin M) (a : Fin n) : Fin 3 → ℤ :=
  ![pos a (c a) + sg false * next c a false, pos a (c a), pos a (c a) + sg true * next c a true]

lemma tr3_loc (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n) :
    (fun i => (tr3 out c a i).loc) = lo3 c a := by
  funext i; fin_cases i <;> rfl

lemma cav_refl (x : ℤ) (G : (Fin n → Fin M) → ℝ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => G (refl x c)) = cav (fun _ => univ) G := by
  unfold cav
  congr 1
  rw [Fintype.piFinset_univ]
  exact Bijective.sum_comp ⟨fun a b h => by rw [← refl_refl x a, h, refl_refl],
    fun a => ⟨refl x a, refl_refl x a⟩⟩ G

lemma lo3_refl (c : Fin n → Fin M) (a : Fin n) : ∃ K : ℤ, lo3 (refl 0 c) (rs 0 a) =
    fun i => 2 * 0 - lo3 c a (Fin.rev i) + n * M * K := by
  have h1 : slot n (2 * 0 - pos a (c a)) = rs 0 a := by rw [← rs_slot, slot_pos]
  have h2 := (refl_iff 0 c (pos a (c a))).2 (by rw [slot_pos, lev_pos])
  rw [h1] at h2
  have h3 := pos_slot_lev (n := n) (M := M) (2 * 0 - pos a (c a))
  rw [h1, ← h2] at h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, ?_⟩
  have h4 : pos (rs 0 a) (refl 0 c (rs 0 a)) = 2 * 0 - pos a (c a) + n * M * K := by linarith
  have h5 := next_refl 0 c a false
  have h6 := next_refl 0 c a true
  rw [Bool.not_false] at h5
  rw [Bool.not_true] at h6
  funext i
  unfold lo3
  rw [h4, h5, h6]
  fin_cases i <;> simp [sg, Fin.rev] <;> ring

/-- Functions of the places only, after `w` updates, averaged over the new key: the mirror image. -/
lemma Bi_refl (o o' : Way) (hp : o'.p = 1 - o.p) (w : ℕ) (g g' : (Fin 3 → ℤ) → ℝ)
    (hg : ∀ (K : ℤ) (y : Fin 3 → ℤ), g' y = g fun i => 2 * 0 - y (Fin.rev i) + n * M * K) :
    Bi (n := n) (M := M) o' (fun c s => (itr Q o' w fun _ s => g fun i => (s i).loc) c s) =
      Bi (n := n) (M := M) o (fun c s => (itr Q o w fun _ s => g' fun i => (s i).loc) c s) := by
  have e0 : o' = o.sw.wi o'.out := by
    cases o'; cases o; simp only at *; subst hp; rfl
  have h1 : ∀ (o : Way) (g : (Fin 3 → ℤ) → ℝ), Bi (n := n) (M := M) o
      (fun c s => (itr Q o w fun _ s => g fun i => (s i).loc) c s) =
      (∑ a : Fin n, cav (fun _ => univ) fun c : Fin n → Fin M =>
        (itr QL o w fun _ y => g y) c (lo3 c a)) / n := by
    intro o g
    unfold Bi
    congr 1
    refine sum_congr rfl fun a _ => cav_congr fun c _ => ?_
    rw [Q_iter_eq_QL o w fun _ y => g y]
    dsimp only
    rw [tr3_loc]
  rw [h1, h1]
  congr 1
  rw [e0, QL_wi]
  rw [← (rs_bij (n := n) 0).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [← cav_refl 0]
  refine cav_congr fun c _ => ?_
  obtain ⟨K, hK⟩ := lo3_refl c a
  have h2 := QL_iter_refl (n := n) (M := M) o 0 Fin.rev w fun _ y => g fun i => y i + n * M * K
  have h3 := QL_iter_shift (n := n) (M := M) o.sw K w fun _ y => g y
  simp only at h2 h3
  rw [h3] at h2
  have h4 := congrFun (congrFun h2 c) (lo3 c a)
  dsimp only at h4 ⊢
  rw [hK, ← h4]
  have h5 : (fun (_ : Fin n → Fin M) (y : Fin 3 → ℤ) => g fun i => 2 * 0 - y i.rev + n * M * K) =
      fun _ y => g' y := by funext c y; exact (hg K y).symm
  rw [h5]

end Coin
