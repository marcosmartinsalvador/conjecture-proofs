import conjectures.hibbard_deletion_coin.Comp
import conjectures.hibbard_deletion_coin.Next
import conjectures.hibbard_deletion_coin.Pairs

/-! The run of the pair, and its places among the keys. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The walkers with the pair `u, v` after the updates in the list. -/
def srun (out : ℤ → Bool) (u v : ι) (e : Bool) (c : Fin n → Fin M) (s : ι → Walker) :
    List (Fin n × Bool × Fin M) → ι → Walker
  | [] => s
  | p :: l => srun out u v e (update c p.1 p.2.2) (stt true out u v e p.1 (p.2.1 == e)
      (next c p.1 e) (next c p.1 (!e)) (dist c (s v).loc (sg e) (n * M) 1) s) l

lemma srun_append (out : ℤ → Bool) (u v : ι) (e : Bool) (c : Fin n → Fin M) (s : ι → Walker)
    (l l' : List (Fin n × Bool × Fin M)) :
    srun out u v e c s (l ++ l') = srun out u v e (crun c l) (srun out u v e c s l) l' := by
  induction l generalizing c s with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, srun, crun, ih]

/-- The operator is the average over the runs. -/
lemma QQ_iter_eq_lav (o : Way) (out : ℤ → Bool) (u v : ι) (e : Bool)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) (w : ℕ) :
    ∀ c s, (itr (fun o => QQ 1 1 true o u v e) (o.wi out) w F) c s =
      lav n M o w (fun l => F (crun c l) (srun out u v e c s l)) := by
  induction w generalizing o with
  | zero => intro c s; rfl
  | succ w ih =>
    intro c s
    rw [itr_succ]
    simp only [lav, crun, srun, ← ih]
    unfold QQ
    simp only [ite_self, one_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases e
    · rw [add_comm]; rfl
    · rfl

lemma srun_pair (out : ℤ → Bool) {u v : ι} (huv : u ≠ v) (e : Bool)
    (l : List (Fin n × Bool × Fin M)) : ∀ (c : Fin n → Fin M) (s : ι → Walker),
    srun out u v e c s l ∘ ![u, v] = srun out 0 1 e c (s ∘ ![u, v]) l := by
  induction l with
  | nil => intro c s; rfl
  | cons p l ih => intro c s; simp only [srun]; rw [ih, stt_pair true out huv]; rfl

lemma mvf_side (out : ℤ → Bool) (e d : Bool) (c : Fin n → Fin M) (j : Fin n) (s : ι → Walker) :
    mvf out e j (d == e) (next c j e) (next c j (!e)) s = mv out j (sg d * next c j d) s := by
  unfold mvf
  cases d <;> cases e <;> simp [sg]

lemma srun_other {κ : Type*} [Fintype κ] [DecidableEq κ] (out : ℤ → Bool) {u v : ι} (e : Bool) {g : κ → ι}
    (hg : ∀ k, g k ≠ u ∧ g k ≠ v) (l : List (Fin n × Bool × Fin M)) :
    ∀ (c : Fin n → Fin M) (s : ι → Walker),
      srun out u v e c s l ∘ g = wrun out c (s ∘ g) l := by
  induction l with
  | nil => intro c s; rfl
  | cons p l ih =>
    intro c s; simp only [srun, wrun]
    rw [ih, stt_other true out e _ _ _ _ _ _ hg, mvf_side]

/-- The walker is at the key in slot `x`. -/
def At (c : Fin n → Fin M) (x : Fin n) (w : Walker) : Prop :=
  w.live = true ∧ w.loc = ky c x ∧ w.rest = ky c x

/-- The walker has left the line on the side `e`. -/
def Past (n M : ℕ) (e : Bool) (w : Walker) : Prop :=
  w.live = false ∧ if e then (n * M : ℤ) ≤ w.rest else w.rest < 0

lemma nb_iff' (hn : 2 ≤ n) (c : Fin n → Fin M) (j u : Fin n) (e : Bool) :
    IsNb e (ky c) j u ↔ hopTo c j e = ky c u := by
  rw [nb_iff hn]
  constructor
  · rintro ⟨h1, h2, rfl⟩
    exact eq_ky h1 h2 (hopTo_spec hn c j e).1
  · intro h
    rw [h]
    exact ⟨by positivity, ky_lt c u, slot_ky c u⟩

lemma nb_symm {c : Fin n → ℕ} {e : Bool} {u v : Fin n} :
    IsNb (!e) c v u ↔ IsNb e c u v := by
  unfold IsNb
  cases e
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    refine and_congr_right fun h1 => forall_congr' fun x => ⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩
    · by_contra h4; have := h2 (by omega); omega
    · by_contra h4; have := h2 (by omega); omega
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    refine and_congr_right fun h1 => forall_congr' fun x => ⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩
    · by_contra h4; have := h2 (by omega); omega
    · by_contra h4; have := h2 (by omega); omega

/-- One hop of a walker at a key. -/
lemma At.go (hn : 2 ≤ n) {c : Fin n → Fin M} {j : Fin n} {w : Walker} (h : At c j w) (e : Bool) :
    Past n M e (w.go (outR n M) (sg e * next c j e)) ∨
      ∃ u, IsNb e (ky c) j u ∧ At c u (w.go (outR n M) (sg e * next c j e)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : w.loc + sg e * next c j e = hopTo c j e := by rw [h2, ky_cast]; rfl
  by_cases h5 : 0 ≤ hopTo c j e ∧ hopTo c j e < n * M
  · right
    refine ⟨slot n (hopTo c j e), (nb_iff hn c j _ e).2 ⟨h5.1, h5.2, rfl⟩, ?_⟩
    have h6 := eq_ky h5.1 h5.2 (hopTo_spec hn c j e).1
    unfold At Walker.go
    rw [h4]
    refine ⟨?_, h6, by simp only [h1, ite_true]; exact h6⟩
    simp only [h1, Bool.true_and, Bool.not_eq_true']
    exact (outR_iff _).2 h5
  · left
    unfold Past Walker.go
    rw [h4]
    simp only [h1, ite_true, Bool.true_and, Bool.not_eq_false']
    have h7 : outR n M (hopTo c j e) = true := by
      by_contra h7
      exact h5 ((outR_iff _).1 (by simpa using h7))
    refine ⟨h7, ?_⟩
    have h8 := ky_cast c j
    have h9 := ky_lt c j
    unfold hopTo at h5 ⊢
    cases e
    · simp only [sg, Bool.false_eq_true, ite_false] at h5 ⊢
      omega
    · simp only [sg, ite_true] at h5 ⊢
      omega

lemma Past.go {e : Bool} {w : Walker} (h : Past n M e w) (out : ℤ → Bool) (d : ℤ) :
    Past n M e (w.go out d) := by
  unfold Past Walker.go at *
  simp only [h.1, Bool.false_and, Bool.false_eq_true, ite_false]
  exact ⟨trivial, h.2⟩

/-- One deletion moves the pair as in `PStep`, or the outer walker leaves the line. -/
lemma stt_slots (hn : 2 ≤ n) {c : Fin n → Fin M} {e : Bool} {s : Fin 2 → Walker} {u v : Fin n}
    (hu : At c u (s 0)) (hv : At c v (s 1)) (huv : KK e (ky c) u < KK e (ky c) v)
    (hp : ∃ p, KK e (ky c) p < KK e (ky c) u) (j : Fin n) (t : Bool) :
    let s' := stt true (outR n M) 0 1 e j t (next c j e) (next c j (!e))
      (dist c (s 1).loc (sg e) (n * M) 1) s
    Past n M e (s' 1) ∨ ∃ u' v', At c u' (s' 0) ∧ At c v' (s' 1) ∧
      PStep (KK e (ky c)) j t u v u' v' := by
  intro s'
  have hzv : dist c (s 1).loc (sg e) (n * M) 1 = next c v e := by
    unfold next; rw [hv.2.1, ky_cast]
  have su : slot n (s 0).loc = u := by rw [hu.2.1, slot_ky]
  have sv : slot n (s 1).loc = v := by rw [hv.2.1, slot_ky]
  have huv' : u ≠ v := by rintro rfl; exact absurd huv (lt_irrefl _)
  have nbt : ∀ x y, IsNb e (ky c) x y ↔ Nb (KK e (ky c)) true x y := fun x y => by
    rw [nb_KK e e]; simp
  have nbf : ∀ x y, IsNb (!e) (ky c) x y ↔ Nb (KK e (ky c)) false x y := fun x y => by
    rw [nb_KK (!e) e]; cases e <;> simp
  have c1 : (u = j ∧ (s 0).loc + sg e * next c j e = (s 1).loc) ↔
      u = j ∧ Nb (KK e (ky c)) true u v := by
    refine and_congr_right fun h => ?_
    subst h
    rw [← nbt, nb_iff' hn, hu.2.1, hv.2.1, ky_cast]; rfl
  have c2 : (v = j ∧ t = false ∧ (s 1).loc - sg e * next c j (!e) = (s 0).loc) ↔
      v = j ∧ t = false ∧ Nb (KK e (ky c)) true u v := by
    refine and_congr_right fun h => and_congr_right fun _ => ?_
    subst h
    rw [← nbt, ← nb_symm, nb_iff' hn, hu.2.1, hv.2.1, ky_cast]
    unfold hopTo; rw [sg_not]
    constructor <;> intro h <;> linarith
  have hC : isC (0 : Fin 2) 1 e j t (next c j e) (next c j (!e)) s ↔
      (u = j ∧ Nb (KK e (ky c)) true u v) ∨ (v = j ∧ t = false ∧ Nb (KK e (ky c)) true u v) := by
    unfold isC; rw [su, sv, c1, c2]
  by_cases h : isC (0 : Fin 2) 1 e j t (next c j e) (next c j (!e)) s
  · have e0 := stt_u (tr := true) (outR n M) (dist c (s 1).loc (sg e) (n * M) 1) ⟨rfl, h⟩
    have e1 := stt_v (tr := true) (outR n M) (by decide : (0 : Fin 2) ≠ 1)
      (dist c (s 1).loc (sg e) (n * M) 1) ⟨rfl, h⟩
    change s' 0 = _ at e0
    change s' 1 = _ at e1
    rw [su] at e0 e1
    rcases hC.1 h with ⟨rfl, h1⟩ | ⟨rfl, h2, h1⟩
    · rw [ite_eq_left rfl] at e0
      rw [ite_eq_left (c1.2 ⟨rfl, h1⟩), hzv] at e1
      rw [e0, e1]
      rcases hv.go hn e with h3 | ⟨v', h3, h4⟩
      · exact Or.inl h3
      · right
        refine ⟨v, v', ?_, h4, Or.inr (Or.inl ⟨rfl, h1, rfl, (nbt _ _).1 h3⟩)⟩
        rcases hu.go hn e with h5 | ⟨x, h5, h6⟩
        · have h7 := ((nb_iff' hn c u v e).1 ((nbt _ _).2 h1))
          have h8 : (s 0).loc + sg e * next c u e = ky c v := by
            rw [← h7, hu.2.1, ky_cast]; rfl
          have h9 := h5.1
          unfold Walker.go at h9
          rw [h8] at h9
          have := (outR_iff (n := n) (M := M) (ky c v)).2 ⟨by positivity, ky_lt c v⟩
          simp [hu.1, this] at h9
        · have h7 := (nb_iff' hn c u v e).1 ((nbt _ _).2 h1)
          have h8 := (nb_iff' hn c u x e).1 h5
          have h9 : x = v := ky_inj c (by omega)
          rw [← h9]; exact h6
    · rw [ite_eq_right huv'] at e0
      rw [ite_eq_right (fun h3 => huv' h3.1)] at e1
      rw [e0, e1]
      rcases hv.go hn e with h3 | ⟨v', h3, h4⟩
      · exact Or.inl h3
      · right
        exact ⟨u, v', hu, h4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, h1, h2, rfl, (nbt _ _).1 h3⟩))))⟩
  · have e0 : s' = mvf (outR n M) e j t (next c j e) (next c j (!e)) s :=
      stt_mv _ _ fun h' => h h'.2
    have g : ∀ i, s' i = if slot n (s i).loc = j then
        (s i).go (outR n M) (if t then sg e * next c j e else sg (!e) * next c j (!e)) else s i := by
      intro i; rw [e0, sg_not]; simp only [neg_mul]; rfl
    have g0 := g 0
    have g1 := g 1
    rw [su] at g0
    rw [sv] at g1
    rw [hC] at h
    push Not at h
    by_cases h1 : u = j
    · subst h1
      rw [ite_eq_left rfl] at g0
      rw [ite_eq_right (Ne.symm huv')] at g1
      have h2 := h.1 rfl
      cases t
      · simp only [Bool.false_eq_true, ite_false] at g0
        right
        obtain ⟨p, hp⟩ := exists_nb (K := KK e (ky c)) (j := u) false (by simpa using hp)
        rcases hu.go hn (!e) with h5 | ⟨x, h5, h6⟩
        · exfalso
          have h7 := (nb_iff' hn c u p (!e)).1 ((nbf _ _).2 hp)
          have h8 : (s 0).loc + sg (!e) * next c u (!e) = ky c p := by
            rw [← h7, hu.2.1, ky_cast]; rfl
          have h9 := h5.1
          unfold Walker.go at h9
          rw [h8] at h9
          have := (outR_iff (n := n) (M := M) (ky c p)).2 ⟨by positivity, ky_lt c p⟩
          simp [hu.1, this] at h9
        · exact ⟨x, v, by rw [g0]; exact h6, by rw [g1]; exact hv,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2, rfl, (nbf _ _).1 h5, rfl⟩)))⟩
      · simp only [ite_true] at g0
        rcases hu.go hn e with h5 | ⟨x, h5, h6⟩
        · exfalso
          obtain ⟨y, hy⟩ := exists_nb (K := KK e (ky c)) (j := u) true (by simpa using ⟨v, huv⟩)
          have h7 := (nb_iff' hn c u y e).1 ((nbt _ _).2 hy)
          have h8 : (s 0).loc + sg e * next c u e = ky c y := by
            rw [← h7, hu.2.1, ky_cast]; rfl
          have h9 := h5.1
          unfold Walker.go at h9
          rw [h8] at h9
          have := (outR_iff (n := n) (M := M) (ky c y)).2 ⟨by positivity, ky_lt c y⟩
          simp [hu.1, this] at h9
        · right
          exact ⟨x, v, by rw [g0]; exact h6, by rw [g1]; exact hv,
            Or.inr (Or.inr (Or.inl ⟨rfl, h2, rfl, (nbt _ _).1 h5, rfl⟩))⟩
    · rw [ite_eq_right h1] at g0
      by_cases h2 : v = j
      · subst h2
        rw [ite_eq_left rfl] at g1
        cases t
        · simp only [Bool.false_eq_true, ite_false] at g1
          have h3 := h.2 rfl rfl
          rcases hv.go hn (!e) with h5 | ⟨x, h5, h6⟩
          · exfalso
            obtain ⟨y, hy⟩ := exists_nb (K := KK e (ky c)) (j := v) false (by simpa using ⟨u, huv⟩)
            have h7 := (nb_iff' hn c v y (!e)).1 ((nbf _ _).2 hy)
            have h8 : (s 1).loc + sg (!e) * next c v (!e) = ky c y := by
              rw [← h7, hv.2.1, ky_cast]; rfl
            have h9 := h5.1
            unfold Walker.go at h9
            rw [h8] at h9
            have := (outR_iff (n := n) (M := M) (ky c y)).2 ⟨by positivity, ky_lt c y⟩
            simp [hv.1, this] at h9
          · right
            exact ⟨u, x, by rw [g0]; exact hu, by rw [g1]; exact h6, Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr ⟨rfl, h3, rfl, rfl, (nbf _ _).1 h5⟩)))))⟩
        · simp only [ite_true] at g1
          rcases hv.go hn e with h5 | ⟨x, h5, h6⟩
          · left; rw [g1]; exact h5
          · right
            exact ⟨u, x, by rw [g0]; exact hu, by rw [g1]; exact h6, Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨rfl, rfl, rfl, (nbt _ _).1 h5⟩)))))⟩
      · rw [ite_eq_right h2] at g1
        right
        exact ⟨u, v, by rw [g0]; exact hu, by rw [g1]; exact hv,
          Or.inl ⟨Ne.symm h1, Ne.symm h2, rfl, rfl⟩⟩

end Coin
