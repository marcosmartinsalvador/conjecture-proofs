import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import conjectures.posa_square_cycle.Statement

/-!
Square paths and square cycles as lists, a square cycle as a periodic function, and the move that
replaces a stretch of a square cycle by another square path with the same ends.
-/

namespace Posa

variable {V : Type*} {G : SimpleGraph V}

/-- Every two points one or two places apart in the list are joined. -/
def SqP (G : SimpleGraph V) : List V → Prop
  | a :: b :: c :: l => G.Adj a b ∧ G.Adj a c ∧ SqP G (b :: c :: l)
  | [a, b] => G.Adj a b
  | _ => True

@[simp] theorem sqP_nil : SqP G [] := trivial
@[simp] theorem sqP_one (a : V) : SqP G [a] := trivial
@[simp] theorem sqP_two (a b : V) : SqP G [a, b] ↔ G.Adj a b := Iff.rfl
@[simp] theorem sqP_cons (a b c : V) (l : List V) :
    SqP G (a :: b :: c :: l) ↔ G.Adj a b ∧ G.Adj a c ∧ SqP G (b :: c :: l) := Iff.rfl

/-- Two square paths that overlap in two points can be glued. -/
theorem sqP_glue (A : List V) (a b : V) (B : List V)
    (h1 : SqP G (A ++ [a, b])) (h2 : SqP G (a :: b :: B)) : SqP G (A ++ a :: b :: B) := by
  induction A with
  | nil => simpa using h2
  | cons x A ih =>
    cases A with
    | nil =>
      simp only [List.cons_append, List.nil_append, sqP_cons] at h1 ⊢
      exact ⟨h1.1, h1.2.1, h2⟩
    | cons y A =>
      cases A with
      | nil =>
        simp only [List.cons_append, List.nil_append, sqP_cons] at h1 ih ⊢
        exact ⟨h1.1, h1.2.1, ih h1.2.2⟩
      | cons z A =>
        simp only [List.cons_append, sqP_cons] at h1 ih ⊢
        exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

theorem sqP_tail {a : V} {l : List V} (h : SqP G (a :: l)) : SqP G l := by
  cases l with
  | nil => trivial
  | cons b l => cases l with
    | nil => trivial
    | cons c l => exact h.2.2

theorem sqP_right (A : List V) {B : List V} (h : SqP G (A ++ B)) : SqP G B := by
  induction A with
  | nil => simpa using h
  | cons a A ih => exact ih (sqP_tail h)

theorem sqP_left {A : List V} (B : List V) (h : SqP G (A ++ B)) : SqP G A := by
  induction A with
  | nil => trivial
  | cons a A ih =>
    have h' := ih (sqP_tail h)
    cases A with
    | nil => trivial
    | cons b A =>
      cases A with
      | nil =>
        cases B with
        | nil => simpa using h
        | cons c B => exact h.1
      | cons c A => exact ⟨h.1, h.2.1, h'⟩

/-- A square cycle, as the list of its points. -/
structure SqCyc (G : SimpleGraph V) (l : List V) : Prop where
  nodup : l.Nodup
  len : 3 ≤ l.length
  path : SqP G (l ++ l.take 2)

/-- A square cycle with `c` points, as a function with period `c`. -/
structure CycF (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop where
  three : 3 ≤ c
  per : ∀ t, f (t + c) = f t
  inj : ∀ s t, s < t → t < s + c → f s ≠ f t
  adj1 : ∀ t, G.Adj (f t) (f (t + 1))
  adj2 : ∀ t, G.Adj (f t) (f (t + 2))

/-- The points `f s, f (s+1), ..`, `m` of them. -/
def seg (f : ℕ → V) (s m : ℕ) : List V := (List.range' s m).map f

@[simp] theorem seg_length (f : ℕ → V) (s m : ℕ) : (seg f s m).length = m := by simp [seg]

theorem seg_succ (f : ℕ → V) (s m : ℕ) : seg f s (m + 1) = f s :: seg f (s + 1) m := by
  simp [seg, List.range'_succ]

theorem seg_zero (f : ℕ → V) (s : ℕ) : seg f s 0 = [] := by simp [seg]

theorem seg_add (f : ℕ → V) (s m n : ℕ) : seg f s (m + n) = seg f s m ++ seg f (s + m) n := by
  simp only [seg, ← List.map_append]
  congr 1
  rw [List.range'_append_1]

theorem mem_seg {f : ℕ → V} {s m : ℕ} {v : V} :
    v ∈ seg f s m ↔ ∃ i, s ≤ i ∧ i < s + m ∧ f i = v := by
  simp [seg, List.mem_range'_1, and_assoc]

theorem sqP_seg {f : ℕ → V} (h1 : ∀ t, G.Adj (f t) (f (t + 1)))
    (h2 : ∀ t, G.Adj (f t) (f (t + 2))) (m : ℕ) : ∀ s, SqP G (seg f s m) := by
  induction m with
  | zero => intro s; simp [seg]
  | succ m ih =>
    intro s
    rw [seg_succ]
    cases m with
    | zero => simp [seg]
    | succ m =>
      have := ih (s + 1)
      rw [seg_succ] at this ⊢
      cases m with
      | zero => simpa [seg] using h1 s
      | succ m =>
        rw [seg_succ] at this ⊢
        exact ⟨h1 s, h2 s, this⟩

theorem seg_nodup {f : ℕ → V} {c : ℕ} (hinj : ∀ s t, s < t → t < s + c → f s ≠ f t)
    {m : ℕ} (hm : m ≤ c) (s : ℕ) : (seg f s m).Nodup := by
  rw [seg]
  refine List.Nodup.map_on ?_ (List.nodup_range' (step := 1))
  intro x hx y hy hxy
  simp only [List.mem_range'_1] at hx hy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (hinj x y h (by omega))
  · exact h
  · exact absurd hxy.symm (hinj y x h (by omega))

namespace CycF

variable {c : ℕ} {f : ℕ → V}

theorem per_mul (hC : CycF G c f) (t m : ℕ) : f (t + m * c) = f t := by
  induction m with
  | zero => simp
  | succ m ih => rw [show t + (m + 1) * c = (t + m * c) + c by ring, hC.per, ih]

theorem mod (hC : CycF G c f) (t : ℕ) : f (t % c) = f t := by
  conv_rhs => rw [← Nat.mod_add_div t c, mul_comm]
  rw [hC.per_mul]

/-- The square cycle as a list, starting anywhere. -/
theorem toList (hC : CycF G c f) (s : ℕ) : SqCyc G (seg f s c) := by
  have h3 := hC.three
  refine ⟨seg_nodup hC.inj le_rfl s, by simpa using h3, ?_⟩
  have : (seg f s c).take 2 = seg f (s + c) 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
    have h0 := hC.per s
    have h1 := hC.per (s + 1)
    rw [seg_succ, seg_succ, seg_succ, seg_succ, seg_zero]
    simp only [List.take_succ_cons, List.take_zero]
    rw [h0, show s + (m + 2) + 1 = s + 1 + (m + 2) by ring, h1]
  rw [this, ← seg_add]
  exact sqP_seg hC.adj1 hC.adj2 _ _

/-- **The move.** Between places `t, t+1` and `s, s+1` of a square cycle put the points `P`
instead of the points at places `t+2, .., s-1`. -/
theorem move (hC : CycF G c f) {t s : ℕ} (h1 : t + 2 ≤ s) (h2 : s ≤ t + c) (P : List V)
    (hP : P ≠ []) (hnd : P.Nodup) (hdis : ∀ p ∈ P, ∀ i, s ≤ i → i ≤ t + c + 1 → f i ≠ p)
    (hp : SqP G (f t :: f (t + 1) :: (P ++ [f s, f (s + 1)]))) :
    ∃ l, SqCyc G l ∧ l.length + s = P.length + (t + c + 2) := by
  have h3 := hC.three
  obtain ⟨m, hm⟩ : ∃ m, t + c + 2 = s + (m + 2) := ⟨t + c - s, by omega⟩
  have hPl : 1 ≤ P.length := List.length_pos_iff.mpr hP
  refine ⟨seg f s (m + 2) ++ P, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine List.Nodup.append (seg_nodup hC.inj (by omega) s) hnd ?_
    intro v hv hvP
    obtain ⟨i, hi1, hi2, rfl⟩ := mem_seg.1 hv
    exact hdis _ hvP i hi1 (by omega) rfl
  · simp; omega
  · have ht : (seg f s (m + 2) ++ P).take 2 = [f s, f (s + 1)] := by
      rw [seg_succ, seg_succ]; simp
    rw [ht]
    have he : seg f s (m + 2) = seg f s m ++ [f t, f (t + 1)] := by
      rw [seg_add, seg_succ, seg_succ, seg_zero]
      rw [show s + m = t + c by omega, hC.per, show t + c + 1 = t + 1 + c by ring, hC.per]
    have hq := sqP_seg hC.adj1 hC.adj2 (m + 2) s
    rw [he] at hq ⊢
    have := sqP_glue (seg f s m) (f t) (f (t + 1)) (P ++ [f s, f (s + 1)]) hq hp
    simpa using this
  · simp; omega

end CycF

/-- Every square cycle (as a list) is a square cycle as a function. -/
theorem SqCyc.toFun {l : List V} (h : SqCyc G l) :
    ∃ f : ℕ → V, CycF G l.length f ∧ (∀ v, v ∈ l ↔ ∃ t, f t = v) := by
  classical
  have h3 := h.len
  have hpos : 0 < l.length := by omega
  have key : ∀ (L : List V), SqP G L → ∀ i (hi : i + 1 < L.length),
      G.Adj (L[i]'(by omega)) (L[i + 1]) ∧ ∀ hj : i + 2 < L.length, G.Adj (L[i]'(by omega)) (L[i + 2]) := by
    intro L
    induction L with
    | nil => intro _ i hi; simp at hi
    | cons a L ih =>
      intro hL i hi
      cases i with
      | zero =>
        cases L with
        | nil => simp at hi
        | cons b L =>
          cases L with
          | nil => exact ⟨by simpa using hL, fun hj => by simp at hj⟩
          | cons c L => exact ⟨by simpa using hL.1, fun _ => by simpa using hL.2.1⟩
      | succ i =>
        have := ih (sqP_tail hL) i (by simpa using hi)
        refine ⟨by simpa using this.1, fun hj => ?_⟩
        have := this.2 (by simp at hj; omega)
        simpa using this
  have hget : ∀ i (hi : i < l.length + 2) (hi' : i < (l ++ l.take 2).length),
      (l ++ l.take 2)[i] = l[i % l.length]'(Nat.mod_lt _ hpos) := by
    intro i hi hi'
    by_cases hlt : i < l.length
    · rw [List.getElem_append_left hlt]
      simp only [Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right (by omega)]
      have : i % l.length = i - l.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [this, List.getElem_take]
  have hlen : (l ++ l.take 2).length = l.length + 2 := by simp; omega
  refine ⟨fun t => l[t % l.length]'(Nat.mod_lt _ hpos), ⟨h3, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t; simp
  · intro s t hst hts he
    have := (List.Nodup.getElem_inj_iff h.nodup).1 he
    have h5 := Nat.sub_mod_eq_zero_of_mod_eq this.symm
    have h6 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h5)
    omega
  · intro t
    have hr := Nat.mod_lt t hpos
    have := (key _ h.path (t % l.length) (by omega)).1
    rw [hget _ (by omega), hget _ (by omega)] at this
    simpa using this
  · intro t
    have hr := Nat.mod_lt t hpos
    have := (key _ h.path (t % l.length) (by omega)).2 (by omega)
    rw [hget _ (by omega), hget _ (by omega)] at this
    simpa using this
  · intro v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ⟨i, by simp only [Nat.mod_eq_of_lt hi]⟩
    · rintro ⟨t, rfl⟩
      exact List.getElem_mem _

/-- A square cycle through all points is what the statement asks for. -/
theorem SqCyc.contains [Fintype V] {l : List V} (h : SqCyc G l)
    (hl : l.length = Fintype.card V) : ContainsHamiltonCyclePower G 2 := by
  classical
  obtain ⟨f, hf, hmem⟩ := h.toFun
  rw [hl] at hf
  have hinj : Function.Injective (fun i : Fin (Fintype.card V) => f i) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hf.inj i j h (by omega) hij
    · exact hf.inj j i h (by omega) hij.symm
  have hbij : Function.Bijective (fun i : Fin (Fintype.card V) => f i) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  refine ⟨Equiv.ofBijective _ hbij, ?_⟩
  have main : ∀ i j : Fin (Fintype.card V), i.val < j.val → cyclicDist i j ≤ 2 →
      G.Adj (f i) (f j) := by
    intro i j hij hd
    have hi := i.isLt
    have hj := j.isLt
    simp only [cyclicDist, ite_eq_left hij.le] at hd
    have : j.val = i.val + 1 ∨ j.val = i.val + 2 ∨ i.val + Fintype.card V = j.val + 1 ∨
        i.val + Fintype.card V = j.val + 2 := by omega
    rcases this with h | h | h | h
    · rw [h]; exact hf.adj1 _
    · rw [h]; exact hf.adj2 _
    · have := hf.adj1 j; rw [← h, hf.per] at this; exact this.symm
    · have := hf.adj2 j; rw [← h, hf.per] at this; exact this.symm
  intro i j hne hd
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact main i j h hd
  · refine (main j i h ?_).symm
    simp only [cyclicDist, ite_eq_left h.le, ite_eq_right (not_le.2 h)] at hd ⊢
    exact hd

end Posa
