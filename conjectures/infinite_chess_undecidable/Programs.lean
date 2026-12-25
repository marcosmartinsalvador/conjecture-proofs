import Mathlib

/-!
Programs on registers whose only choice is made by the player: every partial computable function is
computed by one of them.
-/

namespace InfiniteChess
open Relation

inductive Prog
  | inc (i : ℕ) | dec (i : ℕ) | tst (i : ℕ) | seq (p q : Prog) | star (p : Prog)
  deriving Encodable

abbrev Regs := ℕ → ℕ

def sem : Prog → Regs → Regs → Prop
  | .inc i, s, s' => s' = Function.update s i (s i + 1)
  | .dec i, s, s' => 0 < s i ∧ s' = Function.update s i (s i - 1)
  | .tst i, s, s' => s i = 0 ∧ s' = s
  | .seq p q, s, s' => ∃ t, sem p s t ∧ sem q t s'
  | .star p, s, s' => ReflTransGen (sem p) s s'

infixr:60 " ;; " => Prog.seq

theorem loop {p : Prog} (σ : ℕ → Regs) (c : ℕ → Prop)
    (h : ∀ t, (∀ u < t, c u) → ∀ s', sem p (σ t) s' ↔ c t ∧ s' = σ (t + 1)) (s' : Regs) :
    sem (.star p) (σ 0) s' ↔ ∃ t, (∀ u < t, c u) ∧ s' = σ t := by
  constructor
  · intro H
    change ReflTransGen (sem p) (σ 0) s' at H
    induction H with
    | refl => exact ⟨0, by simp, rfl⟩
    | tail _ hs ih =>
      obtain ⟨t, ht, rfl⟩ := ih
      obtain ⟨h1, h2⟩ := (h t ht _).1 hs
      refine ⟨t + 1, fun u hu => ?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h3 | rfl
      · exact ht u h3
      · exact h1
  · rintro ⟨t, ht, rfl⟩
    change ReflTransGen (sem p) (σ 0) (σ t)
    induction t with
    | zero => exact .refl
    | succ t ih =>
      exact (ih fun u hu => ht u (by omega)).tail
        ((h t (fun u hu => ht u (by omega)) _).2 ⟨ht t (by omega), rfl⟩)

/-- a loop that counts register `i` down to zero -/
theorem loopN {p : Prog} (i N : ℕ) (σ : ℕ → Regs) (hi : ∀ t, σ t i = N - t)
    (h : ∀ t < N, ∀ s', sem p (σ t) s' ↔ s' = σ (t + 1)) (h' : ∀ s', ¬ sem p (σ N) s')
    (s' : Regs) : sem (.star p ;; .tst i) (σ 0) s' ↔ s' = σ N := by
  have L := loop (p := p) σ (fun t => t < N) (fun t ht s' => by
    by_cases h1 : t < N
    · simp [h1, h t h1]
    · have : t = N := by
        rcases Nat.lt_or_ge N t with h2 | h2
        · exact absurd (ht N h2) (lt_irrefl _)
        · omega
      subst this
      simp [h'])
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (L _).1 h1
    rw [hi] at h2
    have : k = N := by
      rcases Nat.lt_or_ge N k with h3 | h3
      · exact absurd (hk N h3) (lt_irrefl _)
      · omega
    rw [this]
  · rintro rfl
    exact ⟨_, (L _).2 ⟨N, fun u hu => hu, rfl⟩, by rw [hi]; simp, rfl⟩

def clr (i : ℕ) : Prog := .star (.dec i) ;; .tst i

theorem sem_clr (i : ℕ) (s s' : Regs) : sem (clr i) s s' ↔ s' = Function.update s i 0 := by
  have := loopN (p := .dec i) i (s i) (fun t => Function.update s i (s i - t)) (by simp)
    (fun t ht s' => by
      have : 0 < s i - t := by omega
      simp [sem, this, Nat.sub_sub]) (fun s' => by simp [sem]) s'
  simpa [clr] using this

def cpy (i o t : ℕ) : Prog :=
  (.star (.dec i ;; .inc o ;; .inc t) ;; .tst i) ;; (.star (.dec t ;; .inc i) ;; .tst t)

theorem sem_cpy {i o t : ℕ} (h1 : i ≠ o) (h2 : i ≠ t) (h3 : o ≠ t) (s s' : Regs) (h : s t = 0) :
    sem (cpy i o t) s s' ↔ s' = Function.update s o (s o + s i) := by
  have A := loopN (p := .dec i ;; .inc o ;; .inc t) i (s i)
    (fun k => Function.update (Function.update (Function.update s i (s i - k)) o (s o + k)) t k)
    (by simp [h1, h2]) (fun k hk s' => by
      have : 0 < s i - k := by omega
      simp only [sem]
      constructor
      · rintro ⟨a, ⟨-, rfl⟩, b, rfl, rfl⟩
        funext j
        simp only [Function.update_apply]
        grind
      · rintro rfl
        refine ⟨_, ⟨by simpa [h1, h2] using this, rfl⟩, _, rfl, ?_⟩
        funext j
        simp only [Function.update_apply]
        grind) (fun s' => by simp [sem, h1, h2])
  have B := loopN (p := .dec t ;; .inc i) t (s i)
    (fun k => Function.update (Function.update (Function.update s i k) o (s o + s i)) t (s i - k))
    (by simp) (fun k hk s' => by
      have : 0 < s i - k := by omega
      simp only [sem]
      constructor
      · rintro ⟨a, ⟨-, rfl⟩, rfl⟩
        funext j
        simp only [Function.update_apply]
        grind
      · rintro rfl
        refine ⟨_, ⟨by simpa using this, rfl⟩, ?_⟩
        funext j
        simp only [Function.update_apply]
        grind) (fun s' => by simp [sem])
  have e0 : s = Function.update (Function.update (Function.update s i (s i - 0)) o (s o + 0)) t 0 := by
    funext j; simp only [Function.update_apply]; grind
  have e1 : Function.update (Function.update (Function.update s i (s i - s i)) o (s o + s i)) t (s i)
      = Function.update (Function.update (Function.update s i 0) o (s o + s i)) t (s i - 0) := by
    funext j; simp only [Function.update_apply]; grind
  have e2 : Function.update (Function.update (Function.update s i (s i)) o (s o + s i)) t (s i - s i)
      = Function.update s o (s o + s i) := by
    funext j; simp only [Function.update_apply]; grind
  constructor
  · rintro ⟨u, hu, hs⟩
    rw [e0] at hu
    have hu := (A u).1 hu
    subst hu
    rw [e1] at hs
    have hs := (B s').1 hs
    rw [hs, ← e2]
  · intro hs
    refine ⟨_, by conv_lhs => rw [e0]
                  exact (A _).2 rfl, ?_⟩
    rw [e1]
    refine (B s').2 ?_
    rw [hs, ← e2]

open List

def Comp {n : ℕ} (f : List.Vector ℕ n →. ℕ) : Prop :=
  ∀ (x : Fin n → ℕ) (o B : ℕ), (∀ i, x i < B) → o < B → (∀ i, x i ≠ o) →
    ∃ p, ∀ s : Regs, s o = 0 → (∀ j, B ≤ j → s j = 0) → ∀ s',
      sem p s s' ↔ ∃ y ∈ f (List.Vector.ofFn fun i => s (x i)), s' = Function.update s o y

theorem mem_mOfFn : ∀ {n : ℕ} (g : Fin n → Part ℕ) (v : List.Vector ℕ n),
    v ∈ List.Vector.mOfFn g ↔ ∀ i, v.get i ∈ g i
  | 0, g, v => by
    have : v = List.Vector.nil := Subsingleton.elim _ _
    subst this
    simp [List.Vector.mOfFn, pure]
  | n + 1, g, v => by
    obtain ⟨a, w, rfl⟩ := v.exists_eq_cons
    simp only [List.Vector.mOfFn, Part.bind_eq_bind, Part.mem_bind_iff, mem_mOfFn, pure,
      Part.mem_some_iff]
    constructor
    · rintro ⟨a', h1, w', h2, h3⟩
      have e1 : a = a' := by simpa using congrArg List.Vector.head h3
      have e2 : w = w' := by simpa using congrArg List.Vector.tail h3
      subst e1 e2
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h1
      · simpa using h2 j
    · intro h
      exact ⟨a, by simpa using h 0, w, fun i => by simpa using h i.succ, rfl⟩

/-- registers `B`, ..., `B + n - 1` hold `y` -/
def ext (s : Regs) (B n : ℕ) (y : Fin n → ℕ) : Regs := fun j =>
  if h : B ≤ j ∧ j - B < n then y ⟨j - B, h.2⟩ else s j

theorem clrs (B : ℕ) : ∀ n : ℕ, ∃ p, ∀ s s', sem p s s' ↔
    s' = fun j => if B ≤ j ∧ j < B + n then 0 else s j
  | 0 => ⟨.star (.seq (.tst B) (.dec B)), fun s s' => by
      have h : ∀ a b, ¬ sem (.seq (.tst B) (.dec B)) a b := by
        rintro a b ⟨c, ⟨h1, rfl⟩, h2, -⟩; omega
      have e : (fun j => if B ≤ j ∧ j < B + 0 then 0 else s j) = s := by
        funext j; rw [ite_eq_right (by omega)]
      rw [e]
      constructor
      · intro H
        rcases ReflTransGen.cases_head H with h1 | ⟨c, h1, -⟩
        · exact h1.symm
        · exact absurd h1 (h _ _)
      · rintro rfl
        exact ReflTransGen.refl⟩
  | n + 1 => by
    obtain ⟨p, hp⟩ := clrs B n
    refine ⟨p ;; clr (B + n), fun s s' => ?_⟩
    have e : (fun j => if B ≤ j ∧ j < B + (n + 1) then 0 else s j) =
        Function.update (fun j => if B ≤ j ∧ j < B + n then 0 else s j) (B + n) 0 := by
      funext j; simp only [Function.update_apply]; grind
    simp only [sem, hp, sem_clr, e]
    exact ⟨fun ⟨t, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩

theorem comp_zero : Comp (n := 0) (fun _ => (Part.some 0 : Part ℕ)) := fun x o B _ _ _ =>
  ⟨clr o, fun s _ _ s' => by simp [sem_clr]⟩

theorem comp_succ : Comp (n := 1) (fun v => (Part.some (Nat.succ v.head) : Part ℕ)) :=
  fun x o B hx ho hxo => ⟨cpy (x 0) o B ;; .inc o, fun s hs hB s' => by
    have h1 := hx 0
    have h2 := hxo 0
    have hc := sem_cpy (i := x 0) (o := o) (t := B) h2 (by omega) (by omega) s
    simp only [sem, hc _ (hB B le_rfl), hs]
    simp⟩

theorem comp_get {n : ℕ} (i : Fin n) : Comp (fun v => (Part.some (v.get i) : Part ℕ)) :=
  fun x o B hx ho hxo => ⟨cpy (x i) o B, fun s hs hB s' => by
    have h1 := hx i
    have h2 := hxo i
    rw [sem_cpy (i := x i) (o := o) (t := B) h2 (by omega) (by omega) s _ (hB B le_rfl)]
    simp [hs]⟩

theorem comp_comp {m n : ℕ} {f : List.Vector ℕ n →. ℕ} (g : Fin n → List.Vector ℕ m →. ℕ)
    (hf : Comp f) (hg : ∀ i, Comp (g i)) :
    Comp fun v => (List.Vector.mOfFn fun i => g i v) >>= f := by
  intro x o B hx ho hxo
  have key : ∀ k ≤ n, ∃ p, ∀ s : Regs, (∀ j, B ≤ j → s j = 0) → ∀ s', sem p s s' ↔
      ∃ y : Fin n → ℕ, (∀ i : Fin n, i.1 < k → y i ∈ g i (List.Vector.ofFn fun i => s (x i))) ∧
        (∀ i : Fin n, k ≤ i.1 → y i = 0) ∧ s' = ext s B n y := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨.tst B, fun s hB s' => ?_⟩
      have e : ext s B n (fun _ => 0) = s := by
        funext j; unfold ext; split_ifs with h
        · exact (hB j h.1).symm
        · rfl
      constructor
      · rintro ⟨-, rfl⟩
        exact ⟨fun _ => 0, by simp, by simp, e.symm⟩
      · rintro ⟨y, -, h2, rfl⟩
        have : y = fun _ => 0 := funext fun i => h2 i (Nat.zero_le _)
        exact ⟨hB B le_rfl, by rw [this, e]⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨q, hq⟩ := hg ⟨k, hk⟩ x (B + k) (B + n) (fun i => (hx i).trans_le (by omega))
        (by omega) (fun i => by have := hx i; omega)
      refine ⟨p ;; q, fun s hB s' => ?_⟩
      have h0 : ∀ y : Fin n → ℕ, (∀ i : Fin n, k ≤ i.1 → y i = 0) → ext s B n y (B + k) = 0 := by
        intro y hy
        unfold ext
        rw [dite_eq_left ⟨by omega, by omega⟩]
        exact hy _ (by simp)
      have h1 : ∀ y : Fin n → ℕ, ∀ j, B + n ≤ j → ext s B n y j = 0 := by
        intro y j hj
        unfold ext
        rw [dite_eq_right (by omega)]
        exact hB j (by omega)
      have h2 : ∀ y : Fin n → ℕ, (List.Vector.ofFn fun i => ext s B n y (x i)) =
          List.Vector.ofFn fun i => s (x i) := by
        intro y
        congr 1
        funext i
        unfold ext
        rw [dite_eq_right (by have := hx i; omega)]
      simp only [sem]
      constructor
      · rintro ⟨t, h3, h4⟩
        obtain ⟨y, h5, h6, rfl⟩ := (hp s hB t).1 h3
        obtain ⟨z, h7, rfl⟩ := (hq _ (h0 y h6) (h1 y) s').1 h4
        rw [h2] at h7
        refine ⟨Function.update y ⟨k, hk⟩ z, fun i hi => ?_, fun i hi => ?_, ?_⟩
        · by_cases h : i = ⟨k, hk⟩
          · subst h; simpa using h7
          · rw [Function.update_of_ne h]
            exact h5 i (by have : i.1 ≠ k := fun e => h (Fin.ext e); omega)
        · rw [Function.update_of_ne (by rintro rfl; simp at hi)]
          exact h6 i (by omega)
        · funext j
          unfold ext
          simp only [Function.update_apply, Fin.mk.injEq]
          grind
      · rintro ⟨y, h3, h4, rfl⟩
        refine ⟨ext s B n (Function.update y ⟨k, hk⟩ 0),
          (hp s hB _).2 ⟨_, fun i hi => ?_, fun i hi => ?_, rfl⟩,
          (hq _ (h0 _ fun i hi => ?_) (h1 _) _).2 ⟨y ⟨k, hk⟩, ?_, ?_⟩⟩
        · rw [Function.update_of_ne (by rintro rfl; simp at hi)]
          exact h3 i (by omega)
        · by_cases h : i = ⟨k, hk⟩
          · subst h; simp
          · rw [Function.update_of_ne h]
            exact h4 i (by have : i.1 ≠ k := fun e => h (Fin.ext e); omega)
        · by_cases h : i = ⟨k, hk⟩
          · subst h; simp
          · rw [Function.update_of_ne h]
            exact h4 i (by have : i.1 ≠ k := fun e => h (Fin.ext e); omega)
        · rw [h2]; exact h3 _ (by simp)
        · funext j
          unfold ext
          simp only [Function.update_apply, Fin.mk.injEq]
          grind
  obtain ⟨p, hp⟩ := key n le_rfl
  obtain ⟨q, hq⟩ := hf (fun i => B + i) o (B + n) (fun i => by omega) (by omega)
    (fun i => by omega)
  obtain ⟨c, hc⟩ := clrs B n
  refine ⟨p ;; q ;; c, fun s hs hB s' => ?_⟩
  have h0 : ∀ y : Fin n → ℕ, ext s B n y o = 0 := by
    intro y; unfold ext; rw [dite_eq_right (by omega)]; exact hs
  have h1 : ∀ y : Fin n → ℕ, ∀ j, B + n ≤ j → ext s B n y j = 0 := by
    intro y j hj; unfold ext; rw [dite_eq_right (by omega)]; exact hB j (by omega)
  have h2 : ∀ y : Fin n → ℕ, (List.Vector.ofFn fun i : Fin n => ext s B n y (B + i)) =
      List.Vector.ofFn y := by
    intro y; congr 1; funext i; unfold ext
    rw [dite_eq_left ⟨by omega, by omega⟩]; congr 1; ext; simp
  have h3 : ∀ (y : Fin n → ℕ) (z : ℕ), (fun j => if B ≤ j ∧ j < B + n then 0 else
      Function.update (ext s B n y) o z j) = Function.update s o z := by
    intro y z; funext j; simp only [Function.update_apply]; unfold ext
    have := hB j
    grind
  simp only [sem]
  constructor
  · rintro ⟨t, h4, u, h5, h6⟩
    obtain ⟨y, h7, -, rfl⟩ := (hp s hB t).1 h4
    obtain ⟨z, h8, rfl⟩ := (hq _ (h0 y) (h1 y) u).1 h5
    rw [h2] at h8
    refine ⟨z, ?_, ?_⟩
    · refine Part.mem_bind_iff.2 ?_
      exact ⟨_, (mem_mOfFn _ _).2 fun i => by simpa using h7 i i.2, h8⟩
    · rw [(hc _ _).1 h6, h3]
  · rintro ⟨z, h4, rfl⟩
    obtain ⟨w, h5, h6⟩ := Part.mem_bind_iff.1 h4
    have h5 := (mem_mOfFn _ _).1 h5
    refine ⟨_, (hp s hB _).2 ⟨w.get, fun i _ => h5 i, fun i hi => absurd i.2 (by omega), rfl⟩, _,
      (hq _ (h0 _) (h1 _) _).2 ⟨z, ?_, rfl⟩, (hc _ _).2 ?_⟩
    · rw [h2]; simpa using h6
    · rw [h3]


def st3 (s : Regs) (B a b c : ℕ) : Regs := fun j =>
  if j = B then a else if j = B + 1 then b else if j = B + 2 then c else s j

theorem comp_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Comp fun v => (Part.some (f v) : Part ℕ))
    (hg : Comp fun v => (Part.some (g v) : Part ℕ)) :
    Comp fun v : List.Vector ℕ (n + 1) => (Part.some (v.head.rec (f v.tail) fun y IH =>
      g (y ::ᵥ IH ::ᵥ v.tail)) : Part ℕ) := by
  intro x o B hx ho hxo
  obtain ⟨p, hp⟩ := hf (fun i => x i.succ) (B + 2) (B + 5)
    (fun i => by have := hx i.succ; omega) (by omega) (fun i => by have := hx i.succ; omega)
  obtain ⟨q, hq⟩ := hg (Fin.cons (B + 1) (Fin.cons (B + 2) fun i => x i.succ)) (B + 3) (B + 5)
    (fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp
      · simp
      · simpa using (hx i.succ).trans_le (by omega)) (by omega) (fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp
      · simp
      · have := hx i.succ
        simp; omega)
  refine ⟨cpy (x 0) B (B + 4) ;; p ;;
    (.star (.dec B ;; q ;; clr (B + 2) ;; cpy (B + 3) (B + 2) (B + 4) ;; clr (B + 3) ;;
      .inc (B + 1)) ;; .tst B) ;;
    clr (B + 1) ;; cpy (B + 2) o (B + 4) ;; clr (B + 2), fun s hs hB s' => ?_⟩
  set w : List.Vector ℕ n := List.Vector.ofFn fun i => s (x i.succ) with hw
  set N := s (x 0) with hN
  let r : ℕ → ℕ := fun t => t.rec (f w) fun y IH => g (y ::ᵥ IH ::ᵥ w)
  have hr : ∀ t, r (t + 1) = g (t ::ᵥ r t ::ᵥ w) := fun t => rfl
  have hx' : ∀ (a b c : ℕ) i, st3 s B a b c (x i) = s (x i) := by
    intro a b c i; have := hx i; unfold st3
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have h0 : ∀ a b c j, B + 3 ≤ j → st3 s B a b c j = 0 := by
    intro a b c j hj; unfold st3
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hB j (by omega)
  have s1 : ∀ s', sem (cpy (x 0) B (B + 4)) s s' ↔ s' = st3 s B N 0 0 := by
    intro s'
    have := hx 0
    rw [sem_cpy (by omega) (by omega) (by omega) _ _ (hB _ (by omega))]
    have e : Function.update s B (s B + s (x 0)) = st3 s B N 0 0 := by
      funext j; unfold st3; simp only [Function.update_apply]
      have := hB B le_rfl; have := hB j
      grind
    rw [e]
  have s2 : ∀ s', sem p (st3 s B N 0 0) s' ↔ s' = st3 s B N 0 (r 0) := by
    intro s'
    rw [hp _ (by simp [st3]) (fun j hj => h0 _ _ _ j (by omega))]
    simp only [hx', Part.mem_some_iff, exists_eq_left]
    have e : Function.update (st3 s B N 0 0) (B + 2) (f w) = st3 s B N 0 (r 0) := by
      funext j; unfold st3; simp only [Function.update_apply]
      have : r 0 = f w := rfl
      grind
    rw [← hw, e]
  have s3 : ∀ t < N, ∀ s', sem (.dec B ;; q ;; clr (B + 2) ;; cpy (B + 3) (B + 2) (B + 4) ;;
      clr (B + 3) ;; .inc (B + 1)) (st3 s B (N - t) t (r t)) s' ↔
      s' = st3 s B (N - (t + 1)) (t + 1) (r (t + 1)) := by
    intro t ht s'
    have a1 : ∀ s', sem (.dec B) (st3 s B (N - t) t (r t)) s' ↔
        s' = st3 s B (N - (t + 1)) t (r t) := by
      intro s'
      have e : Function.update (st3 s B (N - t) t (r t)) B (N - t - 1) =
          st3 s B (N - (t + 1)) t (r t) := by
        funext j; unfold st3; simp only [Function.update_apply]; grind
      simp only [sem]
      rw [show st3 s B (N - t) t (r t) B = N - t by simp [st3], e]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have a2 : ∀ s', sem q (st3 s B (N - (t + 1)) t (r t)) s' ↔
        s' = Function.update (st3 s B (N - (t + 1)) t (r t)) (B + 3) (r (t + 1)) := by
      intro s'
      rw [hq _ (h0 _ _ _ _ (by omega)) (fun j hj => h0 _ _ _ j (by omega))]
      have e : (List.Vector.ofFn fun i => st3 s B (N - (t + 1)) t (r t)
          ((Fin.cons (B + 1) (Fin.cons (B + 2) fun i => x i.succ) : Fin (n + 2) → ℕ) i)) =
          t ::ᵥ r t ::ᵥ w := by
        simp only [List.Vector.ofFn, Fin.cons_zero, Fin.cons_succ, hx']
        simp [st3, hw]
      rw [e]
      simp [hr]
    have a3 : ∀ c, Function.update (Function.update (st3 s B (N - (t + 1)) t c) (B + 3)
        (r (t + 1))) (B + 2) 0 = Function.update (st3 s B (N - (t + 1)) t 0) (B + 3) (r (t + 1)) := by
      intro c; funext j; unfold st3; simp only [Function.update_apply]; grind
    have a4 : Function.update (Function.update (Function.update (st3 s B (N - (t + 1)) t 0) (B + 3)
        (r (t + 1))) (B + 2) (r (t + 1))) (B + 3) 0 = st3 s B (N - (t + 1)) t (r (t + 1)) := by
      funext j; unfold st3; simp only [Function.update_apply]
      have := hB j
      grind
    have a5 : Function.update (st3 s B (N - (t + 1)) t (r (t + 1))) (B + 1) (t + 1) =
        st3 s B (N - (t + 1)) (t + 1) (r (t + 1)) := by
      funext j; unfold st3; simp only [Function.update_apply]; grind
    have a6 : ∀ s', sem (cpy (B + 3) (B + 2) (B + 4))
        (Function.update (st3 s B (N - (t + 1)) t 0) (B + 3) (r (t + 1))) s' ↔ s' =
        Function.update (Function.update (st3 s B (N - (t + 1)) t 0) (B + 3) (r (t + 1))) (B + 2)
          (r (t + 1)) := by
      intro s'
      rw [sem_cpy (by omega) (by omega) (by omega) _ _ (by
        rw [Function.update_of_ne (by omega)]; exact h0 _ _ _ _ (by omega))]
      simp [st3]
    have a7 : st3 s B (N - (t + 1)) t (r (t + 1)) (B + 1) = t := by simp [st3]
    constructor
    · rintro ⟨u1, h1, u2, h2, u3, h3, u4, h4, u5, h5, h6⟩
      rw [a1] at h1; subst h1
      rw [a2] at h2; subst h2
      rw [sem_clr, a3] at h3; subst h3
      rw [a6] at h4; subst h4
      rw [sem_clr, a4] at h5; subst h5
      simp only [sem] at h6
      rw [a7, a5] at h6
      exact h6
    · rintro rfl
      refine ⟨_, (a1 _).2 rfl, _, (a2 _).2 rfl, _, (sem_clr _ _ _).2 rfl,
        Function.update (Function.update (st3 s B (N - (t + 1)) t 0) (B + 3) (r (t + 1))) (B + 2)
          (r (t + 1)), ?_, _, (sem_clr _ _ _).2 rfl, ?_⟩
      · rw [a3]; exact (a6 _).2 rfl
      · simp only [sem]
        rw [a4, a7, a5]
  have s4 := loopN B N (fun t => st3 s B (N - t) t (r t)) (by simp [st3]) s3 (by
    rintro s' ⟨u, ⟨h, -⟩, -⟩
    simp [st3] at h)
  have e1 : Function.update (st3 s B (N - N) N (r N)) (B + 1) 0 = st3 s B 0 0 (r N) := by
    funext j; unfold st3; simp only [Function.update_apply]; grind
  have s5 : ∀ s', sem (cpy (B + 2) o (B + 4)) (st3 s B 0 0 (r N)) s' ↔
      s' = Function.update (st3 s B 0 0 (r N)) o (r N) := by
    intro s'
    rw [sem_cpy (by omega) (by omega) (by omega) _ _ (h0 _ _ _ _ (by omega))]
    have : st3 s B 0 0 (r N) o = 0 := by
      unfold st3; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hs]
    rw [this]; simp [st3]
  have e2 : Function.update (Function.update (st3 s B 0 0 (r N)) o (r N)) (B + 2) 0 =
      Function.update s o (r N) := by
    funext j; unfold st3; simp only [Function.update_apply]
    have := hB j
    grind
  have fin : (∃ y ∈ (Part.some ((List.Vector.ofFn fun i => s (x i)).head.rec
      (f (List.Vector.ofFn fun i => s (x i)).tail) fun y IH =>
      g (y ::ᵥ IH ::ᵥ (List.Vector.ofFn fun i => s (x i)).tail)) : Part ℕ),
      s' = Function.update s o y) ↔ s' = Function.update s o (r N) := by
    simp only [Part.mem_some_iff, exists_eq_left]
    simp only [List.Vector.ofFn, List.Vector.head_cons, List.Vector.tail_cons]
    rfl
  rw [fin]
  constructor
  · rintro ⟨u1, h1, u2, h2, u3, h3, u4, h4, u5, h5, h6⟩
    rw [s1] at h1; subst h1
    rw [s2] at h2; subst h2
    have h3 := (s4 _).1 h3
    subst h3
    rw [sem_clr, e1] at h4; subst h4
    rw [s5] at h5; subst h5
    rw [sem_clr, e2] at h6
    exact h6
  · rintro rfl
    refine ⟨_, (s1 _).2 rfl, _, (s2 _).2 rfl, _, (s4 _).2 rfl, _, (sem_clr _ _ _).2 rfl,
      Function.update (st3 s B 0 0 (r N)) o (r N), ?_, (sem_clr _ _ _).2 ?_⟩
    · rw [e1]; exact (s5 _).2 rfl
    · exact e2.symm

theorem comp_prim {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    Comp fun v => (Part.some (f v) : Part ℕ) := by
  induction h with
  | zero => exact comp_zero
  | succ => exact comp_succ
  | get i => exact comp_get i
  | comp g _ _ hf hg =>
    have := comp_comp _ hf hg
    simpa only [Vector.mOfFn_part_some, Part.bind_eq_bind, Part.bind_some] using this
  | prec _ _ hf hg => exact comp_prec hf hg

theorem comp_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : Comp fun v => (Part.some (f v) : Part ℕ)) :
    Comp fun v => Nat.rfind (fun k => Part.some (decide (f (k ::ᵥ v) = 0)) : ℕ →. Bool) := by
  intro x o B hx ho hxo
  obtain ⟨p, hp⟩ := hf (Fin.cons B x) (B + 1) (B + 3)
    (fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using (hx i).trans_le (by omega)) (by omega) (fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · have := hx i
        simp; omega)
  refine ⟨.star (p ;; .dec (B + 1) ;; clr (B + 1) ;; .inc B) ;; p ;; .tst (B + 1) ;;
    cpy B o (B + 2) ;; clr B, fun s hs hB s' => ?_⟩
  set w : List.Vector ℕ n := List.Vector.ofFn fun i => s (x i) with hw
  have hx' : ∀ (a b c : ℕ) i, st3 s B a b c (x i) = s (x i) := by
    intro a b c i; have := hx i; unfold st3
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have h0 : ∀ a b c j, B + 3 ≤ j → st3 s B a b c j = 0 := by
    intro a b c j hj; unfold st3
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hB j (by omega)
  have s1 : ∀ k s', sem p (st3 s B k 0 0) s' ↔ s' = st3 s B k (f (k ::ᵥ w)) 0 := by
    intro k s'
    rw [hp _ (by simp [st3]) (fun j hj => h0 _ _ _ j (by omega))]
    have e : (List.Vector.ofFn fun i => st3 s B k 0 0 ((Fin.cons B x : Fin (n + 1) → ℕ) i)) =
        k ::ᵥ w := by
      simp only [List.Vector.ofFn, Fin.cons_zero, Fin.cons_succ, hx']
      simp [st3, hw]
    rw [e]
    have e2 : Function.update (st3 s B k 0 0) (B + 1) (f (k ::ᵥ w)) = st3 s B k (f (k ::ᵥ w)) 0 := by
      funext j; unfold st3; simp only [Function.update_apply]; grind
    simp [e2]
  have s2 := loop (p := p ;; .dec (B + 1) ;; clr (B + 1) ;; .inc B) (fun k => st3 s B k 0 0)
    (fun k => f (k ::ᵥ w) ≠ 0) (fun k _ s' => by
      have e1 : ∀ a, Function.update (Function.update (st3 s B k (f (k ::ᵥ w)) 0) (B + 1) a) (B + 1) 0
          = st3 s B k 0 0 := by
        intro a; funext j; unfold st3; simp only [Function.update_apply]; grind
      have e2 : Function.update (st3 s B k 0 0) B (k + 1) = st3 s B (k + 1) 0 0 := by
        funext j; unfold st3; simp only [Function.update_apply]; grind
      constructor
      · rintro ⟨u1, h1, u2, ⟨h2, rfl⟩, u3, h3, h4⟩
        rw [s1] at h1; subst h1
        rw [sem_clr, e1] at h3; subst h3
        simp only [sem] at h4
        rw [show st3 s B k 0 0 B = k by simp [st3], e2] at h4
        refine ⟨?_, h4⟩
        simp [st3] at h2; omega
      · rintro ⟨h1, rfl⟩
        refine ⟨_, (s1 _ _).2 rfl, _, ⟨?_, rfl⟩, _, (sem_clr _ _ _).2 rfl, ?_⟩
        · simp [st3]; omega
        · rw [e1]
          simp only [sem]
          rw [show st3 s B k 0 0 B = k by simp [st3], e2])
  have e0 : st3 s B 0 0 0 = s := by
    funext j; unfold st3
    have := hB j
    grind
  have s3 : ∀ k s', sem (cpy B o (B + 2)) (st3 s B k 0 0) s' ↔
      s' = Function.update (st3 s B k 0 0) o k := by
    intro k s'
    rw [sem_cpy (by omega) (by omega) (by omega) _ _ (by simp [st3])]
    have : st3 s B k 0 0 o = 0 := by
      unfold st3; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hs]
    rw [this]; simp [st3]
  have e3 : ∀ k, Function.update (Function.update (st3 s B k 0 0) o k) B 0 =
      Function.update s o k := by
    intro k; funext j; unfold st3; simp only [Function.update_apply]
    have := hB j
    grind
  have fin : ∀ k, k ∈ (Nat.rfind (fun k => Part.some (decide (f (k ::ᵥ w) = 0)) : ℕ →. Bool)) ↔
      f (k ::ᵥ w) = 0 ∧ ∀ u < k, f (u ::ᵥ w) ≠ 0 := by
    intro k
    refine Nat.mem_rfind.trans ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h1, fun u hu => by simpa using h2 hu⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h1, fun {u} hu => by simpa using h2 u hu⟩
  constructor
  · rintro ⟨u1, h1, u2, h2, u3, ⟨h3, rfl⟩, u4, h4, h5⟩
    rw [← e0] at h1
    obtain ⟨k, hk, rfl⟩ := (s2 _).1 h1
    rw [s1] at h2; subst h2
    have h3 : f (k ::ᵥ w) = 0 := by simpa [st3] using h3
    rw [h3, s3] at h4; subst h4
    rw [sem_clr, e3] at h5
    exact ⟨k, (fin k).2 ⟨h3, hk⟩, h5⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨h3, hk⟩ := (fin k).1 hk
    have s4 := (s2 _).2 ⟨k, hk, rfl⟩
    beta_reduce at s4
    rw [e0] at s4
    refine ⟨st3 s B k 0 0, s4, _, (s1 _ _).2 rfl, _,
      ⟨by simpa [st3] using h3, rfl⟩, Function.update (st3 s B k 0 0) o k,
      by rw [h3]; exact (s3 _ _).2 rfl,
      (sem_clr _ _ _).2 (e3 k).symm⟩

theorem comp_partrec {n : ℕ} {f : List.Vector ℕ n →. ℕ} (h : Nat.Partrec' f) : Comp f := by
  induction h with
  | prim hf => exact comp_prim hf
  | comp g _ _ hf hg => exact comp_comp g hf hg
  | rfind _ hf => exact comp_rfind hf

end InfiniteChess
