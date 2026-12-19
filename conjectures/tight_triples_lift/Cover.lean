import Mathlib
import conjectures.tight_triples_lift.Statement

/-!
# Cyclic orders as periodic sequences, and the bridge to `Tight`

A cyclic order of `n` points is written as a sequence `o : ℕ → V` of period `n` that is
injective on one period (`IsHam n o`). Its windows are `win o j = {o j, o (j+1), o (j+2)}`.
A family with the right number of orders that covers every triple at least once covers
every triple exactly once.
-/

namespace TightLift

/-- The window of three successive entries starting at position `j`. -/
def win {V : Type*} [DecidableEq V] (o : ℕ → V) (j : ℕ) : Finset V :=
  {o j, o (j + 1), o (j + 2)}

/-- `o` has period `n` and is injective on the positions `0, …, n-1`. -/
def IsHam {V : Type*} (n : ℕ) (o : ℕ → V) : Prop :=
  (∀ j, o (j + n) = o j) ∧ ∀ i < n, ∀ j < n, o i = o j → i = j

/-- A family of `C(n,3)/n` cyclic orders on `n` points whose windows contain every triple
is a tight Hamilton decomposition. -/
private lemma cover_val_one (n : ℕ) [NeZero n] (hn : 3 ≤ n) : ((1 : Fin n) : ℕ) = 1 := by
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)]

private lemma cover_val_two (n : ℕ) [NeZero n] (hn : 3 ≤ n) : ((2 : Fin n) : ℕ) = 2 := by
  simp [Nat.mod_eq_of_lt (show 2 < n by omega)]

private lemma cover_val_add_one (n : ℕ) [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    ((x + 1 : Fin n) : ℕ) = (x.val + 1) % n := by
  rw [Fin.val_add, cover_val_one n hn]

private lemma cover_val_add_two (n : ℕ) [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    ((x + 2 : Fin n) : ℕ) = (x.val + 2) % n := by
  rw [Fin.val_add, cover_val_two n hn]

private lemma cover_periodic {V : Type*} (n : ℕ) (o : ℕ → V) (hp : ∀ j, o (j + n) = o j) :
    ∀ y, o (y % n) = o y := by
  have key : ∀ q r, o (r + n * q) = o r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]
  intro y
  conv_rhs => rw [← Nat.mod_add_div y n]
  rw [key]

/-- Three successive points of `Fin n` (`n ≥ 3`) under an injective map are three points. -/
private lemma cover_card_three {W : Type*} [DecidableEq W] (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (c : Fin n → W) (hc : Function.Injective c) (x : Fin n) :
    ({c x, c (x + 1), c (x + 2)} : Finset W).card = 3 := by
  have h1 : x ≠ x + 1 := by
    intro h
    have := congrArg Fin.val h
    rw [cover_val_add_one n hn] at this
    rcases Nat.lt_or_ge (x.val + 1) n with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · have : x.val + 1 = n := by have := x.isLt; omega
      simp_all
  have h2 : x ≠ x + 2 := by
    intro h
    have := congrArg Fin.val h
    rw [cover_val_add_two n hn] at this
    rcases Nat.lt_or_ge (x.val + 2) n with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · have hx := x.isLt
      have : (x.val + 2) % n = x.val + 2 - n := by
        rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
      omega
  have h3 : x + 1 ≠ x + 2 := by
    intro h
    have := congrArg Fin.val h
    rw [cover_val_add_one n hn, cover_val_add_two n hn] at this
    have hx := x.isLt
    rcases Nat.lt_or_ge (x.val + 2) n with h' | h'
    · rw [Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt (by omega)] at this; omega
    · have e2 : (x.val + 2) % n = x.val + 2 - n := by
        rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
      rcases Nat.lt_or_ge (x.val + 1) n with h'' | h''
      · rw [Nat.mod_eq_of_lt h'', e2] at this; omega
      · have e1 : (x.val + 1) % n = x.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod h'', Nat.mod_eq_of_lt (by omega)]
        omega
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact fun h => h3 (hc h)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h1 (hc h), fun h => h2 (hc h)⟩

/-- A window of a Hamilton sequence, read in `Fin n`. -/
private lemma cover_win_eq {V : Type*} [DecidableEq V] (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (o : ℕ → V) (hH : IsHam n o) (j : ℕ) :
    win o j = {o (⟨j % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val,
      o ((⟨j % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1).val,
      o ((⟨j % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 2).val} := by
  have hp := cover_periodic n o hH.1
  unfold win
  rw [cover_val_add_one n hn, cover_val_add_two n hn]
  simp only
  rw [Nat.mod_add_mod, Nat.mod_add_mod, hp, hp, hp]

private lemma cover_inj {V : Type*} (n : ℕ) (o : ℕ → V) (hH : IsHam n o) :
    Function.Injective (fun x : Fin n => o x.val) := by
  intro a b h
  exact Fin.ext (hH.2 a.val a.isLt b.val b.isLt h)

/-- A family of `C(n,3)/n` cyclic orders on `n` points whose windows contain every triple
is a tight Hamilton decomposition. -/
theorem tight_of_cover {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (hV : Fintype.card V = n) (o : ι → ℕ → V)
    (hH : ∀ i, IsHam n (o i)) (hcount : Fintype.card ι * n = n.choose 3)
    (hcov : ∀ T : Finset V, T.card = 3 → ∃ i j, T = win (o i) j) : Tight n := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hV
  let f : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let cyc : Fin (Fintype.card ι) → Fin n → Fin n := fun a x => e (o (f.symm a) x.val)
  have hinj : ∀ a, Function.Injective (cyc a) := by
    intro a x y h
    exact cover_inj n (o (f.symm a)) (hH _) (e.injective h)
  let Wf : Fin (Fintype.card ι) × Fin n → {T : Finset (Fin n) // T.card = 3} := fun q =>
    ⟨{cyc q.1 q.2, cyc q.1 (q.2 + 1), cyc q.1 (q.2 + 2)},
      cover_card_three n hn (cyc q.1) (hinj q.1) q.2⟩
  have hsurj : Function.Surjective Wf := by
    rintro ⟨T, hT⟩
    have hT' : (T.image e.symm).card = 3 := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hT]
    obtain ⟨i, j, hij⟩ := hcov _ hT'
    refine ⟨(f i, ⟨j % n, Nat.mod_lt _ (by omega)⟩), ?_⟩
    apply Subtype.ext
    show _ = T
    have hTe : T = (T.image e.symm).image e := by
      rw [Finset.image_image]; simp
    rw [hTe, hij, cover_win_eq n hn (o i) (hH i) j]
    simp [Wf, cyc, Finset.image_insert, Finset.image_singleton]
  have hbij : Function.Bijective Wf := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin, hcount]
  refine ⟨Fintype.card ι, cyc, fun a => ?_, fun T hT => ?_⟩
  · exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj a, rfl⟩
  · obtain ⟨q, hq⟩ := hsurj ⟨T, hT⟩
    refine ⟨q, congrArg Subtype.val hq.symm, fun q' hq' => hbij.1 ?_⟩
    rw [hq]
    exact Subtype.ext hq'.symm

/-- A tight Hamilton decomposition, as a family of periodic sequences. -/
theorem cover_of_tight (n : ℕ) [NeZero n] (hn : 3 ≤ n) (h : Tight n) :
    ∃ (M : ℕ) (o : Fin M → ℕ → Fin n), (∀ i, IsHam n (o i)) ∧ M * n = n.choose 3 ∧
      ∀ T : Finset (Fin n), T.card = 3 → ∃ i j, T = win (o i) j := by
  classical
  obtain ⟨m, cycles, hbij, huniq⟩ := h
  let o : Fin m → ℕ → Fin n := fun i j => cycles i ⟨j % n, Nat.mod_lt _ (by omega)⟩
  have hfin : ∀ x : Fin n, (⟨x.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = x :=
    fun x => Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have hwin : ∀ (i : Fin m) (x : Fin n),
      win (o i) x.val = {cycles i x, cycles i (x + 1), cycles i (x + 2)} := by
    intro i x
    unfold win
    have e1 : (⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = x + 1 :=
      Fin.ext (cover_val_add_one n hn x).symm
    have e2 : (⟨(x.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = x + 2 :=
      Fin.ext (cover_val_add_two n hn x).symm
    simp only [o, hfin, e1, e2]
  refine ⟨m, o, fun i => ⟨fun j => ?_, fun a ha b hb hab => ?_⟩, ?_, fun T hT => ?_⟩
  · simp only [o, Nat.add_mod_right]
  · have := (hbij i).1 hab
    have := congrArg Fin.val this
    simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · let Wf : Fin m × Fin n → {T : Finset (Fin n) // T.card = 3} := fun q =>
      ⟨{cycles q.1 q.2, cycles q.1 (q.2 + 1), cycles q.1 (q.2 + 2)},
        cover_card_three n hn (cycles q.1) (hbij q.1).1 q.2⟩
    have hb : Function.Bijective Wf := by
      refine ⟨fun q q' hqq => ?_, fun ⟨T, hT⟩ => ?_⟩
      · obtain ⟨p, -, hp⟩ := huniq _ (Wf q).2
        have h1 := hp q rfl
        have h2 := hp q' (congrArg Subtype.val hqq)
        rw [h1, h2]
      · obtain ⟨p, hp, -⟩ := huniq T hT
        exact ⟨p, Subtype.ext hp.symm⟩
    have := Fintype.card_of_bijective hb
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_finset_len,
      Fintype.card_fin] at this
    exact this
  · obtain ⟨q, hq, -⟩ := huniq T hT
    exact ⟨q.1, q.2.val, by rw [hwin]; exact hq⟩

end TightLift
