import conjectures.heawood_empire.Small
import conjectures.heawood_empire.SurgStar

/-! # Single sizes with rows of flips and stars -/

open Function

namespace HeawoodEmpire
namespace Num
open Head (HS hnx hnx3 hnx_ne)
variable (T : Num)

/-- A row: first place, step, how many, side. -/
abbrev Row := ℤ × ℤ × ℕ × ℕ
def ex (R : List Row) : List (ℤ × ℕ) :=
  R.flatMap fun r => (List.range r.2.2.1).map fun i => (r.1 + i * r.2.1, r.2.2.2)

/-- The two triangles of a flip, as (place modulo `n`, triangle). -/
def tri (x : ℤ) (s : HS T.k) : ℤ × ℕ := ((x - T.hpos s) % T.n, s.1 / 3)
def flT (k0 : 0 < T.k) (a : ℤ × ℕ) : List (ℤ × ℕ) :=
  let s := T.st k0 a
  [T.tri a.1 s, T.tri (a.1 + T.sh s) (T.g s)]
def stT (k0 : 0 < T.k) (a : ℤ × ℕ) : List (ℤ × ℕ) :=
  let s := T.st k0 a
  let s1 := hnx s
  let s2 := hnx s1
  [T.tri a.1 s, T.tri (a.1 + T.sh s) (T.g s), T.tri (a.1 + T.cu s + T.cu s1 + T.sh s2) (T.g s2),
    T.tri (a.1 + T.cu s + T.sh s1) (T.g s1)]
/-- The sides whose opposite tips are joined. -/
def sds (k0 : 0 < T.k) (F S : List (ℤ × ℕ)) : List (ℤ × HS T.k) :=
  F.map (fun a => (a.1, T.st k0 a)) ++ S.flatMap fun a =>
    let s := T.st k0 a
    [(a.1, s), (a.1 + T.cu s, hnx s), (a.1 + T.cu s + T.cu (hnx s), hnx (hnx s))]
/-- The joins that are made. -/
def mds (k0 : 0 < T.k) (F S : List (ℤ × ℕ)) : List (ℤ × ℤ) :=
  (T.sds k0 F S).map fun d => ((d.1 - T.cu (hnx (hnx d.2))) % T.n,
    (d.1 + T.sh d.2 - T.cu (hnx (hnx (T.g d.2)))) % T.n)

/-- The labels `x` and `y` meet in a new join. -/
def Md (F S : List (ℤ × ℕ)) (k0 : 0 < T.k) (x y : ℤ) : Prop :=
  (x % T.n, y % T.n) ∈ T.mds k0 F S ∨ (y % T.n, x % T.n) ∈ T.mds k0 F S
instance (F S k0 x y) : Decidable (T.Md F S k0 x y) := by unfold Md; infer_instance

def OkF (F S : List (ℤ × ℕ)) (k0 : 0 < T.k) : Prop :=
  (∀ a ∈ F, T.tw (T.st k0 a) = false) ∧ ∀ a ∈ F, T.Md F S k0 a.1 (a.1 + T.cu (T.st k0 a))
instance (F S k0) : Decidable (T.OkF F S k0) := by unfold OkF; infer_instance

def OkC (F S : List (ℤ × ℕ)) (k0 : 0 < T.k) : Prop := ∀ x < T.n / 2,
  (∃ s, (T.cu s - (x + 1 : ℕ)) % T.n = 0) ∨ (∃ s, (T.cu s + (x + 1 : ℕ)) % T.n = 0) ∨
    ∀ y < T.n, T.Md F S k0 (y : ℕ) ((y : ℕ) + (x + 1 : ℕ))
instance (F S k0) : Decidable (T.OkC F S k0) := by unfold OkC; infer_instance

def OkR (F S : List (ℤ × ℕ)) (k0 : 0 < T.k) : Prop :=
  T.OkF F S k0 ∧ (F.flatMap (T.flT k0) ++ S.flatMap (T.stT k0)).Nodup ∧ T.OkC F S k0
instance (F S k0) : Decidable (T.OkR F S k0) := by unfold OkR; infer_instance

def OkS (F S : List Row) : Prop := (0 < T.n ∧ T.M = 1) ∧ T.Ok1 ∧ T.Ok2 ∧ T.Ok3 ∧
  (∃ k0 : 0 < T.k, T.OkR (ex F) (ex S) k0) ∧ ex S ≠ [] ∧
  T.n * (3 * T.k) + 6 * (ex S).length < T.n * (T.n - 1) + 6
instance (F S) : Decidable (T.OkS F S) := by unfold OkS; infer_instance

variable {T}

theorem emod_cast {n : ℕ} {a b : ℤ} (h : a % n = b % n) : (a : ZMod n) = b :=
  (ZMod.intCast_eq_intCast_iff' a b n).2 h

theorem mapS {F S : List Row} (h : T.OkS F S) : ∃ χ : ℤ, Possible false χ T.m T.n ∧
    6 * ((T.m * T.n : ℤ) - χ) < (T.n * (T.n - 1) : ℤ) + 6 := by
  obtain ⟨⟨n0, M1⟩, o1, o2, o3, ⟨k0, ⟨r1, r3⟩, r2, r4⟩, hS, hc⟩ := h
  generalize ex F = F at *
  generalize ex S = S at *
  haveI : NeZero T.n := ⟨by omega⟩
  let E := cyc k0 o1
  have hM : T.M ∣ T.n := by rw [M1]; exact one_dvd _
  let Q : E.Par T.M T.par := toPar k0 o1 o3 hM
  have ss : ∀ a b : ZMod T.M, a = b := by rw [M1]; decide
  haveI : Nonempty (Fin S.length) := ⟨⟨0, List.length_pos_iff.2 hS⟩⟩
  let f : Fin F.length → ZMod T.n × HS T.k := fun i => ((F[i].1 : ZMod T.n), T.st k0 F[i])
  let a : Fin S.length → ZMod T.n × HS T.k := fun i => ((S[i].1 : ZMod T.n), T.st k0 S[i])
  let ky : HS T.k → ℕ := fun s => s.1 / 3
  -- triangles as numbers
  let J : ZMod T.n × ℕ → ℤ × ℕ := fun d => ((d.1.val : ℤ), d.2)
  have Jt : ∀ (x : ℤ) (s : HS T.k), J (E.tr ky ((x : ZMod T.n), s)) = T.tri x s := by
    intro x s
    have : (x : ZMod T.n) - E.pos s = ((x - T.hpos s : ℤ) : ZMod T.n) := by push_cast; rfl
    simp only [J, Cyc.tr, tri, ky, this, ZMod.val_intCast]
  have esh : ∀ s, E.sh s = (T.sh s : ℤ) := fun s => sh_val k0 o1 s
  have ec : ∀ s, E.c s = (T.cu s : ℤ) := fun s => rfl
  have Jf : ∀ (i) (b : Bool), J (E.tr ky (if b then E.ot (f i) else f i)) = (T.flT k0 F[i])[if b then 1 else 0]'(by
      cases b <;> simp [flT]) := by
    intro i b
    cases b
    · simpa [flT, f] using Jt F[i].1 (T.st k0 F[i])
    · have := Jt (F[i].1 + T.sh (T.st k0 F[i])) (T.g (T.st k0 F[i]))
      push_cast at this
      simp only [if_true, Cyc.ot, f, esh, flT]
      exact this
  have Js : ∀ (i) (l : Fin 4), J (E.tr ky (E.qu (a i) l)) = (T.stT k0 S[i])[l.1]'(by simp [stT]) := by
    intro i l
    have h1 := Jt S[i].1 (T.st k0 S[i])
    have h2 := Jt (S[i].1 + T.sh (T.st k0 S[i])) (T.g (T.st k0 S[i]))
    have h3 := Jt (S[i].1 + T.cu (T.st k0 S[i]) + T.cu (hnx (T.st k0 S[i])) + T.sh (hnx (hnx (T.st k0 S[i]))))
      (T.g (hnx (hnx (T.st k0 S[i]))))
    have h4 := Jt (S[i].1 + T.cu (T.st k0 S[i]) + T.sh (hnx (T.st k0 S[i]))) (T.g (hnx (T.st k0 S[i])))
    push_cast at h2 h3 h4
    fin_cases l
    · exact h1
    · simp only [Cyc.qu, Cyc.ot, Cyc.ad, a, esh, stT]; exact h2
    · simp only [Cyc.qu, Cyc.ot, Cyc.ad, a, esh, stT, ec]; exact h3
    · simp only [Cyc.qu, Cyc.ot, Cyc.ad, a, esh, stT, ec]; exact h4
  rw [List.nodup_append] at r2
  obtain ⟨n1, n2, n3⟩ := r2
  have fm : ∀ (l : List (ℤ × ℕ)) (g : ℤ × ℕ → List (ℤ × ℕ)), (l.flatMap g).Nodup →
      ∀ (i i' : Fin l.length) (u u' : ℕ) (hu : u < (g l[i]).length) (hu' : u' < (g l[i']).length),
        (g l[i])[u] = (g l[i'])[u'] → i = i' ∧ u = u' := by
    intro l g h i i' u u' hu hu' e
    rw [List.nodup_flatMap] at h
    have h2 := List.pairwise_iff_getElem.1 h.2
    have hii : i = i' := by
      rcases lt_trichotomy i.1 i'.1 with h3 | h3 | h3
      · exact absurd e fun e => h2 i.1 i'.1 i.2 i'.2 h3 (List.getElem_mem hu) (e ▸ List.getElem_mem hu')
      · exact Fin.ext h3
      · exact absurd e fun e => h2 i'.1 i.1 i'.2 i.2 h3 (List.getElem_mem hu') (e ▸ List.getElem_mem hu)
    subst hii
    exact ⟨rfl, (List.Nodup.getElem_inj_iff (h.1 _ (List.getElem_mem _))).1 e⟩
  have mk1 : ∀ x y : ℤ, (x % T.n, y % T.n) ∈ T.mds k0 F S → E.Mk f a x y := by
    intro x y h
    obtain ⟨d, h1, h2⟩ := List.mem_map.1 h
    have tA : E.tA ((d.1 : ZMod T.n), d.2) = x := by
      have := emod_cast (congrArg Prod.fst h2)
      push_cast at this; exact this
    have tB : E.tB ((d.1 : ZMod T.n), d.2) = y := by
      have := emod_cast (congrArg Prod.snd h2)
      push_cast at this
      simp only [Cyc.tB, esh]; exact this
    refine ⟨((d.1 : ZMod T.n), d.2), ?_, .inl ⟨tA, tB⟩⟩
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact .inl ⟨⟨i, hi⟩, rfl⟩
    · obtain ⟨b, hb, h1⟩ := List.mem_flatMap.1 h1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      refine .inr ⟨⟨i, hi⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [Cyc.ad, a, ec]; rfl⟩
      · exact ⟨2, by simp [Cyc.ad, a, ec]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨χ, h1, h2⟩ := E.flipStar (m := T.m) ky hnx_div
    (fun G hG d => F_const k0 o1 o3 hM (F := G) ⟨fun x s _ => hG.1 x s, fun x s _ => hG.2 x s⟩ d (ss _ _))
    (fun s => ⟨T.ka s, o2.1 s⟩)
    (fun s h => by
      replace h : T.tw s = false := h
      have := (o2.2.1 (T.g s) true).1
      simp only [link, (o1.2 s).1, (o1.2 s).2.1, h] at this
      exact Fin.ext this.symm)
    (fun s h => by
      replace h : T.tw s = true := h
      have := (o2.2.1 s true).1
      simp only [link, h] at this
      exact Fin.ext this)
    (fun s h => by
      replace h : T.tw s = true := h
      have := (o2.2.1 (hnx s) false).1
      simp only [link, hnx3, h] at this
      exact Fin.ext this)
    (fun j => by
      obtain ⟨h, h', -⟩ := o2.2.2.2 j ⟨0, by omega⟩
      exact ⟨⟨_, h⟩, Fin.ext h'⟩)
    (fun G g0 g1 g2 s s' h => sep o2 G (link_inv o1 G g0 g1 g2) (congrArg Fin.val h) (by rw [M1]; omega))
    f (fun i => r1 _ (List.getElem_mem _)) a
    (by
      rintro ⟨i, b⟩ ⟨i', b'⟩ h
      have := congrArg J h
      simp only [Jf] at this
      obtain ⟨h1, h2⟩ := fm F _ n1 i i' _ _ _ _ this
      subst h1
      cases b <;> cases b' <;> simp at h2 ⊢)
    (by
      rintro ⟨i, b⟩ ⟨i', b'⟩ h
      have := congrArg J h
      simp only [Js] at this
      obtain ⟨h1, h2⟩ := fm S _ n2 i i' _ _ _ _ this
      exact Prod.ext h1 (Fin.ext h2))
    (by
      have key : ∀ i j (b : Bool) (l : Fin 4), E.tr ky (if b then E.ot (f i) else f i) ≠ E.tr ky (E.qu (a j) l) := by
        intro i j b l h
        have h' := congrArg J h
        rw [Jf, Js] at h'
        exact n3 _ (List.mem_flatMap.2 ⟨F[i], List.getElem_mem _, List.getElem_mem _⟩) _
          (List.mem_flatMap.2 ⟨S[j], List.getElem_mem _, List.getElem_mem _⟩) h'
      exact fun i j l => ⟨key i j false l, key i j true l⟩)
    (by
      intro i
      have e : (f i).1 + E.c (f i).2 = ((F[i].1 + T.cu (T.st k0 F[i]) : ℤ) : ZMod T.n) := by push_cast; rfl
      rw [e]
      rcases r3 _ (List.getElem_mem i.2) with h | h
      · exact mk1 _ _ h
      · exact Cyc.Mk.symm E (mk1 _ _ h))
    (by
      have half : ∀ x : ℕ, x < T.n / 2 → ∀ y : ZMod T.n, let z : ZMod T.n := ((x + 1 : ℕ) : ℤ)
          (∃ s, E.c s = z) ∨ (∃ s, E.c s = -z) ∨ E.Mk f a y (y + z) := by
        intro x hx y z
        rcases r4 x hx with ⟨s, h⟩ | ⟨s, h⟩ | h
        · exact .inl ⟨s, cast_eq h⟩
        · refine .inr (.inl ⟨s, ?_⟩)
          rw [← sub_neg_eq_add] at h
          exact (cast_eq h).trans (Int.cast_neg _)
        · refine .inr (.inr ?_)
          have ey : ((y.val : ℤ) : ZMod T.n) = y := by simp
          have ez : ((y.val + (x + 1 : ℕ) : ℤ) : ZMod T.n) = y + z := by
            rw [Int.cast_add, ey]
          rcases h y.val (ZMod.val_lt y) with h | h
          · have := mk1 _ _ h; rwa [ey, ez] at this
          · have := Cyc.Mk.symm E (mk1 _ _ h); rwa [ey, ez] at this
      intro x y hxy
      have hz : y - x ≠ 0 := fun h => hxy (sub_eq_zero.1 h).symm
      have hv : 0 < (y - x).val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero _).1 h)
      have hl := ZMod.val_lt (y - x)
      by_cases h : (y - x).val ≤ T.n / 2
      · have := half ((y - x).val - 1) (by omega) x
        simpa [Nat.sub_add_cancel hv] using this
      · have := half (T.n - (y - x).val - 1) (by omega) y
        have e : (((T.n - (y - x).val - 1 + 1 : ℕ) : ℤ) : ZMod T.n) = -(y - x) := by
          rw [Nat.sub_add_cancel (by omega), Int.cast_natCast, Nat.cast_sub hl.le]; simp
        simp only [e, neg_neg, neg_sub, add_sub_cancel] at this
        rcases this with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr (Cyc.Mk.symm E h)))
  refine ⟨χ, h2, ?_⟩
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  have hc' : (T.n * (3 * T.k) + 6 * S.length : ℤ) < T.n * (T.n - 1) + 6 := by
    zify [show 1 ≤ T.n from n0] at hc
    exact hc
  push_cast at h1
  linarith

end Num
end HeawoodEmpire
