import Mathlib.Data.List.Sort
import conjectures.oberwolfach_full.AllAverage
import conjectures.oberwolfach_full.CasesW1
import conjectures.oberwolfach_full.CasesW2
import conjectures.oberwolfach_full.CasesW3
import conjectures.oberwolfach_full.CasesW4
import conjectures.oberwolfach_full.CasesW5
import conjectures.oberwolfach_full.CasesW6
import conjectures.oberwolfach_full.CasesW7
import conjectures.oberwolfach_full.CasesW8
import conjectures.oberwolfach_full.CasesW9
import conjectures.oberwolfach_full.CasesW10
import conjectures.oberwolfach_full.CasesW11
import conjectures.oberwolfach_full.CasesW12
import conjectures.oberwolfach_full.CasesW13
import conjectures.oberwolfach_full.CasesW14
import conjectures.oberwolfach_full.CasesW15
import conjectures.oberwolfach_full.CasesW16
import conjectures.oberwolfach_full.CasesU7
import conjectures.oberwolfach_full.CasesU8

namespace Ober

open Data

theorem sorted23 {x : ℕ} {K : List ℕ} (hk : K ≠ []) (hx : 23 ≤ x)
    (sorted : (x::K).Pairwise (· ≤ ·)) : OP (x::K) := by
  have pos := List.length_pos_iff.mpr hk
  have ne : 2 ≤ (x::K).length := by rw [List.length_cons]; omega
  have hn : 3 ≤ (x::K).sum := by rw [List.sum_cons]; omega
  obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
  have all : ∀ y ∈ x::K, x ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Nat.le_refl _
    exact le y hy
  have regular {a b d : ℕ} (w : Window.Works a b d [])
      (mod : (a+b)%16=(x::K).sum%16) (low : d ≤ x) : OP (x::K) :=
    w _ (x::K) ne hn (by simpa using mod) (by simp) sorted
      (fun y hy => Nat.le_trans low (all y hy)) (by simp)
  have isolated {a b : ℕ} (w : Window.Works a b 23 [23])
      (mod : (a+b+23)%16=(x::K).sum%16) (e : x=23) : OP (x::K) :=
    w _ K ne hn (by simpa using mod) hk tail (fun y hy => Nat.le_trans hx (le y hy))
      (by rw [e]; exact List.perm_append_comm)
  by_cases e1 : (x::K).sum%16=1
  · exact regular coversW1 (by omega) hx
  by_cases e2 : (x::K).sum%16=2
  · exact regular coversW2 (by omega) hx
  by_cases e3 : (x::K).sum%16=3
  · exact regular coversW3 (by omega) hx
  by_cases e4 : (x::K).sum%16=4
  · exact regular coversW4 (by omega) hx
  by_cases e5 : (x::K).sum%16=5
  · exact regular coversW5 (by omega) hx
  by_cases e6 : (x::K).sum%16=6
  · exact regular coversW6 (by omega) hx
  by_cases e7 : (x::K).sum%16=7
  · by_cases ex : x=23
    · exact isolated coversW7 (by omega) ex
    exact regular coversU7 (by omega) (by omega)
  by_cases e8 : (x::K).sum%16=8
  · by_cases ex : x=23
    · exact isolated coversW8 (by omega) ex
    exact regular coversU8 (by omega) (by omega)
  by_cases e9 : (x::K).sum%16=9
  · exact regular coversW9 (by omega) hx
  by_cases e10 : (x::K).sum%16=10
  · exact regular coversW10 (by omega) hx
  by_cases e11 : (x::K).sum%16=11
  · exact regular coversW11 (by omega) hx
  by_cases e12 : (x::K).sum%16=12
  · exact regular coversW12 (by omega) hx
  by_cases e13 : (x::K).sum%16=13
  · exact regular coversW13 (by omega) hx
  by_cases e14 : (x::K).sum%16=14
  · exact regular coversW14 (by omega) hx
  by_cases e15 : (x::K).sum%16=15
  · exact regular coversW15 (by omega) hx
  by_cases e16 : (x::K).sum%16=0
  · exact regular coversW16 (by omega) hx
  omega

theorem minimum23 : Minimum23 := by
  intro L ne low
  let cmp (x y : ℕ) := decide (x ≤ y)
  have perm := List.mergeSort_perm L cmp
  have sorted : (L.mergeSort cmp).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le:=cmp)
      (by simp [cmp]; omega) (by simp [cmp]; omega) L
    simpa [cmp] using h
  generalize L.mergeSort cmp = K at perm sorted
  apply OP.perm _ perm
  cases K with
  | nil => exact False.elim (ne (List.eq_nil_of_length_eq_zero (by rw [← perm.length_eq]; rfl)))
  | cons x K =>
    have hx := low x (perm.mem_iff.mp List.mem_cons_self)
    by_cases h : K=[]
    · subst K; exact single23 _ hx
    exact sorted23 h hx sorted

end Ober
