import conjectures.bipartite_thickness.Walk

namespace BT
variable {k a b d s N x z q : ℕ} {w v : Cut}

/-- Two parts meeting the same block must be consecutive, and meet
there in the tail of the earlier part and the head of the later one. -/
theorem adjacent (H : Params k a b d s N) (hx : Row a b d s x w)
    (hz : Row a b d s z v) (lt : x < z) (za : z < a)
    (l : w.active q) (r : v.active q) :
    x+1 = z ∧ q = w.last ∧ q = v.f ∧ w.r+v.p = d := by
  have he := Fits.stop hx
  unfold stop at he
  rw [ite_eq_right (by omega : x+1 ≠ a), add_zero] at he
  have hu := Fits.start hz
  have hopen := Fits.ppos hz
  have hclose := Fits.rpos hx
  have lb := Nat.mul_le_mul_right d l.2
  have ub := Nat.mul_le_mul_right d (show v.f+1 ≤ q+1 by have := r.1; omega)
  have he' : (x+1)*b ≤ z*b := Nat.mul_le_mul_right b lt
  have hc : x+1 = z := by
    by_contra! hne
    have := Nat.mul_le_mul_right b (show x+1+1 ≤ z by omega)
    rw [Nat.add_mul, one_mul] at this
    rw [Nat.add_mul q, one_mul] at ub
    have := H.hb
    have := H.hd
    omega
  have ql : q = w.last := by
    by_contra! hne
    have := Nat.mul_le_mul_right d (show q+1 ≤ w.last by have := l.2; omega)
    omega
  have qr : q = v.f := by
    by_contra! hne
    have := Nat.mul_le_mul_right d (show v.f+1 ≤ q by have := r.1; omega)
    omega
  rw [hc, ← ql] at he
  rw [← qr,Nat.add_mul,one_mul] at hu
  exact ⟨hc,ql,qr,by omega⟩

theorem split_parity (H : Params k a b d s N) (hx : Row a b d s x w)
    (hn : x+1 ≠ a) :
    (w.r%2 = 1 ∧ base a b x = 1 ∧ base a b (x+1) = 0 ∧ b%2 = 1) ∨
    (w.r%2 = 0 ∧ base a b x = 0) := by
  have e := Fits.stop hx
  unfold stop at e
  rw [ite_eq_right hn, add_zero] at e
  have hd := H.hd
  have eq : w.last*d%2 = 0 := by rw [Nat.mul_mod, show d%2 = 0 by omega]; simp
  have hm := Nat.mul_mod (x+1) b 2
  unfold base
  rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with hb|hb <;>
    rcases (show (x+1)%2 = 0 ∨ (x+1)%2 = 1 by omega) with ht|ht <;>
    rw [hb,ht] at hm <;> split_ifs <;> omega

theorem apart (H : Params k a b d s N) (ha : 2 ≤ a)
    (hx : Row a b d s x w) (hz : Row a b d s z v)
    (lt : x < z) (za : z < a) (l : w.active q) (r : v.active q) :
    (w.arc k a b d x q).apart (v.arc k a b d z q) N := by
  obtain ⟨hc,ql,qr,eq⟩ := adjacent H hx hz lt za l r
  have hn : x+1 ≠ a := by omega
  have hw := hx.tail_end H ha hn
  have := H.hk
  have hd := H.hd
  have := H.size
  have := base_le (a:=a) (b:=b) (x:=x)
  have := base_le (a:=a) (b:=b) (x:=z)
  rw [show w.arc k a b d x q = _ from ql.symm ▸ Cut.lastArc,
      show v.arc k a b d z q = _ from qr.symm ▸ Cut.firstArc]
  unfold Band.apart
  simp only
  omega

end BT
