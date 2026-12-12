import conjectures.bipartite_thickness.Parameters

namespace BT

/-- A part starts in block f with p units, spans t whole blocks, and
ends with r units. Even a part aligned at both ends has two end pieces. -/
structure Cut where
  f : ℕ
  p : ℕ
  t : ℕ
  r : ℕ

def Cut.last (w : Cut) := w.f+w.t+1

structure Fits (d lo hi : ℕ) (w : Cut) : Prop where
  ppos : 0 < w.p
  plen : w.p ≤ d
  rpos : 0 < w.r
  rlen : w.r ≤ d
  start : lo+w.p = (w.f+1)*d
  stop : hi = w.last*d+w.r

variable {k a b d s N x lo hi : ℕ} {w : Cut}

theorem cut_exists (hd : 0 < d) (hl : lo+d < hi) : ∃ w, Fits d lo hi w := by
  let f := lo/d
  let l := (hi-1)/d
  have u : f*d ≤ lo := Nat.div_mul_le_self _ _
  have v : lo < (f+1)*d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)
  have ul : l*d ≤ hi-1 := Nat.div_mul_le_self _ _
  have vl : hi-1 < (l+1)*d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)
  rw [Nat.add_mul, one_mul] at vl v
  have hfl : f+1 ≤ l := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.add_mul, one_mul]; omega)
  refine ⟨⟨f, f*d+d-lo, l-f-1, hi-l*d⟩, ?_⟩
  have eq : f+(l-f-1)+1 = l := by omega
  constructor <;> simp only [Cut.last, eq, Nat.add_mul, one_mul] <;> omega

theorem Fits.len (h : Fits d lo hi w) : hi = lo+w.p+w.t*d+w.r := by
  rw [h.start, h.stop, Cut.last]
  ring

theorem Fits.lower (h : Fits d lo hi w) : w.f*d ≤ lo := by
  have := h.start
  have := h.plen
  rw [Nat.add_mul, one_mul] at *
  omega

theorem Fits.upper (h : Fits d lo hi w) : hi ≤ (w.last+1)*d := by
  rw [h.stop, Nat.add_mul, one_mul]
  have := h.rlen
  omega

def stop (a b s x : ℕ) := (x+1)*b + if x+1 = a then s else 0

def Row (a b d s x : ℕ) (w : Cut) := Fits d (x*b) (stop a b s x) w

theorem Params.row (H : Params k a b d s N) (x : ℕ) :
    ∃ w, Row a b d s x w := by
  have := H.hd
  have := H.hb
  have := H.hk
  apply cut_exists (by omega)
  unfold stop
  rw [Nat.add_mul, one_mul]
  omega

theorem Row.len (h : Row a b d s x w) :
    w.p+w.t*d+w.r = b + if x+1 = a then s else 0 := by
  have e := Fits.len h
  unfold stop at e
  rw [Nat.add_mul, one_mul] at e
  omega

theorem Row.last_le (h : Row a b d s x w) (H : Params k a b d s N) (hx : x < a) :
    w.last < 2*k := by
  have ha := Nat.mul_le_mul_right b (show x+1 ≤ a from hx)
  have he : stop a b s x ≤ 2*k*d := by
    rw [← H.cap]
    unfold stop
    split <;> omega
  rw [Fits.stop h] at he
  have := Fits.rpos h
  exact Nat.lt_of_mul_lt_mul_right (show w.last*d < 2*k*d by omega)

theorem Row.final (h : Row a b d s x w) (H : Params k a b d s N) (hx : x+1 = a) :
    w.last+1 = 2*k ∧ w.r = d := by
  have ht : stop a b s x = 2*k*d := by simp [stop, hx, H.cap]
  have hle := h.last_le H (by omega)
  have hge := Fits.upper h
  rw [ht] at hge
  have hu : 2*k ≤ w.last+1 := by
    by_contra! hlt
    have := Nat.mul_lt_mul_of_pos_right hlt (show 0 < d from lt_of_lt_of_le H.ha H.ad)
    omega
  have he : w.last+1 = 2*k := by omega
  rw [Fits.stop h, ← he, Nat.add_mul, one_mul] at ht
  exact ⟨he, by omega⟩

theorem Row.short (h : Row a b d s x w) (H : Params k a b d s N) :
    w.t*d < b := by
  have := Fits.ppos h
  have := Fits.rpos h
  have := H.ad
  have := H.slack
  have el := h.len
  split at el
  · rename_i hx
    have := (h.final H hx).2
    omega
  · omega

theorem Row.count (h : Row a b d s x w) (H : Params k a b d s N) (ha : 2 ≤ a) :
    w.t+2 ≤ k := by
  have hk := H.hk
  have hd := H.hd
  have cap := H.cap
  have hs := H.slack
  by_cases aa : a = 2
  · subst a
    have be : b = k*d := by rw [Nat.mul_assoc] at cap; omega
    have hp : w.p = d := by
      have e := Fits.start h
      rw [be, ← Nat.mul_assoc, Nat.add_mul, one_mul] at e
      have u := Fits.lower h
      rw [be, ← Nat.mul_assoc] at u
      have v : x*k ≤ w.f := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
        (show x*k*d < (w.f+1)*d by rw [Nat.add_mul, one_mul]; have := Fits.ppos h; omega))
      have := Nat.mul_le_mul_right d v
      omega
    have hr := Fits.rpos h
    have he := h.len
    rw [Nat.mul_assoc] at cap
    have : (w.t+1)*d < k*d := by rw [Nat.add_mul, one_mul]; split at he <;> omega
    exact Nat.lt_of_mul_lt_mul_right this
  · have hk3 : 3 ≤ k := by have := H.ad; omega
    by_contra! hbad
    have ht := Nat.mul_le_mul_right d (show k ≤ w.t+1 by omega)
    rw [Nat.add_mul, one_mul] at ht
    have := Nat.mul_le_mul_right d (show 3 ≤ k by omega)
    have := Nat.mul_le_mul_right b (show 3 ≤ a by omega)
    have := h.short H
    rw [Nat.mul_assoc] at cap
    omega

theorem Row.odd_count (h : Row a b d s x w) (H : Params k a b d s N) (ho : b%2 = 1) :
    w.t+4 ≤ k := by
  obtain ⟨ha,hk⟩ := H.odd ho
  have hd := H.hd
  have cap := H.cap
  have hs := H.slack
  have ad := H.ad
  have hshort := h.short H
  by_cases hk4 : k = 4
  · have de : d = 6 := by omega
    have ae : a = 5 ∨ a = 6 := by omega
    rw [hk4, de] at cap
    have be : b = 9 := by rcases ae with e|e <;> rw [e] at cap <;> omega
    have pe := Fits.start h
    rw [be, de] at pe
    have pp := Fits.ppos h
    have rp := Fits.rpos h
    have el := h.len
    rw [de] at el
    split at el
    · rename_i hx
      have := (h.final H hx).2
      rcases ae with e|e <;> rw [e] at cap <;> omega
    · omega
  · by_contra! hbad
    have ht := Nat.mul_le_mul_right d (show k ≤ w.t+3 by omega)
    rw [Nat.add_mul] at ht
    have := Nat.mul_le_mul_right d (show 5 ≤ k by omega)
    have := Nat.mul_le_mul_right b ha
    rw [Nat.mul_assoc] at cap
    omega

end BT
