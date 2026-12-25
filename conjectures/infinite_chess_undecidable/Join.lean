import conjectures.infinite_chess_undecidable.Answer
import conjectures.infinite_chess_undecidable.Floor

/-!
# From the files of the floors to `Blue.UGood`
-/

namespace InfiniteChess

/-- The rows between the two lines of a unit. -/
theorem Blue.ugood {B : Blue} {u : UK} (K : Kit) {co : List ℕ} {R : List (Bool × ℕ × ℕ)} {S : Tr View} (hK : B.kit u = K)
    (hc : B.core u = co) (hr : B.rows u = R) (own : K.u = u) {lo hi : List ℕ}
    (hlo : (if u.lo = none then [] else B.ab u.lo) = lo) (hhi : (if u.hi = none then [] else B.be u.hi) = hi)
    (hE : K.E = B.be u.lo ++ ((lo ++ (co ++ hi)) ++ B.ab u.hi)) (hl : K.len = (lo ++ (co ++ hi)).length)
    (hp : UOk B.C.g K.E K.len R K.zr) (hv : K.views.All fun v => Win B.C.g K.E v.x v.y v.ls)
    (ht : K.tab.All fun e => entOk B.C K e = true) (hi' : ∀ p ∈ K.ins B.C, ∃ i e, K.tab.get i = some e ∧ p.le e.p = true)
    (hz : ∀ z ∈ K.zr, z.2 < K.E.length) (hw : K.Way B.C B.P S R) : B.UGood u := by
  have hb : B.body u = lo ++ (co ++ hi) := by unfold Blue.body; rw [hlo, hhi, hc]
  constructor
  · rw [hK, own]
  · rw [hK, hb, hE]
  · rw [hK, hb, hl]
  · rw [hK, hr, hb, ← hl]; exact hp
  · rw [hK]; exact ⟨fun i v h => Tr.All.get hv h, fun i e h => Tr.All.get ht h, hi', hz⟩
  · rw [hK, hr]; exact ⟨S, hw⟩

end InfiniteChess
