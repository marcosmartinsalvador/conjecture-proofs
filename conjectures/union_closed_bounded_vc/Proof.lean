import conjectures.union_closed_bounded_vc.Reduce
import conjectures.union_closed_bounded_vc.Loss

/-- For every `d`, every large enough union-closed family of VC dimension at most `d` has an element in more
than half of its members. -/
theorem result : Claim :=
  UCL.claim_of_loss fun d =>
    let ⟨K, hK⟩ := UCL.loss_bound d
    ⟨K, fun ι _ A X n hA h => hK ι A X n hA h⟩
