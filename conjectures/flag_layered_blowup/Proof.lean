import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.Triple
import conjectures.flag_layered_blowup.Transfer
import conjectures.flag_layered_blowup.RateAll

/-- The blow-up for every `q ≥ 1`, its transfer corollary, and the equivalence of
`UnboundedRatio` and `NoUniformLinearBound` (`PROOF.md`, Theorem 1 and Corollary 6). -/
theorem blowup_result :
    BlowupClaim ∧ TransferClaim ∧ (UnboundedRatio ↔ NoUniformLinearBound) :=
  ⟨FlagBlow.blowup, FlagBlow.transfer, FlagBlow.unbounded_iff⟩

/-- For every rank `r ≥ 3`: flag 1-layered families with `2m - O(m^(3/4))` layers, and so
more than `(2 - 1/k) m` layers for every `k` (`PROOF.md`, Theorem 3 and Corollary 5). -/
theorem rate_result : RateClaim ∧ FailsEveryR :=
  ⟨FlagRate.rate_all, FlagRate.fails_every_r⟩

theorem result : Claim :=
  ⟨triple_result, blowup_result.1, blowup_result.2.1, blowup_result.2.2,
    rate_result.1, rate_result.2⟩
