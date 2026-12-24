import conjectures.evasiveness_general_bound.CertData

/-! The kernel runs the checker on the certificate: no `F` satisfies `Hyps F`. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Evasive.Fin20

theorem cert_run : (run (certTests.map prep) 10000 .empty certSteps).isContra = true := by
  decide +kernel

/-- No function on world states satisfies the facts that the world provides. -/
theorem no_function (F : ℕ → Bool) (hH : Hyps F) : False :=
  no_function_of_run cert_run hH (prep_all hH certTests)

end Evasive.Fin20
