import conjectures.winter_cycles_six.Statement
import conjectures.winter_cycles_six.Real
import conjectures.winter_cycles_six.W3M
import conjectures.winter_cycles_six.W4M
import conjectures.winter_cycles_six.W5M
import conjectures.winter_cycles_six.W6M
import conjectures.winter_cycles_six.Sanity

/-!
# Winter's two-cycle statement for 3 to 6 common vertices

`Real.lean` reduces the graph statement to the chord model; `W3M` to `W6M` settle the chord
model for 3, 4, 5 and 6 common vertices by a checked case analysis.
-/

open WinterSix in
theorem result : Claim := by
  intro V G k a b C D hC hD hCl hDl hdisj h3 h6
  refine winter_of_models G k a b C D hC hD hCl hDl hdisj (by omega) ?_
  intro s hs t ht hlt hnd x hx
  have h3' : 3 ≤ s := hs ▸ h3
  have h6' : s ≤ 6 := hs ▸ h6
  interval_cases s
  · exact model3 t ht hlt hnd x hx
  · exact model4 t ht hlt hnd x hx
  · exact model5 t ht hlt hnd x hx
  · exact model6 t ht hlt hnd x hx
