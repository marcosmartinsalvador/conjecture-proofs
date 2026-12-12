import conjectures.queue_by_stack.S4a3
import conjectures.queue_by_stack.S4a4
import conjectures.queue_by_stack.S4c3
import conjectures.queue_by_stack.S4d2
import conjectures.queue_by_stack.Step5
import conjectures.queue_by_stack.Step8

/-!
# Section 4 (the Hilbert transform on the lists), assembled

`HilbertL2 → HilbertL4 → JUnitAverage → Toolkit →
Section3 → Section4`. (`JUnitAverage` is not used: the kernel identity at every integer cell
is `Step4.integral_unitHilbert_int`, proved directly as in `Toolkit1.lean`.)
-/

namespace QueueByStack.Analysis

open Finset

theorem section4 : HilbertL2 → HilbertL4 → JUnitAverage → Toolkit → Section3 → Section4 := by
  intro h2 h4 _ hT h3
  obtain ⟨h3a, h3b, _, h5⟩ := h3
  obtain ⟨C4, hC4⟩ := Step5.dH4_of h2 h4
  have hD2 : Step3.DH2 := Step5.dH2_of h2
  exact ⟨S4a3.r6a hT h3a, S4a4.r6b hT h5,
    S4c3.r6c hT hD2 C4 hC4 (Step8.dHret_of h2) h3a h3b, S4d2.r6d hT hD2 h3b⟩

end QueueByStack.Analysis
