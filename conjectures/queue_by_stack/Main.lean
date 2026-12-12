import conjectures.queue_by_stack.Chain
import conjectures.queue_by_stack.Section3
import conjectures.queue_by_stack.Section4

/-!
# The statement about orderings, from the three classical theorems

`Core` (the statement about orderings of `ℤ/2^m`) follows from the three classical theorems
of `Classical.lean`: the Hilbert transform preserves the `L²` norm, it is bounded on `L⁴`,
and Calderón's first commutator estimate in its jump form.
-/

namespace QueueByStack.Analysis

/-- From the three classical theorems to the statement `Core` about orderings. -/
theorem core_of_classical (h2 : HilbertL2) (h4 : HilbertL4) (hc : CalderonJump) :
    QueueByStack.Core :=
  core_of_sections h2 h4 hc section3
    (section4 h2 h4 jUnitAverage (toolkit_of_hilbert h2 h4) section3)

end QueueByStack.Analysis
