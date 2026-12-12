import conjectures.queue_by_stack.Final
import conjectures.queue_by_stack.Toolkit
import conjectures.queue_by_stack.Lemma7
import conjectures.queue_by_stack.R9
import conjectures.queue_by_stack.R10

/-!
# The chain

From the three classical theorems and the statements `Section3` and `Section4` to the
statement `Core` about orderings. `Section3.lean` and `Section4.lean` prove those two
statements, and `Main.lean` puts everything together.
-/

namespace QueueByStack.Analysis

/-- Sections 5, 6 and 7: from the classical theorems and the statements of sections 3 and 4
to the statement `Core` about orderings. -/
theorem core_of_sections (h2 : HilbertL2) (h4 : HilbertL4) (hc : CalderonJump)
    (s3 : Section3) (s4 : Section4) : QueueByStack.Core :=
  core_of_rungs s4.2.2.1
    (r10_of_rungs (toolkit_of_hilbert h2 h4) s3 s4 (r9_of_lemma7 (lemma7_of_calderon hc)))

end QueueByStack.Analysis
