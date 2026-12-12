import conjectures.queue_by_stack.Graph
import conjectures.queue_by_stack.Main
import conjectures.queue_by_stack.Bridge2
import conjectures.queue_by_stack.Bridge5

/-!
# Queue-number is not bounded by stack-number

`Bridge2.lean` and `Bridge5.lean` prove the three classical theorems about the Hilbert
transform of step functions; `Main.lean` proves the statement `Core` about orderings from
them; `Graph.lean` proves that `Core` implies that queue-number is not bounded by
stack-number.
-/

theorem result : Claim :=
  QueueByStack.noBound_of_core
    (QueueByStack.Analysis.core_of_classical QueueByStack.Analysis.hilbertL2
      QueueByStack.Analysis.hilbertL4 QueueByStack.Analysis.calderonJump)
