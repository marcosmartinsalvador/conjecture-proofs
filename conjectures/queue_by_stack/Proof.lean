import conjectures.queue_by_stack.Graph
import conjectures.queue_by_stack.Main

/-!
# Queue-number is not bounded by stack-number, from three classical theorems

`Main.lean` proves the statement `Core` about orderings from the three classical theorems;
`Graph.lean` proves that `Core` implies that queue-number is not bounded by stack-number.
-/

theorem result : Claim := fun h2 h4 hc =>
  QueueByStack.noBound_of_core (QueueByStack.Analysis.core_of_classical h2 h4 hc)
