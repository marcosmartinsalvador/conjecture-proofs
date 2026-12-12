import conjectures.queue_by_stack.S5

/-!
# The entropy estimates: the rungs `R3a`, `R3b`, `R3c`, `R5`

Assembly only. The rungs are proved in `S3a.lean`, `S3b.lean`, `S3c2.lean`, `S5.lean`.
-/

namespace QueueByStack.Analysis

/-- The entropy estimates (3a), (3b), (3c) and (5). -/
theorem section3 : Section3 := ⟨r3a, r3b, r3c, r5⟩

end QueueByStack.Analysis
