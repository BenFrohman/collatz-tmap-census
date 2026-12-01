/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part0

Kernel evaluation of the census checker for the map `T` on the seeds
`0 ≤ n < 100000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 0 for `T`: seeds `0 ≤ n < 10000`. -/
theorem chunkT_0 : Kernel.allCheck Kernel.stepT RT 1000 (0 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 1 for `T`: seeds `10000 ≤ n < 20000`. -/
theorem chunkT_1 : Kernel.allCheck Kernel.stepT RT 1000 (1 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 2 for `T`: seeds `20000 ≤ n < 30000`. -/
theorem chunkT_2 : Kernel.allCheck Kernel.stepT RT 1000 (2 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 3 for `T`: seeds `30000 ≤ n < 40000`. -/
theorem chunkT_3 : Kernel.allCheck Kernel.stepT RT 1000 (3 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 4 for `T`: seeds `40000 ≤ n < 50000`. -/
theorem chunkT_4 : Kernel.allCheck Kernel.stepT RT 1000 (4 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 5 for `T`: seeds `50000 ≤ n < 60000`. -/
theorem chunkT_5 : Kernel.allCheck Kernel.stepT RT 1000 (5 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 6 for `T`: seeds `60000 ≤ n < 70000`. -/
theorem chunkT_6 : Kernel.allCheck Kernel.stepT RT 1000 (6 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 7 for `T`: seeds `70000 ≤ n < 80000`. -/
theorem chunkT_7 : Kernel.allCheck Kernel.stepT RT 1000 (7 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 8 for `T`: seeds `80000 ≤ n < 90000`. -/
theorem chunkT_8 : Kernel.allCheck Kernel.stepT RT 1000 (8 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 9 for `T`: seeds `90000 ≤ n < 100000`. -/
theorem chunkT_9 : Kernel.allCheck Kernel.stepT RT 1000 (9 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
