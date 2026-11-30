/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part5

Kernel evaluation of the census checker for the map `T` on the seeds
`500000 ≤ n < 600000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 50 for `T`: seeds `500000 ≤ n < 510000`. -/
theorem chunkT_50 : Kernel.allCheck Kernel.stepT RT 1000 (50 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 51 for `T`: seeds `510000 ≤ n < 520000`. -/
theorem chunkT_51 : Kernel.allCheck Kernel.stepT RT 1000 (51 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 52 for `T`: seeds `520000 ≤ n < 530000`. -/
theorem chunkT_52 : Kernel.allCheck Kernel.stepT RT 1000 (52 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 53 for `T`: seeds `530000 ≤ n < 540000`. -/
theorem chunkT_53 : Kernel.allCheck Kernel.stepT RT 1000 (53 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 54 for `T`: seeds `540000 ≤ n < 550000`. -/
theorem chunkT_54 : Kernel.allCheck Kernel.stepT RT 1000 (54 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 55 for `T`: seeds `550000 ≤ n < 560000`. -/
theorem chunkT_55 : Kernel.allCheck Kernel.stepT RT 1000 (55 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 56 for `T`: seeds `560000 ≤ n < 570000`. -/
theorem chunkT_56 : Kernel.allCheck Kernel.stepT RT 1000 (56 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 57 for `T`: seeds `570000 ≤ n < 580000`. -/
theorem chunkT_57 : Kernel.allCheck Kernel.stepT RT 1000 (57 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 58 for `T`: seeds `580000 ≤ n < 590000`. -/
theorem chunkT_58 : Kernel.allCheck Kernel.stepT RT 1000 (58 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 59 for `T`: seeds `590000 ≤ n < 600000`. -/
theorem chunkT_59 : Kernel.allCheck Kernel.stepT RT 1000 (59 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
