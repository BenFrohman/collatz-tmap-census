/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part1

Kernel evaluation of the census checker for the map `T` on the seeds
`100000 ≤ n < 200000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 10 for `T`: seeds `100000 ≤ n < 110000`. -/
theorem chunkT_10 : Kernel.allCheck Kernel.stepT RT 1000 (10 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 11 for `T`: seeds `110000 ≤ n < 120000`. -/
theorem chunkT_11 : Kernel.allCheck Kernel.stepT RT 1000 (11 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 12 for `T`: seeds `120000 ≤ n < 130000`. -/
theorem chunkT_12 : Kernel.allCheck Kernel.stepT RT 1000 (12 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 13 for `T`: seeds `130000 ≤ n < 140000`. -/
theorem chunkT_13 : Kernel.allCheck Kernel.stepT RT 1000 (13 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 14 for `T`: seeds `140000 ≤ n < 150000`. -/
theorem chunkT_14 : Kernel.allCheck Kernel.stepT RT 1000 (14 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 15 for `T`: seeds `150000 ≤ n < 160000`. -/
theorem chunkT_15 : Kernel.allCheck Kernel.stepT RT 1000 (15 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 16 for `T`: seeds `160000 ≤ n < 170000`. -/
theorem chunkT_16 : Kernel.allCheck Kernel.stepT RT 1000 (16 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 17 for `T`: seeds `170000 ≤ n < 180000`. -/
theorem chunkT_17 : Kernel.allCheck Kernel.stepT RT 1000 (17 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 18 for `T`: seeds `180000 ≤ n < 190000`. -/
theorem chunkT_18 : Kernel.allCheck Kernel.stepT RT 1000 (18 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 19 for `T`: seeds `190000 ≤ n < 200000`. -/
theorem chunkT_19 : Kernel.allCheck Kernel.stepT RT 1000 (19 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
