/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part3

Kernel evaluation of the census checker for the map `T` on the seeds
`300000 ≤ n < 400000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 30 for `T`: seeds `300000 ≤ n < 310000`. -/
theorem chunkT_30 : Kernel.allCheck Kernel.stepT RT 1000 (30 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 31 for `T`: seeds `310000 ≤ n < 320000`. -/
theorem chunkT_31 : Kernel.allCheck Kernel.stepT RT 1000 (31 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 32 for `T`: seeds `320000 ≤ n < 330000`. -/
theorem chunkT_32 : Kernel.allCheck Kernel.stepT RT 1000 (32 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 33 for `T`: seeds `330000 ≤ n < 340000`. -/
theorem chunkT_33 : Kernel.allCheck Kernel.stepT RT 1000 (33 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 34 for `T`: seeds `340000 ≤ n < 350000`. -/
theorem chunkT_34 : Kernel.allCheck Kernel.stepT RT 1000 (34 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 35 for `T`: seeds `350000 ≤ n < 360000`. -/
theorem chunkT_35 : Kernel.allCheck Kernel.stepT RT 1000 (35 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 36 for `T`: seeds `360000 ≤ n < 370000`. -/
theorem chunkT_36 : Kernel.allCheck Kernel.stepT RT 1000 (36 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 37 for `T`: seeds `370000 ≤ n < 380000`. -/
theorem chunkT_37 : Kernel.allCheck Kernel.stepT RT 1000 (37 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 38 for `T`: seeds `380000 ≤ n < 390000`. -/
theorem chunkT_38 : Kernel.allCheck Kernel.stepT RT 1000 (38 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 39 for `T`: seeds `390000 ≤ n < 400000`. -/
theorem chunkT_39 : Kernel.allCheck Kernel.stepT RT 1000 (39 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
