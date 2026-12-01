/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part8

Kernel evaluation of the census checker for the map `T` on the seeds
`800000 ≤ n < 900000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 80 for `T`: seeds `800000 ≤ n < 810000`. -/
theorem chunkT_80 : Kernel.allCheck Kernel.stepT RT 1000 (80 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 81 for `T`: seeds `810000 ≤ n < 820000`. -/
theorem chunkT_81 : Kernel.allCheck Kernel.stepT RT 1000 (81 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 82 for `T`: seeds `820000 ≤ n < 830000`. -/
theorem chunkT_82 : Kernel.allCheck Kernel.stepT RT 1000 (82 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 83 for `T`: seeds `830000 ≤ n < 840000`. -/
theorem chunkT_83 : Kernel.allCheck Kernel.stepT RT 1000 (83 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 84 for `T`: seeds `840000 ≤ n < 850000`. -/
theorem chunkT_84 : Kernel.allCheck Kernel.stepT RT 1000 (84 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 85 for `T`: seeds `850000 ≤ n < 860000`. -/
theorem chunkT_85 : Kernel.allCheck Kernel.stepT RT 1000 (85 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 86 for `T`: seeds `860000 ≤ n < 870000`. -/
theorem chunkT_86 : Kernel.allCheck Kernel.stepT RT 1000 (86 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 87 for `T`: seeds `870000 ≤ n < 880000`. -/
theorem chunkT_87 : Kernel.allCheck Kernel.stepT RT 1000 (87 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 88 for `T`: seeds `880000 ≤ n < 890000`. -/
theorem chunkT_88 : Kernel.allCheck Kernel.stepT RT 1000 (88 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 89 for `T`: seeds `890000 ≤ n < 900000`. -/
theorem chunkT_89 : Kernel.allCheck Kernel.stepT RT 1000 (89 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
