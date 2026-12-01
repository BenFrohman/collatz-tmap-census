/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksC.Part8

Kernel evaluation of the census checker for the map `C` on the seeds
`800000 ≤ n < 900000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 80 for `C`: seeds `800000 ≤ n < 810000`. -/
theorem chunkC_80 : Kernel.allCheck Kernel.stepC RC 1000 (80 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 81 for `C`: seeds `810000 ≤ n < 820000`. -/
theorem chunkC_81 : Kernel.allCheck Kernel.stepC RC 1000 (81 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 82 for `C`: seeds `820000 ≤ n < 830000`. -/
theorem chunkC_82 : Kernel.allCheck Kernel.stepC RC 1000 (82 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 83 for `C`: seeds `830000 ≤ n < 840000`. -/
theorem chunkC_83 : Kernel.allCheck Kernel.stepC RC 1000 (83 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 84 for `C`: seeds `840000 ≤ n < 850000`. -/
theorem chunkC_84 : Kernel.allCheck Kernel.stepC RC 1000 (84 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 85 for `C`: seeds `850000 ≤ n < 860000`. -/
theorem chunkC_85 : Kernel.allCheck Kernel.stepC RC 1000 (85 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 86 for `C`: seeds `860000 ≤ n < 870000`. -/
theorem chunkC_86 : Kernel.allCheck Kernel.stepC RC 1000 (86 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 87 for `C`: seeds `870000 ≤ n < 880000`. -/
theorem chunkC_87 : Kernel.allCheck Kernel.stepC RC 1000 (87 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 88 for `C`: seeds `880000 ≤ n < 890000`. -/
theorem chunkC_88 : Kernel.allCheck Kernel.stepC RC 1000 (88 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 89 for `C`: seeds `890000 ≤ n < 900000`. -/
theorem chunkC_89 : Kernel.allCheck Kernel.stepC RC 1000 (89 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
