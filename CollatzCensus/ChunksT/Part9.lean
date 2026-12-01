/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part9

Kernel evaluation of the census checker for the map `T` on the seeds
`900000 ≤ n < 1000000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 90 for `T`: seeds `900000 ≤ n < 910000`. -/
theorem chunkT_90 : Kernel.allCheck Kernel.stepT RT 1000 (90 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 91 for `T`: seeds `910000 ≤ n < 920000`. -/
theorem chunkT_91 : Kernel.allCheck Kernel.stepT RT 1000 (91 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 92 for `T`: seeds `920000 ≤ n < 930000`. -/
theorem chunkT_92 : Kernel.allCheck Kernel.stepT RT 1000 (92 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 93 for `T`: seeds `930000 ≤ n < 940000`. -/
theorem chunkT_93 : Kernel.allCheck Kernel.stepT RT 1000 (93 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 94 for `T`: seeds `940000 ≤ n < 950000`. -/
theorem chunkT_94 : Kernel.allCheck Kernel.stepT RT 1000 (94 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 95 for `T`: seeds `950000 ≤ n < 960000`. -/
theorem chunkT_95 : Kernel.allCheck Kernel.stepT RT 1000 (95 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 96 for `T`: seeds `960000 ≤ n < 970000`. -/
theorem chunkT_96 : Kernel.allCheck Kernel.stepT RT 1000 (96 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 97 for `T`: seeds `970000 ≤ n < 980000`. -/
theorem chunkT_97 : Kernel.allCheck Kernel.stepT RT 1000 (97 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 98 for `T`: seeds `980000 ≤ n < 990000`. -/
theorem chunkT_98 : Kernel.allCheck Kernel.stepT RT 1000 (98 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 99 for `T`: seeds `990000 ≤ n < 1000000`. -/
theorem chunkT_99 : Kernel.allCheck Kernel.stepT RT 1000 (99 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
