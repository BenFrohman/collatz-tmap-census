/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksC.Part9

Kernel evaluation of the census checker for the map `C` on the seeds
`900000 ≤ n < 1000000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 90 for `C`: seeds `900000 ≤ n < 910000`. -/
theorem chunkC_90 : Kernel.allCheck Kernel.stepC RC 1000 (90 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 91 for `C`: seeds `910000 ≤ n < 920000`. -/
theorem chunkC_91 : Kernel.allCheck Kernel.stepC RC 1000 (91 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 92 for `C`: seeds `920000 ≤ n < 930000`. -/
theorem chunkC_92 : Kernel.allCheck Kernel.stepC RC 1000 (92 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 93 for `C`: seeds `930000 ≤ n < 940000`. -/
theorem chunkC_93 : Kernel.allCheck Kernel.stepC RC 1000 (93 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 94 for `C`: seeds `940000 ≤ n < 950000`. -/
theorem chunkC_94 : Kernel.allCheck Kernel.stepC RC 1000 (94 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 95 for `C`: seeds `950000 ≤ n < 960000`. -/
theorem chunkC_95 : Kernel.allCheck Kernel.stepC RC 1000 (95 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 96 for `C`: seeds `960000 ≤ n < 970000`. -/
theorem chunkC_96 : Kernel.allCheck Kernel.stepC RC 1000 (96 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 97 for `C`: seeds `970000 ≤ n < 980000`. -/
theorem chunkC_97 : Kernel.allCheck Kernel.stepC RC 1000 (97 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 98 for `C`: seeds `980000 ≤ n < 990000`. -/
theorem chunkC_98 : Kernel.allCheck Kernel.stepC RC 1000 (98 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 99 for `C`: seeds `990000 ≤ n < 1000000`. -/
theorem chunkC_99 : Kernel.allCheck Kernel.stepC RC 1000 (99 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
