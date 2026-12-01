/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksC.Part3

Kernel evaluation of the census checker for the map `C` on the seeds
`300000 ≤ n < 400000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 30 for `C`: seeds `300000 ≤ n < 310000`. -/
theorem chunkC_30 : Kernel.allCheck Kernel.stepC RC 1000 (30 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 31 for `C`: seeds `310000 ≤ n < 320000`. -/
theorem chunkC_31 : Kernel.allCheck Kernel.stepC RC 1000 (31 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 32 for `C`: seeds `320000 ≤ n < 330000`. -/
theorem chunkC_32 : Kernel.allCheck Kernel.stepC RC 1000 (32 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 33 for `C`: seeds `330000 ≤ n < 340000`. -/
theorem chunkC_33 : Kernel.allCheck Kernel.stepC RC 1000 (33 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 34 for `C`: seeds `340000 ≤ n < 350000`. -/
theorem chunkC_34 : Kernel.allCheck Kernel.stepC RC 1000 (34 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 35 for `C`: seeds `350000 ≤ n < 360000`. -/
theorem chunkC_35 : Kernel.allCheck Kernel.stepC RC 1000 (35 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 36 for `C`: seeds `360000 ≤ n < 370000`. -/
theorem chunkC_36 : Kernel.allCheck Kernel.stepC RC 1000 (36 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 37 for `C`: seeds `370000 ≤ n < 380000`. -/
theorem chunkC_37 : Kernel.allCheck Kernel.stepC RC 1000 (37 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 38 for `C`: seeds `380000 ≤ n < 390000`. -/
theorem chunkC_38 : Kernel.allCheck Kernel.stepC RC 1000 (38 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 39 for `C`: seeds `390000 ≤ n < 400000`. -/
theorem chunkC_39 : Kernel.allCheck Kernel.stepC RC 1000 (39 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
