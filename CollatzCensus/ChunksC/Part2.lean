/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksC.Part2

Kernel evaluation of the census checker for the map `C` on the seeds
`200000 ≤ n < 300000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 20 for `C`: seeds `200000 ≤ n < 210000`. -/
theorem chunkC_20 : Kernel.allCheck Kernel.stepC RC 1000 (20 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 21 for `C`: seeds `210000 ≤ n < 220000`. -/
theorem chunkC_21 : Kernel.allCheck Kernel.stepC RC 1000 (21 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 22 for `C`: seeds `220000 ≤ n < 230000`. -/
theorem chunkC_22 : Kernel.allCheck Kernel.stepC RC 1000 (22 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 23 for `C`: seeds `230000 ≤ n < 240000`. -/
theorem chunkC_23 : Kernel.allCheck Kernel.stepC RC 1000 (23 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 24 for `C`: seeds `240000 ≤ n < 250000`. -/
theorem chunkC_24 : Kernel.allCheck Kernel.stepC RC 1000 (24 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 25 for `C`: seeds `250000 ≤ n < 260000`. -/
theorem chunkC_25 : Kernel.allCheck Kernel.stepC RC 1000 (25 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 26 for `C`: seeds `260000 ≤ n < 270000`. -/
theorem chunkC_26 : Kernel.allCheck Kernel.stepC RC 1000 (26 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 27 for `C`: seeds `270000 ≤ n < 280000`. -/
theorem chunkC_27 : Kernel.allCheck Kernel.stepC RC 1000 (27 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 28 for `C`: seeds `280000 ≤ n < 290000`. -/
theorem chunkC_28 : Kernel.allCheck Kernel.stepC RC 1000 (28 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 29 for `C`: seeds `290000 ≤ n < 300000`. -/
theorem chunkC_29 : Kernel.allCheck Kernel.stepC RC 1000 (29 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
