/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksC.Part0

Kernel evaluation of the census checker for the map `C` on the seeds
`0 ≤ n < 100000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 0 for `C`: seeds `0 ≤ n < 10000`. -/
theorem chunkC_0 : Kernel.allCheck Kernel.stepC RC 1000 (0 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 1 for `C`: seeds `10000 ≤ n < 20000`. -/
theorem chunkC_1 : Kernel.allCheck Kernel.stepC RC 1000 (1 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 2 for `C`: seeds `20000 ≤ n < 30000`. -/
theorem chunkC_2 : Kernel.allCheck Kernel.stepC RC 1000 (2 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 3 for `C`: seeds `30000 ≤ n < 40000`. -/
theorem chunkC_3 : Kernel.allCheck Kernel.stepC RC 1000 (3 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 4 for `C`: seeds `40000 ≤ n < 50000`. -/
theorem chunkC_4 : Kernel.allCheck Kernel.stepC RC 1000 (4 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 5 for `C`: seeds `50000 ≤ n < 60000`. -/
theorem chunkC_5 : Kernel.allCheck Kernel.stepC RC 1000 (5 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 6 for `C`: seeds `60000 ≤ n < 70000`. -/
theorem chunkC_6 : Kernel.allCheck Kernel.stepC RC 1000 (6 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 7 for `C`: seeds `70000 ≤ n < 80000`. -/
theorem chunkC_7 : Kernel.allCheck Kernel.stepC RC 1000 (7 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 8 for `C`: seeds `80000 ≤ n < 90000`. -/
theorem chunkC_8 : Kernel.allCheck Kernel.stepC RC 1000 (8 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 9 for `C`: seeds `90000 ≤ n < 100000`. -/
theorem chunkC_9 : Kernel.allCheck Kernel.stepC RC 1000 (9 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
