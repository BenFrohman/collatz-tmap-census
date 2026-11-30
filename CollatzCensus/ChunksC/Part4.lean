/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksC.Part4

Kernel evaluation of the census checker for the map `C` on the seeds
`400000 ≤ n < 500000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 40 for `C`: seeds `400000 ≤ n < 410000`. -/
theorem chunkC_40 : Kernel.allCheck Kernel.stepC RC 1000 (40 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 41 for `C`: seeds `410000 ≤ n < 420000`. -/
theorem chunkC_41 : Kernel.allCheck Kernel.stepC RC 1000 (41 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 42 for `C`: seeds `420000 ≤ n < 430000`. -/
theorem chunkC_42 : Kernel.allCheck Kernel.stepC RC 1000 (42 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 43 for `C`: seeds `430000 ≤ n < 440000`. -/
theorem chunkC_43 : Kernel.allCheck Kernel.stepC RC 1000 (43 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 44 for `C`: seeds `440000 ≤ n < 450000`. -/
theorem chunkC_44 : Kernel.allCheck Kernel.stepC RC 1000 (44 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 45 for `C`: seeds `450000 ≤ n < 460000`. -/
theorem chunkC_45 : Kernel.allCheck Kernel.stepC RC 1000 (45 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 46 for `C`: seeds `460000 ≤ n < 470000`. -/
theorem chunkC_46 : Kernel.allCheck Kernel.stepC RC 1000 (46 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 47 for `C`: seeds `470000 ≤ n < 480000`. -/
theorem chunkC_47 : Kernel.allCheck Kernel.stepC RC 1000 (47 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 48 for `C`: seeds `480000 ≤ n < 490000`. -/
theorem chunkC_48 : Kernel.allCheck Kernel.stepC RC 1000 (48 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 49 for `C`: seeds `490000 ≤ n < 500000`. -/
theorem chunkC_49 : Kernel.allCheck Kernel.stepC RC 1000 (49 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
