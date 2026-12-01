/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part7

Kernel evaluation of the census checker for the map `T` on the seeds
`700000 ≤ n < 800000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 70 for `T`: seeds `700000 ≤ n < 710000`. -/
theorem chunkT_70 : Kernel.allCheck Kernel.stepT RT 1000 (70 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 71 for `T`: seeds `710000 ≤ n < 720000`. -/
theorem chunkT_71 : Kernel.allCheck Kernel.stepT RT 1000 (71 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 72 for `T`: seeds `720000 ≤ n < 730000`. -/
theorem chunkT_72 : Kernel.allCheck Kernel.stepT RT 1000 (72 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 73 for `T`: seeds `730000 ≤ n < 740000`. -/
theorem chunkT_73 : Kernel.allCheck Kernel.stepT RT 1000 (73 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 74 for `T`: seeds `740000 ≤ n < 750000`. -/
theorem chunkT_74 : Kernel.allCheck Kernel.stepT RT 1000 (74 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 75 for `T`: seeds `750000 ≤ n < 760000`. -/
theorem chunkT_75 : Kernel.allCheck Kernel.stepT RT 1000 (75 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 76 for `T`: seeds `760000 ≤ n < 770000`. -/
theorem chunkT_76 : Kernel.allCheck Kernel.stepT RT 1000 (76 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 77 for `T`: seeds `770000 ≤ n < 780000`. -/
theorem chunkT_77 : Kernel.allCheck Kernel.stepT RT 1000 (77 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 78 for `T`: seeds `780000 ≤ n < 790000`. -/
theorem chunkT_78 : Kernel.allCheck Kernel.stepT RT 1000 (78 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 79 for `T`: seeds `790000 ≤ n < 800000`. -/
theorem chunkT_79 : Kernel.allCheck Kernel.stepT RT 1000 (79 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
